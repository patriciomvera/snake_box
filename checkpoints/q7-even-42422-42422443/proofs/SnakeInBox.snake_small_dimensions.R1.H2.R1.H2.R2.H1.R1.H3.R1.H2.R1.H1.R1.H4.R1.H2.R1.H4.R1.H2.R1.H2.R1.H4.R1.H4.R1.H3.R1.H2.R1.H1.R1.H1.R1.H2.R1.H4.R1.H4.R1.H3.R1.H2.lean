import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s30327 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 7674728333653995716650) (lf 155653)) (node (lf 11342749833) (lf 7600842277067709333544) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 1004413776705437704) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 9002758780282980319240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 107212048367632) (lf 8117504239017405317170) (lf 5033517067)) (node (lf 1089973376418857106) (lf 8855256906177794457646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 828753594659684364) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 954870336271843392) (lf 8707809069770579001418) (lf 5838921751)) (node (lf 12416630952) (lf 1135023662652096564) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057755) (lf 990896933328093234) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 828743699055116308) (lf 2023615) (lf 2023615))) (node (node (lf 6510092321) (lf 783705503489703952) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 8043744299713359953998) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 990906280049344592) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 7674647265562168016932) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1098979471933243440) (lf 1335443)) (node (lf 15906201765) (lf 7084387486198430908456) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125265038) (lf 12818186252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 6936804508817045258248) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 9002902921859335503928) (lf 11745222795)) (node (lf 64325255864357) (lf 8265069182209072152622) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 882795693293994020) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 990889780730806284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269907) (lf 1008919577168183374) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 9298023804341949300790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 990896933730746424) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 7453313349478921994260) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 954842291477315600) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 8265105231896812109908) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1099008064269221996) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 8117450188125295378468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 990902974870536240) (lf 11074183301)) (node (lf 131403384971431) (lf 927833890268758056) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353743) (lf 111057050353676) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867109) (lf 8707754990291166740488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114908697059465) (lf 116559171977268) (lf 7748515319844572790844) (lf 114908697059465)) (node (lf 101717107957911) (lf 1008901982096457774) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 93464864096298) (lf 6510272597) (lf 6510272597)) (node (lf 141304224653533) (lf 909834881834975244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853200020) (lf 1080981571400237142) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980123837) (lf 9298167921729048674362) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 891820484734795844) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227913) (lf 8117450179329202356244) (lf 3227913) (lf 3227913))) (node (node (lf 100617059377319) (lf 7896071233846752313360) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107553867) (lf 1008923972329013334) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 1098953083653816328) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 801731996492890150) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 9002839868166017318962) (lf 1122313)) (node (lf 62126769446929) (lf 9298167911833444024360) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 1004392886789505044) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 828743699054886924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161191059) (lf 1008906383028650038) (lf 8117504248913009967172) (lf 14161191059)) (node (lf 3825655849) (lf 954868679756480564) (lf 3825655849) (lf 3825655849)) (node (lf 67626072629275) (lf 111057050353712) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007727) (lf 1099008059235991564) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 1135039058432458864) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 963875881427320896) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 1099000917779185732) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 765702099828031524) (lf 3440927) (lf 3440927))) (node (node (lf 22542605918217) (lf 8265105194513416765456) (lf 22542605918217) (lf 22542605918217)) (node (lf 5033730061) (lf 122604673400840) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399416036) (lf 6125057697579801018376) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359055) (lf 8707745999584586399782) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 891810587452260400) (lf 1106053)) (node (lf 32438747488267) (lf 8855220874082240544808) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 1062924286098661384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 828737101985349640) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624500363) (lf 783718705078321192) (lf 9003074055346641010738) (lf 13624500363)) (node (lf 31339638579221) (lf 8264979110216524578862) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433477) (lf 1062930883168428052) (lf 7852433477) (lf 7852433477)) (node (lf 16980599027) (lf 828755793682972684) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 981891934036115520) (lf 9003002014245277368400) (lf 14429642887)) (node (lf 67624059232307) (lf 1135024762163740724) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057749) (lf 1004406083345154104) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 909808493555744788) (lf 2105473) (lf 2105473))) (node (node (lf 12953329809) (lf 7600842263873569800208) (lf 12953329809) (lf 12953329809)) (node (lf 15369543813) (lf 9298122896727891165262) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 1062972121565462608) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 6936804524210208047140) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3178869) (lf 990895278289027120) (lf 872488965)) (node (lf 129754989936804) (lf 837761897721184296) (lf 129754989936804) (lf 129754989936804)) (node (lf 7583965263) (lf 97862910623756) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 8707691939896383438856) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 981880387217866798) (lf 9002920936257845018680) (lf 13892968591)) (node (lf 64325524299797) (lf 8265096203806836424750) (lf 64325524299797) (lf 64325524299797)) (node (lf 990909030104334484) (lf 1004417077119418404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658419804) (lf 891813885987192844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1135020366734786638) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1080963974181027894) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 1098979471933562936) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 8707691946493453205524) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414891845003001860) (lf 1080943082922737680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027382981) (lf 8265123246295321624660) (lf 14027382981) (lf 14027382981)) (node (lf 1974503) (lf 738665108095467528) (lf 1974503) (lf 1974503)) (node (lf 3277117) (lf 8707755005684329529380) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3441021) (lf 990906273405468720) (lf 1105927)) (node (lf 1071961176664260750) (lf 8265096200508301541416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948497) (lf 122609505796108) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 8707773004689676255240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114358941237384) (lf 123156241842228) (lf 8117477222917199183932) (lf 114358941237384)) (node (lf 135801968418983) (lf 1135002771931463726) (lf 135801968418983) (lf 135801968418983)) (node (lf 794711) (lf 882810541734133802) (lf 794711) (lf 794711)) (node (lf 139104664527037) (lf 1098986069003108364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 532543) (lf 8043708263219759530048) (lf 532543) (lf 532543)) (node (lf 1153045214564843680) (lf 936856487451033668) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 864770301345923088) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 1135024762164019286) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 666607514862911496) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 1098969576328527910) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 837759150552727568) (lf 8117414167024857743410) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 1004400583371014164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 936830091722391564) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 107214598504502) (lf 8707809066472044118084) (lf 14161240211)) (node (lf 66524816023605) (lf 1080969471201902644) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825607806998102042) (lf 120952655151152) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 6789140490831622602772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 756683905725431824) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151800) (lf 8855446067257749012544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1099000917913403462) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 846766893926055972) (lf 3195173) (lf 3195173))) (node (node (lf 31339370061861) (lf 8265123208911926280208) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241787973) (lf 1004384089891045384) (lf 6241787973) (lf 6241787973)) (node (lf 7449960527) (lf 6789140484234552836104) (lf 7449960527) (lf 7449960527)) (node (lf 3539279) (lf 7748569350945473429542) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 846777889042399280) (lf 1597573)) (node (lf 12550791339) (lf 864783491727261736) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967755) (lf 81370235961356) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194349) (lf 990866690986606600) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 878307491728326696) (lf 7453367412465659838520) (lf 1171471)) (node (lf 64325524299827) (lf 7822284274044454305838) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 105014366699556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 107756703318028) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825377289) (lf 1080971125838446656) (lf 9003074078436385194076) (lf 3825377289)) (node (lf 94905178124558541550665770) (lf 1080987063388209204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 891817741928415288) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 6789203541226405904404) (lf 8658067521) (lf 8658067521))) (node (node (lf 303139) (lf 8264925050528321617936) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 9298140911126400680014) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15369543845) (lf 990907373118521426) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 8707691955289546227748) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 936856480001851440) (lf 2483134469)) (node (lf 15839232164) (lf 8043645199630836695080) (lf 15839232164) (lf 15839232164)) (node (lf 62127843434513) (lf 105015977410572) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 8707709954294892953608) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 95668451344430) (lf 9002947957855609290808) (lf 26939175837705)) (node (lf 31339772796967) (lf 8265105211006091182126) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151175) (lf 1098983323445657636) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792886373586534460) (lf 990893079265738764) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684845205) (lf 1008922875703066708) (lf 12684845205) (lf 12684845205)) (node (lf 1423205656265465908) (lf 8265006138411358617658) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 7453331363877431509012) (lf 3219847) (lf 3219847))) (node (node (lf 1026913085091496068) (lf 8855256889685120040976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027382921) (lf 9298167936022699835476) (lf 14027382921) (lf 14027382921)) (node (lf 1876137) (lf 846751500762972168) (lf 1876137) (lf 1876137)) (node (lf 3440961) (lf 8117504231320823922724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1098993765584617520) (lf 9597689991)) (node (lf 26941189333009) (lf 8265105207707556298792) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 120952655151116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 8707800026287440527368) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 10939727924) (lf 9002947960054632546364) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1080963973643681844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991317) (lf 122607492284464) (lf 991317) (lf 991317)) (node (lf 9445872513900345000124) (lf 1062960569982205964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 1135026965952036954) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 9298086860234290741312) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1004418178778546244) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 9002947938064399990804) (lf 3457297) (lf 3457297))) (node (node (lf 6715398561535624495238) (lf 8265069165716397735952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 1080983765390327898) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 9002812839971183280166) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454789) (lf 954852740864573456) (lf 7674728338052042227762) (lf 92918464454789)) (node (lf 92487031301390908245950482) (lf 963865983540690990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 882810540257738772) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 801730896981164044) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704687637) (lf 927843788759089210) (lf 9003074065242245660740) (lf 5704687637)) (node (lf 4362543145) (lf 1080977167783411764) (lf 4362543145) (lf 4362543145)) (node (lf 120410684874907) (lf 1004403883919212594) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 8707601874500905631764) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 7600815242275805528080) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 9298239982621621616704) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 990902981514461258) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 945846087204601892) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335525) (lf 9298167898639304491024) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787917) (lf 122604673695752) (lf 6241787917) (lf 6241787917)) (node (lf 16175194343) (lf 7674584199774221926408) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 936842186350526506) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 936849882931986480) (lf 1597575)) (node (lf 15772115115) (lf 92367030222888) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 122606552645644) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177937) (lf 7231925392399170682888) (lf 16175177937) (lf 16175177937))) (node (node (lf 9731956875) (lf 107213658980392) (lf 8707746009480191049784) (lf 9731956875)) (node (lf 33538930286629) (lf 8855301942174068244526) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319301) (lf 1004403882979688484) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 129749620228108) (lf 16846119099) (lf 16846119099))) (node (node (lf 466953) (lf 1135014321366990912) (lf 466953) (lf 466953)) (node (lf 138001394393267) (lf 1135039055815114804) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 936849883938816056) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 8707664924895688933396) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351843) (lf 819734300642934800) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1080977168320561230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958119) (lf 1062970465587028060) (lf 1958119) (lf 1958119)) (node (lf 3424565) (lf 8117414159328276348964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 936857579513495600) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 9298023796645367906344) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 107758515421196) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 102265520603188) (lf 9003002001051137835064) (lf 82209907429028706310520840)) (node (lf 93694038668630720082395158) (lf 8265123225404600696878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1004406082137194534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180221) (lf 909830483788398604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607393) (lf 1135023667417153620) (lf 14832607393) (lf 14832607393)) (node (lf 1548475) (lf 8265069188806141919290) (lf 1548475) (lf 1548475)) (node (lf 6510321745) (lf 1004417078730031164) (lf 6510321745) (lf 6510321745)) (node (lf 3326211) (lf 9002857866071852417044) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 8855274904083629555728) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613961) (lf 8265123247394833252438) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 936823494652559368) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 8707854084876131860516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 6936804531906789441586) (lf 13355835527)) (node (lf 62125695688721) (lf 8855419032465845207080) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953392339) (lf 129757338238988) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 9003074032256896827400) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570453523) (lf 864791194952532022) (lf 7674755369545411149892) (lf 5570453523)) (node (lf 3825655861) (lf 1008908577555300404) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 107764957872176) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1062963868517138444) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 954868682172563520) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 747687701318516772) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 7896161305839299887120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529803) (lf 1135039055815180400) (lf 7315529803) (lf 7315529803)) (node (lf 16980484331) (lf 7748299118475156291592) (lf 16980484331) (lf 16980484331)) (node (lf 3342667) (lf 7674674288259443916838) (lf 3342667) (lf 3342667)))) (node (node (node (lf 756683911430455428) (lf 1008913528579162128) (lf 9002893911361545863218) (lf 756683911430455428)) (node (lf 133603213598867) (lf 6863008546213539004462) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704933397) (lf 909808494965243924) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 936838887815544844) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558232961156) (lf 107214866939962) (lf 7748569370736682729546) (lf 116558232961156)) (node (lf 106115288719529) (lf 981901273039798324) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 7231871355800711905300) (lf 2056415) (lf 2056415))) (node (node (lf 532513) (lf 8264898028930557345808) (lf 532513) (lf 532513)) (node (lf 680003) (lf 8265096221399022469198) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 6789203550022498926628) (lf 3326247) (lf 3326247))) (node (node (lf 12416524455) (lf 783718697629237288) (lf 12416524455) (lf 12416524455)) (node (lf 7315431437) (lf 1004403881100640264) (lf 7315431437) (lf 7315431437)) (node (lf 16040943791) (lf 747672308155727880) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 7674647268860702900266) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 828760191729549360) (lf 155655)) (node (lf 12416524425) (lf 7822203205952626606120) (lf 12416524425) (lf 12416524425)) (node (lf 44535523139655) (lf 936823495659749384) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 765686706665242632) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 1134986279256350736) (lf 9002947954557074407474) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 819750797746552878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820741) (lf 1004418175557320724) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 882796790993436684) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 963875884313002048) (lf 8707854105766852788298) (lf 12282159251)) (node (lf 105565532897448) (lf 1008923970718318644) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241869909) (lf 1062954527366152242) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 846758097833033748) (lf 1958111) (lf 1958111))) (node (node (lf 1319057) (lf 6715398548333900709904) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 8265105228598277226574) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 990906273606893648) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 8117369123332002562084) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3482023) (lf 882808885621522480) (lf 1597587)) (node (lf 15906349227) (lf 7600896320263237877800) (lf 15906349227) (lf 15906349227)) (node (lf 8781650092016033906830) (lf 6375735308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 7231952413996934955016) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 878307492130979886) (lf 7674755362948341383224) (lf 13892706443)) (node (lf 64325255864341) (lf 927837188803641390) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 1004410480049553444) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 1062947375842476044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269899) (lf 1008919579315667022) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 8265069186607118663734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 1062954527768805432) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050817) (lf 7674674278363839266836) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773132748219717271556) (lf 963849490866274320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14430036103) (lf 8855401042256591503444) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1099008059235991647) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 8707745998485074772004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1062960569982206000) (lf 13221666949)) (node (lf 131403384971407) (lf 9298086847040151207976) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085573265) (lf 122609103093772) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 9002902895471056437256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817673) (lf 116561319460916) (lf 8117450201319434911804) (lf 114909770817673)) (node (lf 135802102669491) (lf 9298167915131978907694) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 860285396771553322) (lf 8120885333) (lf 8120885333)) (node (lf 141304224653501) (lf 936856480001851404) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 120958896832666) (lf 117658683899990) (lf 120958896832666) (lf 120958896832666)) (node (lf 16980123837) (lf 9298239979323086733370) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714698912) (lf 909834889686761540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8707745989688981749780) (lf 3293449) (lf 3293449))) (node (node (lf 96218610196615) (lf 8043645186436697161744) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 828753594659766310) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1140924423) (lf 79168327147536) (lf 7231970451485188653106) (lf 1140924423)) (node (lf 11215908654132681310224) (lf 1080956277599633448) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908639444) (lf 846758097832804364) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 8120639543) (lf 963875879145439284) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961290) (lf 114362027737136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007711) (lf 6125057704176870785044) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 1135039060579942512) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 9298122889031309770816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 6789167521225479897124) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061863) (lf 8855401004873196158992) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628107) (lf 666607515869544456) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 9002893904764476096550) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 936846584397054000) (lf 1138821)) (node (lf 58827831894059) (lf 783718702192640040) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929432590) (lf 1098953083654496264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 882780298319101960) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 909820593553129611) (lf 878297596123529256) (lf 7674692312553558081592) (lf 909820593553129611)) (node (lf 64325255864371) (lf 8855274920576303972398) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704818709) (lf 1098959680724262932) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 97859890708492) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1008911880586788928) (lf 9003074071839315427408) (lf 14429905047)) (node (lf 32439015923739) (lf 1008926169741606964) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 882810542673657912) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 936830091722620948) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 7822203192758487072784) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 8265123242996786741326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 1098992666073096272) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 7231952429390097743908) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1062952873400696880) (lf 1409359877)) (node (lf 15839084708) (lf 7600923341861002149928) (lf 15839084708) (lf 15839084708)) (node (lf 5436465169) (lf 122607492284428) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 9002839845076273135624) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 1008901984982138926) (lf 7748569360841078079544) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 8855392014166615818286) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1004418176631062564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419772) (lf 909828284765110284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1135020368882270286) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 9298239977124063477814) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 1099000916973879352) (lf 778327) (lf 778327)) (node (lf 1157563658807279808) (lf 9002839851673342902292) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10773348927598900822020) (lf 79172890689552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630405) (lf 8855419056655101018196) (lf 1630405) (lf 1630405)) (node (lf 16175128745) (lf 74770012012552) (lf 16175128745) (lf 16175128745)) (node (lf 3350935) (lf 7674755351953225105444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1062963868517138480) (lf 2617319431)) (node (lf 1071961176664227982) (lf 8855392010868080934952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898670224) (lf 115461539381260) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329300565) (lf 9002920909869565952008) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114359947894926) (lf 123158389325876) (lf 8707773033276978577468) (lf 114359947894926)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991319) (lf 882798991828877354) (lf 991319) (lf 991319)) (node (lf 139104664395965) (lf 1098987168514752524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 516155) (lf 8265069192104676802624) (lf 516155) (lf 516155)) (node (lf 843877) (lf 936856481008582724) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8707773011286746021908) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 9298023783451228373008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 8855446081551400173658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 6789203551122010554406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92918464454791) (lf 864780748316999696) (lf 9002857882564526833714) (lf 92918464454791)) (node (lf 30240126951443) (lf 837765192095268910) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929188018558074372242) (lf 860288693830090772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 1062930883167813644) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 3825639465) (lf 105561169854516) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439179) (lf 129755190755376) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 6936714443421567451156) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 6715371526736136437776) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 1008911877701107776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925283) (lf 936859779543466058) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 882795691481890852) (lf 3260709) (lf 3260709))) (node (node (lf 26940786647049) (lf 9298140877041540218896) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529797) (lf 860277697908342792) (lf 7315529797) (lf 7315529797)) (node (lf 7449927727) (lf 6936714436824497684488) (lf 7449927727) (lf 7449927727)) (node (lf 3162451) (lf 8707800042780114944038) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 882806686598234160) (lf 1138823)) (node (lf 11745452171) (lf 927833887449972776) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 122605478772748) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 1062924286098276360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3154255887) (lf 1008898686447255592) (lf 7674728341350577111096) (lf 3154255887)) (node (lf 29140480991253) (lf 7896071250339426730030) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 860285396368900132) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315707) (lf 111055640854540) (lf 16846315707) (lf 16846315707))) (node (node (lf 172041) (lf 105564055994432) (lf 172041) (lf 172041)) (node (lf 94905178124558541550665754) (lf 123153356161076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 1004411580903374904) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 6936777493816350752788) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 8855446074954330406990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1062964968028889170) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 9002839860469435924516) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 990899676335603760) (lf 4630618117)) (node (lf 1433647) (lf 8265006128515753967656) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 103360468844556) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 9002857859474782650376) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 107214061633582) (lf 8707809059874974351416) (lf 44531361882121)) (node (lf 65424767508531) (lf 8855401021365870575662) (lf 65424767508531) (lf 65424767508531)) (node (lf 7986667591) (lf 1099000915631702052) (lf 7986667591) (lf 7986667591)) (node (lf 139105067245805) (lf 1062950674377408524) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832607387) (lf 1008922877850550356) (lf 14832607387) (lf 14832607387)) (node (lf 12953559227) (lf 8855301948771138011194) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 1004411581171810364) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 7674692292762348781588) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 819734305072136208) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 1080980466855444564) (lf 1630345) (lf 1630345)) (node (lf 1974441) (lf 882780298318807048) (lf 1974441) (lf 1974441)) (node (lf 3473729) (lf 8707800041680603316260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 1062970465587003440) (lf 10134560903)) (node (lf 62125695688745) (lf 8855401018067335692328) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 122610311200780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 9002947931467330224136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 13087211572) (lf 9002956967253887303740) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 100063611633716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991329) (lf 105015708942384) (lf 991329) (lf 991329)) (node (lf 9445872513899808129212) (lf 1098989367538040844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778267) (lf 1080987066810892384) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 7896161332227578953792) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 990899676537126980) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065))) (node (node (lf 8486322024707362447522) (lf 8855364976076177129488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 1080987063925211232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533805) (lf 7305577260705321746440) (lf 8389533805) (lf 8389533805)) (node (lf 3162443) (lf 6936804525309719674918) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 963859940119330832) (lf 7748515314347014651954) (lf 9731907717)) (node (lf 92487031319405306755432466) (lf 1008901980485484590) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820755) (lf 882786897200971796) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 828752495148040204) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645083369476) (lf 1008908582051905594) (lf 7748569368537659473990) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 113257751363636) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1004406082942500914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9002749779680795328532) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 7822176171160722800656) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 1135012667536113728) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 990882084149395492) (lf 3211559) (lf 3211559))) (node (node (lf 92919941079177) (lf 1080943083460100112) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529741) (lf 860285394489851912) (lf 7315529741) (lf 7315529741)) (node (lf 16175194319) (lf 8117306057544056471560) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 1098971775351783466) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 945857082320945200) (lf 1204363)) (node (lf 15771984011) (lf 7084369471799921393704) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 91265840758796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 7674647250169005228040) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956871) (lf 95668450787374) (lf 9002893914660080746552) (lf 9731956871)) (node (lf 33538930286613) (lf 864786794020339758) (lf 33538930286613) (lf 33538930286613)) (node (lf 117112149942421) (lf 860290893927120932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 134148203610124) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450144256008) (lf 954876381639639118) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 138001394393259) (lf 138546787582004) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 1004417078461595704) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 837748699420852240) (lf 1368227) (lf 1368227)) (node (lf 14430101703) (lf 9298239990318203011150) (lf 14430101703) (lf 14430101703)) (node (lf 2023655) (lf 1062972122370768988) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 9002857874867945439268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 1062958370958917680) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 7822347321140702724136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206735) (lf 122608700391436) (lf 15101206735) (lf 15101206735)) (node (lf 16309182643) (lf 8117450172732132589576) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 107214866432052) (lf 9003074058645175894072) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 8855419035764380090414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 882796792805621798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067049149) (lf 936852081955274764) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832607381) (lf 1008923975214694486) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 8855392020763685584954) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 1004418178241675324) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 9297996761853464100880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712265) (lf 981902374564741206) (lf 1712265) (lf 1712265)) (node (lf 7181262891) (lf 945830694041518088) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 9003001990056021557284) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 10939293748) (lf 7231952437086679138354) (lf 11208417415)) (node (lf 35737416572945) (lf 9298140890235679752232) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605092925651) (lf 134153237331980) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554908754148) (lf 738671705165299724) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 8117477227315245695044) (lf 10134659219)) (node (lf 66524279136309) (lf 1080966172666970164) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 107758515421232) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 1098992666072973324) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 9298113881832055013440) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 6789149506826970382372) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 8855391997673941401616) (lf 1384489) (lf 1384489)) (node (lf 5436432397) (lf 105014367084580) (lf 5436432397) (lf 5436432397)) (node (lf 16175177957) (lf 8117233999950018412552) (lf 16175177957) (lf 16175177957)) (node (lf 3375437) (lf 8707691956389057855526) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138699) (lf 1080953530431176720) (lf 7674737345251296985138) (lf 1138699)) (node (lf 837769598262853778) (lf 7084369475098456277038) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 1004413777510744084) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131065) (lf 990882084149297164) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 8117504252211544850506) (lf 1237015)) (node (lf 105565532897448) (lf 1008922871206674484) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8707610881700160389140) (lf 2056383) (lf 2056383))) (node (node (lf 794657) (lf 8855193839290336739344) (lf 794657) (lf 794657)) (node (lf 1614019) (lf 8855392031758801862734) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1062972121162809418) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 6936777502612443775012) (lf 3162411) (lf 3162411))) (node (node (lf 11342766217) (lf 6715398561528040243240) (lf 11342766217) (lf 11342766217)) (node (lf 7315628045) (lf 1004406080123928584) (lf 7315628045) (lf 7315628045)) (node (lf 16040911055) (lf 6789149491433807593480) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 9002812842170206535722) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 846774590507466800) (lf 155659)) (node (lf 828755251310133384) (lf 7895990182247599030312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 945830694914506760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 8707628889501600137224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 33538930286643) (lf 7084387489496965791790) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852499029) (lf 990873288258060308) (lf 7852499029) (lf 7852499029)) (node (lf 8255266907) (lf 936839987327189004) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 9003074068540780544074) (lf 14429642899)) (node (lf 12886417576) (lf 1080981565829988404) (lf 12886417576) (lf 12886417576)) (node (lf 8389369947) (lf 1062972119552196658) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 882786895388868628) (lf 1958079) (lf 1958079))) (node (node (lf 1581217) (lf 6862972500923845558288) (lf 1581217) (lf 1581217)) (node (lf 11953940565910645915652) (lf 8855401038958056620110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876133) (lf 1004423677142073424) (lf 1876133) (lf 1876133)) (node (lf 3359023) (lf 8707664933691781955620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 909830483788398640) (lf 7158066364012550996100)) (node (lf 15906349221) (lf 8264979106917989695528) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 14965669900) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7453313342881852227592) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 954858789453594670) (lf 8117477220718175928376) (lf 11745222791)) (node (lf 33538661720085) (lf 9298086850338686091310) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 1004411579561197604) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329235005) (lf 1098976173398310924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1532059) (lf 1080977171206242382) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 8265096208204882935862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1062972119954849848) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 7748461254658811691028) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348927599102173218) (lf 981863889644191760) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023109831) (lf 963886876543598676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1099008066416705644) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 9002893903664964468772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 1098989367538040880) (lf 13221798021)) (node (lf 855780147877691534) (lf 7896161319033439420456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 114362027737100) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867061) (lf 7674755336560062316552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87970662170760) (lf 117658683621428) (lf 8707746011679214305340) (lf 87970662170760)) (node (lf 101717107859607) (lf 1080959576134516782) (lf 101717107859607) (lf 101717107859607)) (node (lf 712789) (lf 860288695306485802) (lf 712789) (lf 712789)) (node (lf 141304224522429) (lf 990899676335603724) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 120958896783508) (lf 117660831383638) (lf 120958896783508) (lf 120958896783508)) (node (lf 2072765) (lf 1135009369001230394) (lf 2072765) (lf 2072765)) (node (lf 1153045214564941984) (lf 909834883244310596) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 9002893894868871446548) (lf 3326217) (lf 3326217))) (node (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 1080981566367072342) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 6124985639985762959368) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 936839987327270950) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1140924421) (lf 89619861766160) (lf 7453331380370105925682) (lf 1140924421)) (node (lf 11216124826914795094032) (lf 9298239969427482083368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605092909203) (lf 1004396185324437524) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 882786895388639244) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 9002947964452679057476) (lf 14161207443)) (node (lf 35737953542185) (lf 981890277923356724) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357961242) (lf 114355585286192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 738671705970737172) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 138551552344184) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 981890279936835648) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 990900782491205702) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 801730896981262372) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663433) (lf 963849493148254224) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738765) (lf 860268901815189512) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 738665108900970504) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 7674737338654227218470) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1062947375842476080) (lf 1204357)) (node (lf 10994736874783047434250) (lf 9297942731852075089960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644899552838074382) (lf 1099000913752653832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323012656) (lf 909801896485978120) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1140957189) (lf 92369915904040) (lf 9002857885863061717048) (lf 1140957189)) (node (lf 33538661834789) (lf 837765196256067630) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433429) (lf 1099000914557960212) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 101158828245004) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1008913531800387648) (lf 9003002015344788996178) (lf 963870385950048390)) (node (lf 67623924949035) (lf 1080983764853276724) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 882806688410271800) (lf 8389369941) (lf 8389369941)) (node (lf 8658067569) (lf 1062930883168043028) (lf 8658067569) (lf 8658067569))) (node (node (lf 15101075617) (lf 7895990169053459496976) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1099000918584492112) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 7674674287159932289060) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 1098981670956531760) (lf 2483101701)) (node (lf 15839232170) (lf 7822284270745919422504) (lf 15839232170) (lf 15839232170)) (node (lf 62128917192783) (lf 105015708942348) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 7231970428395444469768) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 8117504242315940200504) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 954858786567913518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 990896932388569124) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 936849882931986444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 1135007169977974838) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 882810542942093372) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371))) (node (node (lf 11342749829) (lf 1134986279256490000) (lf 11342749829) (lf 11342749829)) (node (lf 13356277897) (lf 8855446078252865290324) (lf 13356277897) (lf 13356277897)) (node (lf 1892521) (lf 801715503818178568) (lf 1892521) (lf 1892521)) (node (lf 3375425) (lf 8707773020082839044132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1098992666072973360) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 954855488033030184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 115455096930316) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7748569334452799012872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233928) (lf 131952334995508) (lf 8117504244514963456060) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 954863182198259764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 909820589593149482) (lf 8120967253) (lf 8120967253)) (node (lf 139104127525053) (lf 936859778536783884) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 516151) (lf 8855365002464456196160) (lf 516151) (lf 516151)) (node (lf 876645) (lf 945863686705791044) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 8117504222524730900500) (lf 3326221) (lf 3326221))) (node (node (lf 127005875364007) (lf 7822347307946563190800) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1008926171352268890) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 6789068426640514777096) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 7231925408891845099558) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9731907719) (lf 878307490117713936) (lf 7305793456577180106802) (lf 9731907719)) (node (lf 32439284424723) (lf 864786790262145070) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206032956583854226) (lf 1004403881905946644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 1098959680723648524) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 864793393975787578) (lf 8707854102468317904964) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 1135012667535654964) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139083) (lf 134155384815664) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 7231862348601457147924) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 6862945479326081286160) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 9298167925027583557696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 1004417079669555274) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 891802890870849572) (lf 3309861) (lf 3309861))) (node (node (lf 31338833158153) (lf 8855446040869469945872) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436383245) (lf 1004392885984198664) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 9003074048749571244070) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 891813885987192880) (lf 1204359)) (node (lf 15772016811) (lf 1008898681950601256) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 105014366601228) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 1098953083654111240) (lf 16175194321) (lf 16175194321))) (node (node (lf 5301739535) (lf 1080956280485314600) (lf 7748515317645549535288) (lf 5301739535)) (node (lf 64324987412517) (lf 8043645202929371578414) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 1004400584444756004) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250203) (lf 114354578391052) (lf 16846250203) (lf 16846250203))) (node (node (lf 466965) (lf 107215269593152) (lf 466965) (lf 466965)) (node (lf 103916399648939) (lf 1135030259721961524) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 1004413779926663224) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 7231925398996240449556) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 783705508053106704) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 1008919574282502222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 1099000918718709842) (lf 7449927751) (lf 7449927751)) (node (lf 3326259) (lf 7231970443788607258660) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 1062957271447273520) (lf 2483200005)) (node (lf 26941189349415) (lf 8855301938875533361192) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223377) (lf 122608163454988) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 7453367386077380771848) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 1135002774548742190) (lf 9002956965054864048184) (lf 44533509398541)) (node (lf 30239992635415) (lf 963865985822670894) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 860288695038050342) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 1098979471933243404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12684894357) (lf 1080980471888609364) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 864793391090106426) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 909830485197799484) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 8117414150532183326740) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 9297978747454954586128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712325) (lf 9298239993616737894484) (lf 1712325) (lf 1712325)) (node (lf 131956832239784) (lf 891787497707765768) (lf 131956832239784) (lf 131956832239784)) (node (lf 3506497) (lf 9002947946860493013028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 1098999263142838320) (lf 11208302727)) (node (lf 35737416622097) (lf 963862687287787560) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 129755190755340) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 9002956938666584981512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 138549404860468) (lf 9003002003250161090620) (lf 5570207763)) (node (lf 1515577) (lf 864793387331960884) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272724) (lf 122607894986800) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9335178535360133824700) (lf 945870276460675084) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778255) (lf 123156242038880) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 8265096213702441074752) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1004423676336767044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 9003001981259928535060) (lf 3522833) (lf 3522833))) (node (node (lf 8486285992611741450374) (lf 927820696129224720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432453) (lf 9298240000213807661152) (lf 5436432453) (lf 5436432453)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 7231952430489609371686) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520453) (lf 981874338628845584) (lf 8117450195821876772914) (lf 11342520453)) (node (lf 133603213631667) (lf 1080959575597154350) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933445) (lf 1004410478975811604) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 882795691481792524) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 8707854103567829532742) (lf 14295408787)) (node (lf 8120705081) (lf 1135020364117164084) (lf 8120705081) (lf 8120705081)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 747678905225494548) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 7895963147455695224848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 7896161339924160348238) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004423676739420234) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1062939679261065252) (lf 3227943) (lf 3227943))) (node (node (lf 11342766245) (lf 9298239956233342550032) (lf 11342766245) (lf 11342766245)) (node (lf 7315628101) (lf 1004400582565707784) (lf 7315628101) (lf 7315628101)) (node (lf 16175194287) (lf 8707601867903835865096) (lf 16175194287) (lf 16175194287)) (node (lf 3211609) (lf 6789203553321033809962) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 990893079265738800) (lf 1335435)) (node (lf 8633913991695749628042) (lf 8264961092519480180776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 105014769303564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952529) (lf 8707664918298619166728) (lf 17248952529) (lf 17248952529))) (node (node (lf 11745239183) (lf 819750800632234030) (lf 7674737348549831868472) (lf 11745239183)) (node (lf 64325524332597) (lf 9298023799943902789678) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470319253) (lf 1004406082002976804) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727732019293) (lf 828760191729549324) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 954876383787122766) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 8855301946572114755638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305045) (lf 945860937456959544) (lf 15101305045) (lf 15101305045)) (node (lf 8657838145) (lf 6936804515414115024916) (lf 8657838145) (lf 8657838145))) (node (node (lf 1400995) (lf 864770297587728400) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1135020364117508174) (lf 15503843527) (lf 15503843527)) (node (lf 1892551) (lf 1098999268176199772) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 7453367401470543560740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 1098987168514752560) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 8265069178910537269288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 108858027065356) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 105564055535668) (lf 7453367414664683094076) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 981880384332185646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1062940778773078054) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 1062952873400696844) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103364831690900) (lf 1008923977362178134) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091067) (lf 8265123232001670463546) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474257) (lf 1099000917242314812) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553314) (lf 7600923328666862616592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114362498449544) (lf 9298140915524447191126) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040960235) (lf 990866690986311688) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 9003074047650059616292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 107215269134371) (lf 7674674294856513683506) (lf 13356032135)) (node (lf 62126769446953) (lf 8855446054063609479208) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211795902611) (lf 134148203995148) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554908754132) (lf 81367081844748) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10403094675) (lf 927841589735833654) (lf 8707773037675025088580) (lf 10403094675)) (node (lf 35737953558569) (lf 102262634922036) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 108858027065392) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 1062970465587003404) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 131952335061104) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241712) (lf 8265105220901695832128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7674593222366639472676) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 954842293893496848) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738821) (lf 105012487356424) (lf 6241738821) (lf 6241738821)) (node (lf 16980517101) (lf 8707529810309797806088) (lf 16980517101) (lf 16980517101)) (node (lf 3391821) (lf 9002839861568947552294) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885787659) (lf 1080971122617221136) (lf 9002902918560800620594) (lf 2885787659)) (node (lf 1089973376620322978) (lf 7822239238048180518958) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 936830092729516052) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 1062939679260966924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 450583) (lf 927847087293972544) (lf 8707800062571324244042) (lf 450583)) (node (lf 105565532897448) (lf 1080980466318344244) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 909824987639660594) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8707628896098669903892) (lf 2023663) (lf 2023663))) (node (node (lf 4362346513) (lf 756683910288834576) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 954876378753957966) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1099000918181838922) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 7231925407792333471780) (lf 3195179) (lf 3195179))) (node (node (lf 101716168319113) (lf 6862972514117985091624) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802479684) (lf 882810539452432392) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040911023) (lf 7674593206973476683784) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 7674674290458467172394) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 882803388063301680) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8264925063722461151272) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1062954524547579912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132323242064) (lf 801715503818473480) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 1134986279256612880) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 31339638579237) (lf 7822257252446690033710) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820693) (lf 1062954525352886292) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 1062940778772611084) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 981890282822516800) (lf 8707854109065387671632) (lf 12282159239)) (node (lf 33539064487979) (lf 117655797940276) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1099000916571226162) (lf 6510321749) (lf 6510321749)) (node (lf 9445859000902036996286) (lf 891794094777827348) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1843361) (lf 7084333429808762830864) (lf 1843361) (lf 1843361)) (node (lf 14295801989) (lf 963883578008715342) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 1062963868517261392) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 9002812838871671652388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3539313) (lf 936852081955274800) (lf 1089541)) (node (lf 12617859236) (lf 8855274917277769089064) (lf 12617859236) (lf 12617859236)) (node (lf 6510223439) (lf 105015306240012) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 7674674271766769500168) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 963865988708352046) (lf 8707773031077955321912) (lf 13892706439)) (node (lf 64325524299813) (lf 7896161322331974303790) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364932) (lf 936838888822538276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68726792364093) (lf 882806686598234124) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1794203) (lf 113262784872526) (lf 1794203) (lf 1794203)) (node (lf 1548349) (lf 8265123229802647207990) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1098983324787834936) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 8117396136133673811988) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773348921001831055364) (lf 1008885487811067920) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 9298122900026426048596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 666607512983797768) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 882795696851320965) (lf 3416479) (lf 945870276460675120) (lf 882795696851320965)) (node (lf 1071961176664260774) (lf 8043735271623384268840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 114355585286156) (lf 15101206673) (lf 15101206673)) (node (lf 66528306044981) (lf 8117477194329896861704) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 936836693155233928) (lf 117660831105076) (lf 9002893916859104002108) (lf 936836693155233928)) (node (lf 100617327796375) (lf 9298239972726016966702) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 1004403883382341674) (lf 8120967255) (lf 8120967255)) (node (lf 139104664527069) (lf 1062957271447273484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120958896832660) (lf 1135024766928781398) (lf 120958896832660) (lf 120958896832660)) (node (lf 1564735) (lf 7822347334334842257472) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 1004413780731969604) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178765) (lf 8707754996888236507156) (lf 3178765) (lf 3178765))) (node (node (lf 100616656707719) (lf 8855301925681393827856) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 9298239994716249522262) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 1062940778772693030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2751602697) (lf 819744752043212816) (lf 7674692309255023198258) (lf 2751602697)) (node (lf 1466419) (lf 1134999473396580392) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 122605479002132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 909808493555515404) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 100066497855542) (lf 8117513256112264724548) (lf 12013756563)) (node (lf 4362543157) (lf 1008911876090232884) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608357357895706) (lf 120959097602096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 6567779561946705330196) (lf 909407) (lf 909407))) (node (node (lf 1564827) (lf 6420223621556246741008) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 9298140903429819285568) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 1062958370959122502) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 828752495148138532) (lf 3178789) (lf 3178789))) (node (node (lf 31338833174537) (lf 9298122862643030704144) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480589) (lf 666607518017028104) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 6567779555349635563528) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 8707755006783841157158) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1098976173398310960) (lf 1335429)) (node (lf 10994736881380117200906) (lf 819747494782468136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858300615) (lf 105013292728332) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 936823494652854280) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1206973497100812292) (lf 864783498371137576) (lf 7305793459875714990136) (lf 1206973497100812292)) (node (lf 33538661834773) (lf 7600923345159537033262) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045637) (lf 1004393987374891044) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 103358119936012) (lf 16980598971) (lf 16980598971))) (node (node (lf 188437) (lf 1080969474624847936) (lf 9003074072938827055186) (lf 188437)) (node (lf 67623924883483) (lf 119854821228596) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890978005) (lf 1004410481391730744) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 1098959680723877908) (lf 8658067553) (lf 8658067553))) (node (node (lf 1335331) (lf 8043564121643404345360) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 981897976518230094) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 990907379560972370) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 8117396144929766834212) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 909834881834975280) (lf 4630585349)) (node (lf 129754989936804) (lf 7896071247040891846696) (lf 129754989936804) (lf 129754989936804)) (node (lf 53331750412305) (lf 122607894986764) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 7674692286165279014920) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 1080971124630487086) (lf 8707800052675719594040) (lf 26939175854093)) (node (lf 1499191) (lf 9298113871936450363438) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1062972118612672548) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 945857082320945164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 981901280086278228) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 7600923351756606799930) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 882808887433527356) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 7305757411287486660628) (lf 3187075) (lf 3187075))) (node (node (lf 15369314469) (lf 7084369458605781860368) (lf 15369314469) (lf 15369314469)) (node (lf 1712327) (lf 1008922872817385556) (lf 1712327) (lf 1712327)) (node (lf 1974501) (lf 828737101985054728) (lf 1974501) (lf 1974501)) (node (lf 3408193) (lf 7748569349845961801764) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1062964968028782640) (lf 4765048839)) (node (lf 35737416622121) (lf 9298113868637915480104) (lf 35737416622121) (lf 35737416622121)) (node (lf 50033618231379) (lf 120959097602060) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 8117504215927661133832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114359947894920) (lf 131954482479156) (lf 8707800054874742849596) (lf 114359947894920)) (node (lf 9076653869361651925142) (lf 1008906378532012084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 105015306240048) (lf 794709) (lf 794709)) (node (lf 9445872513900345131196) (lf 990902974870536204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 119859854639194) (lf 221207) (lf 221207)) (node (lf 516143) (lf 927847084408291392) (lf 516143) (lf 516143)) (node (lf 942181) (lf 945863680263340100) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 8707800032884510294036) (lf 3375377) (lf 3375377))) (node (node (lf 127005875298439) (lf 7896134284241535614992) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 9298167939321234718810) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 6936642379230459625480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 7674647266661679644710) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520455) (lf 927831143100301328) (lf 7453367409167124955186) (lf 11342520455)) (node (lf 63225878470707) (lf 954858784151732270) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 1004406080929234964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 90163174998028) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 878307492936286266) (lf 9003002007648207601732) (lf 1220629)) (node (lf 8120639541) (lf 1008919572671742004) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 860288695843356722) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 7674584206371291693076) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 7084306408210998558736) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 1080969471739166784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 936838887815643172) (lf 3326245) (lf 3326245))) (node (node (lf 31339370061833) (lf 1008885489422041104) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315628113) (lf 105012487651336) (lf 7315628113) (lf 7315628113)) (node (lf 16175194347) (lf 7453223270889304653832) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 828755793683021866) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 909828284765110320) (lf 1335431)) (node (lf 12550758539) (lf 1080956277062271016) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 90166329114636) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952557) (lf 6936777487219280986120) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 1080971124227833896) (lf 8117450199120411656248) (lf 5301985295)) (node (lf 64324987412501) (lf 8265006131814288850990) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 860288694903832612) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 120952453464076) (lf 16846250171) (lf 16846250171))) (node (node (lf 270345) (lf 1135012670153392192) (lf 270345) (lf 270345)) (node (lf 103916399648923) (lf 131949449314356) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 936853738202202168) (lf 14832853205) (lf 14832853205)) (node (lf 8658034753) (lf 7674647256766074994708) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 9297942718657935556624) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 9298167932724164952142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1062970471157170268) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 7674692301558441803812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 1098986069003108400) (lf 4630683653)) (node (lf 61026049810471) (lf 864783495485456424) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 107764957872140) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 7674728314962298044424) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 100066497314868) (lf 8707854095871248138296) (lf 44533509398537)) (node (lf 65424633258023) (lf 9298122879135705120814) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 1004403883113906214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180253) (lf 882808885621522444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832378005) (lf 116561319755860) (lf 14832378005) (lf 14832378005)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 936852082962071612) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 8707709960891962720276) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 7084387473004291375120) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027366537) (lf 1135023662652391508) (lf 14027366537) (lf 14027366537)) (node (lf 1925227) (lf 909801896485683208) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 8707809048879858073636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 1099008059235991600) (lf 11208351879)) (node (lf 62126769446959) (lf 8265123222106065813544) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 129749620613132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 8707854069482969071624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 138551552344116) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 35737953558581) (lf 954865381221548084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 122608163455024) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 990906273405468684) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614215221262) (lf 123158389522528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 8855392024062220468288) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1062957277017636932) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 9003074038853966594068) (lf 3178773) (lf 3178773))) (node (node (lf 8486322021408760414342) (lf 9298086833846011674640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241787979) (lf 1135030259722158176) (lf 6241787979) (lf 6241787979)) (node (lf 16175177963) (lf 7674512142180183867400) (lf 16175177963) (lf 16175177963)) (node (lf 3244363) (lf 7453313359374526644262) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342585993) (lf 1008895936393117712) (lf 8707746006181656166450) (lf 11342585993)) (node (lf 133602945163411) (lf 95665565106222) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433491) (lf 1004411578487455764) (lf 7852433491) (lf 7852433491)) (node (lf 16577781943) (lf 909817289648668684) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1080966176089964602) (lf 9003074066341757288518) (lf 14295408773)) (node (lf 8120639529) (lf 963886874261880884) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 882803389875388466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 6936723450620822208532) (lf 2056431) (lf 2056431))) (node (node (lf 270353) (lf 8043537100045640073232) (lf 270353) (lf 270353)) (node (lf 614467) (lf 8043735292514105196622) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1062960575552520266) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1098968476816900132) (lf 3309863) (lf 3309863))) (node (node (lf 101716168335497) (lf 1134986279257047056) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241689613) (lf 860288693024784392) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 9002749773083725561864) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 7231925411090868355114) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1062950674377408560) (lf 1597579)) (node (lf 12684976293) (lf 819747499211669544) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092566125297806) (lf 93464864047116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 9002812823478508863496) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 8707755016679445807160) (lf 13892722831)) (node (lf 31339638464533) (lf 7822347324439237607470) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 882810541331480612) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727731888189) (lf 882803388063301644) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6107389979) (lf 981897979403911246) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 864791192066850870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 1004418177973239864) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 927820693310439440) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 8043744303011894837332) (lf 13893165191) (lf 13893165191)) (node (lf 1892519) (lf 1098999263142862940) (lf 1892519) (lf 1892519)) (node (lf 3424567) (lf 7674728330355460833316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 936859778536783920) (lf 13221568645)) (node (lf 96218744414351) (lf 8855364989270316662824) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 111063492804620) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 113262784528436) (lf 7674728343549600366652) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 8855446057362144362542) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1099000915765919782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 1098981670956531724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120957017735316) (lf 1080981569252753494) (lf 120957017735316) (lf 120957017735316)) (node (lf 1581245) (lf 981886981401952314) (lf 1581245) (lf 1581245)) (node (lf 123709890896033) (lf 891820491177246788) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 7822284257551779889168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1062924286097981448) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 765703199339659302) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 756694357259911184) (lf 8707691962986127622194) (lf 7305658333200028598407)) (node (lf 62125695639569) (lf 1008898683561574440) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361361107) (lf 134155384815628) (lf 133605361361107) (lf 133605361361107)) (node (lf 134706416615636) (lf 801722100888010764) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 9002920942854914785348) (lf 12013707411)) (node (lf 4362543159) (lf 927847081589604404) (lf 4362543159) (lf 4362543159)) (node (lf 67626072694859) (lf 111063492804656) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 1098999263142838284) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 131954482544752) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 8855401031261475225664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 1098986069003329604) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 8707610890496253411364) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 9298113855443775946768) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480645) (lf 74773166129160) (lf 7315480645) (lf 7315480645)) (node (lf 16980484325) (lf 9002677715489687502856) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 7674728331454972461094) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 89619862323216) (lf 9002920932959310135346) (lf 5033271307)) (node (lf 1089971177395601554) (lf 8264961095818015064110) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 1004417076045676564) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1098968476816801804) (lf 2056315) (lf 2056315))) (node (node (lf 712727) (lf 927848738507571264) (lf 9002947967751213940810) (lf 712727)) (node (lf 12886417590) (lf 116556286296116) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 1004418177570586674) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 801722100888240148) (lf 2023647) (lf 2023647))) (node (node (lf 6509830161) (lf 9297915697060171284496) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 9298113889528636407886) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 945870277333106768) (lf 1941733) (lf 1941733)) (node (lf 3244331) (lf 7453286336677250744356) (lf 3244331) (lf 3244331))) (node (node (lf 12416524453) (lf 7084333443002902364200) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285802479628) (lf 882780300131205128) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 9002839863767970807850) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p30327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c0eb524584ba096c1278b17135629dc2249164a487167c0ea5241806e0e1291fc5810b6a48f62b1865a8f3f20e43cf523b84220c7291cc0671c1148de092813ca46b1f0c4165233830a0db2918c05724520752917c589071548b60969146a45701742d383a6a45302940508024870b0dcc1c252278a36151279fc477091a122479f52258d1a1464368446b870211aa911c357013a4522272c11f0d0e113c27245f18d1e0c7a2f7c5f10bde15c241bc839106d488617b82f505c6286a90fc59f0b69487602a803b00f13b4e1ef83f91da5486e7a2847921d511ae31d846aa4330e041bd84aaa42f048c09e52158e3e177436752138a6619d41d084bca42340dc787847f20a111ae075846a913322640338880a2eb1c7c8ba92030ae1483e1bf85cd0ae10c861a98320a41b00f402a80788f071eac3c142e185c20bc416f8a1e85c328dc1708b1ea41701141c5520981c211b200cc011003201e2903c05503ad4816298853308cd480e2d285a30e0d09c60cb8270a4030d6c4e48b6f23ff096454d51fd8702038423551fb8d1e0c828bac71f22e91d0e40187429d973b2c76984031db51f4e0cd859f03a51e163e98784a3f3024c11e432386a60c8a8fbc3530d1e0c8a8fac125028547ce38586450d5947c60c180ca84970d5c12551ef86a206141b351ed848e17e62fe85f90ae147ae0ca807d041d152622287250a910dbe394836ea3d32c5c58791c51635479e8f391e91d8a0f7c76e51e9a3ce47a41ee8ec6a3d30f8c8f3ced11d9e0fd476051e587e20fb41ed90daa3c7478c70480b31d19478e05a80b71b5d478678081131c112b2e89691e115960bd456951e185be0b8c57551df87ca0f8487651dd832a020410751db8cba18bc25447c390061f0a0d8c591008a06c28ecc58f0cb5475e2c391d58d92196a3adc7ab0eb5474e1fa83f71b7d44c62d39130883f14bc221809f083d474639186d2a39f10e438c85e7239b202c8e5c823104218328e4c729031a0db28e3c5e7069e0964049823aa38b1c3434085d30a0a1abc305881f908a211c40f51c3813a032a8e0c343237f1c8c1b651bd8e220d7a8ddc5270e3210e429d51b983120db28dbc573005a457a3abc78d0ead465e0c59196a3571ca48d551b58232044c78f51b3810208328d8c213042a0f42414c625091a034c329882904e51e3641f878c819f044c73240c9819e057406451af833201040d851ad84a609744c351ab8a5e06342a451a9813e031a8d3d1a70af615dc87851a79f4615cc7d251a5a34a438c2bc910aa34b15cc2ba90e4a34703ac23742bb869a0aea3dec73f0f7945ee1a4917a80b30df402c80a9074d468615f9130a33f049c09183cca33b21443c2519b8c1a46663e987e08d131a2c3448570a32f027406651959ede3f140f08e0e83ab066c0ea5131833644c28c9d04b07be40fa8c5d19321c6462c86c5193a3260f841ef8ed8a32743f41fc8ecca32317241e783cb003a1a442b8518f86a20dba8c6c5810b69462e1f383df1d8546262f382530c1944ae29a80a92255461e348845f09ed461671b8e5107f236e28c1d18321c60fdc76c518387ea0fec76151819dae441c1fc90e0a2ff149c0c0917b0a7645f63da880d901e20328bdc18106c545e6343811f062545de1a9869722eb17bc38351738a5e14742a251718c7603ac13f516f813a051e0c480c4828b05140ac8146a2db165c0278396a2d707848b4c1a722cf01a43b4873f90821cfa8b2c5f50c3d458e39787baa2c3064401881aaa2bf06448aec2a70355456e3df8819906220628acc2a70d46194a8abc67902160b3a8aac6170c221c1a8a9c48101aa03ca8a8c57b055606aa8a7c679021612ea3acc0f30ed6206c3ac514d8be6187a8a5c15d02b6092c37e82d0a29317d412551478d1a13da8a2c52f0a9144fe1bf913ea287167c0fc82c500b6075a89fc5cd01120f3a06ec0dd01b605d2414c78d107e20a2895c5ff083d09261ab82488daf14d42ff84228dab1b5437586d68fdf067c89547798a6a107a39dc73b0ef11f3e40187ce8fa7214440e47c7907e1f4a397c72f0f8d1f7e0cc81b08f93208c3ef478f86f644fa3bdc83f0ef51cd639a87ee8e631cc43e447738ee621043c7514190821dca89fc58d094a0e2a122c35704891e463b988410ef91dc641f87708eff1e44418877ea27b202c3a8c8230ea144ee0828109004944e6083810300490db61a8836ca26f1a3409384f6a26b024c12a80bca26715fc30f513180ba075a1b0c34906c144be06f827e80d701ac03880248cc71bcc377821304911976331855b0cb944b617782e705b22c7a895c0df0c6209fa894c15b02c6050a893d127212e0f84852512787ca0fdc84851258246049c1e85123a246429c1fc9090a2470f9c1f09098a17b0fe485e511ba236448c82e82912161448e14e82852105446e833908b051643427bcc15d02ca050a0d3c191034d21f67bc911b10fa3e6c143906a9ef33de414e828505323e1a88ed11d053a0a647bb51218de61bac092832090fb0a2c1508f7a90c32184488886d04b2228a430c861115e095443e50059ed20a54802511ba2363de68908291054e3de2890cf93051a418288fc25704c2261288ecf67054e408288dcf8920b20a54846486184ae098443051198de61bc488bc05700b605d288ac25704c22652889c18106bd) (ReplayFast.packedGroup 6 0x111c2a18447162e2c6c2e9851323d21794579809f0ef210841df839b251a2c1a947cb1706861c243778721030e2c6c2e98327084a10a4579809f0ef210841df839b160e150c946c4fd0a2614745878aff0d02113c35784e325171eac4255289860a0bc480c5283904a1832933c12f0d3213e28c1c39b0842183e37e84bc8c13183c36d860886872c5c50c832723062c4c21992831636499c1a18aeb030249c427f8507161e2bfc2989287a26e1164942c4c9160d4a0e21992818e320c9c2e9850b250205ec29d5281900e202c41588210d5e1b843035183a4ee460a93fc71b06c1460e58b927f064e061c8c1527f9432097c93289aaa4fb1d4c3da527b8a66116489b5279813a092293bc51f24c149d638e8360a4e700f43ef52718e3a0d848bed17d0a7549be04a8408a4db0fac748526b8f6e209a933c25d24cd49a62449012a4cf0d045755265888e498e0c59144a4c3061c2a247ff8ffe02f453b8091012a084412485ff15e5497e2f2860ca4bb14ec40688248e9f1f843a7525b8bea092292cc5ff0491484679f9210a4af02f43aa860ca4ab1cd43e0525387c23e7a7c7c33f15d63e3c924c33f06094916357882b100d44f68dd913d0179488641586ae86df0d441b74f8f943248845898b1b0a160c9c388817914320bc41af87af10561ed4406853b099e2bfc7c79245044a407c1f98e8ca48b08949224f8f864e3e3c28b8e73161e1a049245221864e061c9109182a48f1f0c3b1523b808246b2918c4351355489e80f901307f23a32910c54904ba2c5a029c127161d0146028805302e9486e2bf85b4a30745142a2843b0a9210942899182a3f3055c40a47558eaa209a8f6c01300f1477e2bf921ea37b0e6c25e45fd849645242fe85b4a367028412251b1807a46b62c287dea32317d4123518395e62c5c2f291e8a30303ac31d82808d6320ac3585175833645d28bfc19b248d45ae1ab91ec9053065c4145159805a45aa8a8c19b2461452e79f921aa26b15ec8ac5113869245fa42cd1832301215e1a9923a90ab14bc91344e58a521392429c3e723bd21461a791f885c34884170484784be46b2422c349237921062dd91b2907f1c9c30f483986fe46c2418c15f2295208e01a9150901f15ec8af480386fe46420d1c19103450d8e1a4836284770d3c11d420f832a083a106c19504190f0e1bb83c28fff05f489a453b8a4e14ea1c8c37507210e5e1ba8396857b0d3415e41bd832606f20dfc193037d06ee0c981ba847b0d3c11e4239869e08e215cc34d05710c461a58310835306440d441a5832206920d5c191035509ce0cb82728f730d24889435f86920d7a1aec34906b911561bc845487270dd41c9439586ea0e521ccc375073111461bc845088a70de422944e78a52139a204c52d0811138e29484e28ec31ee43b047b78f721eda3d3c7b90f4d1e8e3dc87a28eab1ee43aa4157901e055a3f3c80f0fcd1eae40787fe8ea7203c3a940078f56001a3b7c7ab0edd1d363d5874c8e8b1eac3a247958f561e5239bc8030e6d1d2e401874a8fe3200c3f84821904620823f2c8230fc91e6641c87989057211c42247fb908e1fea3eec8470fb91e5e423879690272144409473990a21ce23fcc8510ff11f8642887e08f4b21443d2479b90a21e6a40dc81b10551fde40d87f68f53206c3d447d790621f5a3c5c8310f151d2641887488feb21043fa4555907e1552396c83f0e591fae41f87ea8dd32154374484f90b21ba240bc8530dd1205642b86e89027213c3744555902615523b2c8170aa91d8e40a855482af1d8c0ab47618eca055a3afc76102ad1ce63af8156800f1ce400347378e6e001a399c733000d1cb63968006a2bb06442b9915ca45f010c250838a86270d2c18944e98a5213a2203c52d080d1036296840c880b14b4202440b8a5a102a22bc37908ad48b61bd922ea41b14c491645f186a617c28a3c531228d1526297854883e707cc906436f831a0dba903c19b240d482e1bd920aa41f067490751fb86a647ea904c381241146862d391a0a37705fc8dd517b8e3a45ea8eec5bb23b9470e0c491c2a33f0dfc8cf51a38c76468a928c57722c145ce0c39172a2f30d2c8bc516d86ea45b28c3c531230d45261ab9148a26f146489b424786ae091a126c3570499108e29a842289e714c4279438b86f60e2a1e9c37f07a50f361bf83cc87970dfc1e5512f833e44ba20ec5350839106e29a841a884314d421042cd86aa0b32168c35505a10b4e1aa82d288cf0e04233432586a60c9218fc353063d0c761a9831c83af066c0eb41d38336074a0ecc19b03b109ee0cf827a84ff067c13f446f870211ba234c38108d107460cd81d0897f14cc25f44bd8a6612f225dc53309750b2e1aa82ca859f0d5416746638142198a141c19f050509f60cf827c8503067c140421d833a08721d3c37d074d0f3e1bf83ce87a30dfc1e8446d870211b225bc533096d12e629984b886d30d441b4436b86a20daa1b3c35106cd1516297854489f714c427d44f78a6213da27ac53109e913e629884f8a24b0dfc89245438a5e150a2a0c52f0a81151e2978546a4570df4915520587024812927c58f235d06c60cc81b0a49b06148e0514f8a66453a8b8c19f22e1455e1aa9156a287066c8a1524b80861e3a3abc5810cb503ce06982710eae03ca924c3f30d5d1d7641c875ca48f)) (q (ReplayFast.packedGroup 6 0x145c57f52bb962605ec11c8b171626060c96a8aeb0e32234c468805322264bbc53b92bb05e22862978c12102460092029c06100a54bbe2f38719239a14ea029c4fd09fe014a96ac2390e32493458d850b0ba614ec40588210c16179421f8af2a37f06248df52d1824e050a966c7fb0fc54b1e09291f6a50f048407a814090af1bb437a86d2847326ac030823910ae4724575826125a1215e030885725ce2bac4d5823904b640a62d98a18984b4ab40ae84e490af2c4c11c89ab00c22c5c130871904be09645758a1914ee06148f7924d06da0b5417c8b1b0dde2b4c07e844b0a16174c05491bb0496202440581b30f3e208415e86e50c0d16ae390868f0da508e611c84450b551d4674b8e9107ba3a4a2d5c9ab25b64b5458b806104724724575818711a623442728add258e1c6c03085d30d060cac7c784fd0a0a014a272c12510ae0844956813d01be089c0209228847308e4589806109ca4b9c575871d13564b6c61285ab09fa14ec4058751259a02ea2d5d2871d2e142c58d423980c213949738aeb162626ac96d823914ee17d42d581451ef24a6c8a48add20522c6c2ee86d504624b2e0fa924ea053142c19590288b572c4c03092e715d61c7427e853b222649c440287f90b562c6c29085190bba2c3c11682310422161456e920b0d0e047c27383e70fff0f8481a45ab8bea01849738aeb11a623441958add024a084442b822d048e0c8c31c85d70bb615c40e68aca8473139403088d311a208e40a287ff16361c7c2ee86d50da608c4927858f0b561a223ffc061047226ac58984e525ce2bac38e92db0a1640a429d91130656202c56e875102321ffa11cc9ab01262c4c03084e525ce2bac38e92db09fa14ec40287e104722c6c28c92caa5db19c4383423993564b6c0498b1300c213949738aeb0e3a13f429d880b0ea202f4402919d222649c41958add024a186411c52cb961e4b2c975c3c1047717b4204423986a6018446988d1045a08c4103821925c608e411d8af303ce178c29a8a19035e18742d5857125d31a4c19086358c6a1c1a973c18525cb1c9c1b652e38bda08ea41cc18523e9139641c89ab25b64b545898b1700c24b8c58d844b0a6a17fc05492ad04922b742729287a50e3a5a971cb13162e4b844d5483993564b6c96a8b171626018422585350bfe02a4124929b15ba4b8458d84e5028a20e4943c50709fe2bfc9438b0e907346ec40588210c1217441fc86d5249640ca272c0a90bfe13f4290851923762bfc5878839100a108c3fc839b09c94b8628585d325bf46ec40588210c114b76377824aa55b049495652db80c205f40bf8aeb23922c4a96aca7725aa061c96d92c7a58e2c6a820d04107ee0f948175041a0660f8482052db962e018496a91c915d61c6c2f389ab01261a6c2e9860b104a20744138753233a1edc05e91c710a20d841b181e7040e0cac50c822d044e2b740d781250bc24b6634b8322a5ab2c5c4d58b1322f74b5457587190bce024c03092d9238e081c11685d10c16209441387530f6e45ea96cc787233a1d4c3d6917b817a04648bd52d5a49a2c6c0c2871900c24b5c96a91baa5af018427e850100a7014c0a152d58bce2014405919d1042471c30582070ba208b2969c62b0cbd4b462228b16a59f16bc34452cd812a4b2e21e8af2a593084437586ef0646059494d5189901620848c451cf84b2473a956c211251f4a6c37b8322a51b1c942a34061a55a0182940c7111f1f0d84357834390561eba030c343162e4a047c79281030e14bc58b8343064e234c468928f13564a3419f8aeb0e36095c53b834506720d5c04e8b1b15ba03142e98683257601840bc88450f621ebc3ae882b0d5e13f42828b0f024e05d409f80fb01de046a946d281030e4a34963c7210a3e1512946cb17067e2bac38d83271636174c963928d0c154b1e58b928f13564a042f28af30887110c04f91f0a51f2c5c96383452502061c58b832716361c342e9833f15d605f494752c784c20cfc5755281962e2c4c219834516362c4c9408b16a58b0b4456552c38ede1f12960c44522c94afe34383c109cd4af63909264a577027416a8acb2576070403881ad04094aee16a8acb0382091412582130dfa4ae689c82d0a56f025c20552b5884a1502959c69909f54ac62ed8570a55f10e41309270a4df179493752ad8b660d0a955c25501264aa61b0927d017509e6349812904f20c92953c44523554a6e1088248a46349ac30551a980ee03227c7c425086e10a44d58af300ee062c8d44343868a48c494d8b13067e2bac0c08b1b0e1e0d0c50c83270a1614ec93888110f6e21140f48f8f0c3a4a82952c11f09cd4a8e10e822aa543093c12d8a7713564a1604e91f0a4634a6c589923125362c4c1a18425084e2bcc2f9809f08420e6c9424b07873a15c2272c4e5160d4a7e0ea82d2a48b491429d529d888a4a7294dc3430e4a4a6c94b529d8e4a498a944caeb2512286294dc44506854a660c3851f0a8d4a5e0c39144a52b049c27c52938bca1022948c165018d47a634084e686870d0c8f48345067e1caa8f4c3430e122c5c50c83270e421ca458d8aeb0ba609740c391e9135605f421b928f86c21ebc3d9882b1042182c37085e50d5e2bcc27e843b0a8547a61a187090dde1c843948327251e47a2946c8270f6e05e493f51e9830e2c5c50c8aeb04ba) (ReplayFast.packedGroup 6 0x11c41c2538f8012005407c538d815e06a2923d24707094e2e1a9835506ae09f413d8563002a07626aec35306aa35749b48cf4a713076c0d3538786a60d5c9c2c5cd01120872635c58318d54e0e0f891ae9a2f1cb43b381a898d732d463583b51a2d4e061a9835526d14dfe22a937d8e6a1f3268bc35506ae1f4c1aa835103f22b2c68b537b8996134c4f049ef93ca13244f75379816245a26cec52d012e055a635c35506ae31ac1c5800903a216b40ec4d218e6e1db2635c35506ae0d4469087d3077207e45658c6a9b1f0d541ab8d658b4e01740ec4c6b97ee044c6354d21884a4de40b686fb02ce1c04925922f093613dc25d922b26f636746c78d651ae212c42018b8706aa0d5c69081f90fa536761f883d7187d34866ce867b1a414dee1aa835707960f342b0801303b14de6382817106aa0d5c210839d073e07629bbc583245d4dd6207913ea6e702bc0d553718c5e19629b7c35306aa0a0e075863b05054db62e085e0a6d72ba412a8a74a6d318c413e5367803603e28f5c3070b7247aa65accb526cb0d541a882fea6c718bc9b0c5810cbd4d7e3638660a6bb18a406c8454996b32d49adc35506a22b2a9acc49d26af038407c53558ca24d4e40d876aa6a30d4c1aa827d04f6156c00687dea69f18bc904534d86aa4d2e1a882fa807b00f42c787dea5eb179c97a5349865e21129a3c34b0d06204a9a2c79b0f594aa638d817d04c24aa29a1c19d0336091a9a0c465097d18d631c86348d5f1a0c357533f9e4642c41558f8ca32f00949149196a67b195432b85f8838b09241258215038a15c299dc6ed097908ee04b823a960f1de421083c5160d4ce6097869909ed4cde04c809b004949f693e8362a3ef0cec8fb53358cee0b4a999c70f0a0214ea998c4ff0782109c87d532f867e0db2996c6ef2232092a995c60710421ba2994c57d07094c9e26984c917914c9689d84bca64719ac171867c857b0b8c07e866b05794c8626584d117414c7e08584bea1b7048409e40e9a3ce214c86d83f92205039607480e502e94c7622c84b6a63305e498c531b830e14742a15319865e1c44173835ea62f4c5c4f7842713a94c5e21a842b17293e3e38886810a0a3e3a98ac353024a05d2989c5130a8d2b7605385f315b94c460928322a6174c2c5e952358bfe02a4210464fa46a193a947c101251d4c3e96d887ca58f0cf49635275830249d2986c68725494c2e2138b98a60f4c1c4f7843313e54c2609291faa60f10d421b8bd2a60b18c432f52d5824a4b520e5c0a50396092a981c45909754a662ff9298a60309140b582d2a5ff1ca42a252fd8e5245ca97dc33f23914be64108606a5ef1a0435752f584b2182a979c2951c2949162e99244a5df0ccc8e452e982060b2a970c12101ea04fa8bcc26922f13afe8168ebf016238ca96dc0df04f54b5e08584bca48b1c3c92252c38496070c0e58300a57748a412552a187020dfc27a52998152092a947c66f05751d863b087e88e9f1d3c05e528d8dd61bbc944c4f924e305943bc4b3f8d061a0459f525985f2463c8fac6ed0dde45ea8e3c5e7036621428cbc2130491464e0b284f8962f070412382450dfa2c5a8bdc1c104962c5e0b582d0962711648a74239866608e2579c0a924b12bae39b878080db05147bc814300da031a4d5c187251901b601d806d25e1014e57589ab00a610948f8809f15d626ac58b818300a62bcc213854916252c5e57589ab00a62c5c2148af3013e10948f84aeb80a610dc21a8b17162628660c3854891a31a5c10c832280e70d4c974406180760144012405380e623440308aeb254228648d48052984b049c289814295ff060493848d381be03e2468c05300e60324612806180c2014c0c1807323e2059409e88d311a2026c04c80c90076009407a8aff2392133c589502980ee465a612c07725112c6e8c99030961f15642b3865e95bb0e7c2104a778ff6201a272c7ab09cd02be961838480a702bc57589ab00a601cc1308b17254240a2029caeb00e6014c58984e50fbb1c8494c44e5830e01cc030902711a6234458d871106562b7409284e523ea29dc28e865d209a1a8c3ee872522891f76039904b00c22c5c2f3860b103a46748e38207044e0c8c2c586970bc1014e0398e9500c2409c57588d311a245ec53b8c2515ba0cac58d87dd162e4a3c27e850709fe014c1fb814515fe2c3c0ac90310936451a947c073209246ec28c8805161e1fe4343811f257e139c57983bf225545ee03992db22f62c5c2d9928895a705748a247dd8e3e17748b240af935601840c2836d0e124b9c58b924d23de0b548e48b1325b64a3c12f8a1905f22b4c1a680fd04b229dc58d852700e6018496b91bb10122014403880b0eba1f7441080af0ba60ffc1df912b15e6179430340af815e02c439c811b023a03bc09e528f80c24b9c58b924d23922c4c9708b1a84734b24108836d02b2057494740738472112403952778e4249da039c239088e01ca0fbc121024601aa039cb1704724aec0398aeb04ba095c50c8a77013a060c0fb52d5842247da0fbc077018901ce589817b162e2c4c0308239257606241b686f10dde0d9c1a888d311a24b5453b809d0492092c8b7821303ee015418082c502ea04840398024a5ab1c6403091bf1636142c29d88050fc206241298a1900ee03140488f79013e2bcc9758b0f099e))) (q (q (ReplayFast.packedGroup 6 0x340058009000a371c22b838f09be135c2aa83cf008600fc0228dc3004e00246e48af30cce1d9c0d381db03ba490c6e24667807e010c3f58451075612c46e94555808600fc3ad8dd489bf0f446ea8d1d0d9a1784291844507b6375a1c7c07d0b6e15842b385bf0b8237541f28ddb0d9a0e3c6f184df16010e3e6ea86230af6064422684d709f604bc1c7876715ae06aa1c7c3790f8e1fac2aa83c308a210041c784af074e374a26fc3270ba2188c2bd819117c62f9c1bc8af909be378c0d587670ed61dec2aa881b041a19442f5870b0cce488440b4de3852a372c658c33905012be619c8af915af0a0414a8dca88af01141134005808a00fc0218dc30af60e24013800b0b862b5c6ea83cf07a2135c00287f30ede088c8af8dce800b188c22b80051962170c2bd82a703561db43b5874b1036194c34d85e1087a37248a98dd69a3b0f946ed4cb18446373a56bc03f00861d6e1ed83b51bad1d3668e8ad7008a00fc658800b004e0e24721874d1bde0f6c1da8df08e9b120431180d50b820f3c1e884d708ae1fcc3ad874d1c9637ac36682230bc2378c21e807d1bca37c48a9c0b5011d392e15491529c8700fc0228cb117da0e24005844d1c864944725913707a1392e7258df2a63f1a3427952519be61704725c3e51bdd390e6f983f107ca37c46f785c1079e10f42f04cb18af6208e15581910902188c06a8cb1104539062b181d69a9b17041e74ad7808a00fc6fb8d1d01aa009c0058009076a0eac7298e4308f212c41ed8e4b0b820f3c1e88401246a135c56b84530b26152c2cb87f31c021dbc9c481d49a3b00fc02283b50756347472c83f31ca5347606a8623090234740c88d4d1c8212c422a87f30ede208a6a6c57b0556120431180d51962494268ecdf507e637c2638c1911045312e2e683d098630d141184c1d824e13ea607c2bf03ad2b5e1c8937d08a51d6615f827e8e5b19e498f447b807206aa132c031005a36ca104c1bf04ca1e2c3ba40af8afa00e46138209051a0a1c6188c2d0276313c241847b015d1bee2be8039034d11ee1aa835103b60bea184c1dd034d08263ac8209186204ec627847b0612120c396447b989e1bec0b383bf09f24d3c625847b1a9908262be803903561d9c3bd878d041206dc56b8309090611d46278c4b0c5e4d7c68b4ad7860e477461f848308ea313c625862f159b13ac9044773856230b22a9c0392651082624e84a31896313c31480d907ba09cc183830880f730542a9807b08e2324c6138209181d1d6623881b68aa701ec60a8c9319ea31c41598d1d052600d40d180d308e21d6203dc07b186d09be2bd8625035209c40dec78d0ecd064e0c987670352153c2a582710ee606f20c9c7710f1a154a03dcc15181e122c6498c270326307406982930afa00e41b982b306a60d541ab8acd15ae29bc13781b503521d9c3b7807a9a2f0f7c62a419381a60a4c24582b306a60d541ab8acd15ae064c5374209852606de2be803926e5064e104857d00720dcc0c981b5036e345a396c57d00720dcc396536f8562348a5f5c0d917d51cb60d5872d0ecd2fae3148456902b367440a472d8566064c1a9835506ae2b3456b8a6f04de2faa0dcc15f02ce04f203dc2b303260d4c1ab81b9036e1d9439685b700f608729a8c00504e54cae3ca87649a9b136457c4553837a154c1384c939926353460a4be583c62f926a6d38118b60d4c1aa827b04fa159c1ab801b043a31ac1598d4d181e3074610823505460d541ab835114d20b7c5364d4d985a07fc9a84ccf8ee206fa649c267192615f42bd8d5c992735346498c6b181e4dbc6258039199e0acc0ee8c20a4030e1492a84549a9b4e0462d4ccf8556333c0d44cb5803609ea649cc6b26de099c1598d4d18e200d465a8c93199e06a468ec1dd19b1333e311848101aa32c63b3876b0fd6206c6584cb585563572658c6511937132c22a4c9384ce3572635c35306aa4b6a5f5c1b9041615525f2c23506b6098a5eec47d1a392f6e2b3827c868f0d1c0178029186d0d1e5fe803317b90c2660e9387187d0ace65a835506ae31ac3e981f503f634449d08be527560acc01c802f17d50ace1aa83570fa607ec0fa8ccf19621fbc6499379193632441ad8beb17b60d4c0b8834702be0d541ab8351018a4e9460a89af130e26dc15985b306120fe41f69201138e1c4c2f3932aa6f304ec60a83f71959333e1aa83570b3e076402487d303b607ec2be9391050e4e2c5f98ccf26f2309a9c8c57d06aa0d5c3e981db03521db43e1835506ae167c0ec801500124e4407c53ab9a220d541ab87d303f64eaa5f2cd1106aa0d5c3e981fb17c94e86688835506ae1f4c0fd93a117cb046408a8be4a74334441aa83570fa607ec9d093ab82322ff29d4c07d00fe33249c38d42a74b32440588c14a7430d541ab859f03b2005402480090fa6076c0fd81f527424e929d3c039015f02bc0d347bd805e1ef29d2c579274632445f58c15005e02c43dec3850f7a01a29d1c57905424e3601c938ca74311c407c4d8f8462089c2e1821c9a230d541ab87d303f2342c1aa83570fa607e40fd8bf703ea325c01c81db1b1e15f40d3876d0e8634446698c2d009a4e523afc79f0ebd4e7e2b085e0a73b161c32c939b8ace17829ccc25925ea1e14428539784c20964548535f8b0e4d7a9cac0b100d14e4e2b3865aa723) (ReplayFast.packedGroup 6 0x40a62239028a68b4d149f55323906a4c8aa47c63b05a552361c0837d096d522e08582d3229e52260cf83810c7615c2a43c15b0c1d496617c9259106307044185485833a066ca0854838c5e197aa40c6cb0cb951fe18a827aa8fb116c25b547b8ae2116c8a7547980120762a3bc32b0d06190c356545d897a517425b52cda57e4b3404b547589f6058c25f5471a8e22ab4a39c64d00a551c6322864314dd1ac63859319065e1914358546f87e60fac764517d8e3a05e4285917d263151b628c9294a8d31e6ca34546b82764f4aa34c7a5057208d4188546782160b4aa32c4cb12e94f4e9e98fb51dde0a5c7c05463899229523bbc77709bd51860ac84f6a8bf060c9e6545d820a11b2a2dc16305a5516607e93eaa8af1c748be87b8906b20ac41a54558a2213e2358c6b10f5d514e89f9123a2463acc75383df1d550e662cb8398825304bc094846ca8a310ec8d5544f82160b42667cccf0ecd137e2cb84dea89b056c8a2438f83420e3c6ef82931c3d512e36f867ca89313f44254ea3852a3a8aa23d22b00b20912a22cbd3288713245e25441a8820b8c1778998a88326cc16c805296532ca402982e315a12ca617782d9165150fe02d81d69bc307bc0f18de0a87b46041694fad9f4639f41f08fac94a7298c2658a52a87750147d183ed1cf950c6a188bb3099e2f4aa1ccb6b099e2d62a1bc05d03a950d61fa8e74a8431c5c0bc9420a867274c21389eca863134c2688baca4171914905542f93da134c4f9542d934e50ae2698052a85319ac07e91f8a84f3ed41458f80a84b1d0c3c047918f2206fa3bbc7770f9e45b2a11c3e70811508615e934506bd507e3dd941d8e5e0e5a97cc0b70f7946ce208913f236520ee97c883aa83705ac06254198312463aa0bce2901623acaa0ac51d0895504e21f80cca8230274122540fa5f2202aa05d40b281b0b9c17a8052a8172dbc1778ae8a81328d417a8a629d731914174908c9d6f3ae41ef8eb6a80f501c7ce83e71ce9501e1fc83df1ced50161f583f31ce9500e7cf83f91cf13af61f08ebca80301fc0cb53ff887e18029fec15902ca0312882d0f1220a0f8477051b38c0246cc1e753fb830604f2961c18301891376069827082931c440a44197832e13728cbd343232d07162fc81c4814b029496143a38ce20e8a057cc93015d09be14a826ea733179c9cc52ab82fa4aaa414c29710514fe624493f0a7af16649eb53cb89a24f2a996c031034d36761a78d9ca5d702949964097812e4baa956c33925594afe08f92bea55f05fc95753f78e4e463a0e3c107038d1d6e2f9875a84cb00e413253418ce24d0296ac33b25a94c4e0c39312984b061c61248558e422152420c19510811ee638e87b8a69f12749a74add887a2b7289bc531226d4fd60ac8165019516e603e85b904194fce2458384a7e315e41c253ef89d60f421d1c56f0ada44ec01283a3097901b60c1806ca5af19e496b53ed8b32166c383532f830a4cba9f1c51727c54fae33582baa7d30ce49f3c21115ad4f9628989aaa7c711649f0c12709ed4f7e0c38542a7bb0a7c1518df6a7b71bf437b863d0bdd4f660b1815b027d4f5e2de857f0ae1071e0e382d0880f02542178406881b025c2f6840ca7ab060c04d8174a7a74f4c14982ab21054f4e7a882951e2d4f4610091b0815f02bc61b53cf8c6a0a029e6c535013e05d24a1c943099225525e0c5270a562f029e5c4cf098a2f02156c26905594f262e680890a320f427a6cf4d1f620aac88451bf868246fa9e3c5f70ae14bfe37b8778a2271c748894f8f812a10c42f2840a9097063497f44e589fe46ea0a4c5050d024bdc7c7884b02921392138c62504e14f16155829719294f0e258935ca78303540698cfea77f18bc23753bd8c62196a9ddc21f04914ee69dc8c95054a33ca9dcc293051e32729dbc31504914ed63e7876ca7670a9465c53b1890219429d7c1f103614d4e9a981a895ef2bec2648af6a75b4eb4143829919e54eb6684828d19e14eae3a287d09a3b134c68e53a588ee2e929d0c1db0361326e24a8c9aa41719245da4209846a08228acc04b22b116462c8920a88d3125c2344beb8c62128c9af47618d961982399c761081113761bb8beb01b21cca26dc4dd09b647e29c8c04324592fae26c8beaa71718c49c4c0df05014e0615f87eea6f707f4939447b8afa11ea990c4d326414de6378816126e70db417d4395809e165c1ca52e396fa132c5ba47338e6a1cca948c36d060949462c4922ea443159c23752058d36196a8e6c5310a6a472e04485cd07a5468e3188280a2bf1b6c29d4e4384c2390a8a9c5330a622f9a658c0df196141068c7912c9e13025c9714e4b85a209f2721c71b0bca05f42188ddb9bb60d8a6f7c719087247348dd4de38e360d726edd1cb0f6537561a186ac9ba70abc1804dcb846a06fa6e3c58b235d34762658b0288d314cc2988468993718bc902446981c211a25f3c38123452f8e2c59272960314c429a8af98b820f2a56bc699025e0c8a4f7c54b07091d468208750902f397478483e11e091d6e21e84208e9b05649484667a6f627ba2aac7f11935137e02781be88af167c607438f871e0a5414b8dc2871f372c1558de6800b0e1c0024389862a0afc13d4005807e010c3a68ddf008600fc0028ddd076a0fcc6eb400588ee188c022803f0086370c2bd8389004e)) (q (ReplayFast.packedGroup 6 0xbc9fc555d8aee4cb2a48c691292151b6346946ca89f19e4a2754378b4e50da9a0c10526814c2619e930889b714a426d47338a5a1cca2aac0d50aa9556e1f983d91d55462e8c58ed19da20fac1f983d91d815566aac955b07d60fcc753555b9d5a0fe48495559a15e42641f68eb2aaaf0fdc1f48eacaa7754ec5d749439286134c265893aaa8b5514244848b1e1d55562e283ca9da33b441ed83ed21b93b4676383d51da1452ea588a5e9ea73dbc0db90309e7f452c79f848b08ea3d4a2d1c0550b45554e37b86fd097e55460b184f69d9b0f747664e779cf20f5473b554f87e20fdc818554d88920322aa5c4470191552604e80c4915f22bc127825d157d54fea9f8b6aa4bb1c6492e860aaa8f27fc11d8a2a912f225c519546389a6518a906d20d2a81503e38c940f0a7550969e58a4d09a6292293fc585292549ae93f920da4d654f2792d20d1a993956a1280689c733c7c795847d1e4937e60f68df88b47168c0ea44818902124423f90b48903426c24090949bb338e46e88dd908fa377a71cce39092211fc72a4e399c7e120471c5545a06e123478246538c46194a457cb6904a62a5a44bca5d04ae281a445c88b112e244412988a2912f097412788ae9117225c4458257112143a6aa290f108ee43a2aa2c4750912443a7f3c04d00963f9aa86c63b2a19550e2ba91a69fcb01340258fe4a9c70f641f5902ea8733acc1ed90a696ab2d54a1c48db91b6538aaa0c71b06c554fe2658b5c91b70bd446d553d8e36182aa9dc4c9174954e6109822aaa6f0844092833906454a2e282928aaa6b038431e553386522d12985c53b08664c2aa98d4c32a3554be1f090a2aa0338ac0588eb4a8d31eb43d2950128d1533e2e284110795171e38287030b8e0874a67808302e91e9e1a5866b05b609a442787a30f4e54869f59501829e0c4a8f3c1ad0461214ea9082612a0103a68f380e910a60fec1fb90dcaa4b144c930528b8e220cac95f928b0d5d547e75680b11c4d54162658b62a9f706740cc8226a97b460439654b38b665494a5e86ef265e47fca7d94b309a245cca8f54b38dde4cbc8ff94b32a0953eea5e86ef29f5545e1979516aa4b52f4377932f23fe134ca9294f2aa5b11348a74a818ba61aba4d8ca8113612b8e2658ae2aa57144c94a5529865e0cb459a552788562e4aa92c4d122e65472a91c2a51ea14e5e9cb951faa3e2d5aa90d50104aa2b1aa8fc2551555541613082592a0954764df89db04ae262aa8dc5bd0bc1546654e8a6d065a2a12a7cd4f91395545e1968b32aa2b177c2b8550990561aa2540d50904c22a02a89c433138d54461cd92d6aa1f132c5af550d81d611b2a85d50b05ce0bbc4e4550b80a60bd44ce5509aa122c72a80cb7104b22a721ccc04f073126c64d79501136126ce4d982f505c626ba4d9c9c905be26caa84c25914f5541e28e89aaaa0b1344548550390f6095c4354a8184aa2a02a80c257130553fea7f8980a6d74dac130825914d953fe4d48257133953f626889a0a9f74cbca7b54f9932e095c4fa54f7a3fe53d626994f296bf2d7ca7c898ca9e753cca7a4b5fa9f6096412a8b5ea9e753cc13094f6a9f72a4c1308ab2a9eb53d44f654f99382095c4f154f396d2095455f51ffa9e647fc5b78255158947fe88a91fea9e753cc4f954f784b22a5aa7ac99104ae2712a79d1151391523e37e948f278d53c6a778ac109922ad2a77c4d31563132c55854ed81c2129aa75c44b077953a61cf805ea9cf056c16854758dee1bf4a3a54e5a1623c8c154908aa9c7245416f88e8a9c3161c2f054bd80ee52f2a6fc3390459533e04394ce91830aac46054dd8aca15ac30054bf8e2e0d7aa5ed4bd0e0a1bdc38186fd22aa52fc06454c7a1060a347da54c59f2e419c14a90d0a97f52f42de843f0b33166430054bd81921bbc93285b30dfa52f4a0c944328360ebc25e5445a97e5112a5ec5b3297952fe26984cb177d52f621f94c4a88752f4a639443297d531ea6394bd89a6132ca5e54c7a97e1324a6345a18b420e9aa6dc3e11e853e1677882971f095366318827ea9af027c20e4f19852a3c62a6ac57d22b1534e04d805ea9a301348b4c02d22d1459e01691670345533e2e3821ca837056ca0d54c38aae530aa66c28f20c141668468f1d052e4162992d48d2649532e115823106720872a64c19d033208aaa63cab504ae2d82a5ed4bd1561531638286f70e061bbc9f681ff0c02171c11554c38ab2180275cc32f1d7153062e283cea97f2f4c5b58257158152f65df825716b925c621a842712e102ae004800b01550c5e073831704f552ee486842711fd52e61778a10a96f05941924b5589a62d52a4fc15b293d504e04f8077282529a61718a68a96b134c55454b38dde45ca5aac4d116a952c62658a50a923145ca4848db85c6236a980c19d0336067c98054af8d921982a56c09729571f9c3da4dfd9bfa07ac7ae54a98336066410254a78ac6159c30054a582b61522a51c515230d526e1f2823aa2eb1c1437b87030dfa17bc8ba819d033e526aa50c2cf059a041c0ea549f82d6032aa4dd49b05a5116e22d84baa93b05641b6483b8e2619142e9883b0cf9526e0b18324a9330e6c25b54978336067c1665495a302453aa49c5990b69523e1cd947ca78f17ec9e350cb8c923caa862c10b291e1cb275ed0cb1d7a4312a48c45f27c1) (q (ReplayFast.packedGroup 6 0x10941c09271077a364449d8ba108c2117c9e3841b08420f1c27884eb02ba05c403084aca4e30e041d689e92b3a14ac293842507360e7449d8ba10d22117c9e38571078a1de40b2851709f101261d689e92b3a14ac293842506f649c402494a307360e7c49d8ba108c2117c1c38025278e0f1c0518778a9470dec29585271b2224ec5d0846108be0e1c24993c7232610841e395aa9b23118c22c89312af101262958527084a0eb49388c8b07720eac5bb8ba100921fb4acb8c05022632042508d9107e23132024c52b0a4e10941d6959d13d249c464583ab16ee2e8439887f509aa01242fd812b8b3616a42108bbf02d6027c21b9568809314ac293893b07560dec34895c5070e14ac293893b075648d41bd852d078a0f1c2b8812b0092029c56e8393084216d4a598cdc825714ac293893b06f6009409594a3178619145815271a4e2322cace89e9075a32141bd84250756106ca6b841d0dfa56c40b591bd075a17cc29585272b7956c6295852710ee27841cd84632af149c6645959d13d20eb464284252b6248bc9384c8588e20e2c0218485190a13acad8c48d08ee32021e4c04307150eb61d6852d0a4e248c490852b170627a4ace8b9516f20e1c1d583c8ab4b04ac0124b958a5a149c5ca43ad875a149c29689e92b3a322c21283bd0b3a56c45bc95a52b9f122424284771aa613ac6a755a58a5a149c1d68425077a1674ace89e9191656c4ad2946d172d569629685272b4a2de2ad8c5270a5a248449186910a564f8c5c143ad8a5a149c49189210a562e0c4f4959d075a56c422c84ab00760ecc1e44b9589a22e52ad8c5270a5a56c45bc55c1ab4a2e5aad8cc8b0a4e14b45ca864915dd0eb62968527124624842958b83075a00fc1e4838aab4b190c5ca43c988b251f498e84b90dea19d40b1913b0ae20f2427d5579a78e106c21083c502d6563c2b852ff82c605ac97f84fa977b044c5ef4b0b82ca105c27d49e98a5a14a42958527084a27a45858bb9171656945bbc4b9096e05ac37e8420961714a42958b0b177614ac2948b7716162ef46458643291f2e7c65ec42526352e3e212929696172ddc21289e919162e3c25d84b702b6150c28e839b16152e3e21286ed252d2dde21287dc93d314a4295842513d22ddc5c787dd17792e3e21289e90a5614a45bb8c8b1776190c98d8b9e96ef10944f48c8b0a5a14a45c7839b197a2ddcad884250fba27a228dc7210a3532f6212931b13d12e3e98d852d0a5232f40ad815d097a1bf42108b7709a22e3a65ed1450dda1bbc39084bd2af22c2e29685292b822dda4f4c5270a5225242968b8b0a562ee41c0959d084a569496b9235164e2ae45858ba908ba523c20d842102d6027c04280a72b1e27a41e8802503b210dc2e08387179616cc52b81b519760fac65e4b0b991614a42938bcd0c922c2aae6c41b083a1bf4ae5c16b097d57262958527177e14ac293842529ae10dc4f055c78d1a13ea8c9c41b083a1bdc8c9527189e613d437b9270a56704bc95955c589f6059420e4b758a5a14ac5ba55c393b210dc5d155c18a5a14a4ad855bf87b23562a3ac3ed07aa310234ad47508351a4634886950ae156f621b8bbeab77027c2104b7596ea2e1c3218b88ab73279c32189e4ab6f1bf420a84beab6b174c6ac55b38b3619c42b855b1971e190c5c855af87de0fcc62855ad890a354aad5c0a7004932162468c84ab5317042b855a787e2315a040c52d0a5202042dd83c2ab4b14b4294852b0a4e2ee41cd8b8aab3b160cace55a38a264f7aaced59d0afe35641f98c38ab43125c9044acd892e2b32acfd255070956761f683eb0afe315aacbc5290a56188c2284d9f88ee1142645cc8b2b2e357a645cd9f19160ee40898c0aab37160c1c55599809a0e4a6cfcc5d2b2e357c1f983f11b4649446cf559787da3172acac72306d10c262be8308ab2700a403454578e3214ea9cdc18128ad475e2c3939b23ad56460c49412a563175c9584c4b8112312a88bd11703b15636ac682ab052a3c52750ce7b052a3a82ac7c6750979563677682971ef9562e31a827c9187230c49c89650c92235a461d473126e191446154738c8651caac4d13f2b060f3aac3c6370c661c1aac2c6710e0e18dc25f558381420922ac0c62d0c561c1aabfc58f0cc155f607a80f7245154562ec95148c171794218860aa4fb05f493e410b8cf2042a28dc51b0a8155ee1cd91bd2af305ac210557782fa019c12d927da4fa02f2ab8c2612a81396e72d82971ce15476ab88a0912f6095451a5397a72e5472abac5e506b955ce0fe81b0a9ff4daca7f5571aae2098412b8966aae327fc12c896eaadf4d0c012922900aa092aab6ca3712fa0984531424d833609329dfc17d24d51e1625693bf09510d860be8360847b179c3058785047920d641a86aa9bab0cbc3888dd5263155ae2e483caaad312f4333543d8a421b52967c5a9259d48c6a4a91568217042c96b914f286e50f2784c6f70dd6187a3c3cf0904761f9c3c3435d8e3648c41ae4d218afe15842da4191832207840258d210345559e0f5955caacb0f042f2870d0ba614143408607104a1eac3f384e72ac7054420455618b121782457c7190e1e2dc244bc8af112d557e24881b6a7e700ac9f955438ba2550a22dc67108b551563469454a8b30b8ca2c50c58cf24312a3ec67128f94ade2f692b6a7f3) (ReplayFast.packedGroup 6 0x1634278849f02560e2c01f924b030e15249ce815280c3109409584b509e214940c38549263601249ce845f00c20f2c2e0839c8a4b0124363839c89e310949ef812a896b1094ad1812a88c314448a3439d873a49c46ac412d825a569220bc33f25c90e761f983eb187104ae030852d0a52149c5c5812b0a2e05320a9d2ff02a60fcc5de4153822630220a6c52d0a4e2e545bc412b8092105c925852d0a4e01842948b8b2b3a14ac5c186e302a6053436e92d3274a049c4918921025619d41ce44178092018429685290a4e2e2c9d281272b3a248c490852b17062e2409591d52252484a1cec145073a0ce459c439d8ba218fc09f814527b2061419386c916962e5c3558843109a1e943db831306be099c16a82df059e2c8a095c69116ea13e2030c06108c21a5429584b50a4e24ec49e8525082e01843778049084a04ac1ce8bbf086e278404f8b06873b1c7c32c412b8a56149c25a8695127624f4292841700c21094095928d078a15c4ab48bbf0e3e1a5420b865b009104ae34a852b096a149c49d893d0a4a105c03086ef0dd60124212849509e20f142b884b500c21bbc2958527084a0e7409546958a4a01242c685871712145c25a852b0a4e4f2c5d0464383120d9a292c0610a5214ac2938425096a107c5dc44b5809216040308721082e012465e86588833062c2a14417882e12d420c852b0a522eec295852909a2523a20bc527096a14a421280610dda1bbc024862f0a56105c5dc44b5809218bc03086eb27c2145c25a44f188362c2c3bc44b580c2012435f865c88330184024862f0dde1bb421284178736572c2104061809210945d180610c5e105c1cd95cc80c301242c08060882f109420c841728ea2e8a030c425174610642788b9f00c2149429384b5126211645d244f187020dfc1be8694896b4f1c1d695790d2215c41e2877902e212d43834419882e2e8c5cf8061009214a4293842529462ea220bcba307362e8c0248425082e18bc5bb4417884a14a45cf8527082e252c4a48ba300c22ea4ace93c7084205ac20c804916ee563c24c8b75171110665cf85270a52105c4a4894b1746012421289e90832573420d862f278d10661cd8ba2882f2e8c21284170736464a20bcba3173e018402485250a4e13c40b281710832105cac08c8b0dea19d427b845912623642278cba3084a13c437b864289e310945d18b8706fe2e7c03080490a4a149c944839b0842554c22c84f112622f1c95a52898c5e13dc0b181672b6e56025d1cb9f00c20124294852b0a4e10945dc893d12762e845d1946d178619543468657278e4a241e285712af60e74210557b8a4e14ac5cf893d127601845d0804928da2f0c32b86550a522ee42128ba30d1a4f1c94483c50ae214940b893ecaad3149c29584250bf610dc4f0839d2b7551b60308b9f0a4e14ac5d08529177201242c0949124094ad63488571078a13e28c1c15d27ed2e8e0308b9f0a4e14ac5d085290a2e2ee25cfccbd230601842958b9f174610dc93289d8973f109402485f30a5601848c18529173e4ad428885252ad251b4ac055698b0219628c1c425228a056c0ae9182a94712545d2547589d62e92030c4d100c151b60af9144a74b18b431793e0a5ff32241f98c10a5a756bcad38d98978304bc34c8320971f364c23f8d5880c301845c78bc080c301840b584710092160496991bca4e30fb462b4d9186fe01242128bc72af112d637a84b51615322e0b8816b0a4a1094383839b097e13bc20d4bc796ea16345c4cb89178d32164bc843714b92f1e6a983eb1b312e261f483ef1ab12e1e2fd83a508410186024842500c22e1c5c4862f174b0e6c5bb4b898dfa11c41cd945c970f10943214b7586fe161cad44061884a0184321c39b084117de0b684ba80c301242c08049084a190c31786fd291a17dc2fd80610ae127a602485870b1a117a321c6fd16ee12ec20a92fe80c311c4212800f07164a5c2f985fb0092149c2128953086e0e6c43b83bd00ee4632024c049084a4a5c030804913d2322c29684250dda1bac392864316ea2e1c2a1815902b6062c27c84bd17120eacae74b8996f6273621b89cc970f27a4289804896eb143c981815b0a85190e0308461884a107e37786ed2af50eb62b18565074a55e2030c04913d25674645852d0a56109403083ad0dde1c943908b8717922f1421b85d313ca062c20f854309d64db428793a51b250eb6212804913d2322c2a085110a1e2dd402489e9084a150428780610a562e940248425228a05744f485410a22567464583ad2b9e1de42fb85f30bc2117ea3a95bf1a890eb664283ab0839018602489e92b3a322c296852b084a0eb422f864300c215048a2851102ba2e24230877880c3322c22f8643075a01244f4959d0a5a14ac39287211712018420f8461990a573a22fc04913d2109422f850f27bd117e4f48049084a14ac94b8725174610dc4ec818b0a26150a1d6c04913d2322c29584250dde150493185110a1e2dd42f995c300c3190cadc8437178d01264f48c8b075a0124030845f0736573c2958527160614ac293864d28da2f0a22fc425075a322c4f4804900c2573c20d841d0dfa17cc0b591bd2b91018602483ad13d214ac293806108c20e6c22f8ba088c301841d6852b0a4e10945bb8ba113d2012422fc517094d018602483ad13d25674292852b0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e964fa825b16e14e562fc85710b8609229c6c4cd27194e4e52f84d114914e362698a4ca6a709041155349a53253049a453518ab24e4a9a4d13f048d2b4656882df05b22ba297fc4cf29e54bb68c5808904554b7e19f91eea5a72c4421a89a8a56b543c8ff528da3fe13449cb5289a9e613245af527185b22a0a929c25b142d476eab691db04be09744e451db93e6096c5b751d5a53244fa8a5d4632295464e505825912f9425637b8246963b425423b909a95a32b441738b1c9e833d142428f40a28f1b2cabf5141891612247ab509183fa00f2741c3f31d0542068408251049e26fa840ca9104b6262a837c4eb095534fe2b38d3ea0db0df41d0947a908f211c837906ca0e70574125506f84a2093c4e3506d9326096c54c4a3d885628f24f6c4d313d93fde04f8099079d11961be83a1020a12ec23285709f9b39cc1f68f8c9f5718bc5ba455588f21552107c30726a2083a7cec1e91e2b15f49c64edd8d8e5382763c5f30b4139568268489206138e604e824a9bf310a4ab24def886e4bd26cfc67928cd35d680782931e1d21364268fa49aab13aca864d3f842a45aa3a0cd5507f235d47be90070e8215dc6aa83f91a7e3864058915902323f340fc905a9aeb1d046aa83f91aea07fc82d4d7587f2355469f81191c3134fe1fc83f31aaa0eec83841a3834648aa3a0c3f907e6355483883fb20ea0f9c83783bb075e3864836804d0e821734044913f18964fbc20084d720e612c41c987cd0e6a367c6aa83f907e641c41dd8e19075e41b41f3906f07f641d43a085cd01124fbc83981131e2a44fc200804d09620e4c3e8876f087a41e469f924f1f9a35d47be47419aaa0fe47fb8741200d367e3118d9e8e8335541fc83f320e20ebc83683bb1c32013401480b10e8201a40f581131efa48ec78a47419aaa0fe41f9907107763864058807d00521d023a4c1e51caa16e23a0c7410e92023a69fcd3f243d352624a8d4889db172427683d09b37312c57983cc9b23004c1e64d85810a104c1e64d7583c255726aec1d70fa6015c1244d559aaa0fcc1fd83b521024ddc78b4d578802135c1e5400786f2013425880070fe611526aac11307e60ee41da8e1a9a9318bc6a1c4eb08d934fe2c0858320f134b614a82a705563c4a685cd0b05260a948354d0b9e720a3478d475f81fa1d7ca2c4cf5a97a455a66cc2611341333e667897f04c228e2667c25d04be272a664d1db0cb532f624f94808b7308d42dc4c9f8afe18642f0431189d64d3a15cc53325d9053e1348809100a1e7c3d283130622053c10382b90366091a645c55b0bc1314e130843124d5139e377932e82970f04343811f257e139c3fe814b0fca102220bc185082d30de1ac805315964d225fec725252d2f1e25693ef095502fe24f858d071502e605c814b017d1d3e04a874f1f1d29de18282d089cf14ec53b84e686d31c9c1b44bbd868256525ddc2971eed2a063868a80974f4f441154ba58e4e50625d1c43925bd2e7e0c291c3077655220a9c32d02a52e5e2858dee972b077c0f08e08971337e47e14b878dee1c0c37793ed231912062408e3896ef15842b38281294129e67b78a791cdd2c8e81b8e9b07da4132585c3f107de3b1a583ca7924a63eaa53cc3db07da3e72535c6fd0b460b420dac24f036902be0578c1493d327a47538ead07aa3aaa4f4c9e921260f6c84849e987da54ba419c3eb106524c61a394c8909b0684ac6907905263d123c0c3ed07f23eca3bec57f096a17823a5c2f116dd13c626884cb174d05261e08148896b15842ac85b486ef15942af85b4868f15ac2af85e084db15a42ae85e0849b067412641a3a29e44c20c9d2d7286e513a0c8d2f10279059e61b819102ce3364159822b032607949e88bfc8327064466481671aae336442685b90f021d0c159819317fa0d1c02593948327064466481671aae336442685b90efa450415984df126106461ab8353270a350c0b38d5707ce30da0b3c4b5064e33640af816703220884664884d032633d4635813c83270c9c159835302be059c1aa8357060e29e41588d0b03fe48ec09e4191896a336464f8191186e064c153828d1ab9064e64f8031056607740d1876d0e96327c018835706a621349c28d4300fe023c1ed80b11a920eec5fe4191993e12d41a9835709e233249c285c31a86087461b837700fe30dc018801b19b20acc0ee826d19ea0a340c881a303261d9c0018771037509b61a9835504f5064661b8cd906a60d5c1468a6b05660774018828d03461d9c3b884df1a7e09b40c88bfd13d21db43a5808e89e30c9c1038226896b33641598d2d0446332442684b517fa012c0f28225186e0d1c2788c9e896b336469682230566089461b8c9f275200c425a49e9816a0ec46a444b5896a013c498c3b31a7d12d666482b3109a077425a484d856608d46644833870621641f683e91db91e6e06e82dd807603e20dac2dd036a3f0a3c8cc530f2235d41f08d5507b60ed46c247919602366c1f983f91b0a0ed46aa46958af64d4c32945518866515a292c58926d913c603e84b5896a15342a58791041912d60d3839d0ece117e2a8877b04190e7666781a682a70b6c134866b0d061c2c3228153106619f20a9c79b0f4a5482095c183028501866d68dc1052a36a2024c04900c21634278849f0716492c01f812b0d8e054a095c0610092) (ReplayFast.packedGroup 6 0x58c37a84fb1296248c26889330ada008c1bf813d094609fc46583c120fe41941538f7e90db0df41c084b902b6058c01180110a3a03e409e486186fa0e04a4686ed0e5a23a426884d311be45cc471436b85aa0daa356c4d1099e49dc4ab451589fa0dec1be837f07020c9c28a88610e5a523425c86f502c604ec27d86ad0d9612ac43646ad8ada15741bd83810cb612ac46f8937125e24e446194590d021c2c356888b90561e72430c5150ad2218449b486daad249dc49948618a2a15a4265892c8fb707840ee8e068f0f1a0438886ac8ad315b42ae813b0ad248623bfc1ed1e29165626589368ad31b2c32d451586f60e0444c84710ada15743b0427381b20c1c139877f23b912fe092831c880f0a6423d436b86d6236a1ffc1f503ad0ff6255833d8d9612a219bd1630709081e37a86ce803f007c103837d06fe0ffa103c2071212101c48c83fd02c60cdc28a8901097e24341be8381098243f2103c4bf297623fc486801f080e246404688a306fa0e0427f83c1259a23bc963833d024a081c09587870a4224042b48449111601dc260941b21f915a61bd837f21b20e0423a90f8897f007c20392bd1231007e2038919097e243428f808d003e21841bd837f0ea1007e00f859487fb0dfc1c095c6803f21b41fe890d0fb605fc44884fd011a228c00f8909012e1f8440290dd0a75007e20389190bba023400f856906f60dfc1c092b30a2a0874480822d0d96226609d8f3e87fb101c1fe4891880e24642ee956c8b2b23fc21e8594910304ec25547db884a10e4217891111fe16561be837f2af1101e203890d097f134c48a4407830e1524203851d0d36244413685d312021a6c2b6855d06f60e0433090e8880f1a6c203947b122209b42e9958d121214141bf9103078210ec47f4407ab1a242428281870d360df41bf854713561bbc488826d0836174c87a88ff220e100c88143ff887e535a046c08d029f060caa483bb2509023604683ff0b2a105c25f814f119e13f492688d700a619ac386957b117e1794296823925f622ec4659347100a46ea0a7c2af097e13f4abd837f07024bec11c92df249a4cbc16a86eb0dde307420387db12be255c47c8b3f23760cb40a747db82a61f6a43cc3352241217618092de8ffb34b468547c98e261f222cac59501191f2604a84310bca097c92b45e982fe49722cad24d06fa0e042f4872d0b2a08e43e488f925f61f6e26988f48f9315b42ae802304720a042f4865b002249643ef80190f92259444c833f065a38cc70b82951bd51f262b6855d097e17a432d925900320df41c0872d0f92132c4a347c9865a191419f8ebe8bd34bec47184d311d1165646384cb00a5138e2698926897f12fc97d8878897f134c44043ff811a49341ff844f8ada15741bd83810cb6129a203c96311f624ac4a8896511d61794389834b023e14b404a868702ee50a21ffc33f2ac90dc67508ede866f0dfc1c0931e82971c8c19b949d23f5023604685f502950236abd88ff02960234486837111de51ec1c0837f256624241e0886d08560df494d851d2a6e05ac48086f5097e2414227844521f10ff61fe891886e30dc4046890d28f6052a1b8c08d121a21b40a583fd06e224621fec4450fb90dc634184fd0e4a55ec47f842b012a563428e890912020f0495f87fd0ff21f243f2884308121b6c1b885d125810236448808d1212145c48084cd12290dc61bf838107fa1aa423e91010c3243e2046c89109fa21b40bf85372af623fc215814b012a21741b884d70782391c2e887db07fe0ff404685dd1232148c38793330d0211c440288070fc21fe441584070812138c35485950bd2188c2bc92468fb71f6c3e487e11016457c2044e47aaf623fc44884fd10da05fc21590dd0a76391c40250dd8e2a2452723d57b11fe1fe495f88ef0422537a448d57b11fe052c1bf90dd2542242427f83c10b660eec4488e46a1bb0dfc99892a11211052e488886d2af623fc2f2843121ba24340bf8719029624642e9850b281d052eabd88ff070244dc96a890911de13fc0a550dda4ee437287ec4b91209437643688ff122210c41bd837f123209b42e990fd2b1a4a4c48483c121b94a4e48885d30e1a21b447f8431012a0dfcac689090d020f04282929322061f8ca0a882b1202122435450fd86f60dfc87e90e307820f74abf8908ab1b144c950557f8a26441a05cc753017155ee2ff837d06fe02a4211489190da019c44855798be6106a950c127254155b61bd837f01d155a626989368daf02a436b5121a24248caab2c023002203e40a25553888a4f92a97c4330ba64972a03c72706093eb6a038faca80b0d941825403a80a500aa90d0b11f6a0a6486854c19f4a426c14f8f44a97b09845194ee79dce0a9c6854ee7a97a3bcc1488ee6a97b0a3c1548f86a9472b6c5748b1906564e6aa47c6c10d6e1c1aa45d58708d951ee3929260a46f0ce491b488f911e29726bbcff723151abe19586ae8b970fe41f08d768637172c18d821c9ae30fdc1f08d70a8eb142c2838a4e909b5634426546d9422285c12b89f8911f25e412c8a068b7b16f42df87069113223c42f82551111519e508896904aa27e2a31c4d31415515e53384d314c141ce839836ca73f155c9cf53a78afa4e9a1d0c3a1275319e4a455253a7522ba492989a8a7534ea44ce825f14214ea612e826112d1)) (q (ReplayFast.packedGroup 6 0x52dc47b47a7849a066c0ce919112491d7e38e824d033e09841868aff24ea0c3c4788595123e14049848928861f1ecc410826124bd0c3619394fa856f12fc0a0824d1242229c4a985e50a5a067c0cd819d290a4d0c1228877085a1bf437786f7012205940ae9301064a2384479834d056a242c1b6832712aa23240bb87130f4e09a47fc830f0ebd0ad61a6819f03360674130871b02fa402c7f88fc506160c3415a82b723f1229e0cd819d2321229648588a18992240a44fc09524f910b625f8141049a227c2168876913f12fc0a0824d087210c4490489d9f023e341448eee91374abc57f842d885a21ba44cd52b0a261bac930486d8d0614141e092a486d705f41b5486186560d82424c429086e21ba346c2f12aed093605485ff049912fe0ce819b02824d0c8c886ef24c2147c49842738ba253220a0c141097e22ac13985f189fa51ea25fc27309fa050425f850b09fe22d4454871f0bba1a3436944bf84e60d1428588b484e70c4c44f94fb064e0d1445a889b0d0612fc3d7882b23e622c20a0c8ad108624c42f8889f068a09cc44d88bf0282228419488490a3e22ac219939a9093067c0cc8507a1aa3e6414a906884e724c4139884312620d1428388a509fe22a493d88a7098e22c2283c5070a0622ac4548721244917c60cf819d067617c2421c2ad0f3315bc2af865a897f050498c88a08627067c0ce8339097d0ab61a294fa84e749dc455414190da22fc459889d11322184139889f0ade067c2af869b0d06061419f92e5115a1c342e986ab1092210c3cc87a5113609a4156917920d60c4c07788a90cc2047428b8140917f22cc44e82d9113522ce0cf819b1b3e229c26588b0913309cc44f889b065a21b692688b490c3226c92688b50c8a22c2139c19f033a09ca2cac12f0b2920560c3851d027d20464be8975098e25e23d0c59f03f6481a104c04d0b2e079410446138c26186cac0479d82ba059409f4797a00a40b2368c48908ee439a356c485090611cc8754595833e067434c83248adb211ca8e45699d2640bc1fc90428abb1c6c6ed45158afe1782279c5072225138e5ca8b8889531bdc368444fa24e3ac21c0c6f50da10dfe8828ed321be0f9c764401f8a5a007a1bec2f506f705e4ab843218e465062175c1832a9109ce19a84be811b0bac17b805280471f9c3d584290782558c8f4401f8bda205200cd509100d00461bd83810032007c0119569095203bc1c0801906f6007c0119569095200442274023899e007a008c32106fa0e0439680190ada008c1bd801101f209fc25393090c7e023416a8bbd1595023600f837d07020c8425c815b0032523437685450dfa0dfc0b5842304e61bd427980fb0cca1cb427188e9129e014c47c817b023e09a415d87a10f3a36743cb88b3055a0ca404644e389a6007e1be8381064212e40ad8019291a1bb42a280fb0e5a0dec4ab88e309a20b8c43684a7095218fc07787ef09c6256c465930911ea09a49f5879d0f2e0ab4194924d003d138e00c838106f60c841be84b902b65234376854512ae134443684a70ada1574902436b8bca314a190c01906420dac49e9277089e2514268892c86d700644679277089e1652190c4c9118509ce271892284db2c7424484752169025e3148272803300642698097003213244a24097812e006427e856d00460df41bf83810e5a523425c88610cca1bb437a86fd01f6058c0ad816b09f60dac21184d309c6253c13f8053064223e413482bb0f421eac95f40978032025c2b4826d2ad1006600c851d0a2a233c49e45158032147428a852112b5145634d80190a3a0df4a4686fd06fe0e0425c816b0846248c37a816309f6252c4ab872d08e215b4011855d07822044465827f0cb6191483f40198a2a226400c426d8ada0dec1c0813b228e3cfa00cc37d0702006449684b902b6152493b88be80331ab400c826c8a2b24cc2688956812f231c04b8515119f132c4ab48c78992025a451c23104560ccc10e48918e36095c30645159132025a00cc37b06fa4a7422283bd0b66006204bc515012e228c408837d070212e40b1837f291a1bd427d88909147228c28a9277291a1bb41369173117f0df4a4686fd06fe0e0425c816b0846058c37a84fb125e247449a8df9127109b6136856d0aba0dec1c0847109a219644b288bf12bd228e04b851506fa0e0425c816306fe523437a84fb11462044448c4710d5a148a408c37d070212e40b1948d0dea2184133856d0aba0dec40884d31266148432d88cb095609a409d832111e920461be948d0dfa0dfc1c084b902d6108c0b186f509f61cb449b8957129e249c0bd85211122109c1e08965100a20443f087b7047622cc61b808c91470df41c094a50971025e04b88a30a2b145428e893d1187134c4a245158a2a15b42ae892d0cc2251c1bd83811e7e04dc267893d0a92250413688bf8ba643a245dd0d308ea431a28ac52124ee1452451c899099613244ab48998a3a1656262859490db55a44994515925a133c49e40978a2a0df41c0872d291a12e4376815b06d621b41be8381097205ac1bf948d0dfa108c49381630dea13ec4a7866501f6218415d87a10fce1eac406815b0dda13f44488957228a109404b92bf116654dc47c4891899e05ecab4852112ca109c999486d89a61454436948d06fa0e0439684b902b605ac1bf86fd0846) (ReplayFast.packedGroup 6 0x18320a4c5d32419007600e824d02920c3421344f59bca4bcc70344f39f823d6414a8fc8861b109421591ab11f905261268149003a0c34126810104aa007421294fb0ade00842af800f068a109ca8393e513561e641c584f308da04ec90844f38856246a213c42b086a2482186c42b12490936478886f029221ec00e842710ee1c94432831310d221ac126888510de052443d801d084a157c007950726261e64438838b10ea1934a37928a849b21bc00e8425084e13ca0a4c849003b53ec19381010292007427a82590a120934186450984b21c642f3919a861b13d40a4830d003a040412c87190bce4a0c08094fb0a1224a41a088fc8a1305fc04982590ea602ec38c880d0a760f9493744b388b212e2205c25704990c360a4801d0e32149c08085e729f60c9c1a7830d10de102c12b889b24ea060493585090a021a743da87ad10e221d440987e70cca4adc1c684b3263a21ca205c8f110d50c360a4801d0202179c12c8b96849b49d43d988211121007608081490bce53ec19384f504b223c400e824d1215007647882ad029213d400e8101012609642f394fb064e24a448b871b277e4aa41b083e7061900762b58149003a0f3ca7d88f1020213d412c85e7064e102c8e28899120d165608082590bce53ec19388d5117a174c9df44f5829253ec27a8345110913d630188f10cde21ac08085e710ca4c643d988210ba654f2205c10104b2179ca7d8327049909ce7878eff052a3b92126c273277d0526a7d833f0f720524a7d83270202102c437887710d614b42f6871d24ea2bfc3da87ad09fa1f9c11d92b7077e0ab444285090a0221c443a81270b2a13d44348459049a4d1a205d4fb08162284452834512b12296a7d88a5068a24a2452c10129f60c9c38e92ab24ea1ed43f3949b15fd2286a7d8345122d102e20588a111c223640cd819f1b3e2292470d4fb064e2222450c19b033e23846cf893b09962552205d4fb064e0404205890b12421c4429685ed06c21eb4450833911e522869a3866b12a9102ea7d8327081622262858afe881753ec205833911d9102e20589128f730524a7d810111e21ee412a890b06720d144768917117a222446c8153122522260cf819b1b3e22823dcd4fb033e066c43b886b06720d14434888510ca1a0c3dc88671b3e21cc263887e8f7353ec193810105ae09a4a3487b890c32184444824f10d52186080823304a222220a4d4fb068a1e64430814911ee21920a4d4fb068a1e6419f8149117a23de22294fb033e0664a3589aa8293040412a94fb068a15ac00e83cf067e14dca64844527ca0522430c56b003a53ec1a2833f079e0ce443d892511ee2584337890f10c21ed43d5889910da2532591c2a100a52c762c394ae94f34c849e5953a86871c3432282e90d560d0c6f145518a1615424b2cf9b052e3dea4b1c0a70049257e21c817f2279256e0ff91ae92af12749b14953896e4b5c338827e8acb15942cf859d00be0092011c5050bca008a4a8c70d0ba64bda4a7c50f0a8a056c981494b8a1654ba4a4c3450289251e02180e1093603e2008c0112729251600895149283004495d493d802234fa348c0110d210eb600883ac92730044ad9412d802204b20c8c011032124de008956e926b0044abe493380224bc2497c011257124b600892ce9257004495841f7802207da493c011278d248e0089174923f00449ed406d802201b248ec01127ad2466008933c922b00448cb491180224cda0e2c011038917e600885f8921b00448a845ef802217ba484c01122d51a260088688920b004489c4903802244ea035c01100d5009600880248ae300442b84901865a45e247fd13f1b365554ac148fb9a3a014a47cce5b1cfd23d65dd8f6491e30cfca7d44bf82fa12fa430c71110c11b4624286d08d5f1c4435748918bce2242477c3271dcd20ce212883291d707745ca48e98e0a2e1a184c0390611203e018880e91c71c9c8b248af8e3a22ba46fc04918f923760248ce491b701246a548d78092300a467c0491b05232e0248d189193012465348c78092311a461c0491b0d23060248d6a917f01246bf48b58092362a459c0110466040491448b18a6e4c2a456c34d285122ae38894769153029ca7448a785be508240bcaf3288d1e9e2718f591ece079c6f241498ba253ec19387a712b2242c490814912911e9ea7d856f0042066400789ab2a0e1e6409d922d08da484440b8a7911822c8a3afc1e100f2380a337c1010cde095412c890e8cdf540c08044f38fba21da273c5190255136e21a84f2897f09541b1442f82b60b4a216c72522e5102e0a988bc861f012469b430d8f6a1f9c11d42b789a6254a0a0c18525a104060a0819b033a504408042b5848a1bbc0ae918e849b12cc43941018202050412684bf114e112a080c141056e0404a42842d0f4e10bc453887a82030adc0a08101290a134c43f410182820adc08082b509a6244a15ac4e72685040615b8527028209340cd819d0e3a1d7c0808261061a49d41879343048a1bf42f1809126020ad446e430d82820adc3af810104c2067c0ce900b060e3fc2080c7a7114e0c3404a817f033606749a182450dfa178c37b816502d64c0447282df0e3a0d243dc939b0f6a13f43f3840b08120e341df84bd09f224fc4a6866f0202136a3afc141056e1d7c0cf819b033a4d0c8c882450dee))) (q (q (ReplayFast.packedGroup 6 0x520424f8ca3183219941dd87b987da32a2332c11317d915ae133828506261e442b5887118da21bc1e58c61193652046418471093e31d443a80390afa099c1d986650f7121d65f48c6703d64e9a437c70302e605849e881ff043e2fa4437824918ca304c63380c5046a079405889668b732bac2dc487386264ddc3c848699a56055c6594665ab3e4f0a2b5c2851a1231bc2b5866502ae32722b5cc6f0a730c4c3c8852f0a6613062518a78850b14e49e8828502322fc2142c53927a20a14260856b0a724f44144811117e9130643485390b0a1c0c0b984c10b3e07d43ef8009001a075494d91a2898305840b782d50de2463c37f82d122590a16378816105aa463c434853927a20c4c3c881730a5e14cc02084a311a621cc142835b17ea031461580b1137e271426089c090e74b2c189879105aa1bfc0b782d102764f445fd86f102c20b548c78173018a30d405889b290e30c4c09d879090d305840b782d50dfe21a40d982d10de24102434c53906261e4443482a3053a21bc430813b197121be2c2870302e6318c63781f50b3e087c3ef824910d700240ea48698a7216143818173197e21840fa859f191a1f7c14d80091a7a4eec0ea45398a7221ac189879110d232cc14e813b193921a629c886b06261e441508299027634f2432c52f0a6629e229cc2d50dfe05bc29c82cf0b020c4c3c8801d0d96217c3d0c4a3260914e6434886510de1e842b5886910ca21bc3d082d50a7121be631829f191d21ae4358cb305463182435c29f05423232434c2d50dfe05bc0d982d105aa1bc40b0904090cf0c4c3c8847109424e9c6b0486585aa0c4c3c887ef02764eb464a828519391a5601681ed0d2921862c281f5235d217e42f886118da0a646374861853e0a94684485f9932318414d8c9c87ff167c1ff485b83ca4be2428c59d074d2126258866f26fa4d72421ccf9052631d2332c6651a7a0a3468347b998ee0a4c67d47398e720a943afccb903c22fea39ccc6303c22fa2337c4b122d9199614a82a719e5109e298853307962f9c2138c828c83188c3128cab22a632522f5d1cd1a2915ae08c8be88a73044c08a8bf88a1333fc2588cfa89eb341414b8da4884f36541558caa87970f2c6468c61052a31a21e5d3c51a0e0a4c6594313884e0c4c29783cb0a6a13d46a383e91ada0eec2258173258513d62138313079614bc299853507560ee46b18c01076a14246b68539022631ec06c8d6f09622e0c2148bbe884f0f741f283d709ea30ea189cb0106250f2e2f585350a6215ac1e58427188618641f88d6c8bd714d4298856b079617ac1ee83e30a120ed46ad45eb8c320f941eb8c488ad715842b3856b12560c4a2caca610c8a297a2afcd5122a633e2284c50907de0f8c6b645099af60f5c6c44427884e31641f28d7a884f0fec1f18c4286270c4c21383ef07f613d61da8c48884f0c4c62c83f1076a3622189c3131ab60fec61d431387ea0fdc62c430b8a16444a156c4292ae909c67c282ab1e3108de00591ec8417142c9cd41b5899e134c5564197a7264e342678a4c831f095412d8a0682af16144ad40fb8d9a145206cc49b2721035e4a98105097100762c093bc800f53ec19f8007055a235400e810101b209440ed94fb064e066c45e817d0e220d843da87ad062622e406b82af05f606d206bc007055a235400e810101b2094404981db069e067c00b819b001e22dc6cf88c50a56035c0c78237268e199416980fb02ae01e418580671c0d063e00e810101b209440ed801703320674007875f1ec1035e0cd819f116e367c462852b233a235442d810101260d3c2b7855f031e06747df8fc110a2082c18585eb0e72035c029865b1f921894138864126550076003801d055a235200ec00710ca007400385b3032e10dc46641978d362334a7d833f0b290366003886480c7179c4a5401d911a001e337801d000e210c00b800f087a01e4213850909ea018c42f80b301b1018e03194fb03ce49240cb44278cde53ec19f8101046621820cbc101033e06640cd8427032e08d47ad8fdd052a3f2a34ec3fb206919be2d980068c5310d444445ed9ce63ad414a8e9c856f1c342e98dee832f067c0cc819d1fea3d8c14a8ffe800f0ddc003819710fe0adc0cf819b05fe367c2658872856f53ec17c886706820ccc442815310d1065e003887f10860bbc213866f09a60dbc43b40078336067c0cb85ed11ce367c003837705f20dbc4a140078bda257415b81010126210c00e891305ce1c6c213830503b6001c21b927c8bdb0adc421819f033623c42f686290c9b367c17f462990860adc00e8629099624fa314c4370a1210ec4a145ed85de109a15bc197020219bc12c825111ca22544ae82f906de0ada0cbc8f1032d14260cf819909e7402c82682951edd065e15788430cde44b417f842681b3067c0cc80659cde3a2c14a8e9a80c7067c0cc819b09e5001ea7d819f004206640c7819b033a003c0038f771eca0a5c772813b1cde3dcc1fd8f7500c60fdc7b54063a9f615ac1a29560800f019403184010a12403c7f98d7501f204ec2388e9b20aa02cc03e904d274e40dc24d905101b2065c3148007208a103c81e450980ca0a54155857b1f823bfc07c84711d1602cc80581a7274e1d9c803872f072a0ea480444f5833e066427a4427833e0664186d0211ece0a54801424d8e32) (ReplayFast.packedGroup 6 0x13342618b02850b0ef40b9c59d0b6905a62ad85b482c3159c1e9402b805614bc29988fa8063158c32f402b82c200ac0b4815700620c9c089886e82c300ac0b4816102df07fc0d8416182d205849e88be082c300ac018832702d2055c4378161098205bc255844d22a6157c1fc822509e905be18987910a5e14c41a2852282d30b74234816917da044c630416988d205a40b781610a5e14cc0b983ab095629e20b9c16118ee0aac6b4416982c200c4189879102d204ec213416985ba0de40b9816f050a12c40b0803106261e44337813b0796142422a8535009a0e4c20183b502d114d60b08c0d05562fa222ac02b0a6214d422a82ab18c631ec6c8845688ab0584298853508aa36446be450982c235841558c7482d305a463f428589620e340b08031064e0a14189852f0a660e0c23a846909562e841de842527360cfc5a9445582c200ac2608d0708ae32fa0b9c03106261e4409d837905ba05841e58173191a044c60641738f9a1cd4258803100561c0c0b982ab0af6188c23b8be908aa03442848c63057e07e413d93b70fa5142601687d10ede0e5e0f081a686f305bc0b0803106261e446598641195612c423b83970f9a1cd422a80d506f10e5e16e8bed009a05bc65584b109823254018802b0e0605cc3378397191e164c15f81f908ae074c00a947f04910de609d8c6085bb0de416e8161005611a41e58427191a318423b83b30ad631dc631804f0b2e0ee463a8039283e4ca2234c87100610de601883130f2204ec16e8161084e12c41d98c7685bb05bc0b080ef077212ac432416982c236341558ca882c300c418987910d96007426082dd02c200ac64a909102d10c8e9da866e85bb058401a803106261e44365813b193613042c09481003a32f432d847119fe210c9e086210afa0b741d9850924010b7601883130f221b2c00e84c102c205a60898bf482c300c418987910d9604ec260801d18d100c6191803106261e440b482dd277200743638865093e11c40b083b302de0de401a82a51a7634cc698866f0afa0cda1bcccab194a32bc651866f0aea00dc19b4323805605840b482dd277215ac9d98c8e85bb00c4189879110ca127c251847102c20ecc015816902de13046308c77190631a463a80390afa0e143dd872f0cde15ac6314161806205a426083130f2205845fd8bed17ea0a943188be909464d820b0c03102d2130418987910b02058464a801d260a1b1c24f8caf19460fe460c41618062160401583130f22058416e81db03d60c8c2518739060a4b9490f43238b0213049828cd085bb00c42c0816902de1304189879105ba0c8c25193050b7233fa191c02b0e0605cc378852f0a6605848a585b303f20db4125944319ae0a9463342dd80620c4c3c8852f0a660b7453c849f1a620a9463a42dd8a7200c60b484c106261e4419180311966341c69e82a5191a037c23482dd181a0de42dc93771ac116e623a93a688d300c40b48cb31a7a0a9464684c11a0e0c8c01583130f2211c42508d610072219c1bc8c0d076635a499487bb0e5e19bc2b58cbe86f300c40b48cb303d633b2018c379098233cc0b48c9d055631bc06f832300560c4c3c8847708d200ec1d98d3301f2128461a8d3100624ca43dd872f0cde32e42b5c05508ad11a6191847706f205a464e82ab18de0c4c3c881730a6605845fd84691a6212841d583b51a6630d469c80c7096202cc4ec446986f22fec191847702d232742bd802b27f21eec397846903f232e466b866f0096216c69983af1a7111a61bc8169193a0c8c23b84c119e600ac23482bf0ebe4e9a234d37900550de61918169054e0de4651847d0982325401585b90f761cbc2b58c8f03f2167c15f920708d116e62bc8c1900660e122b5c169054e0c8c23483b30cde329222bc1f908ad11a6153816917da0c8c1bc8ca30982325401586f102c24fe43dd872f08d2323c0fc82bf26e511a660c866f194a0ebc3dc4379854e0aa44398c60864705a40b78cab1b2a0a9c69d416f86261e442268c9b08d2109a0b4c02b0de205840ff836d060a00ae26082850df205bc0b486ff19e215ac695802b1a120a9c1548c9918da218416892db0646473411083791a2900ae14283130f2215ac695802b19320aac09d8c6c86f330bc1f38d248057087c14293d117f21304678887118da00ac298853317ce347c06a8585185e0de43818173198e08946928cd50492065465b81f50b3e21ac3ef419580fa065402585b88ad70a142608cf106261e4437c852f0a6605a42c0856b277a29e436386cb093e349442f8d0f0cca0f7c2f583228ccb1604318816f0dfe468c13e800d05a207d43ef456b8b020a142608cf106261e843c844c1850a0c4c3c8852f0a6615ac148828f051a21a433284c118d921a64348c8c8ccb0c9c37881610cca07fc948466586261e442978533098231822b5c267050a15ac3328d09277207fc3788161252119962b58293052e099c14283130f2205bc37f8665059e34ac64c8c9b0b1e347c23c8877196e07d41ff887b80121f7a43bc28506261e4464d8d1f10ee21246894877850a30bc1d58d0f075e0fb468d46658cca15aa43ac0f1272d199614b82670e0605cc332858503fe087c0d887df044a0924004887518be13d41fc8d6090eb0c4c3c8816f0dfe1b2c32d83010ac64a7a332c29301de099c18987910796)) (q (ReplayFast.packedGroup 6 0xaac7824c83990628b2439c873267d320e4b98255140531be8498f23092242c2583c9e9160e216a62ac2a705223e0a5f0c2e705e228525d3c3f520912e966378c6c940b28140cd82ca907f53bc54d45a3815e43ec76b83e121c102be5f080ae8893553422485a30c2e16cc5d2932f250a0c1462a45a38b662e94a4f8ba710ee0b4c2d1883f059d31fe1158c77043931f663e8e9924da3a5263ecc7d20620fe48254c7d87e60fb481a4c7b9c4e07ac7c64c7784560c541184ba788922e9a62fd13f04552e9e5d38c5f174a527c064887705a24a1402a4c3b949a0bd45164ba798be2e9415f92230b660c14393818923720ccc22480c918762e9a63ac6110c2e167c5814c6f85e20bdc5b54c6d94660bd452f4c699f9a3e2a633cf8d18cb4e9c8494c63a1520f6c75a4c61a74e530262fcba5033e0d543088617089a16a44954c5989962f0a62ac5db0bae015430c949f05960b440cf8672925f525c49747a189f6124c3d043fd867646041fe4c5385de2d62624d15b0ba92e962d98ba498032e5460083f11d4d311e27a84ba983b0cec10e4bef9f1240440f58e2081cf039c0ba41e78566079c0f18bee97f30acc66981e517ed2e96aa68bf9174a0b8460e4c438566077c0f18c909877527c2e3861e986f30dc1fa83f718a930de6cb83f9189d30d66758c2f87f23082432c8650565307660e8bf9089230ae1dc9558960f2c1c0f483d4983b0ee45fc8ba505c218642eb91f11fee27a260cca371436288451c81531421304e71183f91c5130361f390a49807406480983ed1d1930065ca909697f73ac41ed90a497f316cc1804a89958629fc5608a7302a62a225fac70b0c8a19f2481c90309752e263308db707be36fa330c3f907c23922043c0870439030e18d822a80331c3c00c853a815f02bc8f286608183030c060817485730ae41bc486b81de21aa475c4e31ece37a40f28f5a89c7138c47581eb03d237ea432ccd303ba325a42dc86510b62e225f8c6a31ca52fb6a1f887709792fa62669360972f1bdc36944038566100a396cd9f286e1cb2487d19f121d02be87091e51d8901ee057807a821b04340ba4b07960e2e5c73a4be187e20f5c1f48ec08cb3133432c4bbb87ee0fb46c0452f8a5e563c2b84465820a1192440c8810a452e5e5838e76972b555c85683ed1d61168e2fa85a297133dbc7e281df20312e1e7b59037052a401a59fca4105ea28aa58dc3cf23152c0e1aa85710ce61134a504b01aab650e257fceb707ce42f21eac70707da0f547494afb92224b0a575c2cf140a1bb437e913294d33a2c3a0900c9143045408c8dc890e7228443982a11ea1281633982ce938305ac8a1824a936705ac92d49998ce60b4a4b2c18527ed21fe43f82ef24e125864a5820488cb117425c43a3874611949a0495d88aa46324adca250d06298241fc83f06091c5638a870b17a923d62bc857d2a863ef2349c3250d2623d24acc581099a196a4aac4871ea9254e0da894d95521344560494b8b3e13024a1c4cd09ea12aa47bc24104090f2e1a98379079623da49fc70102da12f2330c3d51d9d00ae2c3802b0cc10436009810c927706d4554493782be05c40624929899a4762492c183027d1b1637a831905a516f62de80e88d771aec3624419888e106248dc67306f122de00988b6922f45cc225491382d629da487c13301d1242ea158a14920f08fc16940d7a2e2035a47ec5bf11ef1a4c2b848b7801222da15cc2b90cea15c216fc99d05be266247ac6970ae10f8e7598eab07c63ac2362c6c506f123cea6d8f4a8cef399473583df1ccd121e245848d090e43ba339c6770ce615c2478c43311e117262e4837891e310d4a1948ed8572483a473c05311cb134c57d48e18b8615c2086c01b0219236621989a691ab057c0b880cc919b057496e48c5a7fa4fea45ed13f231522e60d982b3089a0b2429c8570916f005449b48a583f2487a450c8731ddd226e84682ab1e39210e42190d091331c8c83948958d7a1332448c4230895032e0c480ca911b0a8c7cd488981be0092435c86b11e9221614f82a31eed21fe53480528b9f08642e748778dda1bf430f439d84b20e72439c29f05463ed2353c6a70d4a442a438c25104b629b2437c991049e2712435c2ab1ae921a699c938490cf240c25c48659f1a40640ee8fd890bf0954502485b83c607a47ae484385563cca3fec44d04fd1ee67d98fb10d4e3e5a3d0c69109f11e6e128825b1525035625880d50c464dfc33747918f220a7c1438f168f233c8c149905c8ebf15fc9b647398a8615040ad933a8e0f3a4481883db205d1c0e58d94e320860f5481a40ed820603b2063c911018d1bfe3fe89651dd51be618a918080b7016c02b81748de303ac31d87588ccb15e492044dd852e1372320c4bb020a03e231ac0a90eb5184e04381748bd70aacaaf45bd879e0f342e484f68b2724cc0ba456b8ad604640898ee88ad737a408a8dc2805700ac309455f8056562a29cc02b0b7914d6015948a8a6700aca47453180561e6a297c02b2b09142601593ce89eb00acac344cd80565602260c02b222d11a601593d488ab00ac9f6444d805618d2213c02b2629039601580e480e700ac039405180560142201c02b24050f4e0159154879700ac8bb40dd805603721bcc02b0e0d05d601581748627093c12889c080ab01540fd924285bb) (q (ReplayFast.packedGroup 6 0x2cc41968b6c91570a9ca91484390863e5a42cc50d115520ce42c85a39066168a585c4372a4d27664ec84cb13b92c1e58386668b472c2c87683f31d8902be05785a319e2347a4e6c429139934f610a86728a7314e428a4d399d3e0a547644d37a1e20a5483b4d2d9dc23a8c73e4bc5898a2f125a9cb53099613145ac4b5396c213445a94d2ba1de0a5483a4d1b8e5e0e52682cd05054e344e14690789a0b3e941488f7c96770cac59d48ef891211dc86046ff91de1bfa3c0d43b0f0133e635e86b3123516862ff85a099e30fdc7664bf982c62fe2099c139026605d227bc69109ed33b61aa80e725d1283e2ab923c85c7014c17b805305c6283a653c281294e1422073c0e301cd032e1dd80ca98bf037407c444f8f16098a12ec25d28d90f76893844f1a0a0f747554be3a8a608aa5e3c33f028919de33b88f391e60f9c1fc8f3a95a30d041184a6b8ba62ec250fd3ef0ace350a442cf071a3640f2435c4ab095a2f1c27592208fff285c6694707910a3d9c78082ab20410b6604682d9143d1a767809021052e400a347c27311f515a62b48e910d3a40ca2b4c56907ea0fdc74c4569a0a60fe474b42378ffe15a2065c3b9046e29ac06580991a5a21ac653868f14d608dc8e1886b15a2032a11bc86b14d61a3c11b93d107661c1a3c0cf9f0f0239e2383cc5f1a791a3e43585c114d633b411b800717c629ac383857f243e1a3a12ecd1304ba094c5364a6b942e29ac182955898bf48d462f4a6b8e0e21ac5358cf10b823fdc8f84cf1846e34e46a64a6b942e29ac182901894d70ee45354ad1813234f2535cd3710d61c1c9e883b315a2352c63e8cf9293e33c411588bd19e6110c5354cf1896a33c267ccd4b18fa1c1c4358d3727a22b441d9823719f246ac6428d2b03c607a491a940300aa3d7a6a5c70710d634dc9e88ad10b8214545de8a1695a30ecc600955918061d7c2bf86cd177a089c89f8d39292656ea535d5bb112e29ac2198ad09a8f0a7c1448f649a7f3d9c7808293200534f611585cd114534ee83784ac9a730ecc91a856c9a6f21ac18283511a6e4fd4a4f818901964f3404c8ff7227e35342ac9273045534de18283010e0e46ac68383b325ad34ce19993849a63529c26645c98b8a1722696c09f019534ae89f8d4d04553496012827705a5348e9a894e09a3f3b0c1f290d89a3b347421b8429133d34764d4842b15e132166428435086625ea442c8851dca0a847874d1b85563db268cc183246d345614882a71f01344e574824f14e9285e046940d297228da435c86b0772462a435c86b142e498c39087070ef921ae1dc886a9a1746fc2f0486b942e21ac1d987071a1612d40b48377293e462c90d891d0a2a563c71c91bf2885342e383921f0afe462a50bc3b91a1527e66898a1712d209644fc4d139a26094412f8a749a2726a412989809a1f107420d923502ba05ac2e34d0b8e0e46c44358237000e462c2bf921f0d1e476c929830505de27a2347c351096a05a490d877d123a1c8c1a08455044e41cc347821c9a1331dc140486b87720f52307c521094d09ce43582728a5f183c29743d99a160f646848e9887b30fcc1ec8e929a173a5481f83e7209534261ed90429a0f199c21b9444985b30b41fc8d229a0b449c7534cff8dc24a0267dc5390bc1246e1aa891a99f315b41158cf3a46a22f265ed0131ece32f40db4cf19aee032a663d349198d3396a2e8a788fff33943ff8e9899db3fdc0654ce587be0f9c7484cd78a3205120e6c21503991d2ea0482f70e95335691a913e99a30de471c831a9973097c65c4cc798962f049c24105897a12dc0828d48997f1bf437b863d124d06f60de84dc82d3158c0b4447fa0263c0423f901a997b49a48104cb984ba271265bc2270b861452659ccb3196e094c12f8994996f2b1412889f29967464c5314caf8bf2092a0e6c1cd0ae132ae339892e9917159c6454817a86e169c40b470787761c1a654d037208a0f8474d4ca7879e15649394c4384b6094454d8a9389962a4a5fcc15b02791a5615086948023328c0084191a9f60642057c425015d2546282895092834d0c4a0493d8ab224f21d6c5570759071665181c49213328c48441e783ce2fe2432cc4310c91c563898714994b10c49374ca3a90a001a201c4eb092615641e8801b0ab611b2037c07500de01dc0038024869f06cc201401f869e007a64ec71324bd326e13093be87430e8496b406da9f601b264ccf0120263d9c2f59020985744aca1b4707882e1c1a583c42b086a4c5c2658b828e0f0c141dc8c2b0e0e0da41118727231e057492d815b044a46ac1a884490bb6175c11b80070c220ecc02a852f0eb60f3c583914a916f2c0c1704707889230ac2eb823719320f3c45b89e887ab0f54383903f07c23a5245bc5d70892001c2ed82e10ce60d5430b86110b520f4c58188b7125618b431b80790076250c79f8c3b811a30ea64ccc2b08922b7403c803b0be6176c2eb80070c2e16a41d9892b0eb605740b581710a9214bc4a18a78992b0bdc4e44c91854a0a9c7954c2ba7a230aa4aac48312a9121e2438f40991f3f1c81d866f209d255624489549857105c64782e1060630aa41fd14b0cce096c128883e991f105c64783051921320e8408c82992301541dc8877059a08ac63b93852315323e1dc83b30bea18d411582152b12462a646d0371ed6) (ReplayFast.packedGroup 6 0x242412286fd0dee22cc06f953497ab22cc1244085810a3532585c60101f2241406f82d28c1f46049c5860e93a318ec25349639616274421494328e2b27c421b8bd48e1f1c54387871917b10d3e1a783788147028c4b14593a9f604ac07b893289531bbc25441cfa9f605148948f7901ee4cd40e7859287031bb41c04af99e4a2be2455c8ab097535de83f83e11d49193e9f885790c9d345668a94c49adf31548a749a193422bf421b85068c03002c9b3434f869e180259dcb3b176935ae05991589663115490d450793422b845378afd02fa35ba18fc31f1662141a18fcd6b063d2df67ca9063052a431a31cd2db225e18e49884b41968219145ac8bb313ba0dac5be4d13920a0b4a5a0cb5b176a2dfc1b589de8d5b005460746378d5a18da598c483090a344c7d246d18da22cc41978329168135ae2418485218d2b5e3768d6a92ab453c53c46d192aa2b9a094cad72a1a04a231bc6d121de11d4886431fa1aa12248614129863e0c7431b81289adf179c9064d6b8dea1bf415c4c55aa1a2b5c8c0450798aa141a6b1ce6307c23cc26adc27d294e157a48cc5870bb2246467c4d159a2a531a62acc551f760a3484348ab8dea1bf438082b8908722ac42148d991b24b4a455c8ab1f6a0aa47774d3f80a60bd456f4cc794da0bbc54d4c9585e20bdc5a74c49a3a638f41fd8db289f71a4427d42e3a12611f4855428985120a8c1458f1285133ce4144906a80e701cc1718c4898d31a243674c6585c2334a309c0830c2531260398d7a8bef42c475a83ed213502862fb80a10c322ff22bac5751af9311e89f822c98074e141164be394660cbc5304bc19782148a583c3f91c752c0e6ff82351c092b7672e80b31e1529161a887fe947b02246634971982636ba476c517189521ae43582ef05ce2daa42fc85f11da0fdc1fc90b691db3acc1fa8eb091d74c4456b956a916f0a441548f1090d7014c17a8ae6907f4e1c4764803942228841968a388bef02842fb8449000e16cc308857f0c2e16a443585d709c608941108369232222da2fbc0a1089218642d983bd0bee23ac8a58197073611c4634897118c917de05085b3147a112400385a9125618641de857f04424644601883f16da27a41cd867115f2200c27585f707a528f62eb86170afe1844224800706a20da49fb822502b623ac3df914a814316cc050486ba29635dc6b146578caa195c2b8485fa132425c1fd8ea69033217c51740a1814211145fe80a08f7f484c2b88939188d1e9e71582ab1b99175652284cb1499169627a84668aeb0bc464a44af9efa0a2c7d243cd879a0a841458de6879b387c1438df6867b416c7c5829521350b8e10c857085b30b64171427f946e095450540a181424b7c50b41e783d207bc6f840a18b52028453c819703ce0eac1da81b10f4d079e050819703ce29e42d485af0892001c13f91af09c60424aac85f5075e1874581427f8142065c0f38a79095e16a42d78449000e09fc1de86150c3a2c0c6c88a3d0baa159c2ba803726c235b41c283f90f761cbc6b7427f875e5562050c5af04fe10f41da83af0142452c2d2947d224644fc115822d235a002c1e68d3b08b20cf43ab40a184fe0ed421e85af014216968d78be2879703d448a40a184fe112400385af0b520ebc30a861d03ce10f41da85a51606199c2388603128615c42db92df0796085492d80a1045646b400680272246489c43587570d36505c3df8e2301623a9a3dfc57518920e121e5c8fb0c3a18542d484490fa607541e5883f059200248d68d3e8b4b079c23885a90b5e1124003860309c628f42ea91af235a15d401b83df1286002c1c28add0ae21efc1e68d3b0b6e20642d287569607364496b8109042a357256ed0171fae0794712427f8b5221dc56e914b04fe2c0c1d5955884ff2b748a58d5b10ee1124a2795591216452c1d581b128fa119425b827f093225c46a54addaab22c1c43b92df15b92c1e27181b12ab12b762d4844907562b7431a8b030cce2c1c0338e2696074b5c6b54add889207540848add107e2c1c80c4af78036245251ece291fb6079480f45d5a026388c0f28fd48b4b1a6c2ea43cb8b52112400385af0fa62c0c1e585a485bb014c16e8af692e325c451e89789b2f0fec7564d9589a2014a6c8c571127213d425b4d8d87ce428a6c5ce2702263c8a6c4d011223a32f2591cfad06fe19ec59148a1914247826a5cd4b20b933c61d78890972b44745ca8cf120591cce2f28732814f1084053924297db3dbc70781ed20311e9e27192d717d9138e3d388eb09c637826c3d1e32a3e40626c1c4550ae136062c1921e9aff19cc1684d7d92fa0bd44b74d7ba5b215c25fdcbfb215935762cf8d5c9aef513c8a4918305c10b3633982cc9aeb52843e94037805e00dc6e64d6f9d0245b47544d6d8912122c79547c980ce05dc3e44c5998b22f5a6b5d43f097930ae615922a9ad305e4aa04d63a296242c0c982d89ac30a9c8454d5b8892001c56e85f30736108423283bd01460e1c01242d985de0b626a8c26920bd352e85882951f192dde02d92428b4b490c00a8b7683a3453c89884b709721694a1f410983260744a1b81d30212563a6a1c2a11a3f0a2c7b2489b91363e22678c2a11ed130060738280972b44748084b6d98022e5484948d9886e236256cc9270835255656c832b1629121e4aa84869663)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4134818848f209214641138c4b07a935866b09521053a0a847cb4f31a43e05a44844f25a43e138a6b0d5211ac23e3278cc3b520313c5e2d685709bdf37bc58b91f50dea1bf42e185b112353c4ea7b8d6a972b53dc5ca4873889623c44394dc1876a406433d904c9ad737046b54f11853e0a641508f3898df112c4788c6f29ca336480c4f0fa9e251149cc866685130a2482c4ef5a022408414890029bdf2c5c0e08213044208141688075120935be6b79156839307241684dc19b823c3c14d902c9b830a741518f029b530bbc8ff4da785ea331a6bec2f515d121d68ff939710ea432a6b5d01120420aa47804cfb9e4642c47c685eb2125039e073827a94ab13442628a5481b309d4039858924a20364425833f249a1494a8d85e10b8635f46f7932f22523de437684bb10a63a52002cdb9000a39325cdc4cb13ed0d76370835c824710dc2158b9a8117048c0454b99855637925c2c9ad1632098457649e3816e02d44eacda91b4e0aac6e043a1876a01ca156cda5112109d61828073077209d42c483ab076a0e8467d82ad1e224c6c76649cf87b6132c325c64b086e10ac5cc464b93e610a44ea43db87b610dc2158b8487b7278c21489ce855b33ec0398589074217842e18007076a322c1d5852515b207fc0fc83b904ea174416a8227064e3c441ed89cd055a12343258dc91cba3b946b58ef499f701cc1d085890bc207e4003893d075633ea788cf0b0226383a1d0c2751bc601cc0fc858905fe17641d0927714f13b5e77a82ab1eb10f6e82283db1d353a4e70884930e71384625b84b90dda5132420c20d108201f47494ccf999e4e9453249319c2202cc74b42ad89a22e745b982ad17b109d61828073008616241c58471075616b406c81f9076a055c101925105fe453c13a83450a4a322c19c80f526360a044988ecd1dad09d61da8cb70086162406c838b229e494400385d90952146c6f5894504ea037c4a082271ef23a449448e949e0f19cc5854ee783862452770c6710c813a5674a88918752224274ac77911e2412481f83e51d293b7e48a81d89bd70e046f54ed79c1e3dbc81c9049201640fc74a9047005a0134a004ed381c2219a466c541119a150a039c0731d9f080c0654ecd800e322c9b68ad911e13b260068c0f8eb2158c6074eb7953a08ec5a84051826a04c402847158e2a10cc21a89f49d3b028c2104e47947a089a67dc2ff23fe4b5ca874b5f86a609ea096c12d09f52d561098e6690a753c43338259288914c6298813c8b4350c42d08b54815f02bc625822680ef01dc065464d86ca1caa2d2d1ff29fe1914283446f894e3a74237450790a653e213cc90904f2399a039c0732a9601cc75b92fb000e3b248eb8339044a14542df857f26da54ac64581870efa07e449e85070a3a4b8425382810c9a11ba283c77d03b6475c19385150b7e15fc9b6952b1916174416a850727be498421d83af0dda51742338637272e379c4d08b411cc9141e8eb85150b7e15fc9b6952b2a36174416a813b05fe391c1aa8425075e33ec29e92d7058616945af8f3f29fe141a764ceb70a2a170c3be81ff044d3b1624a93709d8338fc14a8e188a97152ca0e873c9d7f4e5c3a84e479c8e4e5c1ea4e479c8e551275bd27700e53aae7bb8fc903c238524e6c9cd13b610ac5bd4bc589a22f12751c8d929fe3d4a29cc33f025501ce03985390ef938ce0f281dd1be114e629c807303fe14542e18d7d867e089a687d3851a1d24c60038515127a4a2229cc53900e61df229cc0731d46475c719893700e61cac29c89311d46088c0fc941103fe0bfc161867914f235f472dd4430d1d38ce0038ea303f201cc28a893d0afe4db439581ff05fe0d5429c867911f60bfc33c82c31c66396c53b4ea383fe01cc65b43a78d662572039d24d0bb215fc1d3834505d6231496194fb126e03249fe815701323de46c786b70d8211549ff80729d3b53b42564a77a8861d421d3c345074e3a7498483530afe477c90d949302d2166c2998145225229dc8974e9d874e001c0fc83450bb215fc74e4ea1a48600248d645a182f248321d3c3050afe176400385ad128a3a840ff81f9068a089c74883bd0b42363c00980831d460e9c1d082fe9d471de4a5983d48b430ef41a2800705fe19cc9d480590b42041c16986310952148453c4ea183f2112c94c83af03fe0d141138d8f1d22020c21194b305fe431453c85210ea13a762d6894505fe09d6339827528b647ea748d1d527092d7e5af82729cef12dc53c4e7592124d04733c8b304890a3e1478f3321a20a5c8334e4fa0923b5c0588e4e91df097c1288abe917723bc45d4b5fa3fe2d7c261939680b301641254e65a06e0fdc82a4e5b827609ca724cbd916e609844fb49dd93ba2d641308bb29c8f13448ff4e3b9d1e408c1f090249c670bfc8ff86792a1d062e0c5954899f714f467d4e25a90e4512710caf318961b5a70bd3fd1afa4fea703cae704c22c421e5c0f70795336657e8cd915c1381635e8e039a62197a6b1cd631e5937ee0588e7e9bef019c5034def80824e0c6bd49638082234a147c28f1e2e0aa4841428f851e0a447a848f191e2258a6f5c9450d1218f26f3ce6f274e3a426f1c52112913786aa78e9107d23a526edd35113320bfa6d2c1651b37057409e495396aa50c412b89529b234bfc9cb4d7d81ea03dc57d4d7b848e) (ReplayFast.packedGroup 6 0x1c3ff815f0b2221fe2d6865682bf02bc43f95950ffe06b400886bd0bb217743638587000e0ab40fa86550c5e18c41668acb16da22242a2815f08763812444c1451dc229e243fc1ff0fff02bc2ee801110fe56542b695950d7a1acc3ff8b3090ff06c4039487d840a35941de4875894a4e42439c591044d1c2e03a82048c5b0eec10240af815e348c00843d38e161aa2057c011000e02bc92585a90c2e184449581b9099902be2d98007002202bc06580a103660acc2d4892b0c5618b41e940af8b66175c0088007015d21c65f18a14815f161c3ab86170c2218b44ac891b2695004605785dd00212146189898c821b452c0cb906d25ad021e12a89fa8107087404380830219116e2d980ca815f0044973885101960044057842d10a202bc0088007060a285c4388bf90b5218644958d8708b6199a438c851142e0c140578011000e371c11385a90c3224ac6c39491189627a41d5947d0ccd215643894668d2325a44ce824f130117a65cd89e68bb702c473441f39c9e07cc49840af815e214418291c900224b940ad80070e4e0d442eb85db0c22169e3df8a78815f00442ed8851019602bc11085910fbe0284004917f1ade205c30c83bc815f004430c8bfd0022214430c8369142e032c00380af2722361c2f4942c815f186406585d70bb602841de91310b4e185c308891b0d22148c05748518b6600423eec85107791e86363939c8e1f44fc47546d18892342a273c12709cd1a966518cae8d3f0cd441c460f8a6e1c3a2dfc4a32901147e651893c833f067c444447f833a23821d1c55b07450e7e34887a08687067c45c419580520652171c32f06850ab62bf8f16852317a4897887c851f0e7c74e426d81ee03d401241f3816e02d46de419180a6542c44d8d7d1a7e024c38984310479048643f8b2904b2510208bc4352a25045608a81191bad036e76b8fc8812f0a447b2408b8382513a037cd9511cd007e63382e3216100460088275239209b400880730b1217842e185bf2622546c13a818501b2485c1a885251916001c439937b275e16440228bc71b4a2fe49978191055a124c60086ed1152240c478828f11f50046439822104da162c2f085bf26224db4645939f0ba207cc0088dc700824e2400f806f184a47bca7f808b0d4a44a4307408ba3de53fc28e95a101f2036c307901b20223fbc80b80972005007e1368c8b10e608842c585e10b7e4c449cf81f3002201046e3936d003e01be0fa8d7a803f322c9c4818723de11fc7bc91290286022c08e812100de03e498d917308761c2437682cf15963bd428391ff0b4a26c475c908d217238ac07e866b02a62cbca8c869f022e007a23fcc8b2712174427e92510da236a428391ff0b4a1ac48469517065a54641c0c259136d0046612818723de162c2e881451b4a2fe486d851d00220a042368591070253fc307847f13410e0643a8d6a83e721cc110826d0b1617842df931123de546c9b68c8b0a3e4e240f9838100a653fc44688a083e709b464588730442162c2f085bf2622147c9c4804123de001c2548af31af607cc3ee4381a3de21547bc83811b5253cc28385a50a1642e21c0cef50da20e04448911a90ab4944a7b86d19dea38ec14e8ca88a3f47bc645939f0ba205146d284fd0022239446c94ff10aa147c368901091cb47bc78946a5a022408480e86a515da2c644d6817d086e4064906843b0bca2bd2450d01109a61b4228fd113294629b428f899c9137369c029488d80a6134c435487384da32da42ad50b26d6123c27e81448c1f014c565950b1afa0b2c21b871303664e646d345e98bd23c44307888d1dd5183e14e829b1de517a644d8c911f260aa4774451f8bce17a2247c05310d6542c5d18d7c84db09b4926827484db09b4247822115e64b545de85df000e12a43078dc7008237bc6bd92db03e6070c49987dd030e147c0a147dd889623c46c3908b1ffa417488d83071335183e5de81451bc6147c2c88c6e891f49dc13692d5091e001c2ef8bbd0c1e1f746f792db09522154917939109363de46f58563038921560298bbd1b1250b42698e068fbb032c792890a8c1f123c003826d25aa21f498793891bde05a2247c48f0a3e2522247c007177a09b4254848f11b2378c3078d9519b1183e78c8c988953285c6f78aca891f09b496a887d10e6460489b8e210736378c53c426d891e08845de826d084a1f7498388d911e2177c2ec80070702358402094f51d463bd41d5922f01be12a474e448f84da10943ee88d9177a2e521c0c86b086a542a136c48f04da061c28f885502862524090804101f109b62478221258e2ef42ef85d904da06c42c885211bc603d425483812252126c25d88fb251244a47bc85d1000e3a54892814302be183c8968a0505a23c5c22681b30e123c3a307cef525b60a0422694f1288a199c65e82d084db123c1108bbd0bbe17640038f3929fe014c9e88bbd11420104430860f26ae23947838acb04d9183e9638bbd0a42183c8948dc1140a2b2a79cc48f04422ef42ef85d91ac20104a7b8ea3977a3a8c9638bbd0a42183c8948dc1140a44b2751c0f901be036c5028acb1de9370680e8e8d07ee404a6b0cbbd1ad6378c43acda910e9123e93b848f177a2e5402994ff1b8132f60d987092731123e93b8bbd091e112c5ca94ff197a2b2ca8888fa891f2ef46b094ff1d46)) (q (ReplayFast.packedGroup 6 0x55c22482310456195419c80c3027644fc22e821d252a159c9048447075e12e453b445d88d24b0c04c826c81db03b40648449074103b607681ff04610ff696182eb01321962076c1ff01920ed402381f928360ebca6984470b62112432a807301da46fc17f92d711f611742e383fd14f1171e224944304e5117604e8e390d4a54e437e8d2481db0cfc22480c9088e193421f81ff076a01cc1158655008e0ebc2d8941b03f20bfc96b82eb11f603b463b82170d8a0864347891a81db0bfc224864d28364ff40c192c30b8e02644888cd105861174076444f9b9608d422787748d1f112437e94b329ba4c94347445d889209cca21845d12a51c560c1874d02791bde2c480728d9f112403946c3890e044c33b46b99b5a1d0470e45c98b923fda348c16926c1196668c92a28cab01cca64464ba6122f02324c6ef0dee1b3a31bce331bf9030e04c80c28c5b12d47fb44879712121a138c27121123ef41498f568c2f23d48d3461197ba349a018c5570061183e72c82a91bb917ee7298df1052a386a2fbc791113917a659191228baf01cc11545d595fe3af22d2c57b22d1168670e8df5052a3962292cc7717b631fa28dca5d0ba62982280c97b0ba625fa260c8550d2112a60858300891f105c2d9830487d30fa481a44879c7a38d41f38db281af4b5c06b44679b922e6470a444d9a0a2df2217c50117a10f5672e8e9b052e3a2a1d3cbbb189e0fa4622427596be1ff20c8c6fd1b3e0b4c0838ec68247161c32c40d980220d1400f403f9612132458a401f803e0e9c691401f8022089406c8191003e0eac01f8123074e162400382751d9a3474383925127bd048e80c81190772383a01fc0110322007c1d583a70a4a162406c8223000e09d401f8ecd1a3a192c1b7844d18c610bc3228e93024617a201fc0110322007c1d3852501b200fc19f844c807f3ab485183e517f6494479183b90226389a00fc01f01b20e9c3af83d4803f064406c83a70022088c00f803f06de11345b689e90bee16942178af30a1e23fa01fc71511b223c49838af30c8a17dc090951110a5007e1d38c8b0322036401f81db0022089419f844d19f6007c5b68acd13d110be2d2842f15e62732226c007095236a4a7f442fa8e62e143248e4884eb322c9b68ad883230e9c69183a700220cfc13a40d9874e348c00883a7085e03640c8833f076a001c300813b0262113421d92611916353437584f9241218dc75f84a907b91136008842f03220ce41128223007e0e9c06c862d026206cc159813500b6322c9cf844b27122bcc0ec915714f106462388011007e08941d3842f01b218b40d983b503b6088c2e88c8b273e11341b7843b067245cca0a8135026203d407b93890dde44645ea8edf22ae4ad46f38dc11cca350c0c8444d874e4e7c6458011007e089421780d90c5a06cc15983b5084a088c2e8844b15e60cfca7b8339027604d40988dc12712130443591570c1e3c3a06cc0d900e510be1d3803f03b6004411283270ba210bc1da8d23089a123c28d843b1916168438385d51e7e119c289848688cf54342339157109a2b2c6b645d593ba2d041778c611f2516861d38011044a014c2688cd915c20bd464c451b891e11341d38011044a10bc1da8d230446112c5798d910e0e223464c448f867e0042226c3a70022089421783b51a46088c2e884ad09fa0cfc28e844b15e653dc383848f193110be1d083a78b6600fa1a7d09b052a416a156c44514f10436293852b0a5a2e0a01fc011044600fc08685dd0682176436186b90afe001c7989493166215b448d8c64821b032c08641e797da057e0f38c7a821b057c086877d0c2e4a5a152ca550ba904360af857f007e00441118225000e1df42eb85a90c2e18442b882a5021a001c1a893f7089a056c57587bf05b2361c40842a58c22185c2bf886509c611346ae8c750ce626cc167415f8c321df20acc25115350436065800702b2361c08682e081b3492c06c415992fa134c4bc40af9ca63b6c058904c807f4924008c0070022161c057815906ae057c15282ad0cbe22541a7859110e60e2c120803f04090d3e003815f0022161c05781592b2a0a9425482ad0cbe1b1c1ab88950bfe17745b6927708950ab62ec887e854b02bc0ac835700221af435985dd1661057e05780110bba01cc0ac86bd0d8e161c003815f0ffe0bfc48c81c1260a0ed46cf854114f1057e2ec85dd00e61af42c3830119f219cc48c930510e60c14120842f06d905660ac815f015e17640088587000e0e9c1a782ad19f252cc152838b0cbe002c3188d8f140a058c8fd42ad8b0e0ab42d683b90caa0814a3c838a869f001c00880af02b20e9c35e85d90d8e161c1a782ad0caa18bc318914f140a056c2a28a78869f001c00880af02be05641d395950d7a17642ee86c715960ab432a862f0c560d3c1dd83b30a8239da1a7c0070d661af4156862b0c5e19542e8820510fa34446b2834f084a225425b843b2512178c2d043a7815e0564aca80110d7a1acc2ee856d148a2cc20acc0af00221774039815f0d7a17643638587000e0e9c3ff82ff19f252cc152838b0cbe4c14005862f1b1e47ec0ac854512a90a9605785d9000e00442c38cf92496177432b8499229e17ec1da851b11f623c47b79027054a3c2a3ffd24d015d0e9e05785dd00221af41808355074d057e00880af0bb2) (ReplayFast.packedGroup 6 0x177483e40358b263f440278e1f00960f447c381e1005a00d42d39079052201a439e873f0e5e1da4337908509364e44844955d1d490a460278e1f06120a4484145dd8756169c83c4291816e403a027c5a7052100d678d8035009e387c1dc848b20f1169e184908307da3a92027c1131e3500d680785931fa20f447c381dd006a4e9c83c403587560f447c38f1b006a0c2484185931fa241f42cb804f201e07749d390790b4e15dc84483b91c3e02dc8b380690dfe1cf43b88dcb04463fea2d3c3d11f0e0c24841907d201e164c7e881dd274e41e402785a70772387a2d3c0b722d10c2680785931fa20f447c385a70ece0c222d3c5a707a23e1c2c986111fa10c2618486488b4f169c1dd8e1e8b4f164c7e883b520f208d47fd86552112012c1ef85a70bb918463b881dd09be184232ac6491d4a164c1e88d7707ee421c2e08c9f0d9a391a324c3b520f1164e80783d11f0e3a942a58e1f03d6192483c85930eda557422f90888b27403c752854b1c3e02c41e88f8703d61d0c2c98649075641e2324d00f1d4a152c70f80b107a23e1c0f586fb0eda1d0c1f690830c0218461d7907c8c030134ac945a787a23e1c0f5802d0aee069c8b4876d016e1f0c84183b520f2169c1fa8f1b0276421a2d3c3d11f0e15f49f9454b83f6032a25dc4b1009a45a42a5806888bf0ed4227c0c901b10f46227822507a1113e752844f27a2387a227d06b097641843a090890442403c7fd80b103de0d6c03e86010b4e0d6c0f7804b17ca08d4227845f0f1118062c584bb20c206c48d790791e3635dc14d85c114221b444b445dd947a41fa2d3c1f51fa1164eac9804d20f915960fa8ea089770f440ff81b108ff21cc039442383fe46b21e8d0890e823a921a2c4eb18950c960fe80ca85230ee483c421b80ee03620ebc8fd08fe0d0c19241b9916e53347954137a89e50dc67a40dd91360b9c663406f80de0b9c629406f80a60bd4570406d97f212ea008c3450022086c36a822d279219240eb927700da369406e8cf100dd037603b92c280df00441a2821b0c9201b46d286d5045a4f243bc943d03ae49dc478918b0b22210c037406d868a0044116806d24ee086ca1e86d5279205ac36a81b901ba0ebc25e8a7881bb4ddc8c5406d80da0d14008821b0daa04dca1e94fb0b5a16c463486f301ba08c40d680f884370d142b291291ef2252400887bf10ae01b4116859303ea07fc12582d10fde4c2410d8b0f0c01086e1a280110aca215c036859303fe44a40fa82d11ef21efc12581ad04021604a7d85ad0d1247444a483d1045a075c93b865701ea2b2c10d8291004a22a42114593868a00441184565868a01b4008822d0a32312c8f380bf00da1604290865f0d7e0d1400881d724ee08c40fa81ff04022ef4116856503060baca0989371a61159611b853325323642299c44b1179139e8018fc32036212480a4423889623c494490188523255c481420782f20d8a008c5d90bbe075c1a294fb24ee004403b82eb1c2e4b0c49b941b1ef2027c36085990b4d00461a2801083731bb4103406d868a01b42bf8585046101b60eb834500da14846f18f79225203dc07a81b900ee164c00985650b6906e60368de3068a48ec0b9c0d9046101b61a281730462075c2da859b292605a425a81b902e601b41a294fb0caa00445de84e724120f4435b8edd0a661b043fe891b0522059c64b8611036d0f4603b80ec843b1a2c10e41b9868a05140dc817303ae16d4a49859b0a6608c20b9d3d12476075c8d6800b02e60d146d28cd700da075c93b84b529260f442118285118a112a036c1b10bba14841a28de3094a0ee436a806d01b11b4e35f86b5099a360a036c3b500da4ddc38a45dd876a0ee41a28c3101b24e4438a41d7868a53ec38f85dd125a1b4c29081d70b2208c20ebc1d70bba30c20ebc899068a53ec49692150b5e16a42d98417113a15c431891ad24e600245fc8305140a075c050489d868a53ec49692150e3e17743698521161d22662ee834529f624b490a85b3249e08c232cc1ff0cb11806300821c9127111c008487388920362356c55b0aae1ab43ac41238d8e048a210c873084122363e48b488fb73d943ed8fc0911352546cf44418882453231bc63723291d4e1e08ca4884310ec1cd841f15a610820a4c5e50852052205dd20d0f6a1d4c3f39423017512fea5684be90e710ec1cd86ef1c4921968d480cb01911cb619f86cf03120d4439680dd10ca03e2396d4fb10e614dc367809901360274488819f01c21cb418048739112212c44980cb11121b3c439938f126614e2396c72d2295222609d83010d9e21348a791c922952196a7d80cb0d9e062407a88648d9f2224367803b22de01040058449096a228a444c6cf06a200ec8b780410016030c568935111451b3e02186ce90ff0d4432e80c290fb01cc22e4021801e008407c487381ea03dc0c488659222031242ac3b700e5213624b93568fff3f7c7418fe08b97172c68b8c3e8ffb14cc1aa8aca8f7f1bbc5cb479186822262362d4c31c051a9607b813e81cb03946a4468f8a1e11644a785450dea518232cc1f50402028232ac5dd00e50e961d284bc8b8f26d44e588a713ed050e224914b29e2094ca2240ed83064ff40a140c3889203241da807301da055c061845d867e08c2061d2c30132506c9fe8183279a552407680c9076a))) (q (q (ReplayFast.packedGroup 6 0x11e1c3804686af14740a2435580362d521a9cee712810d4643991648683036496042d780f61152159c22d270a08da158c4890916113a135c1f10d5a1f7a11ac28d22c1029e2f99235014d032673180c91e6e08d41f98f32846b08d4064826b1e6d09e60fa921e84d70fe47314235876a3cb2064c0d9089201dc6e787ef01923c0c0f781e51e3a3bdc9d780728193036403b8dcf046a3cbc0268e630052032405680690e8a1f141da80d90fde162c73180771b9e11247968d6307ee4fe49b68789089d08d606c8077075e032210ec02d097508661088278841b172435541958432085c655416d96b6174c5ab41678386399a0a5c2110432166209cc18505f5021e2628bc880f701ec1da87050de61d0c03d83ab010e05b4380835706a20ee446a84bd2569021e9ad936519a501ee03d816706a60d5c0438c030b95021e0ca80d880f701ec0ca80d902ce0d4c1ab820c80f7052c03d8167032a04e40438225043a324c1fc93d1190e0444603421d984e1d0468141398272059c1128c2c810f0acc1aa835706a2078c15889b10cb2286c043896a829730840b383ed186a338c30c814a827307fc9a6407b80f6308409c8ceb10e6052e0b383f707c2339c66f86cd0ebd04e60b38c2f00f70654635816706e60acc1aa835706a201ec2c2822502ae46bc9e8821f0cb226c4a7f821d0272052c15882d719862fcc11a80b1130d052e1598cef198a052c5fb407b82ce01ec27e826b186e18641d3426b80f613f40ca8c6b02ce0d541ab835113620fdc61b8073043b0acc3b98c2680f7059c1a9835700f621cc106c22b270a172a03dc07b032a31ac0b382b306aa0d5c1a894ff136208341fc821d05621a2c14a813b19590876635813b1a0108366138c15052a316a0cac077126d01ee0b3813b00f6160461b8d710d920646439936c829709ac0ca413985664dbc68140f38b3e35d2051c0a3083902ae74c80b32095023e24c9482803b07fc0d8801d27a2083471e401da7a208346df814b011e00741fb8e56803b108c006801d0321023e9e881ff041a36fc0a58c07011e108c006800b0012396424891d30cc20fb472b8e5101e60a5c70e8c0f269204e420980ab079e112425a413982720ce409982c101cd03ce10f93d11c26108c00581ff01e62c0c9a48a6f0a2e0cfc09c8d85018a13020a5d3d1041a384c0ff808f02ae38c40a58e590c1e124407988c51b4a087492989f925ba4cba10ec41722921302079c08f0846009c00493d107fe115c15780f31c39052e0ff820d27a2301c211800d02ae161410e814b082e0c120a5c1ff045a108c00581b102ae161490f8601029508763128144829733243df830523a21e440a5821c83231b2c0c8420d8226023e0ff8423001206c40ab858527a237747358395084600240ff815706823bec92182331cd606c49e88ddd004e002c77e807d1e1a2bcc058808f0e8e23cc3bd83cf0b6e08321a0c61502ae15e42278423001a08b400e83408c2b4f440ab8ddd03fe39ac0d88423001216141cacf0d01620e522bcc15703fe06c47a185790c7e4f446ee804b1cd63c348a080b103ca1ef2300c58503fe066430a43959e8623cc1f6913f1e9e10049ba8f47072a3bec9218635243d0e560f2839527561802318c0b1016e3b6230ad23f11d212d4369434183fe06441a083048323087c2c281ff27a24d340d8865b247e18bc30a83bd0c62501c4ac8191060118c60e888168c2b187430a8958803b468c19d801c8c4b1774318801d29b2468c35f86b506f2248c4ae459384be164a057c0af016602dc74d40f38c4a03ca33aca9d147209444e54653a1fe442c1f38eda80f301dc03c43178e4e1d0a107c625041d0a162c2828481c7112413d83171ab6038c9e6460d8e2618322e4c6d92895117e1dc845e892718c43b044038806124c1c5800b001a287a2b3c76f035515562bb882287a311dc329428f8ed6206c3b682ab0c4615541e841cd8ace0a3a0b8c1710b91005e00b81cc88831c9422045dd8dfa17721d2c6750749145622485148e070e0c38145c5a77a376a2b7c1db1e4914be2e291b28043008458543a3927e14ba147c56f07450736004828e833b06740e647fd888e007a3f7c4490462145411347898d921b1c79a475583ee4ff23a1c8730c3d1bde2d88f168a2b170c0088514849b1bdc2f040bd817a1d54126455b84623074115444f889e3d142ad8f5707f239b22adc743089e01cc79580d900ee04646ef444f9cda0ed42ad8789089e3d5a3c4c3b507e63d423bcc02d034e45643b384311a351d0e4398f571cda1d0c1fc8f448ed301340d447438e8639b443983f31ead1d0e1da8f508e7f076c065455b9cda0ee47a283bb07da3d4229ac287006911b62e084eb27de533c00d846d0a6a156c360861b26d91cf68ab8343289d1c5692180a08df7487c25a82cc8da316cc0d8468b9a4e01cc6d042418426090437e88f7035a24ba344c4c1089251b22b0cb110892269a2abc5610aae036422485e08ccb401c7828297206d18e627f850514c10c7609286390639197e7398daf03d63a3232bc0c306091956455816d0571192619c92da8c232c048578d8d1d59177637682c304e9169e7f681e11f79164e1e08ca5233232721e8c62327610f2656b84b68613124433242918b060f220d4c1eb22d1013e2bd802d054207b40d44035806a) (ReplayFast.packedGroup 6 0xe645ef4129835604a460b81ab007203ec62b832107322f7c9fc87c50ede457409d8c3287330eec187412983560c840948c4d08fa565c39a87c127a24fe45ef4129835604ec0948399188104a60d58c33092e0c3c294852709d60d146aa8acd299e307c0948c2909ea0c1c29e8b3c873306ac07d83df18ad0c3e46381ab835603ec461830f07f6233a187c1ab064203ec461830f07f2236a187c30f117e100c1f388c0861f14ac29383f911b60fec46784772b2e1fb43fa830f0942237c2aa88c90226135446b867b2ae6232a187c3f911b60fec46784772b2e1fcc3b78591119231c440788df02760c3a198c52d0a560e62147c3e707f235120d5c0fb03560ed46ac8033075e359c07d832109124fc43dd83bb0e5e0a3a0d5c3b5064215cc296852b07760ebc1fc8bff1a8201341c987d10f9a1e0c3b787350fee0f9c6a281ab08e2123423b84852b9e31cc6a78d532a1a0d1467b8ccb23d604ec69741ab805214ac29384d52b2e19ec6a781131a1a31cc0ab8ca103564cb40f0829519761bc467b428f8a62302211ec3bb180903ee07d8227047a17041d48589076e14b429380d9087e111ca0d8921021a24e425e423d81f60c841138589076e14b4294852701b210fc223941b27fa24845c5810d242613ec1cf8463128a57045bc40fb81f6089e43280d881f703ec29685290a4e036403b843f075e111ca0d810d16f212cc5c5420f918e233c1fb88da81f711fc19080fb0912343461c8331044e328410784771a9d083e1108ccb08e2117c697829d11b611b46a280810b761f643c18795041e315467b4227864203ec2448d0d18720cc422f8d2f053a236c0d0823d044e1dac2e187a9051e1a6c64f445f91b6089411186cd1942332c11e87670f8e02046a285c1193d0cc619084892b590a3e1ad8330847b15ec0f4932c81f703ec06c41558af60a3a07dc4491846055411e8ce10b82117c66d83f701f633a222fc3b511b908f61f0845f19b50556611851519821744113855719c202042dd87d90faa1e0c398884111ba1124024852d02aa1b742958527088e10fc5c983e1047a336c8b683a919b9155e2c5844900224db20c7c18f1466094454b43218642368c45a83bb076a18646058073023234a2190c3211abe0fe462e45318a5a14acacc436d83d6069a190c3b51169086621f80d8836b038c3ff41a9831a361c0d4901f1c123d9c9138577075645a40269014835355641d581b5035208367148e2707e636ba0dacf8d1ce60fcc7c841a98352427c026821d0b4a42cc04790ba835315dc0d4804d213a0fcc754418d876a0ebc0a7d2272246217c0a78ea71ce64e9c2dc848909163abc75a83111cc1053e609818b0162053c2be83f929a2427a0c5cf8b07f23e420a7d099211e15dc3b440cd8d6a197205dc37b29563e3a038c51d24ee1972037c0bb00de2a4455692a7296901be556806f131606d4554807109962a9c210842b153d01c6037898b155a1c5c0388359019a320c0da8aa91406019c44f814e819b16cc05d407180e22ab205dc0cd15222aac556806f13160bd40da8aa9086e02ec0a7c4cb153e108455340cd9556033449d410185aa4b7a066c06f13162ab40c6872906de514454f87c914060db417c8a6f14fa47041998aaf02a62a1a038c2ef14dd01be066809d00de01c204fc09d00e3032c961406f819a04040378327013a060c17587550a6101be066809d013e0d64224810100de060c03882eb0eaa47c43628373124a14c421284fd2736053c122821f0419053e0d99029029d01ae035818a841b027471c82190489053e59288a7175d0336066927712750336537809f155e4c643d7882b0f6220dc19782e708922aac38d8aad28e2174c106409f829e1afc556809f00ee033443f86d8819b01dc22483210e46030c31a95910cb1027e06586bf1406155c2248aab029e062436180cd0e9a027c3128a9f085218da361c6bf0da62ab22abc14f0312112403b85850de606c491d84b50b6a03148df85571fee1b0a379c6bf155a053c0ff86d986de52d2369c4d3088e2aa2362c6610076031235fcb9f029d1aee57e920b1765053e0a78a908d6b1a4438f863484eb246c13a43ed852600d2071c0e307da0fe47f540e39d0e0fac742407b80f6038a236c07b08d91a2e03d945e8cc301ec62f465780f6195a028c07b00a1184e03d8612824701ec09143c980f60f22061c07b0185039603d80e48cb301ec362464380f62582073c07b01cd020e03d80828a6301ec29841cf80f6073a31ac07b17d1189603d8b768c2b01ec600413380f604ca307c07b194d180603d8d30805701ec01542b980f60ae22fcc07b0d75172e03d89428b9301ec4ac45b780f624a22ccc07b129515e603d889480b701ec02d455f80f6157a284c07b0a1113d603d84f4899b01ec266446980f611a21bcc07b06f105d603d8174897701dc90e4499a6061164aa84491a35a06c4004871488ab0cfc32180cb0e5a231220ec2a1089d02ee0be82610bca025405d837a882740ac74783f920450d562fc927883fb38a40f28fda803f145400f41f78016006c1a941f180160d52060c339042207c4114407180f6328c04e92c3250a01c40fb81fd10aa0bfc060953912090e9e17a94be843301dc47b41f183e206bc0d68218872b17d418b4373813a328c58b81c119da084c71c806b0481)) (q (ReplayFast.packedGroup 6 0x25141d780d911261884a0d85210c9e0e8c990439f87223c8c1cb83991e520e0c238846d090107be0f783911e460e647948619072e4e9c23887a11ad90e661fc8e60872f398479383911e460fdc1da8f1e83fb07f41c8ce61084a089c1f98f28871307c49a441fd876a3c8a04bc2a7012d07be0f581ef1dd1078e0fe81e303de37fa1c2c38502b21e9a1c2cde927ba370a094c1291b8607746e2434385aa16cc4b28a16866f441c35191088663167c2bf834286430bdc17a8a38862f10f42f98316831f063c4378978860f11aca2791708593037c1c442c3846e14bc63e42b98a16295a14fc51f19550a3e118822b067204ec13fd38501d106ae0d5822a847b36dc72280b51c1902ae31880aa845f2b7405b85da844337ec7bb420f9cf602c47b941aba41e173463f863c82b30a7c20e414d84fe096c0ac412983d607947714123842253fa086c1ff0609041616182c9040903ee22480070bdd0396a9f84c909a62d82000c0011159020600086e880d3000442740498002204a019c03320960fa48294033806640c41f7903280670fac5d3402b95e623fa00fc581099a15c2001c02d072d000600f8221020a000403480330a5a14a429584750056114c22880030a9e0cdc1c9402b80d20884082801f08ea0004019852d0a561fb439a87310f8227bc1c8401f81f604a40408049005614fc072801f1902044c11e40e589d63614072410580d204a40158001088e03641fc8d66809300ac094844700910206086800100d20f841fc8d79025200ac07d86c70ff9012606c81aa805701240d58129043200aa024c02b0252086400f8069000214a4293804907f23224040852109162ea2040c5270a5214ac5dc84fd01f618fc37186dd0a462f3c24a914f0d522c9c9918bcc809300ac094843f0102146428b802b025210f427e800100d213ac1fc801f00d20e0c07d863f00921b9c37186dd0a4e32245c78bad1762181c40f86a88057007c0348383000214b42948527171600ac1fc810509d6145c28c8b7902462e3c6444123851e03ea082c1290a5a149c2948b8b024e007c0d5892510e6112a015c5290a4e14b45c5801f00d200041f0810d18f2145c2458b78803f01a400080fb0a5a149c015810502460f841fc810d1af22fac3638cfd0276192c69a814d1672007c1838ccc824700ac09180fa829b00ac094843f0101048e251810d80d200041f083f71ae504160158129088e0206034800107c20fe406c8d788057020401581aa80ff1a3c376807e8057020407d802b093a21cc07d81290b82538410c8af8805703ec09485c1020a161c015862f23fa4d3c0c884ef29f60ae42f780112a3500ae07d81290102086401541058b0e1af430d85e0805717042c38af900561782040c129010210ec04080fb0622128c0948069000214a42958527020a2ee45d083f9078a10f476e820e820b04a4040840f082203ec18884a300d2000408286ed0dea16fc09194fb07f204a4208806901f614a42938d930b0211d432a83c51751020607d84a3029a03ec2518311044204a4086913f020a12e4315935f0b7e05ac040822e851f170443994e084430ebc094410d8a5a14a42958b810a260432107c4751b2506ae034800107f20fdc6cc4191893a18bc58e4129800201a407d83f91186161c09486c707c20644460412980d20e0c107407f8dd61262034c07f02520a3c21f80d91ab201fc190828f087a06ac294852700d2145c2908bcf0ba62f2a034c07f06420a3c21e81ab0a52149c0348ba9175a14645354069800204a40348c73064206ac2948527044213445e641ab825206ac147807f087e001c000806901f6354c9ec91bd074a18ac1f28d4516ea0fec6ac428f86420004034807f025231cc19885270a5a14a45c5844b10e635641fd828f1aa613ac28b8d4f08f22de2198c069025231cc03b811317fd0c86034807f025206ac29685290842111493b87fd1ab20c3c5c685d3172106ae094807f0a5a14a429581ab064210ec2898b80864314a429585271772043428c843f087a2f0c06c95b5177d06ae094807f00d2354c0d58145088e10ec0c380d9121e04fa187c513024e061c09f422181f611e46a7862f09d60a3c9af8d58835713f40a283270002012437385290a56149c5dc810d024e0fec21e843f027e2efc4f0818519362d72094c3b500ff01a446d807f0772235a03fc11311bd01a607d806900fd020602084a30a7e1982034c001075e03ec034924b1a8101a607d806900ff492c46d406981f604a42c080810fa21dbc0348d5900fe18646a285c126da3b7435986c90d7a53ec16b8fab16ea2be4208857881030cc42988cbb0a962ffa034c129064204a407d8029009a14c43e8874519b602c4ab380691942076c927407f81f61f2c3eb87d10ede14b4294807f01020f0c1f28ccb0a9a354c110822317d63284697823519ed04a692580fa800303ec0d58c110002492c61c4001800230f41d788c6800306ac60880fb000211c4241847518a231343178acd18820f7c0944001861e1cbc3dd87cd0e6a06ac60880fb0a5214ac2a98c1700824d64626845108a6153c0008384861f06ac60883310a62306c5ef81fb097506ae463811307762f7a094d35f18ad03ee07d83b5061d03ee0948399035603ec62b83f518a10e660d58c3886430eec5ff4129835630e40948c110226) (q (ReplayFast.packedGroup 6 0x16c4a59807307be08c411581d30b9a03a42df85e883a708c4115831b1146246c2ad872a838b17348c5407380d600ec02082050382010c00882d7051d01ae020803b001e0034005800905c201cc0e2820506de167c56581d900d60e7a0e2c07325f60bfa039c043038a010417085b30bae01cc0e981f9041e4a64299420f838a010402182e10b6601cc14741d38d9e0bfa0e2c2e1008200ec0218009040a167c0ec81c522de2b2c1ef83a4838b00ec02082e1073e5104170803b008203641cf81c515a22b2a0e2c2e1007601042d88009040a167c0ec80d9045608fc0e293530b66074c27a92df0e55074e01d804105c203640b9839f001208142cf81d9045608442d881d3042a010c007813b10660ebc1e480f705b9074e006827b05c2076c020803b0086088432e8471079a16fc23880410076010c0e9820f1be50f369d382871c3202c474f41d3879a02c40e983f51bd90f36a1a8e7c844303b41e680b104420bee1458e7085c30b8496f804308fe0b84020845c85c30bec170804100860f7c115803b07450e2e43e92de85fb45047a1848d21e10b264248f5c853303b46a540a3a9ae001c051424d865e014a0e9cdf5274e38f20d1c4472635027698d838a80f701ec04e80e68323174c3868645034620ec30386df0321068e32286e50dc220d45fa4191903e1aaa0b0c41b0146037c65f40cd9b2e42ba019c033044e31f2019c3b9006500e60e988e305f900ce707803302263c2a019c0391c1e00cc0ab8119203100e69e880338066411c01c847508e60b2481840398066411c7b780392092033480c819103464134311857b0cf605843288e0f105a0ee43e185532061068e7b780392092033480c81910066411c0d1900b081240c41f090390efe0ecc70741a3807241249258beb18f9064615082870532413480590270b02128c24940cd881209347678039209200cc1de819103f203348d084a309e506468188f6f0aa61f143b7857d0322383a066c1f903a2068c8d08c2b082a0334279440980720b269bb9048849b00e4824841d1ede00e4824824d209a00cc82386231d9e383c16491352096494423f42c99ede15ec0168567105d093625180110cb900e66f08033208e3dbc01c8875209a0ee43118e0f02c2093480c41618af60a8433d9355009d00e602180390f1e413201ccf6f209615dc01990470c7e1a841dc8e0f0d2a406401c876d105a46dc1e8902709e605840c8c0031f89058606f80430b3e07e415f82c91b02243492d81d2807300cc8238f6f20961a841dc8e0f0d2a406431187cf0fe20eac81c804d278612c4337900b08a20e4c7e280df08ae135c26c84010eb2004c0b0903e8067064401c8947006506460c8824d802209320c8c947203200e48248f6f2062120c20793a31e2a413414c8191204d00e6113840926ee3dbc81880391caa412c82685530f8a1dbc8ae841d8276409a207c1db0196079a204c40f24961024818440f8c5e125c9af440986221c0a1f4c6ad243d045608a8d8a87c34f0c92a8552849b0364224807700e6492c12680c31a410a7628e92e085370a7414d844e87bf21cc042c085044d0f762c083d780224ef21e2c113006d0f0e429836f25690ede00f9242874b08ac1d1d227224655649ba814f0cbe304c0f5818a87431614115439f83b616c406c81a8873304c409a81748477037c68441f7888a2d5c0fb82f5176507de21d844503ee0c9c93b870f167507de21d844516f6111c4ed8095227e0efc21283990f6a1f9c20486db0bc608ec03780d9233e1a3452588ff03ee08ac18785130b2206b49ab85bc8733111422389db02fa52fc5d94397872e0ebc2a18495229e46ac17f8543092a453c8d583970732086c56595588733127c1d48542872f51f493b875687230ebc96b407f8a1e01fa1b9c83106e50de61558e0086ab1c5c3888bd881ab123406a434787de0f5c821431995fa130c58242b98c720ae452d421986f20c6428441d7a8ea29842868a4881db0a8429a408581b2021403b833101d9021606c807727fa089410d808500221cac1d0939f068e322c28a83310afe0ed43be891d26da0d541ee82050ea22b2c0eb9231288502161d080d90022322c03b82190662086c0c4918f1a464ff437686eb028e506c04284f9076a0ebc25e846f19c90cc60088d2301b200449cf8347030610fc03b821b018a4ff404d8099010a0cc4136813b0a461fbc2c58041109a13ea198c0d9087e060c03b93fd04360e8400892df0e560baca98939f118a08943be857f040a190c198873d1cb5086e10d872105af03643fe88648437499406c41fd81ca5114130866683df48d4687419d8d4243320ccc2af0605007e2d9801f0e4e1c9430e86ed10e617d42248199075648d40ce8045045644fc1a18610833b06740098af6833b032c00393250cce285c6c34199803e1c9c30e88730b66285caac401f90e616cc2fa844922ca007c2c283bb075e0ed422280a103320024020917f25ae452c53c86670b96067492d815d27ee0234072825b244d06662d991ad003f21cc2fa8449000e16a41158215003e21cc8b2822b087a44fc43983b50bd102f60bf80bc806f00dc0fe8f1e806f3c0401b8ee907323ca410d81ef1b9900de1c88f2307323ca430c857f1cc2086c01b839703320f8479085c10ebe3b74112869b0d821adc227839f05ae) (ReplayFast.packedGroup 6 0x39ca083d3bd26a207da081ccd506a9020e26284d113c901c62a085430dda539a036cc95145501662d980310142007c079404793e2134c4fb403187be16040188071020616cc10181ff03f216b400887990cb64ef432e862b0946127c02c864d008e172419f822b05fe344c10994b30585016601881030022197425185810f3207e402c8bf90b89016601881030022197424f84a30b02196c3158ec526a24ef42d681f903fe080c2d9807107be061417c887924661bbc1fe822900da020c02c929929d5040e018830502061a44a4092e68207148420b923e806300c419f858100224d443cc83d705fe0c141b593d90062004432e83050f324d442c083d705fe0dac0ad81630d4a040c083802503fe0f7c252822b0672084c13f40318b0253ec018830503f2004489485c48063004432e81450b0200c497385b503fe12941c54031830a16b4018830110724a1c8d181ce83ef0b3456541df8ada00ca088ce3702223cf20e2c5e70c1906d61ef820d076a25c20d1c3ab0e71015e02b8398817b0cec2d54093812609642f3843900ce02f2090c121175a49dc35d81a316ae2ed457e93190f5e20ac19782891756144ca9295a30dd607dc94a41a382424bec5d641218a6e50c2059c913060502be0198467045e02cc05782ab1cdd036619d91fa80eb0b54962401b8196006c1dd83b300ea01dc1dc820125da46ac63e822b19e6071421092b480eb086c00dc07701b20eec00d80cb0066080c0fd820100ee0ee48c592ed26925564429944f0241006e1dd8077077223c41d9923500aa3b3c0d180d9036a006c64281df27a21e0200dc077077623c41d980d9246a001c1dc80750b6208042d68c7d003652cc74e401b803623c491a8ed10b4631f42768853296608ac20f883e83470364aac416582ca0e9c525416582ca04ac0d1897b0a3a212c51a927722e64c6c532874b061a1bac212843b07c228fc26b83c1097e2824a9b88ff144e42941959249219105961b68a5c8137060c0b28099013609b409f41a380c60e9c52584d3034629721d3c4d100c50d2688f8a8b04aa26e2190c8bd045507160e28b1a85fb003c46942b9a2f634f458b424184822c5a053c5b3286e029a03cc5b325ce0c12028d407229900ee01d805100f10a7e58b8213053d0a9615293d11f790a961528ecf21750a96152803b20ae07a41dc90f1274e11c49ab90e8854b05641dc90f105fa3e7482b429989a62b9a135c26b00123b22144c5050f0d075e6a58299284d06e60dc82888257004409582b903ae0d241e483cd0a1a25fcaa98a651472018c152832108420e9a1e6c3c906920ae40eb812b09fa28b44b98c3b2aa6292c7218a3b08764f7a1e4c2b92892075a1a4c2b90692293c2818a5a869314342828a46857313f41a4884b069213f41e482b88693102415c83490cfe4f8c8a54349879a1024095850b0572103c4388a330e220d244bc817d00c631b442287ad009219ac3348a1d16262942207c6e508120f342858871142a04ac519897902fa018c63688450f6220dc5fa4409879a141409585f107c228c403f8063099628ba1f0ca1700c60f84204897700fe5192204c1790ba6018c21b8e4304c2483437082e305c2284a1f0ca5900fe294a1e6c12b12fe515c03192fd14720c841e6842d14c90f3672182e114850f2619f8140874f390c521412b8792515c1e482b903ae13f428581270a72112452e870d0a36049c519812b00c60b743d7882b074e4ce44ad86ab0b2a28521e4c4fd083104ae193812a874f1164a58437785ea390a1b6c4d300c50dae0fc85b113310d564348c4a869f31241a7417580a654a4029953316e5008617f8905004224d40ba434f9b7a2c1c72b434380363b4a1a0c42701cd0cc60c0817f13910c6e2d9875f188d025e04b9004838b170c0e2429b8d2e173a053c5b3014d059e004816683730a6c0dc41cd8ce20732186c71b06a90a760c3829c8617186419842fb805a0db213cc58504f10b760bc83a6811f16340474017802a005a147c3770df50936076834e84431e6c428421582b605ac30a409f8bda03b417d8e7e80c7027c03192fb14bd027e10a809f044209344be8a3700c6297c10a82dd02f2298c53385d3051e0dac16b8a41149a0b8621d931a84430b74110424d946e018c52f821505ba05e4533828f14c6111c98d8a4d049a0b5a16ec06324ee297a16bc5d30a1a0b1667f926a851f018c52f821514c610dc214897d0886290210ac06314be11140318bfd14bd082e39284490681018e10a801114ce0b140318a37142e0c2a031c2c50416298c0088a6708aa25f40bf828f00c6282a162c20b013e1154659828f80a60044533823914520cb4341820b14c608540bd82578a16491204fca63146e476c12b809f1415082e10a801114ce105c51b82210686082a110ca37049a299a10ac215086a25f210ac4490866298a107c57b0aee442a0ecd1cf237501061ef804100d604ec021800f0ad1074e3ed82951d5505ce37c84a681d30c340768d1f1eed01ae3f78172801f010c007847f001e01ac0208043046208ac1478339026204ec09a80e91d220b1411f8174810b05ac483400f87be003a039c4490109003e0208043001e08c409d8832801f4b7c01d8041001e01cc50b818c80e70234020822b0076010c1d1400f80d6010401d8043001e002c10281c10b66))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c4688cb11a75026e039807b00ee031432b8011076a112421f817a813300440628073076a01dc2248a17015901ee03a863300221d5a03ac07300ee0bac961809900ea06449fe941b0d1600440628447089204fc32d40758022031422384490e5601dc961817100f6066403b941b018a01cc03a813880f701dca0d819900f60b3c175818327fa166203dc077258605c40cc809927fa506c234868b05d6060c04d8073299200441da8447089201f409e8d1900f6460430782d1001a066c06185b1025a22020cdc07705d6060c312419980ee03140188656832315642c794ca8313158c2cf8e4a827f1cac30040c38186072204dc073299201dc9fe941b076a060c961868b027e026404d81910b79058e03b941a82870b8c197835c818b062403b844902c612d41d7941b018a45bc7fb81990602506437684bd028506660c4807702c645bc22484b5018a3fdc1d792d7028701cc1da8447028608da0b1c07704124b7a0aac32f081504e61da91228223174c5b940d39f7239ec1fc8fa081a34c9c62c40c79f7239f41fb8fa28077031c004802d07be0344925803b033a4342068d0cf249600ea063c009005a12842c89251046100ee3538336805b002401c803b005901762cf83b70b6900ee925803b00ba0f7c09d83b90b06033433d91091db60fec885405d83f2492201dc03b03f2018a01dc29107561284252803b0336010c430813527be4b8406380630b6600cc02e80d725be07f202ec1d700a500ee0fd803a805b00e40048021804200b491d813b128e2194003803f044601744a380d110ee0eaca3d84b722950346114803280bb010c46681f10756219c8a5403f87be08aa016c0210b6604ec0218583006621941dc8205043e00b40d183ab1cea4b7ca7b402d90ca00cc2d983c302c623340fe4021a49200cc4a383ab004200c41dc80c3000e16cc02184230b0604c42d6813b09ee00b401f91ab1c224ad201fd4f706ca4cba016c00700660f7c6bd9235119a472c0f888670ca6511447d803f0059008602183b90b6600c406180df0bba251c25b82fd0942037c2ee80070262004409a93df0c9a214c99781f1004100b67d78e4d1fd243cc107802d1fca165c1ce8768807f17ec23b803f1f020b247d3403f841e0a5417d8fcf064641ea01cc00903b601740d883b9007e18dc06989470062160c1ef81db0336167c6c08039057e247ca028742807f017400481110086566c0ed80d3036200c4021859f228604e468a894703a20f7c0aa83b90942066401f87b901a2067e0f580328273037c15f890d02720d020ccc9ab1b010446088800882ab4ddc36a411183b60ee40d8863681a700cc0ed83b90362057a068ce5117e238ba02ec009274201740ed800900661cfc0f3863707be00c406980d103d6375c7298c710ece05543c68e4d0de2386c0cc84dc81a7076c4718d8081a300a4777405d83b600249d0805d019600cc0f581db03ce18dc6eb80310fa6394c15782bf18e206f470d405d9dde0ee4014c1131be100260698009091e007a004c00907be00cc01483b31c6e034c119859d050a46347cf90e5234a00b40f581a700c61d9c33d8771212601747ef804b1ba606ea02ec009005216748c690e500660ecc71b82851f3e07ac031867b21260f7c8d2802d034e1d9c3c680d300ba44c48d082af043641c479e826f008203449a9891480fb01040cf4029805201f484940d38052424c088807d840638dc03e8f9f00660f7c01891a503f2034a088d09307be00c48d2807d1f3e002401983b3286e38dc069cfdf22b202c4761407d80120ecc71b80292126055c0898f3c805300241d981191c6d009e699918a801309742d980270052424c1de800910ca00cca7f82011f3e0a8414390e507ba41c2014c2030779009e1de81010406424a004c20d022207fc00480cb1c6d002686b804d041a04441ef837510ca00cc8d68157006200240138ec31e7a4394058802912d2218c0f28fdf04d60ffc838821b01a61e4c39b807d19e64002014c03121ca055c79e8ec307be438c14b82a920e242fc135821f00524002088c20d035e098c849923b0221098e0d791b1041906be849820d0466435c432800703b606b40d781f504023f7c14f8e3709be1dd43c5886500663b0c058826306b20b9c16f425d81960ef210dc2af057e1374838420da46a0f7c19042098062030a014cfdf009600a401980b10e91033610680cd0412086c1f983f1216d086e75983ef1d61033606690ad041348bc1e241a98ade06a20fbc2b11dda12347d241e38d3a0a8c1458efe832301049ab418d86922a141c08349166505ee8919559015a076c0c682790b5a14bca549227075e073c0d6831b064e4b7c89f842502f6112c8ff94ff0a0e14f432281910b6e42847ee8fff2a020824715417b888e254ca21846515f502b60a383a50b0a02b471191af2369051e8918389028e2bcc13c83a2828f448c1c4913f04f208aa056c58503ee086c9139559075e448c1df8425039e13f443d924304ba44fc1168327028e15b40568447112e22bc0bd853b273620143f095471d6e078c1fc85d31b5e3aa474082091d11051e1b7844b0c5a051a12ec43f04534b7c2b6421ba2465564050801f087a44fc2b2822a83ef073c0fb830b13d107de00888730ebd073e1ef885e8317097422484c082c70ad412341458316) (ReplayFast.packedGroup 6 0x9c02384d12356212c0c8843b09fa143c0ce80e5257e0ccc0e44027808e009c50c8132804f04fc0a0823d059a03bc193830705ba1ec43f4883d099603cc268819100fe0394210819d0f3e51643ae87ad0f6a03f40bc8717104e19ac1a685e500d2009c343867d037e20a4025811b03ca10a464e41bf8c8e080a025c0f300fe03943438421033a17941e0820b041220a408d804b037e165c2148404837f1a143b187650f9e1cec8b681bf1b3a138420642cd827e0c9c3db82cd05ba03ba166c7a3028204fca2c8333040609a40e4423d827e0b6c10141df89a60b32053c0a7010506360c682cf045e088c0a9823c80a30f7c028407380e6077a083c073285d011e0398046800f001c083418d80e606321aac073078507f603981fc866301cc1984343800e0d0a15cc007057105860038160869301cc946434180e6273a19bc073073d048e0398122864b01cc683418f80e6063a13ac00704e906560038194864701cc48b432180e619d218ec0070ded0c6e0038998862701cc667430b800e344a183c0730b8d0bf6039850085f701cca7b426d800e09b2110c0730441045e039811685d701cc95a42e980e653f2171c07307b50b7e039889085a301cc6d442cf80e6141a166c073111d0b2e03988d88593001c49c42c380e6336215dc0731c910ad60038692810701cc04142b180e615d2157c07311e10ab60398d1c854301cc4fc429f80e632e214dc07319650a5e0038672852301cc189428b80e627b2142c07323b509fe039884684df01cc929426b80e63212131c00712690976039856c847b01cc4d8422f80e653fa114c0732a15089e03994f2844701cc8ff421b800e249a10bc0732829083e0399114841b01cc4c2420b80e6221a104c0731105080e03989ac840301cc4ce41fb80e6268a0fac073134d0096003802483e701cc4ba41e780e6259a0ebc07312dd074603989b6839301cc4dd41bd80e625b20ddc073131d06be0398982835701cc4c041a580e6265a0d1c073130d067e0398990833b01cc4eb419b80e626220ccc07313a5065e03989bc832301cc4ef418380e626fa0bdc073138d05c6039899e82c701cc4d4415f80e625e20aac0731319053e0398994828f01cc4bf414180e626d209fc07313ed04f603989ae827301cc4f9413380e627d2096c0731325049603989c4822b01cc4e440fb80e6112a079c07313cd03be03989ca81cb01cc4f540e380e6269206ec0731385001e0398006818b145c0a0407380e62192056c5850b6902a664a8b3e810f13c40438bb6814f2d4c0908e4325c502265a9807301060ab41308bc50241020e04189d880eb0f8c1fd8c0c8093169c72c403d807a36c41da83df1c5a0fe4718403d807a089c718403d9c5e0fcc6d84039a1760a5482f402985ca0ba4031402781fa19b402486270575008608980c880130f7c01e823107be00f400480750b66029c01c812b014e00e4010802d001200f47a6845b001216cc22480ac8013009c22d8029007a0f7c01d80a90042029c0048039005a160c7a78dd707ce3d24201822b07be16cc2248089227e312c7848877045e06ac22083ad1021009e014803d07be16cc2248eef005a0e0c0548021007e00cc8c58027270a0c54260848f03ad00a622d802881570ac49d34029807a00a40778115014e00242d983ab0b0600e418283df0e4e46ac30f8197229651f407d40a78afa0e0c22d83df007646141fc80a701c602ac8ac40a787be00f405480a7064102a601e85f507be16cc0548383075600e4062820b003e21dc4e084bd2849031605483ab246a0e0c01c85b307720f7c224800700760e1c105822b006621dc109913f264a2044058823d07ce3942054c5f507be20cc118801f13820c840548132807b00ec01e83df003a1b441fc8008807b00f402cd3d10b66124201ec3df007600f40228009003e0fe400e403d8846007a010c0210062007c2d9803d092100862c083df046203141eb80330062057c2d9801f07be21dc02c80f300420452062c3df0b6600cc118822b0062007c2c083b900aa20cc01383d710b616fc2fb8688807700ec76d80c500623ab201dc03b1d5a031608c80771b7100ee01d81db019636e40898e69033e055c73c403b807639e406283251b71031601d8e790226055c734403b807612249d3403b9d8600ec7348113018900ee761924b1d863b6c01d8ead077204646dc403b80763b0c01c802d07be3b642b98ebb02ae39e415381a50ed6206c1e889471da903161dc8db88187222c1e940ad83e625a204dc5250456085c65a409984220ce409292ad063a366a03dc211212a54da03bc45b003501d673c8fb307f63ec2039c09903b601cc03b80c500ea1bf400886ed0b92195c1da83af0136053c04d80750dda01dc06286fd0022172432b809900f6111c2128449159621aca0583730186037204dc075087e1bf404c81f51c7201cc03b80c500221bb42e48657076a11240bd80750dfa02640fa8e3900f603140088447084a1124435940b01ba23ec068815501c901ee03d8163075e12e204cc07300ee031403a86fd00221bb42e48657142e112421f83b5028e05ea03dc07705d601cc03d8077018a195c04c807529924ff4a0d86330dfa0ed422384250892026c565886b01ba502c33c80ad01871fbc193840b01c902b60fa8585059635fc1838be72302)) (q (ReplayFast.packedGroup 6 0xc62156c009064906a600481a8829700240a54279801209e2154c00906450a960048312851f002414742a38012146a150c00905f90a7e00482fa853700242b7429980123cc208bc009022d0a4600482ea851b0024171428b80120b7a142c0091af909fe00482d084fb0024167414d8012053213dc009059509be00482c284d7002415d425d80120aba12bc00905590956004874a82d300240b44253801209aa128c0090509093e004826e8487002425a423d801249fa11bc009116108be004822e846b0024a2242278012089a111c0090445085e0048216844b002490f4221801216d210cc00915b508360048a988417002453a420980122bc2100c00916990666004819883e70024559417b801205ea0b1c00902c5079e0048b0483cb00245b741e380122c420f0c00916d1077e0048ac48273002409c4133801204ca096c009025907460048b18839b002455f41c980122dc20dfc009165506f60048ac6835f00245ec419380122c320b6c0091575006e0b0800902da006c9bb83b500660fcc6d581131cb905b61da803307e60fbc74b40a9801204845bf816d1c86064200ec2ab003d002e0058d6b044a02a400f9227054606ba005c193003a06f4211800d03fe0f7c116800b27a20ef411b80090bba0f7c25a8569079e10ec20882190bf219320dec00903fe1674056401d803e007415483df043e104a00ec01d035f3c140d6c3f91cb9064e00f866503c600741fc83d482c30f7c001401f803e40dc1ef800307f23a6a073c00907d102a6001801d044a35aa00fc3df003e0ed401983f31d35028663b82bf0141025e130820280eb002459b81c904c22d0a02dc009162a174c58840598012039a027c0092815013605180e102c100fe0d080970f2e00be146803480070024001801b1c25000e01f8003003e010c2c183b52b3648bc1d580330936414c1a381030455007e78680770226384a001d035007e3dd42be80031e1a4fcc3e2876f1eea15f401781a70bd607b482b8031203d000e0269057206a00fc7ba857d1d3208dc2b4801f0aa61f143b7813b205608d40018407201a3f1c9c0901e809b002481a803f1eea4fe424487bb0f8a1cbc3f5876f009e407c63e82370ad201648278623075e40ec647804d096207e41c98451096a355a02cc345045500fe00e8119203d007e244847520ae0c4482740138026016c1854009891e002200bc1ad00ea42da004c009003e0ed42d983df032608da004c01f0b660f7c004839500aa0f62004c0170012007c2d983df16020ac421580a8803f005c00f913f007d007e20b85b3060a007c02c41ad89fa01d41f183e5214d042608480788357032c0da419d80ee06d20c9c01f00a9063e1558036831702543994167871a1d3a091c18f0802059c029812303260a646ca8ae122e61bac0c593e083273654570818f0802059c28b8122831f014c56f818f08422b8a0b3c167031f50ac573418b88b22b8a0b3c725040211142d9835108b6284450b830500aa48e20afc43b2255048e1008ae915ca0f7c56f87530fc61f843fd882b103a057c576870d0ba621b44a8860b15aa0c9c091822c82bf08045728ae915be1d4c3f0880509ca49dc5734153865217520a6ce0703e905066fb819e80bb0a7c02e413d87be1172039c00900e504260068342802b00540b340fd854a396200ec3df003903ee0f0877881f310cc12b40c187be0302079c4310b25039e15780fb006501a61158069013503965ec842f17a501e602080f880ab015403c804680ab0a6c07280e7239201540ef825304a20a2a073c305008f039402a804704a209640b2836901cd011e072804700c603cc8e4836903bd03ce02380e784ba018c2698a19031d011e02a824f01ce045413f80f3031e132c1488445008d03ce0738055049e134c08a40e780aa094c07291c906d20a2c14d405581ca039c07980fd029e04241b481a305e606ac1b481a300b200440d2832f17de3e2402a81dd1fa5046e269814e821303cc03cc0e500f103f607980e525ce039c07e80f381ce039412e91c901e623bc0cf40f389a60a6a073c0e728c6281a073c1e701ca472412e83df0882046c50040e581ce039419f868881cf039407383330542014c301810904a2134c2b080f3026f132c0fd410981ca039c15080530996042453840e78316039607280e7082e004419c8137049e094419081d1022a054c09e810b01ca04dc12780e7082e094408a84cb052104de19c801101ce105c072813701ce105c07283390282063c00881a5041a053c26381530442042c0d741418022105c3928137029e13448b9806e826f0c1412d814d06422a140a98a7b099604dc110411b88561114004410981960ccc08583010212016427140fd860a310c08480590196138a079c4a906dd039607280e7867e0972072c0110672105c18280f301ce1a0c03186450256375460c81370996039200bc43d002d03ce51c8a0d04aa051a073ca2113fa09540de40e5903207ca066c429032d028613d827d002a3902034c0e70486157a02ed4bd02bd014601b81130369012e0f88909039a06b438540478b66007c0c982d908b616bc2d9801f021202841ef80cc802f16cc02885af0b660f7c004801707720eac3ad831702ba152402380cc802f16bc2d985f3002e032c2d9805d0141011e5d284350561009e09f82cd1002) (q (ReplayFast.packedGroup 6 0x8c06e406da4ee023404980530032223493b808d0126014c00c80f300da02f603383050339014e5b9811116ca04545a7870d00a5024e00c82a504be065c6fc80dc810b024c04240bb839203bc3e48b50812710dc066408d8032568c009843b011a134409081830f922d1a046c01324ee524403f950500320234182819d07be024c2e9806702f5024e93b802b011a0c1432287572175006605d8019146602f451884d10996024a05ec019146649dc51c80bb02ca134451682e11bf228aa00cc12b002228e405e8a310d0205940eb843902fe02ec2e980190c8a00aa05eca3902ca075c8dd880b104202f419382b713fe4f9c40140bd81820f7c0b281d702fe08b406480bd144103260eb8165042227fc09581d881830ce4510816503ae05fc05ec011017a28e205dc0bb002228e205dc3df04a203940b24093945e01fc5164081867a09342574075837200aa01cc0ed0071014e3058023104900ae015805325f6048a029c02b00ea014c170842101020d64049826104de130c0f34093805601d421d805305c2108405d82ae80eb00ac00080750412174c068407580a61c44060808100ea024c13083610f66208464e407581821c44040817d06b2014c142835f0f5e20ac3da87ab00ea0864436819310b20484015807f0996079a03ac33900e903061ef802b010249dc064820901822bd2068c3df010208241308002819300ac00083df0656020419380750432030613080e480eb020403a80530e1e1c44040802b06b20a1412b80c122e614749649267041612fc0c940c180a6134409040818056020427e92610dd6014c26581fb0182038c9f182e8818300ac04092770a0a080a040c053010200ac97e82e8810300ac93b820302c608a4060824f045e032428e808105fe0f7c2e990b6810300ac28e81c1010103261748052818308a4091805305d200ac0bc92770406058c170814902e102f634180f881170154072405b842208b2015d42b00b60404045805b005607fc09e405b80b605340b040bb812600ca045c1e303ea285412f83df0006016e008805a80574b7c09188fb00560bfc045402b83c607d4a8892d700562bba045c053099623ec0fa81e302460dec3d6919d029a02ec05e8acf0116513c8e38a72817b07d40f1814d0126048c1bd87b310421ed43f387b10f3e0af40e281b303b6078c0fa8a730eee4a647c78aee817707d450a8be100ce06aa049c053086e04dc049827a8153174c0b0409781a60feca1a40938842095a009c1e5002604540088b7316d60cc42a8880b10420adc54d88071056142c9f48b3502ea2a02009c1270152205404981e524ee044405483df00fe2d8407f81270a26461c08a8177030e025c21b8b35069603dc9c480bb24c21bb4375801309f20efc13683c703162d3a05dc123163e2b2c17f8d508153079493b811116e6144c054409783ca49dc2898b730222025c054cb590a1a0f7c32e94732221025e04b82e1169d025e0f2927716e6144c0c3811d022a100416686eb09f20efc65287e1103a0adc1248a9a8127024c9f482228127024c097869908c21c842889455017a03648fb85d90bbe18ec075913f043609d2049c1e502220582043c38302890216100842b02f501ee043807b00020f7c0018011035e2f5c21c808501262dcc88982ff07f63a32049c01100022f5c2678bb701a201ec0d784390066024c43c80d70736085c34f409380a600440008bd7099e2edc0688085165a01ec0d7843900660f7c5a2826914d20a0c9b480d725b60ea4255408580f600040088bd7035e10e404381770126025c5b9925900c6019c2648bc9035e54440424097835e0344a8892d700562e72049c07b000200445eb81af0872021c0bb8ac90bce024c04b855d16e5024e56481af0126018a04bc1850002004417c8367066a48c4068408780220b54a0692df16e502165ce816725ad01ee008813e8003000400d801100f610ec210931b010d01ee1ef800100f614742b4407b87be01ec000800325f6004404284d10151021697d82ef05ea048a03dd2fb002204fc0d78b73173a01d6a068e4280570e3405d4027803615a2000d2fb00020044042807b0056025c19c8075064e0214a06826b05fe0afc013803704c205dc0df835f021e09a49a2409781820d5c04b40c184fa0a94064835b065200dc0608074805701ec1ef801104fa0a9402080e1027600aa070d2610dda1bbc1a980f501c21904043402b80220004042827d0a3a144c0158099046201d42c8815280f7004413e82a5038201ec44480810a3a021a04bc09704c203c40c8409781e20482042c09703a102060f892610dda1bbc0e582470496021403e879c8003004413e82a500022bcc94c82cf0426070c5ad815f04da0c3a000c011000214740404001802209f493086eb04d654dc03a800101030b3c5ad400186961c2400880ef16a202540e485e502ee061c1248b670ea60f04343811f0fc61f9404080010ff619a459084e92a5a2d8a124c6eb0cc61bbc093929525d644fc136879d0491057e13e802b02bd0b3e00884d104d50b3628e81870552151a072c5d3000500ae625802a80130024072418d80120632056c0090159029e00480a6820f002408342cb80122292161c00906a907f600481fc8243002409041658012059215fc00906190aee0048348856300241a042af8012) (ReplayFast.packedGroup 6 0x83403f8421152a37e4547402582260672004c011005a253400d8a970066073400480250666010c015803505f229fc01d91c11586191443c80c504ce2ae42e994590d021414061403b8036061454b403580364b7c54b401b808a0d6401a822724ee09f4015801b041e4c6426587af1056098402984d112a200ec0374045809a011493b940d02f2006c024814f159210dc72182d715460b840374049808a49dca06801b02f201240d2814900b2066a024c045281a006c015804909a201bc98d84250ba6050a02cc2e100a313440374049808a49dca068049003501360229277281a00ac00d8359065e014c024ce43154a0b84210806f098a2ada022c035033e006ca068e43154235a43d88045006a010ca888ab0808b00d40218837281a00ac53f80110cd62fd45614043806a2b0201dc15500fe06ea00dc01b002206f200dc01b0d360d6402181df005601b498c86450f5e20ac26581f300fe00ea021c06f09a2077a01dc28902d9006e00d81cc805b134c0164033806600d400892fb158500d62698011005900ce97d869b00364b7c004802505f22a22016cac90037046c004802502fe134c0ef843900364b7c997833f05aa0be4376802b1506133c03780c5157a4ccc40488050f3e1e943f08901151a21e41339171251e1d4c55a94991545006e2698223153600ac19786288013076c004801b00aa01ea00dc3df0012077c0ed808a8013002401681db00aa0f7c00185d3003649dc26981408013076c019800929e2544417b8301033900ce019800909a6067c3e48aa08067002426981cc8013076c004802b05da00cc26581f3033a46ac1c883008067076c1ef808b24ee06f40d284cb0f922adc2108aa4805b019c096401b80ce0692004c01b0012015405480008037002493b8013005a05f40128055037a0f7c00d87110006032c178806706c6382c3da83eb07f202e2004c013004a0024172802a801300b401981cd0026015426d8008806701541ef80030ba6004456184d3159100b602a812d07be000c2e98011034900961ef816500aa000c00885d31419002e002800b0e0d007e09d8026802f002c0154005800a4b7c0158025002e09fc00d4017800a009400f85ad002e0eac1da858307720e0c0288337005a087c4a3813b04f200cc96b8071055900ce0988649056a00cc80e901b08e60212019c18d24ee0a7a012c02b003e005c00285830772008c896802500a20cdc021821f04f235ea012c0050056007c1dc8583004644b41d583b500a2361c25281090105008e12082b8803f00141ef83ab076a160c1dc801f044a0a6402a80330006008c009802b005206c40da8f67202a3f0c14d857701f60592011c583003e0a6402a81690442005c0028bbd066600ac0d88a0f012203a200fc5830772001400b821f04420f7c0d4816905b20a3c18a8090802f0f7c1188591000a004496f83b507be08c40228583013a09e411683ab002e007c4a384a101ea040c89480a3097207f402c401f805601d46b580d703f9005e04780bf000e040c00b400587be05bc11883b5003e00d40b7803107560e0c01680050126008a002c383003e0ed4016803502de00c41d58005004700cc01593d301ae0a42002c5830596007c0b7803107be0ed4002815b02d6270412286ef0296008c160806880470e0c01693d30055001601185830596147c18e81f1076a007c019803500620eac1dc8049009a0914125805f0dfa0bfc01d82d30df209dc0128387000a02c4041404d8b060eac16580230a3e012418e83b5003e00cc2d680310772013414b82d3291209dc4598387000a020c058803a809b00d417f4049859212f2011c583059600d400f83b500e608842cd80b3004500d60b7813c80470b2c2fe401f803e010c00f8947076a0eac018858302de0f7c115959b0942040c026825d1c220ac200fc3b9076a0eac0188583059605bc05783df045608c4015801f006a27541f98022806b0f7c1158231005600d413886f9012a012487b910f043a3ef204acfe7016a02547d440b583d6169204acf5f1de203547db403587be08ac118802b0c0a04e405a80350c8a0254099833b03dd00d6227803505260fcc47c40b58c0a0f7c1158c7703de066404a913f07e63b2a04ac13900561914099927704b9007e015816f00620f7c1d583b90006007c233888504e6036c2b986f922b20252057c01b005602bc4a383df045602dc05a8db500c236ec06b8c77096207bc14640af93c602ba04acf7101aa3b92049c3b5246902462cd8215031102361ef823a810b2b2c273406d837a0cbc1064053834a0cbc0d1402381fa37741558df480330e8414c4009824214dc083801302ca096c00c871d030214dc26982f100ce081c0ce87b5101a0c0c58995110022002411b40198a6e08d2009c019004601b4009805309a604943e48b4a80a7004c011801900a604945d28067099606745ae95110605014e2698013804601b4029801904a20454033801316ca2dac38c811509ca13fc402918912be1fe454d809102a202545a78085077e47a49868b7325aa2cd2042c5ff07be44ac36b828b0762121a036c1e502f6006417b80bc80a7008c029811703c1014e08b8023086e0492011c02308420b845a940238032008c0bd82550179008e04692770032024c02980bb24ee023404980850ba61824412806d032e)))) (q (q (ReplayFast.packedGroup 5 0xf7c001800100560084001801b00ee068400e84e3006a03a2010c003000200ac010801b00ee06840f580310b42018400283f91d810086017801b00560084018803f005a450c2cf8003034200e402b81d4807308ac11f8398805f000c000402d803601dc0d081d2804300c400d8077034209cc0f5838e800700ac001800500420f7c00d8077005a0a1c35c8119005b160403b81a10351008601583df0071000e01581db003606840018005006200fc017844d0dfe003c9d388bb109a0c7a001c3df000a068401886170056076c00d807704ca069c3b687c3000607e40108d2d0b4202c401693f929aa3fb2016c01b1a6d0086010813b00620014015801b034200b41fa83f906e100b600d8d2b07f6006c69c402180560f7c00d81a1006200b4138844f052a1d0472f40038036068401080028073006c0d0809f00720fe4040402f80360a9c017401b800a006c0d0806a803700f400d803b01324b6a01ec03b07be068404d403b8036037c01d82c1007a0e641318078807b006c1ef803d00aa007a01dc03d0036010446983df034204ec115803b02e500f600d813b034200f401880df011a274403c403d803604d40d08077020a0f7c10281c7058e01f4309822a807701dc0d0800109c600d62c0822480370f7400d401d80ee00f200dc1a1006a00ac01d80ab03b600740f5801b0085007601583df000600740d6404380ee068423381dd06f204a201dc035005606841ef861700763234022804303f2039a022d1590162033a021cfe305563be201dc0771ba20aac71f4035806a0f7c03b81a1015600ec1c281eb0e0d00f60f581e9036900d601a802a807701dc23d81b70eda00ec23887c303da073c01e8d55090100f633b830906fd00ee238834f090e35546ec4035834205640c794c0805b0aac1f64021970e0fe4032401b87be028200bc031000a055c00b400186da0004016833f006a004403183a7149200ec00d8a2500864b7c06592330dde00ac052832d0796008401e40438996042c528403b90ba000200dc3df0472015400d4035802200b4a2b403384720022016d2fb0003000400881470026018c150812b0d6200aa000c02d0002147401980630026059413082f5086e174c0a1802a80030594016801300c60df43d98821002249849ef86eb084a10ec0009537006a0ddc5214035802605941be87af105604ac1bb85d30d5e288a000c0130e36002497a85d3000100ce031801109a2293a016c02b04a6004c0bc801102ca04ac01682a314c221c402e82c4805b004c173911322fa0a9200dc2a300050026004801b25de00ca00dc01b1536014400d8a9b1526006c0049277153a) (ReplayFast.packedGroup 4 0xdc01a803f0096057437785bf0a8a07f2000c015000600ac0008043142e00841024001800600141ef8001005d005600683df003d0036009800d043e005c00182790b0a00ac0028019009600d401c80150dde1f7415480888033010c00e401780060f7c02380188027000c01d400d8056000c006800b0b0a09e41ef80130d96009a009c003000a0f7c0039226801b00ac001800d0b62004c1eb80590049004e01580030015003600180130049000e001801b03fe16148d6823d04f2005c121816900aa003401e803305020c6c180401b80d60cfc001c0770006006c0ab806a8037000c1ef800502ae04ec00d4003821a0f7c118810d000a00c419c82d500a649240fc802905fe2224001804d0072029a001c00303f900a60168113005101666a3802c8043285c010912c8013016c004401980320022011c02300110006000808680ab08cc02a40478466011a025c04b0011015e119818c80a700040fb405184660b0a026c2330575005600a8008809308cc159404584660a7a021c23304fd00fe6bd8008807b2704004403b800215aa01cd299001100de1228008806b091c004402f80023e2a016c0011dc900a60008de4804b00047b3402183820022009c0290025007601280368037000404b80c680070a7428e8187095a0c3c1cb87848003)) (q (ReplayFast.packedGroup 2 0x258a005ca3d22450026000806a800f000c009858504f200240058011000d002e001801c8013000c0098585000200ac00580750012005c00e400980060f7c0b480ad008e00240484001801a00540078000802f2b2c0218022801f003c8d6821f0b0a21840018017008a014493b944f0672015a00bc00f0006) (q (ReplayFast.packedGroup 1 0x1c004923b000609e42c2804107be0004116800500162b2c02782290046065412c80488017000c0048279000e0f7c000822d000a002c0e7912311da) (ReplayFast.packedGroup 0 0x192df00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30327 : (runProg 6 (evenMask 217) (s30327,get4 s30327 0) p30327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h70 h76 h78 h86 h88 h90 h100 h102 h108 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30327 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7446,(R u1 Z5 1)⟩,⟨(R u116 Z1012 116),Z5214,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨Z2855,Z6778,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R Z4044 u124 124),Z7614,(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),Z5440,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R Z6920 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4528,Z7806,(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5571 u90 90),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2351,Z6434,Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z7083 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4799 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5823,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6638,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7511 u88 88),(R u65 Z31 65)⟩,⟨(R u86 Z1109 86),Z5247,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2028,(R (R Z6046 u70 70) u88 88),Z2028,Z2028⟩,⟨Z2912,Z6818,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z4326,Z7659,(R u79 Z340 79)⟩,⟨Z1303,Z5484,Z1303,Z1303⟩,⟨Z2180,Z6195,Z2180,Z2180⟩,⟨Z3194,(R Z6967 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4634,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1496,Z5607,Z1496,Z1496⟩,⟨(R u78 Z2393 78),Z6478,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3293 127),Z7110,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z864,(R Z4819 u90 90),Z864,Z864⟩,⟨(R u100 Z1799 100),Z5839,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),Z6710,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7253,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7542 u88 88),(R u65 Z69 65)⟩,⟨Z1168,(R Z5290 u124 124),Z1168,Z1168⟩,⟨Z2064,(R Z6071 u70 70),Z2064,Z2064⟩,⟨Z2976,Z6854,Z2976,Z2976⟩⟩,⟨⟨Z386,(R Z4394 u90 90),Z7691,Z386⟩,⟨Z1370,(R Z5504 u124 124),Z1370,Z1370⟩,⟨(R u44 Z2243 44),(R Z6295 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3217,(R Z6993 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u78 Z720 78),Z4684,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u86 Z1541 86),Z5704,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2501 u108 108),Z6535,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3353,Z7133,Z3353,Z3353⟩⟩,⟨⟨Z948,Z4853,Z948,Z948⟩,⟨(R u38 Z1873 38),(R Z5858 u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),(R Z6730 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z7307 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3992,Z7577,Z141⟩,⟨Z1202,Z5309,Z1202,Z1202⟩,⟨Z2116,Z6104,Z2116,Z2116⟩,⟨(R Z3016 u90 90),(R Z6889 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4454,Z7750,(R u65 Z441 65)⟩,⟨(R u12 Z1402 12),(R Z5535 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2315,(R Z6371 u88 88),Z2315,Z2315⟩,⟨(R u63 Z3238 63),(R Z7036 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4726,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1630,(R Z5741 u124 124),Z1630,Z1630⟩,⟨(R u113 Z2530 113),Z6568,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z7188 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z973,Z4890,Z973,Z973⟩,⟨(R u38 Z1931 38),(R Z5956 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2800 u102 102),Z6748,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3680,Z7360,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z7492 u88 88),(R u65 Z19 65)⟩,⟨Z1037,Z5219,Z1037,Z1037⟩,⟨Z2001,Z6023,Z2001,Z2001⟩,⟨(R Z2882 u52 52),(R Z6794 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4194,Z7632,(R u65 Z239 65)⟩,⟨Z1291,Z5450,Z1291,Z1291⟩,⟨(R u44 Z2150 44),Z6163,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3151 127),(R Z6934 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4536,Z7829,(R u79 Z556 79)⟩,⟨Z1454,(R Z5576 u90 90),Z1454,Z1454⟩,⟨Z2360,Z6452,Z2360,Z2360⟩,⟨Z3264,(R Z7087 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z792 79),Z4805,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1754 100),Z5827,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2573 113),Z6648,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3545,Z7227,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R Z7518 u88 88),(R u1 Z36 1)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5256 u124 124),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u38 Z2033 38),(R Z6051 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z6827,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4350,Z7666,(R u79 Z346 79)⟩,⟨Z1307,Z5490,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6208,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3198,(R Z6973 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4646,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R Z5650 u124 124),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6491,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),Z7116,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z888,(R Z4823 u90 90),Z888,Z888⟩,⟨(R u100 Z1845 100),Z5843,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6714 u70 70),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3602,Z7263,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7548 u88 88),Z88⟩,⟨(R Z1179 u88 88),Z5294,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2075 100),(R Z6076 u70 70),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2981,Z6861,Z2981,Z2981⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4406 u90 90),Z7708,(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,(R Z5508 u124 124),Z1382,Z1382⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6310,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3221,(R Z7000 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5727,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u108 108),Z6542,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨Z952,(R Z4857 u124 124),Z952,Z952⟩,⟨Z1917,(R Z5862 u124 124),Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6734 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7319 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4002,Z7584,(R Z164 u36 36)⟩,⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨Z2131,Z6120,Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z6894 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4464 u124 124),Z7757,(R u65 Z450 65)⟩,⟨Z1407,(R Z5539 u90 90),Z1407,Z1407⟩,⟨Z2321,(R Z6387 u88 88),Z2321,Z2321⟩,⟨(R u63 Z3247 63),Z7041,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4770 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z5747,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2535 113),Z6600,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7204 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z981,Z4894,Z981,Z981⟩,⟨(R u38 Z1935 38),Z5960,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2820 63),Z6752,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3688,Z7377,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7501 u88 88),(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R Z5224 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2006,(R Z6031 u70 70),Z2006,Z2006⟩,⟨(R u116 Z2886 116),(R Z6802 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z300,Z4212,Z7644,Z300⟩,⟨Z1295,Z5457,Z1295,Z1295⟩,⟨Z2156,(R Z6178 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R Z6949 u70 70) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4544,Z7851,(R u12 Z579 12)⟩,⟨Z1469,(R Z5581 u90 90),Z1469,Z1469⟩,⟨Z2377,Z6458,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z7095,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4809,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5831,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2577 113),Z6659,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3557,Z7236,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7524 u88 88),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u88 88),Z5263,(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R u86 (R Z1128 u70 70) 86) u88 88)⟩,⟨Z2040,(R Z6058 u70 70),Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6837,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z365,(R Z4362 u124 124),Z7672,Z365⟩,⟨Z1343,Z5495,Z1343,Z1343⟩,⟨(R u44 Z2191 44),Z6230,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3203,(R Z6978 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z703 78),Z4658,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1526 u14 14) u22 22),Z5659,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩,⟨⟨(R Z914 u90 90),Z4835,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1851 100),Z5849,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6720 u70 70),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3616,Z7274,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7556 u88 88),(R u65 Z115 65)⟩,⟨Z1188,Z5299,Z1188,Z1188⟩,⟨Z2104,(R Z6087 u70 70),Z2104,Z2104⟩,⟨Z2989,Z6867,Z2989,Z2989⟩⟩,⟨⟨Z406,(R (R Z4414 u90 90) u124 124),Z7717,Z406⟩,⟨Z1392,(R Z5518 u90 90),Z1392,Z1392⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6352 u88 88),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3226,(R Z7014 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6548,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7157,Z3395,Z3395⟩⟩,⟨⟨Z964,Z4879,Z964,Z964⟩,⟨(R Z1922 u102 102),(R Z5866 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6738,Z2753,Z2753⟩,⟨Z3651,Z7331,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z179,Z4022,Z7590,Z179⟩,⟨Z1259,(R Z5425 u90 90),Z1259,Z1259⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z6904 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z475 12),Z4482,Z7768,(R u12 Z475 12)⟩,⟨(R u12 Z1411 12),(R Z5563 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z7051,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4776,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6614,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7209 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z998,Z4900,Z998,Z998⟩,⟨(R u38 Z1939 38),(R Z5976 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2837 127),Z6757,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R Z7404 u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7505 u88 88),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R (R Z5233 u90 90) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2019,(R Z6036 u70 70),Z2019,Z2019⟩,⟨(R u116 Z2897 116),Z6808,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4248 u124 124),Z7650,(R u79 Z328 79)⟩,⟨Z1299,Z5461,Z1299,Z1299⟩,⟨Z2170,Z6188,Z2170,Z2170⟩,⟨(R u127 Z3166 127),(R (R Z6957 u70 70) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4552,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1480,(R Z5585 u90 90),Z1480,Z1480⟩,⟨(R u78 Z2384 78),Z6467,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u63 Z3272 63),Z7105,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4813 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,(R Z5835 u124 124),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6695,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3566,Z7244,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7532 u88 88),(R u1 Z45 1)⟩,⟨Z1150,Z5267,Z1150,Z1150⟩,⟨Z2050,(R Z6063 u70 70),Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,(R Z4374 u90 90),Z7684,Z376⟩,⟨Z1362,Z5499,Z1362,Z1362⟩,⟨(R Z2237 u108 108),Z6252,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3212,(R Z6984 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u78 Z713 78),Z4672,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5683,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u44 Z2465 44),Z6508,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3327,Z7127,Z3327,Z3327⟩⟩,⟨⟨Z935,Z4846,Z935,Z935⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5853,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2707 49),(R Z6724 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7288,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7567,(R u65 Z127 65)⟩,⟨Z1192,Z5304,Z1192,Z1192⟩,⟨Z2110,(R Z6096 u70 70),Z2110,Z2110⟩,⟨(R Z3012 u124 124),Z6883,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4426,Z7741,(R u1 Z426 1)⟩,⟨(R u12 Z1397 12),(R Z5528 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2300,(R Z6362 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7020 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R Z5736 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7174 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z969,Z4883,Z969,Z969⟩,⟨(R u38 Z1927 38),(R Z5872 u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u86 Z2788 86),Z6742,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3670,Z7336,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4036,Z7596,(R Z188 u76 76)⟩,⟨Z1280,Z5431,Z1280,Z1280⟩,⟨(R u44 Z2140 44),Z6139,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3063 127),(R Z6910 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4508 u124 124),Z7797,(R (R Z509 u76 76) u90 90)⟩,⟨Z1425,(R Z5567 u90 90),Z1425,Z1425⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7058,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4780,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5819,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7215,Z3506,Z3506⟩⟩,⟨⟨(R u116 Z1005 116),(R Z5208 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1943 38),Z5984,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2847 127),(R Z6765 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,Z7416,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7489 u88 88),(R u1 Z9 1)⟩,⟨(R u116 Z1016 116),Z5215,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1978,Z6003,Z1978,Z1978⟩,⟨Z2859,(R Z6779 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z4045,Z7617,(R u65 Z232 65)⟩,⟨Z1287,(R Z5441 u124 124),Z1287,Z1287⟩,⟨(R u44 Z2147 44),Z6148,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),(R Z6922 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4530,Z7813,(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5573 u90 90),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u38 Z2353 38),Z6442,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3260 127),(R Z7084 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4800,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6639,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3525,Z7223,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7512 u88 88),(R u65 Z32 65)⟩,⟨(R u86 Z1111 86),Z5250,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2029,(R (R Z6047 u70 70) u88 88),Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6819,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4328,Z7660,(R u79 Z341 79)⟩,⟨Z1304,(R Z5486 u124 124),Z1304,Z1304⟩,⟨Z2181,Z6196,Z2181,Z2181⟩,⟨Z3195,(R Z6969 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4636,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1497,Z5628,Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6486,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3294 127),Z7111,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4820 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1800 100),Z5840,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6711,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z7255,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7544 u88 88),(R u65 Z70 65)⟩,⟨Z1171,Z5291,Z1171,Z1171⟩,⟨Z2065,(R Z6072 u70 70),Z2065,Z2065⟩,⟨Z2977,Z6855,Z2977,Z2977⟩⟩,⟨⟨Z397,(R Z4396 u90 90),Z7693,Z397⟩,⟨Z1371,Z5505,Z1371,Z1371⟩,⟨(R u44 Z2245 44),Z6298,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3218,(R Z6994 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4686 u124 124),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u78 Z1542 78),Z5706,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2502 u108 108),Z6538,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩,⟨⟨Z949,Z4854,Z949,Z949⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6731,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R Z7308 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3993 u90 90),Z7578,(R u12 Z146 12)⟩,⟨(R Z1203 u22 22),(R Z5310 u124 124),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6890 u70 70),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,Z7752,(R u65 Z446 65)⟩,⟨(R u12 Z1404 12),(R Z5536 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2316,(R Z6374 u88 88),Z2316,Z2316⟩,⟨(R u63 Z3239 63),Z7037,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4728,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1631,Z5742,Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7190,Z3465,Z3465⟩⟩,⟨⟨Z975,Z4891,Z975,Z975⟩,⟨(R u38 Z1932 38),Z5957,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,Z6749,Z2806,Z2806⟩,⟨Z3682,Z7361,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7494 u88 88),(R u65 Z20 65)⟩,⟨Z1038,(R Z5220 u124 124),Z1038,Z1038⟩,⟨Z2002,Z6027,Z2002,Z2002⟩,⟨Z2883,(R Z6796 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z244 u70 70),Z4196,Z7636,(R Z244 u70 70)⟩,⟨Z1292,Z5451,Z1292,Z1292⟩,⟨(R u44 Z2151 44),Z6167,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3152 127),(R (R Z6946 u70 70) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4538,Z7832,(R u79 Z557 79)⟩,⟨Z1464,(R Z5577 u90 90),Z1464,Z1464⟩,⟨(R u38 Z2362 38),Z6454,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),(R Z7088 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4806,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1763 u102 102),Z5828,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2574 113),Z6651,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3547,Z7228,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R Z7520 u88 88),(R u1 Z37 1)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u88 88),Z5260,(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R u86 (R Z1125 u70 70) 86) u88 88)⟩,⟨(R u38 Z2034 38),(R Z6052 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),Z6828,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z4354,Z7667,Z349⟩,⟨Z1308,Z5491,Z1308,Z1308⟩,⟨(R Z2186 u108 108),Z6212,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3199,(R Z6974 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4648,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z5651,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6492,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u124 124),Z7117,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4824 u90 90) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5844,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2680 116),(R (R Z6717 u70 70) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7550 u88 88),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),Z5295,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2080 u102 102),(R Z6078 u70 70),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2982,Z6862,Z2982,Z2982⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4408 u90 90),Z7710,(R (R Z403 u70 70) u88 88)⟩,⟨Z1388,(R Z5510 u90 90),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6311,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3222,(R Z7008 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5728,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6543,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z7150,Z3378,Z3378⟩⟩,⟨⟨Z960,Z4858,Z960,Z960⟩,⟨(R Z1918 u102 102),Z5863,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,Z7320,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z173,Z4006,Z7587,Z173⟩,⟨Z1238,(R Z5419 u90 90),Z1238,Z1238⟩,⟨Z2133,Z6122,Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z6899 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4468,Z7758,(R u65 Z452 65)⟩,⟨(R u12 Z1408 12),(R (R Z5540 u90 90) u124 124),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2326,(R Z6394 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3248 127),Z7042,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4771,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,(R Z5748 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2536 113),Z6603,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7205 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z982,Z4897,Z982,Z982⟩,⟨(R u38 Z1936 38),Z5962,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2824 63),Z6753,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3697,Z7381,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7502 u88 88),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),(R Z5227 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2007,(R Z6032 u70 70),Z2007,Z2007⟩,⟨Z2888,(R Z6804 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z308 15),Z4238,Z7645,(R u15 Z308 15)⟩,⟨Z1296,Z5458,Z1296,Z1296⟩,⟨Z2167,Z6182,Z2167,Z2167⟩,⟨(R u127 Z3163 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4546 u124 124),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1470,(R (R Z5582 u90 90) u124 124),Z1470,Z1470⟩,⟨(R u78 Z2378 78),Z6460,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3269 63),Z7096,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4810,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),Z5832,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6667,Z2594,Z2594⟩,⟨Z3560,Z7237,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7527 u88 88),(R u1 Z42 1)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨(R u38 Z2044 38),(R Z6059 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z6838,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,(R Z4364 u124 124),Z7676,Z366⟩,⟨Z1345,Z5496,Z1345,Z1345⟩,⟨(R u44 Z2197 44),Z6232,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3208,(R Z6980 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z707 78),Z4660,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u86 Z1528 86),Z5660,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6500,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,Z7121,Z3323,Z3323⟩⟩,⟨⟨Z917,(R Z4836 u124 124),Z917,Z917⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5850 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6721 u70 70),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3617,Z7276,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7562 u88 88),(R u65 Z116 65)⟩,⟨Z1189,Z5300,Z1189,Z1189⟩,⟨Z2105,(R Z6088 u70 70),Z2105,Z2105⟩,⟨Z2990,Z6868,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4416 u90 90) u124 124),Z7722,(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5519 u90 90) u124 124),Z1393,Z1393⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6354 u88 88),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3227,(R Z7015 u70 70),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z734 15),Z4710,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5732,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6555,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7162,Z3397,Z3397⟩⟩,⟨⟨Z965,Z4880,Z965,Z965⟩,⟨Z1923,(R Z5869 u124 124),Z1923,Z1923⟩,⟨(R u38 Z2767 38),Z6739,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4026,Z7591,(R u100 Z180 100)⟩,⟨Z1260,(R Z5427 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2137 44),Z6131,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3057 127),(R Z6905 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4498,Z7776,(R Z484 u14 14)⟩,⟨Z1412,(R (R Z5564 u90 90) u124 124),Z1412,Z1412⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7052,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4777,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5752 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7211 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z999,(R Z4901 u124 124),Z999,Z999⟩,⟨(R u38 Z1940 38),Z5978,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2840 127),Z6760,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R Z7410 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7506 u88 88),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),Z5236,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2024,(R Z6039 u70 70),Z2024,Z2024⟩,⟨Z2899,Z6811,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z331 79),(R Z4314 u90 90),Z7651,(R u79 Z331 79)⟩,⟨Z1300,(R Z5462 u124 124),Z1300,Z1300⟩,⟨Z2171,Z6190,Z2171,Z2171⟩,⟨Z3177,(R (R Z6958 u70 70) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u12 Z586 12),Z4622,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1482,(R (R Z5586 u90 90) u124 124),Z1482,Z1482⟩,⟨Z2386,Z6468,Z2386,Z2386⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4814 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),Z5836,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6696,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3572,Z7247,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R Z7537 u88 88),(R u65 Z63 65)⟩,⟨Z1153,Z5285,Z1153,Z1153⟩,⟨(R u100 Z2061 100),(R Z6064 u70 70),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2958 113),Z6844,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,(R Z4376 u90 90),Z7687,Z377⟩,⟨Z1364,Z5500,Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z6255,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3213,(R Z6985 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u78 Z716 78),Z4678,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u86 Z1535 86),Z5690,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2478,Z6512,Z2478,Z2478⟩,⟨Z3328,Z7129,Z3328,Z3328⟩⟩,⟨⟨Z938,Z4848,Z938,Z938⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5855 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u49 Z2719 49),(R Z6725 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z7289,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3919 u90 90),Z7568,(R u65 Z128 65)⟩,⟨Z1199,Z5306,Z1199,Z1199⟩,⟨Z2112,(R Z6098 u70 70),Z2112,Z2112⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6884 u70 70),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4428,Z7744,(R u65 Z434 65)⟩,⟨Z1398,(R Z5529 u90 90),Z1398,Z1398⟩,⟨Z2303,(R Z6363 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z7021 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,Z5737,Z1617,Z1617⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨Z970,Z4886,Z970,Z970⟩,⟨(R u38 Z1928 38),Z5887,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u86 Z2792 86),Z6744,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3671,Z7341,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z194,Z4038,Z7598,Z194⟩,⟨(R Z1282 u90 90),Z5432,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z6140,Z2141,Z2141⟩,⟨(R u44 Z3087 44),(R Z6913 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,Z4512,Z7799,Z512⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5568 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7066,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4781,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5820,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6624,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7216,Z3517,Z3517⟩⟩,⟨⟨(R u116 Z1006 116),Z5209,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1944 38),Z5988,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2849 127),Z6767,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,Z7422,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7490 u88 88),(R u1 Z12 1)⟩,⟨(R Z1017 u88 88),Z5216,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1998,Z6007,Z1998,Z1998⟩,⟨Z2875,Z6791,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),Z4046,Z7622,(R u65 Z233 65)⟩,⟨Z1289,Z5443,Z1289,Z1289⟩,⟨(R u44 Z2148 44),Z6155,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3138 63),(R Z6925 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,Z7817,(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5574 u90 90),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u38 Z2356 38),Z6444,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R Z7085 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4801,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z1736 u36 36),Z5825,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6640,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3536,Z7225,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7514 u88 88),(R u65 Z34 65)⟩,⟨(R u86 Z1120 86),Z5254,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2030,(R (R Z6048 u70 70) u88 88),Z2030,Z2030⟩,⟨(R u49 Z2921 49),Z6821,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4342,Z7663,(R u79 Z343 79)⟩,⟨Z1305,Z5487,Z1305,Z1305⟩,⟨Z2182,Z6200,Z2182,Z2182⟩,⟨Z3196,(R Z6970 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4638,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1499,Z5634,Z1499,Z1499⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,⟨(R u127 Z3298 127),Z7112,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4821 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1808,(R Z5841 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6712,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7256,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7545 u88 88),(R u65 Z71 65)⟩,⟨(R Z1176 u88 88),Z5292,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6074 u70 70),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2978,Z6856,Z2978,Z2978⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4398 u90 90),Z7695,(R (R Z400 u70 70) u88 88)⟩,⟨Z1375,(R Z5506 u124 124),Z1375,Z1375⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6302,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3219,(R Z6997 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4688 u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5707 u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2503 u108 108),Z6539,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩,⟨⟨Z950,Z4855,Z950,Z950⟩,⟨Z1911,(R Z5860 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6732,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7313 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3994 u90 90),Z7580,(R u12 Z152 12)⟩,⟨(R Z1205 u22 22),Z5311,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2125,Z6112,Z2125,Z2125⟩,⟨Z3018,(R Z6891 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4458,Z7753,(R u65 Z447 65)⟩,⟨Z1405,(R Z5537 u90 90),Z1405,Z1405⟩,⟨Z2318,(R Z6375 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7039 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4732 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,(R Z5745 u124 124),Z1645,Z1645⟩,⟨(R u113 Z2533 113),Z6586,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7202 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z976,(R Z4892 u124 124),Z976,Z976⟩,⟨(R u38 Z1933 38),Z5958,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),(R Z6750 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,Z7363,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7499 u88 88),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),Z5221,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2003,Z6028,Z2003,Z2003⟩,⟨(R Z2884 u52 52),(R Z6798 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4198 u90 90),Z7642,(R u38 Z260 38)⟩,⟨Z1293,(R Z5452 u124 124),Z1293,Z1293⟩,⟨(R u44 Z2152 44),Z6168,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3153 127),(R (R Z6947 u70 70) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4540,Z7839,(R Z562 u76 76)⟩,⟨Z1465,(R Z5578 u90 90),Z1465,Z1465⟩,⟨(R u38 Z2365 38),Z6455,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3266 63),(R Z7093 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4807,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6652,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,Z7231,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7521 u88 88),(R u1 Z38 1)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),Z5261,(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2038,(R Z6054 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6829,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z4358,Z7669,Z353⟩,⟨Z1311,(R Z5492 u124 124),Z1311,Z1311⟩,⟨(R Z2188 u108 108),Z6218,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,(R Z6975 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R Z5652 u124 124),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6494,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩,⟨⟨(R u86 Z902 86),(R Z4825 u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z1848 100),Z5847,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6718 u70 70),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3614,Z7270,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7551 u88 88),(R u1 Z92 1)⟩,⟨Z1181,(R Z5296 u124 124),Z1181,Z1181⟩,⟨Z2083,(R Z6079 u70 70),Z2083,Z2083⟩,⟨Z2984,Z6863,Z2984,Z2984⟩⟩,⟨⟨(R Z404 u88 88),(R Z4410 u90 90),Z7714,(R Z404 u88 88)⟩,⟨Z1389,(R Z5514 u90 90),Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z6319,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3223,(R Z7009 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5729,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6546,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7154,Z3380,Z3380⟩⟩,⟨⟨Z961,Z4876,Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z5864 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6736,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,Z7322,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4008,Z7588,(R u100 Z174 100)⟩,⟨Z1247,(R Z5420 u90 90),Z1247,Z1247⟩,⟨Z2134,Z6124,Z2134,Z2134⟩,⟨(R u63 Z3031 63),(R Z6900 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z455,Z4470,Z7764,Z455⟩,⟨Z1409,(R Z5541 u90 90),Z1409,Z1409⟩,⟨Z2329,(R Z6400 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z7043,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4772,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5749,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2537 113),Z6604,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z7206 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z984,Z4898,Z984,Z984⟩,⟨(R u38 Z1937 38),Z5964,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2826 63),Z6754,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7397,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R Z7503 u88 88),(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),(R Z5231 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,(R Z6034 u70 70),Z2015,Z2015⟩,⟨(R u116 Z2891 116),(R Z6805 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4242,Z7646,(R u15 Z309 15)⟩,⟨Z1297,Z5459,Z1297,Z1297⟩,⟨Z2168,Z6184,Z2168,Z2168⟩,⟨(R u127 Z3164 127),(R (R Z6952 u70 70) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4548 u124 124),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1478,(R Z5583 u90 90),Z1478,Z1478⟩,⟨Z2380,Z6464,Z2380,Z2380⟩,⟨(R u63 Z3270 63),Z7097,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4811 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5833 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2606 49),Z6672,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3561,Z7238,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7529 u88 88),(R u1 Z43 1)⟩,⟨Z1130,Z5265,Z1130,Z1130⟩,⟨(R u38 Z2045 38),(R Z6060 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2953 113),Z6840,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z369,Z4366,Z7677,Z369⟩,⟨Z1355,(R Z5497 u124 124),Z1355,Z1355⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨Z3209,(R Z6981 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z709 78),Z4664,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u78 Z1529 78),(R Z5661 u124 124),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6503,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7124,Z3324,Z3324⟩⟩,⟨⟨Z922,Z4837,Z922,Z922⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5851,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6722 u70 70),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3618,Z7277,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R Z7563 u88 88),(R u65 Z117 65)⟩,⟨Z1190,(R Z5301 u124 124),Z1190,Z1190⟩,⟨Z2107,(R Z6094 u70 70),Z2107,Z2107⟩,⟨Z2997,Z6873,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4418 u90 90),Z7729,(R u1 Z415 1)⟩,⟨Z1394,(R Z5521 u90 90),Z1394,Z1394⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6356 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3228,(R Z7016 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z739 15),(R Z4714 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5734,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7169,Z3399,Z3399⟩⟩,⟨⟨Z966,(R Z4881 u124 124),Z966,Z966⟩,⟨(R u38 Z1925 38),Z5870,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2775 u22 22),Z6740,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3663,Z7333,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4030,Z7593,(R u100 Z183 100)⟩,⟨Z1274,(R Z5428 u90 90),Z1274,Z1274⟩,⟨(R u44 Z2138 44),Z6132,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3061 127),(R Z6907 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4500,Z7792,(R u78 Z492 78)⟩,⟨(R u12 Z1413 12),(R Z5565 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7054 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4778,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6616,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7213 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u116 Z1000 116),Z4902,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1941 38),Z5980,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2841 127),Z6762,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3726,Z7411,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7508 u88 88),(R u65 Z29 65)⟩,⟨Z1075,Z5243,Z1075,Z1075⟩,⟨Z2025,(R Z6042 u70 70),Z2025,Z2025⟩,⟨(R u116 Z2902 116),Z6816,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4318,Z7653,(R u79 Z334 79)⟩,⟨Z1301,Z5463,Z1301,Z1301⟩,⟨Z2172,Z6192,Z2172,Z2172⟩,⟨Z3185,(R Z6959 u70 70),Z3185,Z3185⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨Z1494,Z5605,Z1494,Z1494⟩,⟨(R u78 Z2387 78),Z6470,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u63 Z3274 63),Z7107,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4815 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5837 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6698,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3574,Z7249,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7538 u88 88),(R u65 Z64 65)⟩,⟨Z1154,Z5288,Z1154,Z1154⟩,⟨(R u100 Z2062 100),(R Z6067 u70 70),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2961,Z6846,Z2961,Z2961⟩⟩,⟨⟨Z378,(R Z4378 u90 90),Z7689,Z378⟩,⟨Z1366,(R Z5501 u124 124),Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6287,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3214,(R Z6990 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4680,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u78 Z1536 78),Z5698,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2494,Z6532,Z2494,Z2494⟩,⟨Z3351,Z7130,Z3351,Z3351⟩⟩,⟨⟨Z939,Z4851,Z939,Z939⟩,⟨(R (R u100 Z1866 100) u108 108),Z5856,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2727 113),(R Z6727 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,Z7292,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,Z7571,(R u65 Z130 65)⟩,⟨Z1200,Z5307,Z1200,Z1200⟩,⟨Z2113,(R Z6099 u70 70),Z2113,Z2113⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6887 u70 70) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4438,Z7746,(R u65 Z437 65)⟩,⟨Z1399,(R (R Z5530 u90 90) u124 124),Z1399,Z1399⟩,⟨Z2304,(R Z6367 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3235 63),(R Z7032 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4722 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1628,Z5739,Z1628,Z1628⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7181,Z3434,Z3434⟩⟩,⟨⟨Z971,(R Z4887 u124 124),Z971,Z971⟩,⟨(R u38 Z1929 38),(R Z5954 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2794 86),Z6746,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3672,Z7342,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,Z7604,(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),Z5436,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,Z6143,Z2144,Z2144⟩,⟨(R Z3093 u52 52),(R Z6915 u70 70),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4522,Z7801,(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5569 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2348,Z6419,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7080,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4782 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5821 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6628,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,Z7217,Z3519,Z3519⟩⟩,⟨⟨Z1010,Z5210,Z1010,Z1010⟩,⟨(R u38 Z1945 38),Z5990,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2850 127),Z6772,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,Z7427,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7491 u88 88),(R u1 Z18 1)⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨Z1999,Z6022,Z1999,Z1999⟩,⟨(R Z2880 u52 52),(R Z6793 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z237 65),Z4047,Z7629,(R u65 Z237 65)⟩,⟨Z1290,Z5447,Z1290,Z1290⟩,⟨(R u44 Z2149 44),Z6162,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3140 63),(R Z6930 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4534,Z7828,(R u79 Z555 79)⟩,⟨Z1452,(R (R Z5575 u90 90) u124 124),Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z6448,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3263 127),(R Z7086 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4802,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u100 Z1753 100),(R Z5826 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2572 113),Z6647,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3542,Z7226,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R Z7515 u88 88),Z35⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u88 88),Z5255,(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R u86 (R Z1123 u70 70) 86) u88 88)⟩,⟨(R u38 Z2032 38),(R Z6050 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2930 49),Z6822,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4346,Z7665,(R u79 Z344 79)⟩,⟨Z1306,Z5488,Z1306,Z1306⟩,⟨(R Z2183 u108 108),Z6207,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3197,(R Z6972 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4644 u124 124),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1500,Z5643,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6490,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),Z7114,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4822 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1817,Z5842,Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z6713 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3875,(R Z7546 u88 88),(R Z87 u70 70)⟩,⟨(R Z1177 u88 88),Z5293,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2074 100),(R Z6075 u70 70),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2980,Z6859,Z2980,Z2980⟩⟩,⟨⟨(R Z401 u70 70),(R Z4400 u90 90),Z7696,(R Z401 u70 70)⟩,⟨Z1381,Z5507,Z1381,Z1381⟩,⟨(R u44 Z2248 44),Z6304,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3220,(R Z6999 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4692,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1553,Z5725,Z1553,Z1553⟩,⟨Z2504,Z6540,Z2504,Z2504⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩,⟨⟨Z951,Z4856,Z951,Z951⟩,⟨Z1912,Z5861,Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7318 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3998,Z7581,(R u12 Z158 12)⟩,⟨Z1235,(R Z5312 u124 124),Z1235,Z1235⟩,⟨Z2130,(R Z6116 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3023 63),(R Z6893 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4462 u124 124),Z7755,(R u65 Z449 65)⟩,⟨(R u12 Z1406 12),(R Z5538 u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2319,(R Z6386 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z7040,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4769,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5746,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2534 113),Z6595,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7203 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z978,Z4893,Z978,Z978⟩,⟨(R u38 Z1934 38),Z5959,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),Z6751,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,Z7368,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7500 u88 88),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z5222 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2004,(R Z6030 u70 70),Z2004,Z2004⟩,⟨(R Z2885 u52 52),(R Z6799 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4210,Z7643,(R (R Z268 u14 14) u22 22)⟩,⟨Z1294,Z5456,Z1294,Z1294⟩,⟨Z2153,Z6172,Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R (R Z6948 u70 70) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4542,Z7842,(R u44 (R u12 Z569 12) 44)⟩,⟨Z1467,(R (R Z5579 u90 90) u124 124),Z1467,Z1467⟩,⟨Z2375,Z6456,Z2375,Z2375⟩,⟨(R u63 Z3267 63),(R Z7094 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z811,Z4808,Z811,Z811⟩,⟨Z1782,(R Z5830 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2576 113),Z6658,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,Z7234,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R Z7523 u88 88),(R u1 Z39 1)⟩,⟨(R u86 (R Z1127 u70 70) 86),Z5262,(R u86 (R Z1127 u70 70) 86),(R u86 (R Z1127 u70 70) 86)⟩,⟨Z2039,(R Z6056 u70 70),Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6832,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z356,Z4360,Z7671,Z356⟩,⟨Z1341,Z5493,Z1341,Z1341⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨Z3201,(R Z6976 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4656,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,Z5655,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6495,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7119,Z3318,Z3318⟩⟩,⟨⟨(R u86 Z903 86),Z4827,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5848 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6719 u70 70),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3615,Z7272,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7555 u88 88),(R u1 Z104 1)⟩,⟨Z1187,Z5297,Z1187,Z1187⟩,⟨Z2084,(R Z6086 u70 70),Z2084,Z2084⟩,⟨Z2986,Z6865,Z2986,Z2986⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4412 u90 90),Z7716,(R (R Z405 u70 70) u88 88)⟩,⟨Z1390,(R Z5517 u90 90),Z1390,Z1390⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6350 u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3225,(R Z7012 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),(R Z4704 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5730 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6547,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,Z7156,Z3392,Z3392⟩⟩,⟨⟨Z963,Z4877,Z963,Z963⟩,⟨(R Z1920 u102 102),Z5865,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6737,Z2750,Z2750⟩,⟨Z3649,Z7325,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4018,Z7589,(R u100 Z177 100)⟩,⟨Z1248,(R Z5424 u90 90),Z1248,Z1248⟩,⟨Z2135,Z6128,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6903 u70 70) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4472,Z7765,Z459⟩,⟨(R u12 Z1410 12),(R Z5562 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2338,Z6402,Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z7046,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4773,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),(R Z5750 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z7208 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z987,(R Z4899 u124 124),Z987,Z987⟩,⟨(R u38 Z1938 38),(R Z5974 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2834 127),Z6756,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7399 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7504 u88 88),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),(R Z5232 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,(R Z6035 u70 70),Z2016,Z2016⟩,⟨(R u116 Z2896 116),Z6807,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4244,Z7648,(R u15 Z320 15)⟩,⟨Z1298,Z5460,Z1298,Z1298⟩,⟨Z2169,Z6186,Z2169,Z2169⟩,⟨(R u127 Z3165 127),(R (R Z6955 u70 70) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4550,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1479,(R (R Z5584 u90 90) u124 124),Z1479,Z1479⟩,⟨(R u78 Z2381 78),Z6466,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u63 Z3271 63),Z7100,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4812,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5834,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6694,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,Z7241,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7530 u88 88),(R u1 Z44 1)⟩,⟨Z1142,(R Z5266 u124 124),Z1142,Z1142⟩,⟨(R u38 Z2046 38),(R Z6062 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),Z6841,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z372,(R Z4370 u90 90),Z7683,Z372⟩,⟨Z1356,Z5498,Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R Z6982 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z710 78),(R Z4668 u124 124),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1530,Z5662,Z1530,Z1530⟩,⟨Z2454,Z6507,Z2454,Z2454⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩,⟨⟨Z934,Z4838,Z934,Z934⟩,⟨(R u100 Z1857 100),(R Z5852 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2700,(R Z6723 u70 70),Z2700,Z2700⟩,⟨Z3619,Z7281,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R Z7566 u88 88),(R u65 Z126 65)⟩,⟨Z1191,Z5303,Z1191,Z1191⟩,⟨Z2108,(R Z6095 u70 70),Z2108,Z2108⟩,⟨Z3008,Z6879,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z420 1),(R Z4420 u90 90),Z7734,(R u1 Z420 1)⟩,⟨Z1395,(R Z5525 u90 90),Z1395,Z1395⟩,⟨Z2295,(R Z6360 u88 88),Z2295,Z2295⟩,⟨Z3229,(R Z7018 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z741 15),(R Z4716 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5735,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6562,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,Z7172,Z3412,Z3412⟩⟩,⟨⟨Z967,Z4882,Z967,Z967⟩,⟨(R u38 Z1926 38),(R Z5871 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u86 Z2783 86),Z6741,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3665,Z7335,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4034,Z7595,(R u100 Z186 100)⟩,⟨Z1277,(R (R Z5429 u90 90) u124 124),Z1277,Z1277⟩,⟨(R u44 Z2139 44),Z6136,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3062 127),(R Z6909 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4502,Z7796,(R u78 Z503 78)⟩,⟨(R u12 Z1414 12),(R Z5566 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2344,Z6411,Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7057,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4779,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5818,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6622,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7214 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1004,(R Z4903 u124 124),Z1004,Z1004⟩,⟨(R u38 Z1942 38),Z5982,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6763,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,Z7413,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R Z7510 u88 88),(R u65 Z30 65)⟩,⟨(R u86 Z1107 86),(R Z5245 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2027,(R Z6043 u70 70),Z2027,Z2027⟩,⟨(R Z2909 u88 88),Z6817,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,Z7658,(R u79 Z335 79)⟩,⟨Z1302,Z5481,Z1302,Z1302⟩,⟨Z2179,Z6194,Z2179,Z2179⟩,⟨Z3187,(R Z6961 u70 70),Z3187,Z3187⟩⟩,⟨⟨(R u15 Z634 15),Z4630,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R Z5606 u124 124),Z1495,Z1495⟩,⟨(R u78 Z2390 78),Z6472,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3292 127),Z7108,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4818 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),Z5838,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6699,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3575,Z7250,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7539 u88 88),(R u65 Z65 65)⟩,⟨Z1167,Z5289,Z1167,Z1167⟩,⟨(R u100 Z2063 100),(R Z6070 u70 70),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2965,Z6847,Z2965,Z2965⟩⟩,⟨⟨Z379,(R Z4392 u90 90),Z7690,Z379⟩,⟨Z1369,Z5503,Z1369,Z1369⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨Z3215,(R Z6991 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4682,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5700 u124 124),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2495,Z6534,Z2495,Z2495⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩,⟨⟨Z940,Z4852,Z940,Z940⟩,⟨Z1871,Z5857,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6729 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R Z7293 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z3982,Z7576,Z139⟩,⟨Z1201,(R Z5308 u124 124),Z1201,Z1201⟩,⟨Z2115,(R Z6100 u70 70),Z2115,Z2115⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6888 u70 70),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4444,Z7747,(R u65 Z440 65)⟩,⟨(R u12 Z1400 12),(R Z5534 u90 90),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2312,(R Z6370 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z7033 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4724 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u113 Z2529 113),Z6567,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7186,Z3460,Z3460⟩⟩,⟨⟨Z972,Z4888,Z972,Z972⟩,⟨(R u38 Z1930 38),(R Z5955 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2797 86),Z6747,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3675,Z7355,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4042 u124 124),Z7611,(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),Z5439,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,Z6144,Z2145,Z2145⟩,⟨Z3124,(R Z6916 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4524,Z7802,(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5570 u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u38 Z2350 38),Z6428,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3258 127),(R Z7082 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4783,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5822,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6631,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3521,Z7219,Z3521,Z3521⟩⟩,⟨⟨(R u116 Z1011 116),Z5211,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1948 38),Z5991,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,Z7433,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30327 ok30327)
