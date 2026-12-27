import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 118759201636402) (lf 57349)) (node (lf 86441664369572614215221262) (lf 131948912312387) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 8855301948771138011194) (lf 15906463941) (lf 15906463941)) (node (lf 1657395039200706664) (lf 8559919828922833928200) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 84122371432583) (lf 3252619) (lf 9003002015344788996178) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 79171280338960) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 113256140800078) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024313) (lf 909804095509135372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1187983) (lf 878304192388087836) (lf 1187983) (lf 1187983)) (node (lf 855784546461073558) (lf 1080947480969510936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 118757188206612) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188949) (lf 1135014320964337722) (lf 31338296188949) (lf 31338296188949)) (node (lf 15369576645) (lf 9298239962830412316700) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 1004411580500721714) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 134153572876324) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3424597) (lf 118760543928376) (lf 1204359)) (node (lf 2214830105) (lf 684626314640162832) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339946054) (lf 8043681241621995257920) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 6272640657369000624136) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 6715317487938654404632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1117012018962432152) (lf 1135026961187029076) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153058410180968664) (lf 765688906225369100) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 7379481341585722294300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 1062930883168428052) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 909834886801080340) (lf 8658067553) (lf 8658067553))) (node (node (lf 972865490711117960) (lf 1116998271643877440) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8486466157489772093634) (lf 9298023799943902789678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175145161) (lf 122610312052828) (lf 16175145161) (lf 16175145161)) (node (lf 3260711) (lf 1098999263142838308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 990900782826750022) (lf 10000343173)) (node (lf 303139) (lf 783705505637187600) (lf 303139) (lf 303139)) (node (lf 131955221397648) (lf 1135012667535818816) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434676557187077582389332) (lf 891820487486259208) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 900827137522073616) (lf 10537246853) (lf 10537246853)) (node (lf 1974465) (lf 9150368770466037219352) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029675210) (lf 1135043453861691488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1044912086343680012) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 1080971124630487086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532061) (lf 7379562406379015110684) (lf 1532061) (lf 1532061)) (node (lf 7852597349) (lf 111057050353700) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 91263223513124) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502125705) (lf 9150666020136072118318) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 122610043666506) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 8707755006783841157158) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1062970471492714588) (lf 11208351879)) (node (lf 12282290311) (lf 864770298930003984) (lf 12282290311) (lf 12282290311)) (node (lf 64327672045651) (lf 981894675970031688) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 666609713080860684) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 16443138197) (lf 864774697781821464) (lf 16443138197) (lf 16443138197)) (node (lf 12839492374438441861204) (lf 105012755988492) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 8707809035685718540300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691175955) (lf 1135007172595253302) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 927827291588378652) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 107763280371750) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 1062947375842476068) (lf 3375377) (lf 3375377))) (node (node (lf 14832378013) (lf 138549404860500) (lf 14832378013) (lf 14832378013)) (node (lf 12175328513094792527882) (lf 981884780365381686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 1062970465587028060) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 990899681570291754) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 8560199075189475590194) (lf 548869)) (node (lf 1564833) (lf 138551552344160) (lf 1564833) (lf 1564833)) (node (lf 1941701) (lf 900822186498523194) (lf 1941701) (lf 1941701)) (node (lf 1974511) (lf 6272559592575707807752) (lf 1974511) (lf 1974511))) (node (node (lf 10268778629) (lf 3506553) (lf 1062970472834891868) (lf 10268778629)) (node (lf 2885984269) (lf 963849491537641488) (lf 2885984269) (lf 2885984269)) (node (lf 8191327264458147414166) (lf 963883576398102606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417144) (lf 1044912086343516172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805715085) (lf 927831143905607708) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 8855401009271242670104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1062954524816015372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1098959680723779604) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 927847087293972544) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 7084387489496965791790) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 122608834625592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 118760812396580) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1062960569982206008) (lf 1597579)) (node (lf 2214797329) (lf 6420169578360718196752) (lf 2214797329) (lf 2214797329)) (node (lf 16040714439) (lf 9298059838636526469184) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 765686707202113544) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 107214866432035) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 702645111196188696) (lf 16040452267) (lf 16040452267)) (node (lf 67626206978123) (lf 1117024657037197396) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 972870987395973132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 8855220867485170778140) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 91265840758820) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 1044942875622440980) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959660571) (lf 109964249694280) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 9150485876150976970798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 129755526979692) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 6567806593440074252326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 1044946177378549834) (lf 13221666949)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 47834460741651) (lf 981890278326222912) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 990899679288590344) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973575) (lf 107212048072720) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 819738700702728216) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 74773166325768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 945863683283238924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046451145187332) (lf 837769597188259894) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072769) (lf 864776896805077020) (lf 2072769) (lf 2072769)) (node (lf 7852564517) (lf 14496292900) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 801734195516096548) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 1080977171206242382) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490495625) (lf 7379562420672666271798) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408036) (lf 1004423677276291154) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 1062968270456193062) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1099008064604766316) (lf 13356032135)) (node (lf 1908903) (lf 9150449830861283524624) (lf 1908903) (lf 1908903)) (node (lf 1531274456545771540) (lf 1135017065582329928) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130775) (lf 7748299120674179547148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 878307490654584856) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 7600959361861928157208) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 860280996711710732) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 1062968268711362572) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893319) (lf 900827140340645946) (lf 10268893319) (lf 10268893319)) (node (lf 1441222253865320480) (lf 85768350105628) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577798375) (lf 122610043371558) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 14495973412) (lf 3490065) (lf 3490065))) (node (node (lf 14832345229) (lf 117660831187030) (lf 14832345229) (lf 14832345229)) (node (lf 15772278987) (lf 1135007169977679926) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1062977070374420584) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 8707755008982864412714) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 108864805060664) (lf 286739)) (node (lf 1564827) (lf 1135043456478969976) (lf 1564827) (lf 1564827)) (node (lf 1941645) (lf 1116994970223018042) (lf 1941645) (lf 1941645)) (node (lf 1974509) (lf 74770549080072) (lf 1974509) (lf 1974509))) (node (node (lf 13490135177) (lf 3375485) (lf 8707908158857985982556) (lf 13490135177)) (node (lf 164933992267812) (lf 9298140877041540218896) (lf 164933992267812) (lf 164933992267812)) (node (lf 136903762043081) (lf 1117005965339394126) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283625) (lf 882796795825274892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319057) (lf 963877533110681628) (lf 1319057) (lf 1319057)) (node (lf 66524816023577) (lf 1080947480969609240) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 1004393986301149204) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 882798995385434132) (lf 2023663) (lf 2023663))) (node (node (lf 119307817394325) (lf 963875884313002048) (lf 119307817394325) (lf 119307817394325)) (node (lf 98531217821735768226848834) (lf 9297996778346138517550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 122608835657798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 1062964968028782628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3490139) (lf 127557845188664) (lf 1089541)) (node (lf 6509830161) (lf 702640712344371216) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 927847082797678656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 8560054936911655288840) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 6715398552731947221016) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072629275) (lf 1135024762163822678) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 801717703244398604) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 927848737299611694) (lf 14161436819) (lf 14161436819)) (node (lf 16845856923) (lf 7379517370382741323804) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 122606955348004) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 972892978165727252) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1080973872671359048) (lf 10537361547) (lf 10537361547)) (node (lf 13490512069) (lf 95663954755630) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 134155385471092) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 8707664934791293583398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 1044950575425060946) (lf 4764803079)) (node (lf 56628540137479) (lf 8855256889685120040976) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438020456222074355730) (lf 1080969471202164800) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 8117513223126915891208) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239495) (lf 89619862126608) (lf 3154239495) (lf 3154239495)) (node (lf 12550856883) (lf 7084387477402337886232) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 122608700948488) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675347548) (lf 1062957273595084812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86321931657349) (lf 900827140072210486) (lf 86321931657349) (lf 86321931657349)) (node (lf 532543) (lf 7600959364060951412764) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 127550328922148) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 945849385739436068) (lf 3482023) (lf 3482023))) (node (node (lf 10478164982626875768844) (lf 117660831105108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15638143177) (lf 8855301946572114755638) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399416036) (lf 1099000918718709842) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211577) (lf 882803394908405802) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 1062968272603676742) (lf 13745036271621)) (node (lf 1400875) (lf 900799096754339856) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 9298140907827865796680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 8707529812508821061644) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 107212585041944) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 9150485864056349065240) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297944732) (lf 1004411577950584844) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 9003001976861882023948) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 963856088607408156) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 107763548807210) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 134148203675684) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 119857706958938) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 1080963973644025910) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 630578717038575624) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 8707809052178392956970) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 120959433146424) (lf 1204357)) (node (lf 1826967) (lf 6715299469142098378768) (lf 1826967) (lf 1826967)) (node (lf 1062970471896088716) (lf 9150666026733141884986) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1990771) (lf 990866690986508296) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 3473789) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354006221000) (lf 117654187327572) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284712) (lf 8560036924712169029644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570207763) (lf 107212853477404) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058732695576) (lf 9298239960631389061144) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843811) (lf 1004413777510744084) (lf 843811) (lf 843811)) (node (lf 1958079) (lf 107762072092692) (lf 1958079) (lf 1958079))) (node (node (lf 7969714099905612644488) (lf 105564055797824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 98531217821735768159698950) (lf 7896071250339426730030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 122609640964178) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 129756868476964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1062977062656868408) (lf 1409392645)) (node (lf 12953329821) (lf 9297861653864642740240) (lf 12953329821) (lf 12953329821)) (node (lf 16174932169) (lf 981890277923520576) (lf 16174932169) (lf 16174932169)) (node (lf 68727329415253) (lf 9002812823478508863496) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974447) (lf 7600842268271616311320) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 1135026961187078234) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 107761535221772) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190509587) (lf 981891932828155950) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 7379535384781250838556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 13154115620) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 8707854076080038838292) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 1117002671837872200) (lf 14698111123) (lf 14698111123)) (node (lf 14564270279) (lf 963865984212058158) (lf 14564270279) (lf 14564270279)) (node (lf 16040943819) (lf 1062958370959122502) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 945863685028069414) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 127557845942376) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 8855274904083629555728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 9298239982621621616704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 8707854069482969071624) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 1116999919636250640) (lf 11745239183) (lf 11745239183)) (node (lf 16308986035) (lf 9297996766251510611992) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 1044909887320743944) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 8707754992490189996044) (lf 16980599029) (lf 16980599029))) (node (node (lf 702645114753925252) (lf 100066497658934) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581247) (lf 8855337961075482624028) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 134148203995172) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1098971775351734308) (lf 3260681) (lf 3260681))) (node (node (lf 14832345243) (lf 13087014996) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 129756868477023) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 1044928579018096682) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3178869) (lf 9003074068540780544074) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 927820694518611984) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748119) (lf 9150666034429723279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 801717702841630732) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 878297595318222876) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730988573316399126) (lf 8855364980474223640600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778327) (lf 118760074739724) (lf 778327) (lf 778327)) (node (lf 974959) (lf 765693303332306964) (lf 974959) (lf 974959))) (node (node (lf 7896026202252887867526) (lf 1080971125435793466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 1080949679992864796) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062954526829281322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 14497120292) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 1135026963804553306) (lf 188431) (lf 188431)) (node (lf 1810635) (lf 9298276005921082507318) (lf 1810635) (lf 1810635)) (node (lf 13577380161132323242088) (lf 630578718380752904) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 8707854088174666743850) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 118760410595378) (lf 90117)) (node (lf 1319067) (lf 131954482479200) (lf 1319067) (lf 1319067)) (node (lf 14832722061) (lf 9150449853951027707962) (lf 14832722061) (lf 14832722061)) (node (lf 132507192107241) (lf 8707493781512778776584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268778631) (lf 3408249) (lf 8707908153360427843666) (lf 10268778631)) (node (lf 1053937981793255562) (lf 1080943082922999824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 1080977167783460942) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 945832893064970252) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520417976457) (lf 864780749122306076) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161190) (lf 1116976278525345816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585337444088922204) (lf 1044912086343737356) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105583) (lf 990873288056274964) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 900825483422728227) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490495621) (lf 9298275991627431346204) (lf 13490495621) (lf 13490495621)) (node (lf 62129454227529) (lf 1004418177570586674) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 118760543928356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3359063) (lf 1062958370958917688) (lf 1597575)) (node (lf 2214830097) (lf 8855121781696298680336) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 900825485033406528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 882796795556839432) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 7084252369413516525592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136354006106264) (lf 131948912312404) (lf 136354006106264) (lf 136354006106264)) (node (lf 2056315) (lf 882798994848563212) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 7600842270470639566876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 1062972117538930708) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 945863683820109844) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 7600959373956556062766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016073) (lf 127556503011423) (lf 16712016073) (lf 16712016073)) (node (lf 3309863) (lf 1062977062656868388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1062958376864809030) (lf 13221568645)) (node (lf 319523) (lf 783705506442493968) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 963875879816708160) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 909834885995773960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 927831143100301328) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1974417) (lf 9297942723055982067736) (lf 1974417) (lf 1974417)) (node (lf 8191345281055680184474) (lf 9298276037806919712880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 1062926485121597452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046451145187346) (lf 1116999921649516590) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2072763) (lf 7600923335263932383260) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 115455096930340) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 107763279904804) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1044957722653294666) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 8560199068592405823526) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1098999268511744092) (lf 13355835527)) (node (lf 15503646887) (lf 7896071233846752313360) (lf 15503646887) (lf 15503646887)) (node (lf 51132995624981) (lf 109957605916744) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 13892706439) (lf 13892706439)) (node (lf 2007189) (lf 8855301930079440338968) (lf 2007189) (lf 2007189)) (node (lf 12839366271999406669852) (lf 76972189581324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050869) (lf 9002956940865608237068) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838659603) (lf 1135014320695902262) (lf 5838659603) (lf 5838659603)) (node (lf 1441187619047669792) (lf 9298086840443081441308) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986798631) (lf 122608701194278) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 13153796132) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 138551552344148) (lf 10537312397) (lf 10537312397)) (node (lf 12175328519691862294538) (lf 100062001266742) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 1062972122370768988) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 1044942877098836010) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 8117513246216660074546) (lf 90119)) (node (lf 1826977) (lf 1117024662070427760) (lf 1826977) (lf 1826977)) (node (lf 1613965) (lf 8855337977568157040698) (lf 1613965) (lf 1613965)) (node (lf 16175177961) (lf 882786899952041992) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490004101) (lf 3539321) (lf 1098999269853921372) (lf 13490004101)) (node (lf 7315218469) (lf 9298122862643030704144) (lf 7315218469) (lf 7315218469)) (node (lf 9076798002144061571222) (lf 981897974907617358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 1062926485121433612) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187981) (lf 927848736091652124) (lf 1187981) (lf 1187981)) (node (lf 35737953558553) (lf 981868288093667352) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088922144) (lf 1062926485121916940) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 882796796362145812) (lf 2056431) (lf 2056431))) (node (node (lf 119307280507029) (lf 927848738507571264) (lf 119307280507029) (lf 119307280507029)) (node (lf 47834058006599) (lf 8043618181331607306286) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 14497079352) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 1044946171204288548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3490135) (lf 118761349333048) (lf 1335443)) (node (lf 4362346521) (lf 6862891436130552741904) (lf 4362346521) (lf 4362346521)) (node (lf 13893165199) (lf 927847081992372288) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 882798994580127752) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 107215269134371) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 8855139800492854706200) (lf 11745419407) (lf 11745419407)) (node (lf 51133398212635) (lf 1135039055815114836) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 8117333081340843999244) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 9150368772665060474908) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 122606686879780) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 1098986071150985236) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 981894683016511560) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 9298059828740921819182) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 129755526299743) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 765703199876530214) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 1098989372907094090) (lf 882786900221427845)) (node (lf 1466531) (lf 7379517363785671557136) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 8855419045659984740416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 1062957273326649352) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 3154255887) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 819738701508034584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 122604673597448) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 118760410284044) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86321931657363) (lf 878304194132918326) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980123805) (lf 8855301932278463594524) (lf 16980123805) (lf 16980123805)) (node (lf 15906709733) (lf 14967046180) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 93462246801444) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 1080977173353726030) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128107668906181) (lf 7600923349557583544374) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 1044957723190165586) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 8707854085975643488294) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 8707809067571555745862) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 9298023783451228373008) (lf 15637733513) (lf 15637733513)) (node (lf 1761367) (lf 963880277863219272) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 972858892767887372) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 900803493995544600) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853149) (lf 107764958461964) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 1098997065730392076) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 1581217) (lf 1080949679992766492) (lf 1581217) (lf 1581217)) (node (lf 15638257863) (lf 1062954526560845862) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 120952453529636) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893197963) (lf 963870382258569270) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 1099005867393450088) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 8560199070791429079082) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 111063828348984) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1135043458626453624) (lf 1826971) (lf 1826971)) (node (lf 15906611397) (lf 1080966172667281466) (lf 15906611397) (lf 15906611397)) (node (lf 17248952553) (lf 107761266622472) (lf 17248952553) (lf 17248952553))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 9003074078436385194076) (lf 7379382255801213173892)) (node (lf 164933992267788) (lf 1080943082923098128) (lf 164933992267788) (lf 164933992267788)) (node (lf 119311441666201) (lf 1135020364117311566) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956283609) (lf 7305658327697637818380) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 981874339434151964) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 1116976278525444120) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 827427) (lf 107762072412180) (lf 827427) (lf 827427)) (node (lf 2023647) (lf 8117333085738890510356) (lf 2023647) (lf 2023647))) (node (node (lf 119307280490633) (lf 963877535526600768) (lf 119307280490633) (lf 119307280490633)) (node (lf 98530627489893313900199942) (lf 7379562416274619760686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 111063828521034) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 1098993765584617508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539291) (lf 129756868476984) (lf 872488965)) (node (lf 6510092321) (lf 702640713149677584) (lf 6510092321) (lf 6510092321)) (node (lf 1695945) (lf 8855365002464456196160) (lf 1695945) (lf 1695945)) (node (lf 9224480056519836713138) (lf 8707628889501600137224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946263563) (lf 783715955024183312) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 6862972505321892069400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 9150666042126304673878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 882803392895139852) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 95668451049518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 819740899725983772) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 122607492284452) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 8707809040083765051412) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 119310502125765) (lf 1080959575597416494) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 107763280052262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1062964973934575698) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 9150404794865009737744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 133605361377491) (lf 1116998268757999680) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 8707809033486695284744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 107212048171024) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 837753099212242968) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 891787499385962504) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 1098986070614114316) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537345173) (lf 927848737836482614) (lf 10537345173) (lf 10537345173)) (node (lf 516155) (lf 900805693018800156) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 127558314950692) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 118758664650788) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 119857706909780) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270217) (lf 9298023804341949300790) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 122610312216668) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 8560090984400371990570) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 8707854103567829532742) (lf 40133315338245)) (node (lf 3959808043) (lf 8855337954478412857360) (lf 3959808043) (lf 3959808043)) (node (lf 12618104422856248573974) (lf 1080973869248675912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 1080971123154092056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 9298059816646293913624) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 909804096918732812) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 8707908114877520871436) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 102265520914490) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 981870487116922908) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 122608701227050) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 108864805060644) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 119859854442586) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 1116992771199860790) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 6124949611188743929864) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 990910676686569514) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 127556503011384) (lf 1335429)) (node (lf 1826959) (lf 6862873421732043227152) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 7600959383852160712768) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1044909887320260616) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033287691) (lf 3506557) (lf 5033287691) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 9298239956233342550032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311374549144) (lf 119853210615892) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153058410315284696) (lf 8707610877302113878028) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422773267) (lf 1080953531236483100) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 9298275989428408090648) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 118757188370452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972865490711134356) (lf 107215269396544) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 118210990497927) (lf 864786792409727022) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 14497120351) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 134154915053604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1099008059235991608) (lf 2483134469)) (node (lf 10805780625) (lf 6862972500923845558288) (lf 10805780625) (lf 10805780625)) (node (lf 1974473) (lf 105559559405632) (lf 1974473) (lf 1974473)) (node (lf 68727597867109) (lf 107761266786312) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940491) (lf 878304191582781456) (lf 9731940491) (lf 9731940491)) (node (lf 16174817455) (lf 783709903683698712) (lf 16174817455) (lf 16174817455)) (node (lf 121510733439131) (lf 9298276025712291807322) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 945832893065134092) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 95668451147822) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581243) (lf 837755298235498524) (lf 1581243) (lf 1581243)) (node (lf 8929278100447367282850) (lf 14966882340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344281792) (lf 8707908119275567382548) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 15638012103) (lf 1080959575597514798) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1062972120894373958) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 118760410497062) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 129756869197932) (lf 10134560903)) (node (lf 12282355879) (lf 9297996761853464100880) (lf 12282355879) (lf 12282355879)) (node (lf 1089988771729391762) (lf 9298276011418640646208) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 9003001974662858768392) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 1134986279256350736) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 7379562404179991855128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 1062924286098661384) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599021) (lf 8560199054298754662412) (lf 16980599021) (lf 16980599021))) (node (node (lf 1237015) (lf 107214598307894) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 9150485866255372320796) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1004400584578973734) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 107764085309476) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 131952334995540) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 9298059833138968330294) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 129757339123820) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 1062942977796014122) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3277173) (lf 990910679370924114) (lf 9740205143286557491204)) (node (lf 129205167055019) (lf 8855364976076177129488) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415303) (lf 9298239987019668127816) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 76969572335628) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 118756651819020) (lf 778319) (lf 778319)) (node (lf 974943) (lf 81367618846740) (lf 974943) (lf 974943))) (node (node (lf 1253401) (lf 1116994973108994106) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 1116978477548699676) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1062972119015325738) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 120959433146404) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 1135026965952036954) (lf 778263) (lf 778263)) (node (lf 1941707) (lf 7379562422871689527354) (lf 1941707) (lf 1941707)) (node (lf 1657386792662171752) (lf 882782501905465352) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293511) (lf 9003001993354556440618) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 990899682107162674) (lf 155653)) (node (lf 1319063) (lf 136352529055840) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 9298023806540972556346) (lf 15906463885) (lf 15906463885)) (node (lf 16175194349) (lf 9002641686692668473352) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187370119) (lf 3424633) (lf 9003074072938827055186) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 1116971880478834704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116066455) (lf 1117005965339295822) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 118756651335692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731940489) (lf 878307490923020316) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161174) (lf 1134990677303263256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348640) (lf 1044912086343999500) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105567) (lf 1044916484390027284) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598996) (lf 900825483422752832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15369543813) (lf 7084369475098456277038) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642313) (lf 13154115640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 1044943972181000228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3408215) (lf 118760812396600) (lf 1204363)) (node (lf 4362346525) (lf 9150269686876188377104) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 8855337980866691924032) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 7748380183268449107976) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 702645110390882328) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 136347495694420) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 7305676342096147333132) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 783712102706954268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 118760410349588) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 1135012670153392192) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 900815588623450158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 127558315704424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326247) (lf 1099005860212703268) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1098987173883838534) (lf 10000375941)) (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 8855401031261475225664) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 945863683014803464) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1171471) (lf 927848735286345744) (lf 1171471) (lf 1171471)) (node (lf 131954281660560) (lf 7379517368183718068248) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029675162) (lf 122608834625599) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1098955282677432332) (lf 2072701) (lf 2072701))) (node (node (lf 10182981044251920580612) (lf 1135002774548742190) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980074653) (lf 864776895999770652) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 122609640030244) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 118758396182564) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 113260637192270) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270277) (lf 9298276001523035996206) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1062960569982378058) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 8707809049979369701414) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 1062977068562481256) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 864770299735310352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 1080973869248577608) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 666609714423037964) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 878304192119652376) (lf 13892968591) (lf 13892968591)) (node (lf 16376021140) (lf 9150449835259330035736) (lf 16376021140) (lf 16376021140)) (node (lf 12839492374438441861148) (lf 860278797688422412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050861) (lf 990910674673303564) (lf 17249050861) (lf 17249050861))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320504) (lf 963856087936303132) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 111055640920100) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 1080963973643927606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 1062957275608350762) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 1062968271261499442) (lf 155655)) (node (lf 1269911) (lf 1135039058432458864) (lf 1269911) (lf 1269911)) (node (lf 1941725) (lf 927843784262795322) (lf 1941725) (lf 1941725)) (node (lf 16175177961) (lf 8707529810309797806088) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268844169) (lf 3187075) (lf 1062977069904658536) (lf 10268844169)) (node (lf 7315218445) (lf 981863890047156240) (lf 7315218445) (lf 7315218445)) (node (lf 9076798002144061472918) (lf 8855419053356566134862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 1098955282677268492) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10805715081) (lf 89620667334684) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 8855419023669752184856) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 8707610881700160389140) (lf 2056415) (lf 2056415))) (node (node (lf 119307280507017) (lf 105564055699520) (lf 119307280507017) (lf 119307280507017)) (node (lf 56630151028807) (lf 837765194645454894) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044872) (lf 14967046200) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 990907372917112868) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1062964968028782648) (lf 1597587)) (node (lf 6509830169) (lf 7084252365015470014480) (lf 6509830169) (lf 6509830169)) (node (lf 16040714383) (lf 7896134310629814681664) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 972870987127537672) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 9150287705672744402968) (lf 16040452263) (lf 16040452263)) (node (lf 67626072694859) (lf 1135043453861691476) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332411) (lf 8560054939110678544396) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 9297942725255005323292) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 105014769303588) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 8707754996888236507156) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 109962102308936) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 927837187193028654) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 129757338959980) (lf 7449960491) (lf 7449960491)) (node (lf 3375405) (lf 882798996593393702) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3195235) (lf 118761350266962) (lf 1105927)) (node (lf 1315106069256880132) (lf 819734302656217104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438002440724053245970) (lf 9150566950839874437184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 1098986070345678856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 8855256894083166552088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 1004393985495842824) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619420) (lf 990899679557025804) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268876947) (lf 864791194952532022) (lf 10268876947) (lf 10268876947)) (node (lf 2072733) (lf 9150449837458353291292) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 107763548373028) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875817996) (lf 1117005970372755534) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502109321) (lf 864791189650931766) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517101) (lf 1062964968028889170) (lf 16980517101) (lf 16980517101)) (node (lf 3522871) (lf 9003074048749571244070) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3408241) (lf 9002956972751445442630) (lf 1122313)) (node (lf 1908873) (lf 900799095949033488) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248672326) (lf 981894676372734024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 8117234002149041668108) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143082815497) (lf 981891931351760920) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772698647) (lf 900803494800850968) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766813) (lf 107761535541260) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 8560280119092047478796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429659287) (lf 107214866645050) (lf 14429659287) (lf 14429659287)) (node (lf 2105537) (lf 1116978477548601372) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 127550328602660) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 15772377291) (lf 8855401025763917086774) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 1099008059235991647) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 972892979642122282) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 115461874925624) (lf 1106053)) (node (lf 1237135) (lf 5756068777307456864272) (lf 1237135) (lf 1237135)) (node (lf 14832672909) (lf 1116994970223116346) (lf 14832672909) (lf 14832672909)) (node (lf 1974505) (lf 909801896485879816) (lf 1974505) (lf 1974505))) (node (node (lf 1812045835) (lf 3416479) (lf 9003074085033454960744) (lf 1812045835)) (node (lf 164933992218636) (lf 1116971880478933008) (lf 164933992218636) (lf 164933992218636)) (node (lf 136903762043033) (lf 9150666037728258162766) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 7748380185467472363532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675923) (lf 981891931620196380) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732695606) (lf 1134990677303361560) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876647) (lf 122608701046804) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 8560054943508725055508) (lf 2023615) (lf 2023615))) (node (node (lf 119307817394313) (lf 981890282822516800) (lf 119307817394313) (lf 119307817394313)) (node (lf 98531217785703672605851654) (lf 7600923345159537033262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 122609104093258) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 120960775323684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 134154915053624) (lf 1409359877)) (node (lf 10805813401) (lf 8855139796094808195088) (lf 10805813401) (lf 10805813401)) (node (lf 1974479) (lf 9150512907644345892928) (lf 1974479) (lf 1974479)) (node (lf 2007157) (lf 9002776794681489833992) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 878297594512916496) (lf 1946296333) (lf 1946296333)) (node (lf 1581231) (lf 7084333434206809341976) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357895706) (lf 1080983764853325914) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 972875385442549772) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 107214061338670) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 14965735460) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 990910675210174484) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698127515) (lf 1117002666804314147) (lf 14698127515) (lf 14698127515)) (node (lf 128106595147973) (lf 1116988373153251374) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 122610043633734) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 118758396330022) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 1098993770953605202) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 9297978747454954586128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410953375891) (lf 1135012667535917120) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 9002956938666584981512) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 837753100017549336) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 1004411577682149384) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 972886380558991372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876933) (lf 107214598209590) (lf 10268876933) (lf 10268876933)) (node (lf 516151) (lf 8043681221830785957916) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 129755190755364) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 990885382684229668) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 119859854393428) (lf 10537361557) (lf 10537361557)) (node (lf 128107668906121) (lf 900819986669961270) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211051) (lf 127558315868264) (lf 7584211051) (lf 7584211051)) (node (lf 3309881) (lf 107763548487722) (lf 3309881) (lf 3309881)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 9002956974950468698186) (lf 40133852274697)) (node (lf 58827831894059) (lf 9150485859658302554128) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 1117002666804510792) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 747674506507878412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 1135014318682636312) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 927825091759816728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 9003056020057410568204) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 107214866743354) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 9150566931048665137180) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 118760074985514) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 111063828348964) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 1080983770423492698) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 1135007169977778230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 6272523563778688778248) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 1044953872215113770) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 129755526299704) (lf 1597573)) (node (lf 8191210140627507527822) (lf 7084234350616960499728) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 900825484228100160) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1062924286098178056) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 3539325) (lf 5033385995) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 9298275985030361579536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136354006220952) (lf 1080983764853276756) (lf 136354006220952) (lf 136354006220952)) (node (lf 1121531563521933528) (lf 9002758782482003574796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570256915) (lf 1080971123422527516) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949035) (lf 6862972507520915324956) (lf 67623924949035) (lf 67623924949035)) (node (lf 942115) (lf 122610043224084) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 1062930883168108564) (lf 8658067577) (lf 8658067577))) (node (node (lf 972861642219094152) (lf 1080969474624847936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 14967046340) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 1044956066809085988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 945864786552963142) (lf 2483200005)) (node (lf 12953329817) (lf 7084333429808762830864) (lf 12953329817) (lf 12953329817)) (node (lf 1646737) (lf 1080969471202066496) (lf 1646737) (lf 1646737)) (node (lf 68727597867093) (lf 990866690986672136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 864780748316999696) (lf 10537246859) (lf 10537246859)) (node (lf 16174669969) (lf 783709904489005080) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855819) (lf 1117024657037197408) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 118756651499532) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509573) (lf 107214061436974) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953542813) (lf 837755299040804892) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 108858027065380) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 9003074038853966594068) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 113260637093966) (lf 14698111115) (lf 14698111115)) (node (lf 13490512009) (lf 1116988373153349678) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 1099000917913403462) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 1062957275339915302) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 134154915709044) (lf 11208302727)) (node (lf 11745419399) (lf 7379562399781945344016) (lf 11745419399) (lf 11745419399)) (node (lf 1089990970752647314) (lf 927851480844189768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 11745222795) (lf 11745222795)) (node (lf 1466517) (lf 7600923333064909127704) (lf 1466517) (lf 1466517)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 8117513225325939146764) (lf 16980599005) (lf 16980599005))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 9298059818845317169180) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 122606687027238) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 118759201587236) (lf 3326217) (lf 3326217))) (node (node (lf 10805813397) (lf 131954482479188) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519692063694914) (lf 7896134305132256542774) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 134155385634932) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 891820489767960618) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205143287027277830) (lf 3309941) (lf 1098997070428012626) (lf 9740205143287027277830)) (node (lf 129204361715851) (lf 9298086833846011674640) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441649815) (lf 9298276015816687157320) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122617) (lf 107761535057932) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 981868287690965016) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 122610043158540) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 107762071928852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759301653) (lf 1116999922454822970) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 1134992876326617116) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 107764085678130) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 127556503011364) (lf 3375389) (lf 3375389))) (node (node (lf 516111) (lf 131948912312355) (lf 516111) (lf 516111)) (node (lf 1663117) (lf 7600923351756606799930) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723052) (lf 972854494452875272) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342663) (lf 8707908131370195288106) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1062957276145221682) (lf 286725)) (node (lf 1319055) (lf 138549404860512) (lf 1319055) (lf 1319055)) (node (lf 1810629) (lf 900822185693216826) (lf 1810629) (lf 1810629)) (node (lf 16175194345) (lf 666607514057605128) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490004103) (lf 3449251) (lf 1044956074325377116) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 1134986279256752144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 1135020364117213262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 990868890009763852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940489) (lf 900827138327379996) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 963853889584152600) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 1044957718492545036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1062930883167944724) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 900827140743299136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026930679425286276) (lf 9150404811357684154414) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044900) (lf 14966882360) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1062958370958917668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1044946171204288568) (lf 1335435)) (node (lf 6509830173) (lf 9297843639466133225488) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 9150485886046581620800) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 6567806576947399835656) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 8043483061248158040088) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 138546787385428) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 7748398199865981878284) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 783712103512260636) (lf 12550824107) (lf 12550824107)) (node (lf 1876163) (lf 105014500835364) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 990899680093896724) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378251) (lf 1135014321366990912) (lf 1946378251) (lf 1946378251)) (node (lf 8486466154191170060422) (lf 900815589428756526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 129755526299711) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 1099008059235991588) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 118760813396042) (lf 13221601413)) (node (lf 1368227) (lf 9297942718657935556624) (lf 1368227) (lf 1368227)) (node (lf 63227757764691) (lf 9298122889031309770816) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724918087124272316500) (lf 118760410251272) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1140973579) (lf 89619862028304) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 7600878297068635340824) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 630578720997998600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 891820487754694668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981046450943836164) (lf 1135014320159031342) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581213) (lf 8043645193033766928412) (lf 1581213) (lf 1581213)) (node (lf 7315693605) (lf 14497079332) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 1062940778772611108) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 113262784675918) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15638012101) (lf 837769592691966006) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 122610043732050) (lf 8389533805) (lf 8389533805)) (node (lf 3326259) (lf 1044953871946678310) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1099005865581510760) (lf 13355901063)) (node (lf 1368201) (lf 8855301925681393827856) (lf 1368201) (lf 1368201)) (node (lf 64327672045589) (lf 1117002666804412488) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 882786900220477452) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 864780748853870616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 9298023787849274884120) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 1004393985764278284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050845) (lf 1044953870201847820) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705568800) (lf 981870486714220572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1004418176765280294) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 115454224302116) (lf 3457297) (lf 3457297))) (node (node (lf 14832345237) (lf 117658683703382) (lf 14832345237) (lf 14832345237)) (node (lf 14698537163) (lf 1116992771199762486) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 1062977062656868447) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 1098986072627380266) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 8707908135768241799218) (lf 155659)) (node (lf 1269903) (lf 1135039060579942512) (lf 1269903) (lf 1269903)) (node (lf 1810573) (lf 102261024522298) (lf 1810573) (lf 1810573)) (node (lf 17248952557) (lf 765686706262540296) (lf 17248952557) (lf 17248952557))) (node (node (lf 13490069641) (lf 3219847) (lf 1099008065946943596) (lf 13490069641)) (node (lf 7315169293) (lf 8855419019271705673744) (lf 7315169293) (lf 7315169293)) (node (lf 9076798001593970114710) (lf 1080977167783559246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 6272640659568023879692) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187977) (lf 107212853379100) (lf 1187977) (lf 1187977)) (node (lf 66524279136281) (lf 9298140881439586730008) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 81370236092436) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 765693304271880212) (lf 2056383) (lf 2056383))) (node (node (lf 88520954912905) (lf 107215269298240) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687948871) (lf 8855274920576303972398) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028488) (lf 108864805265478) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 1044950569250865188) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 120960775323704) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 7379400270195359711248) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 8043708263219759530048) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 8117333079141820743688) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9297861658262689251352) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 1080981565830070358) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 9002776796880513089548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 7084369465202851627036) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 93464864047140) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 8560199058696801173524) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 109964249792584) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 9298086850338686091310) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7181262891) (lf 134153572876383) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 8707628905994274553894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 990907379896516690) (lf 2617319431)) (node (lf 1368103) (lf 819734303461523472) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 9298140903429819285568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 9002920909869565952008) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239499) (lf 981891930814890000) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 9297978751853001097240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 107761267105800) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 1044942875085570060) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312403) (lf 878307492667850806) (lf 10537312403) (lf 10537312403)) (node (lf 138551351525532) (lf 9298023790048298139676) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638241477) (lf 122610311200804) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 891806189405683748) (lf 3416479) (lf 3416479))) (node (node (lf 10478164980977407000588) (lf 1135020368882270286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 864791190456238134) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1098993765584617535) (lf 16980484325) (lf 16980484325)) (node (lf 3178809) (lf 801734195918815274) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 1044953874094161990) (lf 13745036271623)) (node (lf 15570616456) (lf 8043681215233716191248) (lf 15570616456) (lf 15570616456)) (node (lf 12617996332616565440534) (lf 9150566955237920948296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 8559955859918876213260) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 89620398997528) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508519) (lf 8855337958876459368472) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 122608700981260) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 8707854071681992327180) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 12282159251) (lf 12282159251)) (node (lf 17248559265) (lf 1134992876326518812) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 107764958707754) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 129749620293668) (lf 3195157) (lf 3195157))) (node (node (lf 270359) (lf 1135024766928781398) (lf 270359) (lf 270359)) (node (lf 14698504331) (lf 981884780768084022) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 8117513241818613563434) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 14497120312) (lf 1138821)) (node (lf 1564823) (lf 6420151563962208682000) (lf 1564823) (lf 1564823)) (node (lf 15906414733) (lf 1135009369001033786) (lf 15906414733) (lf 15906414733)) (node (lf 2105585) (lf 118756382900232) (lf 2105585) (lf 2105585))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 1134986279256850448) (lf 1433647) (lf 1433647)) (node (lf 136903761928345) (lf 9298239990318203011150) (lf 136903761928345) (lf 136903761928345)) (node (lf 141303956185305) (lf 972868788372684812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422724115) (lf 89620667432988) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262908952) (lf 9150666008041444212760) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942183) (lf 1004411578487455764) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111))) (node (node (lf 720660063086346376) (lf 981891934036115520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217821732469624815622) (lf 864786791604420654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 115461875032146) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 127557845188644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 1062970465587003448) (lf 2483101701)) (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 1695889) (lf 9298086860234290741312) (lf 1695889) (lf 1695889)) (node (lf 66528306159701) (lf 882803392626704392) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946263557) (lf 878301992559493136) (lf 1946263557) (lf 1946263557)) (node (lf 1433745) (lf 7379481339386699038744) (lf 1433745) (lf 1433745)) (node (lf 104576584825607806998102042) (lf 1117012562409160794) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 8560090967907697573900) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 963877534318641198) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260044443) (lf 9150404801462079504412) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 13154902052) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 1062968269248233492) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 1117002666804314179) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 1135002771931168814) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1004423676470984774) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 1062940778772758566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 120960776175708) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 837748701971038224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 9150666030031676768320) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 1062968268442927112) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 8855274908481676066840) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 122610043125768) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 8560181039900245147660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312389) (lf 981891933365026870) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 900805693824106524) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 129757338239012) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211529) (lf 1044928579017981988) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 10939531348) (lf 10537361549) (lf 10537361549)) (node (lf 8560262138234951729288) (lf 900819987475267638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211047) (lf 129756869156972) (lf 7584211047) (lf 7584211047)) (node (lf 3326265) (lf 118758664765482) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 8707908148962381332554) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 9298059812248247402512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804250415315) (lf 1135017065582428232) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 765688905285795852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 783715955829489692) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 927825092565123096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 9298140883638609985564) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 122610043404330) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 115461874925604) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 1117012567442522202) (lf 221199) (lf 221199)) (node (lf 1663173) (lf 9150666024534118629430) (lf 1663173) (lf 1663173)) (node (lf 13577380161132323242088) (lf 6567671468958578475016) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 1062968270724628522) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 134153572876344) (lf 1138823)) (node (lf 1318945) (lf 684626313834856464) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 7896107289032050409536) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 6420169582758764707864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117012018962432152) (lf 1117012562409111636) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153058410315186392) (lf 6567806579146423091212) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 7084333436405832597532) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106994141370981130044981282) (lf 1004423673115541524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 891820488291565588) (lf 8658067569) (lf 8658067569))) (node (node (lf 972865490711134344) (lf 1080971125838446656) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 118211393151111) (lf 9150449847353957941294) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081641) (lf 120959433171036) (lf 16712081641) (lf 16712081641)) (node (lf 3211559) (lf 1062970465587003428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 118760544960582) (lf 9463472261)) (node (lf 864779649611399312) (lf 7379481334988652527632) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1974417) (lf 1116998268757901376) (lf 1974417) (lf 1974417)) (node (lf 66528306045013) (lf 1062924286098341896) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 10537279629) (lf 10537279629)) (node (lf 1581201) (lf 8855220865286147522584) (lf 1581201) (lf 1581201)) (node (lf 138003407855771) (lf 1135039055815114848) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 990868890009927692) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 1080959579020197934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980123835) (lf 8855274910680699322396) (lf 16980123835) (lf 16980123835)) (node (lf 7315726437) (lf 122608834625572) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 765703198936973348) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 113262784577614) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906183) (lf 1135002771931267118) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846250155) (lf 118760812568650) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 972886382303821862) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 1044956072983199836) (lf 13355786375)) (node (lf 15503581351) (lf 7600923328666862616592) (lf 15503581351) (lf 15503581351)) (node (lf 8929206034056095482002) (lf 9150512912042392404040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 9003074032256896827400) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 1134986279256612880) (lf 13892706443) (lf 13892706443)) (node (lf 2007219) (lf 864774696976515096) (lf 2007219) (lf 2007219)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 8560235083095773691916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 927827290783072284) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 107764958674982) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 1044932977064558628) (lf 3293453) (lf 3293453))) (node (node (lf 10805813389) (lf 136352529055828) (lf 10805813389) (lf 10805813389)) (node (lf 12175256455500754599946) (lf 9150512902146787754038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 1044957723861254236) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 118760410529834) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143287027277828) (lf 3342709) (lf 8707854110164899299410) (lf 9740205143287027277828)) (node (lf 837765199679471754) (lf 981863889644453904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415255) (lf 981897974504915022) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077753) (lf 891789696731217932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 83569326850072) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 990868890211549196) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 945837291111481364) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 1135009371618508858) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 9150666010240467468316) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 122608701292594) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391773) (lf 129755526299684) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 131952334995552) (lf 778255) (lf 778255)) (node (lf 14832722117) (lf 864793389479493690) (lf 14832722117) (lf 14832722117)) (node (lf 1657395039200723048) (lf 8117197971152999383048) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424585) (lf 9003074050948594499626) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3da401d90bf1d79433606181d303b60872865c05b00b2005486490b9865a0872431c88110c51e763ce90b91ed142fe02d8059002a362c6c690bea193077c08180c2a17f041406181df03ae087285cc05d1f6a090c85f5021848614f485c479d9ed2405c2a990330f3a0a2c7eb479d8a4614a402f90210aba01747da87910e7e1e74026824304ae0a5c14150c78aaa405a85fc53d049942ee33a8177060942e61268f6890b3028c42c50b385160a3c7eb80a51d793dd61478ebc9007200c4468790911300a400b838690b3007c00b80a1020e024c3fdc18f031208723fac4650232051a3e1c67502ee122a3d5c2270402141c3c388a110791ea63cb877190d21dc23cfc68b0d221c6a3bcc779108e22223a9c0a501851d3e1e885a50e971a3c34b871a8e870de41e583868ac702940fec2a50505001e09181210439000e00180070816001c01b90ba80e7157c85f858b0ac61e72003c03700661ea2001c1fd019601cc06680e9018a1d2c001840b000d002628085ed0861001e01b90b28007102c01b8f7d0e9e002401b83fd1eea000c40287430f3e200c39f8879081e3dec7be8615006a3bf400380010f56095c1298f730a1a145c2ac83bb0b4a19e47b182e91eb60b847c086c70c85002601b8f7d00121d3e1348f42801300dc7be85290a4e148c1fe8f75000620143a1879f006a3bf469b8d3b0062001c000824f0f56094c7b982e70776002413880a5050a1d3c0d981db043a42a4090806702ea05e2004c037006a3bf469b81e316422d442f682b28007002400187528f4b05ac0cb474d8e9a1e923d5c009000e00042b28257072a1e9e3d1875190761fea3a5c0cb00e6033401b80330062002400180010b5639f41bc874b1cea1d44746855521711d4601b80331cfa0de42d5853f0012000c3a8852107ee101c1c08e811d0e16a41f086c71006201439f874310ae218443c87f50f4e172442c857d1cfe1f0c0348461074e3a0c23a8e848e9716ac2af90bf0f3a1e8c39f874b10ae1fec42c87aaa18b1bf42ff889f2187228443550c1911a200a3f9c73f0fe542fe00380010abe095a85ec7f30ac7223442b41fd83fa102c2b141fd8ac600dc0fe90bb88223dfa0fec0370ac607f403980cd2167002400183fd081e3dd47bd85a907c2200c39f885710f242cc7c08037006a0b8c77e50b38a7e1b1c859867f1ec542ce2c585170c85158e01b80331cfa158c01b80331cfa0de40fe8073019a00c40048003000242cc85cc38707ee0ec47408e7f0b520f842ae83950d5a20123a8c037006639f41bc80310012000c1fb8e810b520f8440287430fea21643a88e7ea16707f429f8037006639f403980cd0012000c2aa8e8d07ee101c7408e870b520f8436388030e7e215c43088790f4e172428b857d0c85220e0b6821c8faf1d343eb481d8e8e207242cc009000215741ca480b8e8621623e1c58b0a2e19020fec1fd0b5600dc2058f4304d23df23e0c7470f851ab63a187f483fb070c0658073019a03a401b80310012001c00081fd0e9e157c12b879d0f461cfc3a588570ff60e5435687ab806e00cc0188e7d1cfe0de41d883870f4f14f42aa858b1d1a19fc73d47538b520f823a8c3b1070d1d3e01b80310b561ab606180a508163d32343c379070d16b63cf888f0f7d16ae01b803300621a1c73e8e890a2b0de41e383868a1f200c4468860863b1c7c2ff4277911e1e7a0fec0cb00e607dc0f88033006a001c000831d0a2a157c12b879d0f3e1cfc3a188570f4e21340fe850f0b5616b42c4858b0e4a17f4436874f0efe071a0fec0cb03fa07dc0f88037006600d40048007000609dc0e3877d0f021d4c3a887d90f620c8c14a86ad0a7e147a28ac1c30196033407480370062002400380030002145412b879f0e8620143d580c3014e3dd42d783e08f5700dc0198009000639f43d485ab07ee0f8474047a99cfa158e2048e8a8a2b158428a850d063a070c0fb81f1006e00cc01a81c70efa1dfc3c087530e9e1d443ec886d0f62158c14a467d8e96202a2b1c0cb019a03a40fe81f7006e00cc01a80310012001c001867d0186029c2b1467d9cf20b7473045639eea0f84401880b0e7e1d2c43087ab04ee0c8c37786ab0bfe172218ec31d0012033400080cb000e095c3cf8743100a1e7439f87cf038601c407481f703e200dc01980350062000c0e3877f0f021d3c3a887e70f620a542d590b303fa07c417490b906261ca41b4431d81961ea418e85630ac2070c03880cd01d207fc0fe81f703e200dc0198035000e00040e3877d0efe1d4c3a7889f11061bf433e88050e861e7c12982e91cf6102c7b146879cfa153c744467d8a2a00dc0188009000619f485c87c10d0d42e6003800105d20c5c85a8252a16f22343ce4687806e00cc73d467d8ac6157c28a800700021ca433e868705d2094c18990b58f3a22343e7467d806e00cc0188009000619f4859ce7b0f83030c05383e11ee91ea628b8515000e001400182cf04ee1f0444087a8a163157c2c54f7588163dd2857c0f9215b210c3b3c8730ecd05d60b88175005d42ae0b9816f005d42a60b48167005d429e06580f6a14b1f644508890a1470d441b450a1816a03ba84fc247055e09fa84ec3a708660ea284dc06100ca08726f7d0991bde00cc01b8e609bdf4264703803b1bdd426601a8039007a37c284bc23306cd) (ReplayFast.packedGroup 6 0x966121825884ab090c12a42578486095a129c24304a50a861ab82a085370d5c14d43e186ea0f8217cc35505f10c861a9832085470d5c151429d86ae0a72167c245059d0d9e1a8836686cb0d441b2436386a20d8a3f8c37b213911361bb844c87270dcc1c9439586e60e521ccc3730731112e1bb844a88a30ddc22844b589ee12d2211c4fb08451e1e3f887868fdf1fc43f747e18fe21f823e6c7f10f991eee3f887ba8ef71fc43bd476b8fe21daa100c84704011e0e4238782902b211c40a47e3908e20c23b4c8470ed11e6e3f1879a8ebb1f8c3ae47c78fc61f1a009c83b00251d7e41d875e90e321cc438481390e6204a400c87310011ede43987b68f6321cc3d84821910e2082413c887104d1ffe44387fe90f72254449482f912a20ba3edc8950fb51ebe44a87ae90a32284428474991421d22416c8a11059208e4508822901f228440747d991421f62434c86910f520e643488388fa721a43e94837910220da403c881100d1f4644787d090972234425473d911a1cf240cc88d10311bf645386fc90ab229437e485391461bf2428c89f0df9147e428851e909f213c28f484d909a147a425c84b0a3d1e3e42a851e8f1b214c28f42018f1a08023c5c78b04011e1e3c782008e931e1c10040138e92004a3a2c74500251d063a080128e7b1cf4009431f86a60c7a191c35306450c961a98324896f13dc25b44b389ee12ca236c4f908d911c627c847088df13e4237447389f211ca210c4fb0841109627d842487bf0dd41ef43e386ea0f8a1eec37507b9113e1bb844ea2c713d4283450389ea140a282c4f50a09455e1249156a2c308cc8a4438786f20e1a88ac37f222914261188508a12f1cbc84b50e38c62438a7dac3531f691e761b9879c8e87153c3a142b386be0aca218c501086109fe124827e85070924141428184920a02260c4fd09810fd61be83f486070d74181430786ba0c1a184c35d0611115e1bf845686730d6c19c4265848e0992142c2490509427e054909e88bf0dfc22f445986fe11621d3c37b074d123e27f848e891b13fc246448b89fe122a180c35d06010c161ae830485b7092c16d428784920a1a1d2c37b07490e861bd83a087470dec1d1445d86fe1172243c4ff090d122627f8488899313f426444c589fa1312261c4fd0985131e27e84c687530dec1d4511186fe4442880c24922011f0e27f87c2a1770d7485d515f90f2191a8aec18510821dde44387768f131e24100515b89b244d2415c84710551f2644387c8a2b3018410e5157854e02a414151558c2621f28a9c5750ada1a628a8c05d00d20f5a1d4c0690aee0ea28a7c24b0d6e1ac416d514d81c20374017514b86ba19ac0b58304a29313d43978506a28f1cbc26d813b224a43648a14fb9a09a1194792445b86fe116a785cfb908ca3c2a8a2c4db2269450e11291418352072a89fc465209d44ee39384f922661114416882f1142225441e88252276141a89ec1a909f244cc222882d105e228444a877d104a072c89dc1ef08e144e639384db224a089c89bc84903961e163f88784a26b08cc88e5133835a1abc22284b2a26308ec0cb5035816a40d40e4512f9eee3bf42318f7a8a1713d4285438780860e1a896c4ff093144ae2f085df0a7544a61ae816b0601449e4208885910e2212892c4f5044e136c2835123854a0a02890c7010e121bb222dc6310262116a88fc4d509b632da88ec4f50e5e141c81290a2a23701143a95119840608340cb5117841608640cb5115824e1172889c4ff0939444627e84ff08ad443e2ba85710e350b3612282cca21b08d40cb510b86fe049c22d510986fe116a883c55d00a2162c882c07b10bb21743adc83b0eb5430e11d819e8f67430c3d9510381960a82880c5c1015a0a1287fc5eb0bce14ea87ed059075a40fa87dd09d07ad43e654a80b516f543de75e81831cd543d638486ff0d3d1dce101820d033d184e41d87728c0f184c303871a8eeb1f8c3ba4e55a1ea119c2318e54a1eb39442328e5aa1e714ac29686c2a1e3176c1ab80cb053d43be449889510d943b6390836986a208cc1b450eb8bb6171c2fe50e98e460d9a284c4f50e561422873d0c70e621c6a872c37b0a0213fc1d447bd911a1ef20d0c1a10a92151c83441a19efe15147c0419d833a08140d050e38262117a17ac35505e9425e1a89096a1c30dec03180e50751437e3f290dd91421eca86dc4f50a12072486cc83f0eff22543bf50d7847a43560b6819ea1a717fc868d0c3101d431e35986b10a7542ce2dc85eea06b07dc07a5031835612d2815c5db0bfd40963f68845908e2112810c045000e00ba800c16b047a067a7dac6af035a0c8a78dc4fd06b61b0438d424d8a8609323cec56500ae0e5a3abc0790d431e4c0fec88f0ead03ee07d90310a9e405a07dc57b01f609bc7b490170aa640cc2948523051642cc0fe8fd68d3b1a84380869c8e8f1ccc376473f8482093207dc0fb2066154c80b40fb9ed242cc86390350a7a14a4293879d1ed2090480b8553008640cc01780fb1e3600f480082671f6a157c81087910f2e1cfc3a3884b10f64344817902506ea16a428f50018c36187481581312001434636384670c9140961ff902481f73da43ce85290a4e405c021802f0aa640cc6c58d8d051e03ec75e50cf847a066a85fc235033503ee86481e3000e03ec061479d8f3a)) (q (ReplayFast.packedGroup 6 0x5141888646a5eb0c3418592f3828a455432352f1814a09fa977c1450f5209321cbc3ad0aba01441cb52ed8aaa0e1a975c03d028a4ba63d4873ea5cf0d7c1ac82c4a5cb11d488552e38ad60e9a970c61f023e113296fc55525bb0f341c352db821e024a1e7c3cf0a9e0e1a96cc62522294b5e8569228a5ab176c2fe52d386a61aac42852d18e5a474e11791d2a59f08cc1188a5ea43f18bc90f52cd8d561b3a965c76d028949662bd925907ad48860699220a4df07dc07b482984620334937850a902703344148823102620f421286f124514b2601b8549258f01ec350c6a10e7d4b160df86c1098949963909264a587035406b802ea58346641b352bf83524af63558322a5771c842679162a5731cbc914523b846248ea17bc66302ca0bda95bc273241d4ad626e81cca567057c32f8470a56317642fe5021814a092481052af89ae135465352ad844e06ac2689180a5570c3c0ae92a98cc20bda953c5c70da54a960bb848e955f133c55752a38d5244ea950c22d030d4a7e32f8684a53b04bc095821ca53701040ac529986b606cc10e43ed836a0fb4263523180ea48c294bc25b0565463e11987e5231d4a560d891a981be46a2949c273238d4a462d2826ea5170c9494590a2a51f08cc13986af035a463c946c32525171f6c3f352898b6e0a0a3d6c5db04e60a4c3d687b121ba1fac14f81f1233d4a1e86f829ea50b08cc8c751fd89d247f2941c19304dd4a063579254a4572144915527f819a088c850d0a124fb42b407a52398e5608c491c522da45a03d28f8c23123e203da93dc03f018545a68b481c6a1d313d40af90e90a1549e62df8284a4ef089c85052758d521b3a939c041012549c6065876b112549be211926d9026210a935c4d9045a4992934c1770919499e0b6848ca33b13648ce5265a2c644ce89986cca2771c8489d526386fe0df4261525584e643c492a8324a4c309cc878525f87de49760de84c6a4b71c7c11185c7240302d48654811a4022042866c1650cc6433292cc06d01ed495e8e481cca4ab1f6c3da51cb83521aac8e581cca33b171c8ce5253808a030a928c2c70609493e0d584b2a49b202c4264745900e1d12925c04121b600ba924d13322c5491e2b983a6a3571ad48d552458efe07328e6c28304fe17048e65243a2ca224a920c82f107d48fe85181cd247b1e0c3f6523b819a03d291cc5d9019a432a91bc823107a142a91ac7b30bf948ce0d781b1005d48c60ae8186a45f087417d82b2a45b1d9c3c5522b90d617f2914c2310a15489e285921b8bb6032c41e884321ba1d9c43890f1243603d2912c72323a5488e336871aa4431774211521f8c561c6a90ec5dd053d486e14685fca433162c90bc80b0f25485606585db21951ffe42087ff075d484e06580f4a4231c848b1520f83521aac192520d8b6e0a02905c5550d0d220e27f8882a4131c8c903d0a30d9e21ec3f348019002210a902c151029600ba901c273064948064138472a3ff01d407b51fd8d6a47ee0da91aaa2f345e42fe51f98bb647428fbc0b523dd474639691d0a37713fc8dd51f580ea47ce07c91f1a15a142a8f7c0cb04e603d487891eda1ba1d828f5c215032d47a68558306a3cf034c21251e5844602d406585db0e3e478e2e390caa3c313748c551df844a137488e51dd8d8213228c5c227016a14248c5884303ee1d9c07a51db8716198c0b28472a3b305ac18251898bb246228ebc0cd084a0eb42ff51d58196474e851919901e947468d091cfa2f617f28e6c1bf098d1e263bf8788a3971b3c8e4c7851139471e0d686af06493aa6754828f1fed47160e691c38f0203d28e0c16b060d46fe1f384c2a37b0a0c19c51bb8cea1c6a8dcd199214546de39190a2a36b06d426351b38bb2108a8d8c577074d46be0d584d7096b1aa425a51ad8fc6226a8d5c3e7098d462e113918aa3530fac057519d8e3e467428451778d56224c2ed827310d643743ec9177053d469e86e829ea34b0f9c8d1c1bf0d82131a300c13b039517ee30086f10bf54686112919ea33b20fc421887b10e246728cfc72d2145467636786f70bf9466e139829ea3331da43f651978466465639790a323271fb48c8c8450a150a5685182950f621faa8c7c72f2145463605883d90831462e28490d9039946260668422a30f1cac2ec91790bfd461643885fea30706a40e65181839a45fe86c9162a2fb17641c58424a2f71fbc43b5179a2e2142a8bbc1f7064945d60d586a9088a12ca8b9d16322e3211443a476b8ed603da8b7c80f0ec145b62ee82a0a2d71dac2ff516981f21e063b38780a2bf20648af51678d5212ca8b2d0ef0d9d44f610a819ea277458c367913390f620fa891c509220f42b407b5103817e07aa875c851107943a63a4883ca1b7016402d821c8027004c3c650afa15e1422866c20110a9432e07a85fd0ed71dac43b48478d52211a864c0cd01ed428639084dd22c542763f08848a06b09c4192503189aa44f2453c2232069229602290cc8f5713d43d548a3803e432a450c65f2275227e1d69106912b089c86d45078e4e141a449c71f21d5223e11190a0911b13dc8994887848e448a440c357220521ce1a890e8908f13dc818424d8482093241dc03f2191158e124856285970914165429f86ae0a7a1f2c37507c920c611790a687230dcc1c8439786e60e5a17bc35505ed) (q (ReplayFast.packedGroup 6 0xa1268fc55f0aba346669583a91a7d345e119872f06ce40948b0478da2aa1e3468f8d191a463452688c4ff0a02157c2ae8d110752345a691cd25161e34742a091f11a36186c23083c52702345c2ae8d22a70313fc28083a10ab2348e00884090b52348a8f8c4ff09fa444422c85251a5b0064696478da71245543c691f126ca4e346ee870d0e0a13f46e38461094e102437693811bb547c69c68dc08f1b4e248aa878c9aa713fc2808d52993f03348f8478d961e36546d88c9f0cfe361a008c4a706ea3394404867d103a1e34008844ea72313fc280855f0aba36f66b183a91b21327e6d893651b32118425387050e261a6427e8c9e9b6b13fc2808d69075236d26b6c4ff0a0235b41d48dbca71345549c4538f821e11029c4c0b1271210646e9938d8e0a1c4c1e2938b8d3244b29c4c4091b414e1e37485d0a2ab0b8c8aa53858b6e17429c1c72b22f14dfe8b885fca2ab345468e8deb8aaa4b7488b8dca9bab16dc2a886e90c2217426d2c683110a214a587cdd5161e36926f4c787109214121cac0570aca0e526efc61b22aa1fd2587cb0f02f6372e27f83c50935370e116872722c6341e893868880ab015439e4b0f9b4a101c5878dcb26fe37ac6f485c51a0e370c386870509fa377c3768461094e4e063638ca0961f4d94587821909fe082c27e845922220064292868707920f140cc537f8aaa2c3c6ea92dd222e4df62aa937b809234b29bcc0b10416084c27e8135038a07ac253846316cd37a66f484091b494dde27e8b6f1942134465343f589fa140405685c107e94dbe00f80c2961f4dbc587537589fa4de28aad1550c912c3e3828713161e1a649ba537384c614ea587cddf09fa4ddc9b98aa7954e4dec58584dd161d4dee26884d716294dce27f9372a6f32bf457f84d115494dde9bb8ddea6e719549b9537789fa0d349bb8b0b161e136457e5377a6ee2c542698afea6ef133c2668b04a6eb13fc9b9c49d1ba94876069921ca6e31734220536f880e36926a9c3c11cb5341e1fe83fb1aa6341a9b6d36722c5354e6a98de8a50f034c2ee9286a6d746141b353698e5614249b3d1710bfd354e1478d52a30b46143f5536589fe13f48d852078c4a44428d8c12708b133c61bf90e299cf33c41d48ce69cb7017c1d14e558e421b4a727cb6f1c73133c5b34e358e461aa49034e3380d246c2557c4f509b218f428391270d092a9e5538aaf1551385639b869e9c0f4a74884477580ae095a28dc2891c65100628d844e8283010c2218e070282101c72a41418086050470f80170802187c71c828f0512397c71a85b726c511362b583a48803010c0a084011c9e387c703811900620a3c72f84131cb60714253844d028d100602181411c3e10041478e5e893f0c9c880414188120502226c44f10321db20a0ce070706010c01881411c3a152422687970e7d1136232861b023221a43b8881d089a0514323846b02f619e424f8e5682830a3c2a28e070706010c01883f7080e385470c80990b52071436384a707c6119430d8119101a20243ba8869103a0504320844d02f619e4235849f1c2d381e0248043081238340218049051e381a9b1c32705090dde35a84c0823b16dc1a18284812b0ddc08e80950e794d86251935d0e6e1c6a9afc1b509914d76251866909354d6e1528282a6af02649ab53598aba0eb40288394a6af16a41f05355875a41c29a9c55d075a162a9a8c17b09354a9633a92a4a69f00ec01b8dfaa69b09dc3c9533d8a92187439f82cd0f7a1e422d6d33d0f221cfc288850d059a16b412a533da16e1ef499e534ba36e4d263a487e4a68f10d41625345844a48fa989c35f06b2185498952e9a5d2051a3e3c2e9062d1e3e16787c70f1d222e394868511161fbc1b353438a464d06299865aa67f129c2275225845e489299ec2550a2e0b3299dd0b704ad2f36187831117994ce62b59336a653152c99453118386030a43fd31110fd2ac6186831115614cde30a85a4a66b013c03d5333849e01b41374d798032008496d4d0982164b9a674c24f04dd339604c84a707c533869998ce119ca4c9c99a8ce905120a3c2048d7899d333949938ce119d20a2c2048d08a66b102c999cce1266633949938d6f99d60a246b7533399ca4c9c6708d559ade0a2c2088da899c333842058d369a5b0f1434345898aba1622670d33319c2355499a828d1a594cd69938ce4a667102469b5331802a1a1a997c62522114cb65e4830f184d4cae34a85a4a653182c2d2532786b60d741af8d278502349c13f53258eb64c7a991c107264301040c983d301254b5696a87b311014c7e028807aa63b00f40c192c6a42f485c2c3531b80a2060c03d53198be20b1298bc03704994936926858aa323485c2c447cba3221f2a90cc5432432093298ac4fb01a6080250cca19061a2872977c11725dd35ae2bb806904c9357e01e818325dd349e295801f04c93396693931519ca357c14784091ad54c562058d5ea627042c16253118f361cfa91ed23d03954c3e33c84a2872315741c8530d88ea4c2e02f83a6a613027c2d783e2a60f15541e48386a60b1e5c4348642a6072e141878ab4a6030d6c1ac834ea5ff189432d52fd826218c416d474380921d0a97dcc57061e2f4297cc35f06b24bde30a82c4a5eb0d6c1af92f090f30d6c1af920c8f8b187408b92f5059a1f143de861310f2) (ReplayFast.packedGroup 6 0x74619382e4839f073c0f681d0a7b307d40e553d7864e0d3a5f2cca9187a0c345f253d596120e2c57c53c581464f129e9c04301254f4602d848e9a0f1c9c68353cf89d21bb29e6c1bf06712fb60af815d17d94f2e033847d074d4f2639393c7845a142a9b7c01526dd4f160eb80c2a7871e8c3a8879ca78310a403483a4a73b005c9ce53bf8e061c4432b85990d312006400850aa7471c949d153bd806a384a9ddc32d05094ee611593b0a76f0e2c23953b584664ec29d9c3ad20854ec639793afa326425a9d6c67f211d4eae35790eaa75300940614d079a0e142a9d3c25b23811136330868887870f0c02f844ca74b449c28553a38cc217dc344888510dd4e8642188710bed4e7e15885eea73b007c049539b80be0e929cbc02105b54e560d781329bbf11946ef4e07a40e381a874c22d21d147d611491f49b6f13346db46418a8a1902557c71d155d4a8e26792a2a5df00f497752d58bb64b52953c71f254d4ad611392b4a4d71c849355231845248c28eac22f23a94ba62b392e8a223089c8884dbb89a236ea9c9c10524f54e1e2a893869a33118c68c531586ae4c52957c4d1255d4e461179212a23b08c488e517589aa45d2283c4f50a0d475e0b991d687db13ac1f6538f844a46da8d5c4e9235547ee27591faa71706cc19c52698cea49a29c4c5670ad21c6a17ac66105e94de68b1926d084913160da84c4a67f14bc29385a488a71ae4229533180ce0e8a98dc20d040a07aa229c1b508a613ac26252e98b62152c29d529f89d6117291fc56f074948de031821ca3af098418351c384560612888c4d122c520de112822f0456285240dc837103543962ec80cd0fda1fac3b4881510e2475c07b50e38bca14ea727c2270e5e48fa6f2c5c70e3e17f26e9c0cd0bb210926e8c0a505093726381870b0dd937062ec93689b7b42a40cb4dbb8356361a6dbc88d248214126dac2270395362611892ba9b0f089c0e64d83861a0c2c5894d7f844a02d406691c32305356e393929e9a571874166478d8e4e08b491b92b28827104c3c692071a5633f46e384070af60fd46e9937907ee3702695c40b0f19346608c933e999b046408b8d828f1b3674209c57b1ab6104c6d68d2b1ab6104c6d68d3b0a86481c6cc8d1902321e3467786e9199a35ce01e92e8999b13f40e181c509e236823c6cd5b082610446d644139ab634ec2a192071b3233342098373198a361c08c8241051e0a2c6778d73014a0a942b1827f0b4e0c6c193878d1afd361e2bd83f519be33bc085828b1ae635b60f1911a9ab7356c2aa857b26f6337a6b4c32704fd35967278b689ac715446aec5b7270d33366b4857b1ac633341374401894e10046724d2d89fe13f488884590a4a347e00c86869a3335749038d19082634b46cc84631b42347c6ce4d2d9a5a00f42a18d191b3a1cfc6b686791ac935b63c9880b0a863314280858b0b0e0eac2f8938e9acb13fc24e8d5f812212626aecd19026a13fc27e8db108ca36641bf90e305c934b668c8d3a9a3f347c29f840d1b59347e6688035026a445c6c39113030619e444f4d199a3214948888555080e34b268cc407026a346468f8deb1a5b34b46f284651b9134b623384631ba1347e68c84ff09fa34b422c4d199a32481c6e984671bb934666e98d1188c6371a673c0352635335638284ff0e26445c6c4445fa40e04d42318deb1b8d104e20984ff0a023462209c4130af60fd4673840b09fe14046de441389fe14046da845f19aa347c23284631ada104c1d48d630766155499883a299ab13fc27e920708b244446b680210a5a119c87284139b6e364420a841319ce0a3c6dd445f99aa046408b845f1a3e18c46884cd59aca33546af8d5c9b67150c6af800d263935966d98d64a323464439f445f89fe13f4089811908be347a6e5c1e324a536ce1de93889b0300f439f4d6788ca191a688c4ff0a0234426adc1351bd51dbe0fe876e9aa7218c2e44cc58aba157c6628db49a2336041d48d5a998b34446628135222e372c9c84d1f89fe14046b383a91b65331668f8cc50af60b8466f4d1f8abe15742bd93930e0a1c4c2bd86991a2213fc09a9117093934462bd9391199b0f34382871325be4e2a662d3951a22331401e8d1e998b347c9ca8d110abe15746ae850d0ab213fc280873f0f321d6c66283a91aa633340c19396998b157c2ae8d5d0a1a1cfc3c9880b0f2e1f4c3cc875b0c261e443de93952736344428b84ff09e633146c08117059e0b34175939d19aa060c09f9113093606a433c83ab0b1e0c6403f931d0e5a0894064934921454e762af855d1acb099c6b2539b8e261c142bd9117012244b434c92df27214e6615c8440a72f13fc28083a121ca0eac026807a99ab13fc2808cd5075233329cac55f0aba15ec09a939387ea339c20593909b131a6424e4d5d89fe14046c483a91ab9339e27f850119cd347e27f85011a3d4e360528282a71313fc2808e5aa7030ea413752c78eba1ff2857c037009e4b1a66fc3f5215e337a8f8c0470d0d42be2058d149af708c48574d2b87ea10442048cee8f1b187c3c743f58f1a0fec6bd8d2b07ea1e328aac4d71a63137464d43f587ea0a3469846418d8e19026bdcd571a571e341fa8d2b051e0a246bd4d2b87f61e36695878d22aa101c6d651558f1a101c1478d3a9a7f2db405a8a849a5710343c64d238b6e)))) (q (q (ReplayFast.packedGroup 6 0x4d3c73e4f4d8ace126c08593970e86521c7a6946522293d36388848f040a0854a2580310c863a9e7a68f7f05123f92321ced1034239f4961879710d20a2c7578ea70c36190aa43c437247e4ffc00a811128954e5e38893e705ca4e5ca43848f295318c4a5a5487840a0854a549465886e517a9cbc71127ce10dca2f9397247d1c5e38b808f011a128a38bc2c3056e1c5c21b9489290d509e01e8e0aa587151c39f4717aa020b0c15b945b021609bc21e8571048e540c0c58155029a08ec388849928ca123c1bf92c3086e517ca4490b30e2e1a1ca138418aa0708ec21e94eaaa0310f425154ffa9fe3d36146828f1e9953fe751828b1cf953f67ea828b1ec553ee1868d16a9f319642ab54c78b7617baa47d4c7291d53de3959366a9eb089ca5754f38fb24a4a9b6c72b26d946163969185234153c61e8826ea9df09cc41e94eda1ba4872936d26d2441509e38c88830976509aa75c197179706740b68498966f0c3c5e54aa195422cdaa74c7dd0f6e4872a51c22b0622538aa47d4a3291d539e94e845895430c4455054e584e64872a4cd4030b0a4d9a9edc5850bfd360e119822b11dd2fce6c18bf306222b2a38bc7190e2e4f6a89bd13715c652645a55137969630f46258c51035644daa71c72d06cd5386a009171a2e217eaa6fcbf106162c42a6ec2730539536e123826ea9b30ba418f545b85860adc2d887190e161c5c381810f086e517ca2d94a50bde4ba4887826ea9af1c0c38894d58caa1a62a69c55f2431534632a869aa99f45ec8cf5373a8aa05dc9f3943d26e553361448f94a9971cb42fe446d8cbe11b2a64c37b06f20f5aa63d4a30456089455451c98d5606a48e454c58d5206ac26b84b2a39347243674b37966e0c2c55654a9a9520b6a84ed277213a483a5f9cd8317e52fe658d830b17f1530e2648c20a983083410a80af215152fe31e84d924c952f602b82588c03137c30054ab8e5252aaa5dc0cd01962eb2a5cc4cf168d52de119850aa8f721ec36451598e321c5ca3d915904c94f869f0916281e31e0407854b582621172529c15322191de602b8778944b00fc0494a19944a2864188830f149128965348a250616294aa59c2311a0d52c676a83ad1dcd509e3858711284d2a86551830d154152be0d48d86a95b3c0401d8e6aa9571c7462a524989ba4922a54c7190e2e04a49f54801894603ea1d7c801075d529e01e8f24a94b14c429b85eea5f7049c0ac40d78e4e1ca4628406b81ae01aa566cacd061a2b8a5fbcbf725f551ee032947aa94708cc113822d1545528626884db18c1527e26a8c48a93b1534a27549b8ade0e82a44c5212911526609d8c3ca92f2d3c2688c4ea92b3e0c70b83ad1f2d524e576831118e952461888c5e9f7f157c7df548f95c208845a4548d8a96513aa45c7190e161c5c3819389289e522629185eea8b714bca2d548787a2513aa3dc7190e161c5c381947aa90b028c050821ca907011c06150b98e321c5ca36942921714ffe03183a488e7197c1c593ff08e552062dd8282a8ff02ac10e547d8926499aa3dd10f04c951868549461005d51e60b2946ea8ef00940ac54758cfe422aa39c249049626549e68964a7b304ec26f872127b149ae355926aa8e3007c1d253ab89ea4eac888546f89a206ac3d5517f89ba45fc95a546d8b760a02a35c05b02f151a6a1d81f528cf04ec89c54658ade4f02a31c38b0a1649b48f35461829a065aa2fc52d0a6617baa2cd459061151761dc848ea8b714d42f75459841a0ce2a2bc5b10ba15156123824b06054f661109163108220fc3bb877f27b20612a29d2d30d56514644886cca89f159c2d2517d81a645f2871c5e921c5513638e863d0d09512e38c8717000e0562a24c1bf069d510e12d9442889b16142265447808a0562a22c16d011a1254861544385aa0c0aa20c37f06f6121aa1fc24b06fe18c429d543d85aa0c12226c30d089950ee116813b22ba4492a1cc6af035a12ca408c0cd102150de0da845ca86b1c0c38886570d3150ce0da81eaa8631aaca17c63d0d9950b6073821c945b089c516542b89d2131a6c3cd870a0944de11384db226d50a60548282a84f1324a12c20d091d505e116815d282d508e0d4877f1b695086069881182ca20428e4d1c90395492692492cca7730c449dc48118716198c408541f8276073aa0ec1b509d6131a276c4ed2369506e1938280a8331c9c2855137a26e1412a0bd15d0a09505616890baa82705dc1844e55a492395286cc16508e140c609d90309b0f43646c352c780a20e5c9638078a8230cec16d82e4a74716149d1540f8e061c4434c53c3a7861dd2a06c72109b2458a408c81108492fde188830b17ed502e11693eca813057417a474180f207f60fe8740a307089c8c15407898e13040dc9108a80b197c23954038e56142aa00c72b0a054ffe0fc84248f971f2c95550fda1fa391a9fec3ad1ee51a863508076a7f7157490c53f985ca0b5c1a753f7800e05e29fac58517794fce9c68ffca7e319841878688a7df16145cf53ed8e564e8428553eb825a08726dec5290a4e36f23bcc5650731061e0c387790d094fa601d8ed0a69b4d3439f53e782ee0c1a9f2c02101254f8e7798e03075a3b629f0d0ad01e11dd62b28774a7bf089443953dd905e1f9a9edd29d08b93cb679683ad1e75495e0d5925724e9200e211880307c5) (ReplayFast.packedGroup 6 0xb3608f82ccab87164c2cc853aa7ef4fdc10e45318a6214a42d254f3a9e61f92a9fc543203553fe29585230b494fae124953e9fcb167c70a4da986ba05bc9f58d6f8cd60c12169c2d306013556048819c9a6f53fc7f28f7f05123b42675cd371ade33ac97a8d549adf34dc058828f1ade21e46d455c1a16e094aacfc22b045e2882a10c5dd2841511632a959e9a9f1a5424c4d019a02353a009c2430025378e34a8e2c9b43012428a4d019b42102c680828f0812378a43fc54910fe5112adfc0a52b7b078caddc10b24a556e62a5860d0ba139563908e54ab6f0464232844f8c36113aadac4dd044e4992812d557204a538aad9c4d31119493e26a924eab63032c916482f8cd2121a412c82f104956be1af85eb0e3556b6171819aa303089c8c055a18ad60e820dec1bd2b41560e01f9582ab572274365558fab36563c26343f1ab3614ec1f884c6ab53161434144c58c461894262489d913a569e3f790a2a9bf537c62855a58a9a196aad1cdab25be336aac7c37d0aa2563aad0c1b9005d567e398869aa3bb06fc8ee559d89ee13d464d559b8d721af429d559989223242acbc0490d0d565600d802b02b151de00b94768cdb15a4336853aab2713ec27a8c80ab230714404883909c5563e2da853aa61b0f0498643e589f613dc04f85af07c9143e2d483dd0a1e1722ac6c3dd106a5602ac5c02102b156269728dccab0f13dc27a84eb18d956160208193012555fe27d84f72afd07960f29252ab0313dc27a9580889713dc27c861b0895206e1cc856504d23582270c4f709f2186c23084e11036112a270c4f709ea1b1c23084e0ab07029c0174103814652143fd81031449560636384e087bb13ec27b85a907b90e4627d84f9072155fe04c83deaafb0714271557b87be20d68608834a18701441c942cd8c3e0b32040c081218555e62d483e2aaef125403f55758c9a194c871557386ba19ac38d55718bb64612ab6c0692ad955be3348698a137426c1324fdd9fba3f8c1d68e2aa7fb384c9fe8f7caadb15dc1d25279865e49e2ab5c62d0c521c6aab4c4611eed42968528324aacf429436655658c46188438d5563844602d40e655618d52134c364555f844648028b6c14f02ae4532899d1330a053636069916c9b1736346c5821caabb1fb44229228aab7152c2d253af8e5a4ebaaacc6670cca14ea960c22f258203daa02c15f280955562c895548e6b1cd4a6a55578e5648a21f9c3f3086155562cb90c6aaa71cc437655518e4a48a44208843110a21c4341954f8df217faaa6c48300ce0e9a03fc669091901f603f800100f9552e2a78686aa930e84a4d95478ae61c6aaa2c0d30f65550e9c485a4aa83154c343415182a2052c1af914d043a06c4902553f848e0acaa9ed101056554ee03183a2aa734c6c0cd5537845e428aa9ac585205554ce117872d21ca428a3d9c5db0bfa1ecc15053db8e4a4f6aa98c273239d54be2e88418aa5b4b0407a47a9807a1cfc3d4813eaa5709b40cb5529a0be118c8285291848e14c4294929081df08bc8dc80eea68315449a085d0aa4f1ca48e955258a5a1692a91c5d91c5d54862e392b0aa3f46e407c551d819a4b42a8dc6ab25155466290852b0ba1545e2ec8810a4af088c05a9256aa2b16cc2e854998e4a5262a89c267032d544639493af84664eba945c2730e5a176ca88829f03e207dc94555118f6a43743ed87e5064a07b48cf51cfa43a4884209c8150f7105262098b0e82871cb48e78364800b05240028142aa1f159c995550d8e561c8462c4b4789b613345a354ab98aa135c62448a1899a22829cfc5bb273d523639394aa81af1c9406b54438c065232a1ec66f287950263379442a7cf0c3ca0451e78bba479a276c6b509d91e3e33a93e687db1af41f64245848a1e3a917c35f245d43eea6490faa7a3017c9e854f7a9ee500a91fc429247d542e37482e49e970a3c7a5550993d627d422289dcaa073e8ca818ef2a23f447c5bd55078ace17baa82cc3b168a134461c54d78aa60e1aa68c4d118413aa675494d0a6ff1cac9bf940097d705740af8beaa2e71cac8b985fca73f15c49cf544b8a860eb402887569fb7535c1e8944a9c1f3dbc76182891fb537c66f8828d051e383aa5ac56f085217ba717ce2f233d45ee9c18c229c5f45eca654e199c5e3862009c057002538be6ff82891c5d52767c68f0308ca3e82a43c5430a8e4192a2dd01f08ca4052324c61d0c91511630d8648a783089c6c34e2d894612640b6848e8c87043c085945b0c86512c3858703056e0b0ca5a86ed06865274134843d0ae251b407494d11c5a4f04a2294b1051a521aa4ec26f087a5272a5ac43d296937c66fa828b1be12b1e1868ac6aa070a247fe451b9c06146c70e5501809e1d5aa68cee91f320a247fb54b5880e5342a22ce2d296a511414780511da95346a68857105860adc085945b0c86416c21b85ef0b763aa6a5a828b1d51534616182b70c86512c21b948b04dd52d6742828d1ea538b66fe828d1c59521e1478f52a8cb151c29f8f9685630ac4a40544b8e061c44a6854458a8e1d5a9cbcf0103063da23abc0370eae1cfa7a6cf250306405a753d0a9033d3a4e7bc828b1fbd1c5e028804f1d25190ea2d86c50e161c0c15b82c30e2e19e432a94d7069a1bb4134826d0b460d0c274946d1e9a5114085843728be115c2038ea70c86)) (q (ReplayFast.packedGroup 6 0x11a44cd872105dd180622486c908d3266c30089050996133c23442ef917e08c48b188410eee212441e9653101e266c45f823100de24b4065872109ea180448291db06ae008c297801d06f60dfc8ba84eb10a2265c21a843b1156262c4c389a30846518c4c992a52bc209944a788e9012648c4946807505de12bc7125653889254be2e3899e8d9317144cd872100de24b4b0a80b10d9254bc45f46c98c0202fc482444993361804482844924c6265c26791750e4213d48ed806f125a0d5c3649241ac6e2152364c99b0c0224142249263132e133c920899f0e42476c45589a30a0620fc43d86c90c6a5972224d1752482267c4cd872109ea180448291db00de24b41ab84cb2ca6112436489a30c6a596c41e88512cbb1974b10565b8996266c3909241133e458c118843f117d594e265899b0e42226cb1bc8450a0554be065927d846249f48b1524193364904265806f125a49962ed937ea48317c44cd8601120a498c4cb84cf24821b1430089050a4e14d41bc837d017e54ba920c06f125a176cb2988be8c0318044cd46cf89961b3a8edc37d06fe1aac8ed4601a2ea18044d1871d115601bc496835706fa0dfc27a822709ba458c41e884510aa4b4c8ed517580de24b42ed85dd133e10d44c54f0b886e262a300c99b09ba089c390806f00460de4297837d06fe263c8ba91dd12ce06a4355916324ca20f441f87d90efe4afc3008db5058e23a409a846522964054132894f05d23c2a8bac98f133613740e186c5005a0de400e837f132e13c48ba89932bc223a40ac813b1e4d45d626e82270e4245d49209162ac5f58bcb1b8922acb3126c9ae848e80df0adc037565786f20df405f965589de1062b29c23122e553262d194c8aca313d427d89c693570df41bf896923ba26aaae9ca03141227cc38f95d28f031e046dd564f86f60dfc0ae815f2c9b256c95289e8ac97197442856498b8a17f2b23c5c72599591645b92a51195590e3938502ac83232426d84cd2c7f22c493188ceac7b58f4502872b141558f63928727140558ee118938280df0ad40375637ac6e2822b1cc8fd254a2442b1bc4d113f558d61be837f06ed58ce35595faac6317649c1562fac5e135c26e89f2ac5f24642678914ac5b58b426f84dd13b158b648784d9123137a62488669288122ae1bd837f0cc2197c4a792a513252086ab98669129e264c0b28de88f9708c4282858b90861d9c91d4469a4c6265a224c4eb132e263c31e9560826f132c282406f857201ba038d499134501be4cf9627131622fc14b962d0882266c395823100da1764455837106f20df41d587cb0cf2168ca648491092e142c8bc8829132623a44c78841107a210c2e2806f00e22084407876710e2374c91d85ff071e02c404c853f0b16106442b84cb0e7a04dc22484688f970eac4cd872b04621764455837113461f2c0bd93c31326197c2858829108220f44218827101e1d9c6e9923b00a20264019807b0eaa263c39e8163089211c29e1c37b06fe05b424984888f97268c1d5899b0e5608c42ec80cd06f20dec1bf88e9279220f4421880f0ece21c46e985ff24b2127423592a527861f2c4a7562d917e267cb13898b019a266c118962b81ee1d9c4219556ac5313ac93156278bda589a8edc9670d5247744cb48138716204c8ed562786f60df40728430ac4b0de480c562386f2415a2f1c37b06fa178c21856218e6e167c34c561f84e6584ab0ec72f2ab9586e81e84631e3d498e0da9262ac330eb4820561786f60df42e985d9086226fab0ac37906fa1062b09d23b23da4872b08c347131d583e1bd837f02ba057cb05400981ca0022b06c2d11add5576aae9536ac17255495289d0ac130ae41415299846a4a62a19c2352865581e94f81eaac0b05b424a819aac071c6c25e95d6ac0308b41198ae2abff195c34e55fd8ae619d498543af8e5616141d755fb89ba089c89d55f98e62126c34f55f78ae619a498555f58b6216cc38d52a182ba0c3c950542da90a50b2af9c827280957c616f869cabdf203c8f355ed82621f0aaf5c62508b957a638887030d3d521ea438f7f0a7e3df2329c64d0ca614eaaf3cf970cfe3e6a9d6d3ad2119572e39c95caabcb19a424542cf8c3a0b3aaf1cf9b05c63c0256fcaa515bd57860b68669092a122a3ffc7ff2805506611894188bf343bc2fc54138cea504aaefc23d0f4957762bb90bb04c9576e00f801725b5576605685c10505575eab5845cabab148c99b551f8a5a14942d25325a64a1e629d1c4971aa9375e33591c09aeb02d407a4d47845e02d4a8f4d2b861e4e8a67ccd471a5633e26a3d2f51aea351c675828b082e375a695cd2b1bae21e46ba82891a8d34aeaea8d7525ea575c67c42518f7a090c30e811710961cf41288d2aabaf0a3c6a355d58516351a911c4ff2445574690f82daa5e7186c08c92f286530ca416d40f997ee2c5a079c0f303e203e2aa7c7250fd21fac44288712a9e1a22946c35502ba1e1a569c7230356135c9a24abba34206a49464aa5aba20afc50f8347154a0ad455d8aff23c22c148fb833f15a5574e2e39256a8f31c9ca3c5171a2e21422ae8c2c11601573e0f891a710d551fe13f80a928fd573632a869cab9719ac34f55c98bb64d9e39593672aad489e3959226a3ef088c8fb55c7a8b63c627f7d4a925493e3676e8fef05123e32ae2c4452565) (q (ReplayFast.packedGroup 6 0x28144ef837d06fe11bc8ee842312fa284c39084b309d6247c1139125035220f4924917f0fb20a3490744b3940a11bc2118a1313be13641bf837d06f61304259962288df10d44e689b900de250c2ee835713ee1f2c50986a9140a1c8423789df099a588c27a837b06fe10ec2818e2d2c9620f24dcc7cb142628148c9843f11b11f2e2378a0513be27dc2668435139a0de41be85cd083210fc05887cb11b111be4fb846f137227b61a48070937328144ef895f899a44d2259c709087638b2237ca0513be27dc2668435139a14e4293865b142613c4354843f11b2257c6c489ed108220f42228827105a12cc0fa846f071610ec4dc495f86f60dfc952895f0d5228144ef84cd11b2362441e882d209612cc0d6834112f9412e5028d89107a0d54354872103ce10d44e68a0509ea277c1bc837b06fa0dfc45f967f08ca412c822841d0876214432e8e2cacff277c45f8435139a281427a837906f60df41bf967f087638b432e8851083a3c82b3fc37906f63c7a4a8c95100ea22dab3ec8d32816549c038567b923a489c47c40db86f60df406d56798e4e4442b3bc35306ae24a2458c83d116259dcb3c8749019a032c485962711f159e60d68343120159de1a8835700de23e2b3ac221045222c2476c37b06fe197c47656738582283c1b0806f128e0afc50488e1244f08c491355d386fa0dfc42892d30d525322aaed62f11a6574c48c51938e425572876c2330e42464c876567186fa0dfc42892d30d5224a48ee8938a59b1c842e3889311f224a426e92cca05701bc0388947058240ac50754638bba518ab37c1ab1b0d3696b269653288216146d2566d868e01c2b26c37b06fe197c330964c929f23644e680cb129d59ae27c84f713c959a618893dea8170334065940aaccf0dec1bf8953254a2702b22c37b06fe591281ec3ad207920861bd837f02be05744104d5b8e4e0dec1bf86851ab623b6330882090e721cc712831111d959961bd837f124a4a9449b563986f60dfc32f86612c71269e3a88029134d598e4f292a512ad598689a8070a8f751ec41f565f8b3e09bab2ec72f0e46282206dc0db0861596e39192c0aca70d441ab806f127958fe21e8437135e58d64e3952f8716479aa64c9f323ba25d2a5ec72d0bfd51062ec85db2817271cb13893ca67f24c4219892ea4b30de41bd92590bfd48f604894c8a46b13bc48c5231ac4e24d28edc6350d9945d691e95369fcb176c4e54f0b8cd61a6a712c6a90e461b326c3c0b52689269e9c98ea89347084c38d427784ee1efe1bc901684ef1d441bc827705d2263a13bc37906fe41341bd903f0ea20b343df8277125a263a4cfc66b0605266e85b892c932f01bc49a47c580721f122c5c58b2aad026e08c87a880ab026c02a445189f213dc22840f1839e088c07849938e4251ba4c7c2671f75262e0c18f2491d71c848bf475186f20dec81f898b06f20dec47590fd04d21d4482d82e706f2405c7dd82e9200600b429c82db0a6a0d0cadc475193160b9c1bc837b11d643f43a886151ef20904134933f0cf215ec29c802d06e20df41bf8547132600dc823904d202e3eec2d482e90aca400c16d91dd25861e443cc8797216e212c30987d30eea186c82e868b05c2510479295090306046418c9571027d262e4c5837b06f223ac87e87510c2a09a499f80290a6a0df41bf898f20b6411c8268d9d1f76103449690570f46129c33e93091fbe0a0c14282a92b72477435b87312ae6255a4c9c3791c8d263e4c5837906f623ac87e8f7904d2391c1bc80371f7624b485b87912585262e1bc837b207d23ae1bc901706f21d44014853511d601bc038892f05063f7c139833b12d123ae1bc8f790ea223ac185831112a2262c4dc48eb86f2391c1bd903f00a21d4447592c9033a0b8c82e498b8a4e14d41bc866b288a3f944dd85d11366171c82d49878cd63f924b3c5db0bb227344a7d6271285241638486ff0d351d461bd837907ae185401485350b4609a43a88283120a3f7c144828b1d96104482d492d8aca52f2482c3791ef11d461bc8f7900de0a5c1bd837907ae15ec1d5837d207e405c8238fbb1c8e015c3ba80370f4642dc3a8875b0f220e5403d841d06224b0c505940b140923a61478eca917f0de41bf88ab9f724172364c1530339178e11786c901ee03142f146c990621b22410c963254a27ba364d0c91261180689a84ad89961374267963e88d30eac09b844105df0b040384137857e01c617789a700e2108c4cb407180de24b4300898b01a617744cd84ad120a089c23484f5026e0d5c1bd837f03561344282883d101e479c3a4838b02b6264c21f848f133e19a40384601886e04da256c1371e160bbc4d384ad068a259a256c06f125a034c2ee82ef134e266c09b843f2cae267c2e2872b04e648d414f4469826e10f44c3442389d258d209bc06f058a01bc49688bf01960bbc4d3835706f60dfc399917508d2132c27784e9120a265c4cd8223035613dc30084350876262c4c38137107a21144078749084a108c0ad838b132613fc247865d0e121c4441089a30e4e215425680b506f20dfc764460185de269c00e802908d213bc0614469931e0bbc4d385cd117e58d4b0a89970162266c21a8231099a262c23489050356361a234c0b1117e0bbc4d3806f125a0d14b09827312cd112611880f485df1124a97843f0c02) (ReplayFast.packedGroup 6 0x2094ad9427581b211bc08a82510d5652fc119966c84a359ac23780d90e3a1aac1a9841f13b225540e5c1fb137e58dc3f688550bba072c49a411588de036438e86ab06a60dec1bf92a52cd6045420f89d903f626fcb1b88550bba24d489a806e83f7589c21b8435126a23244ee95570bb643aa08ac37b06fe4a94b35846f01b21c7435585390a4e07bc32d835306fa18f408a89e92c9a27ccad984450fc641d48368855083a51044e384351405045606c846f0c7a0dec1bf92a505ce1c74355811513ca06b4a5f86cd0466224403787d92406599208ad66b01b211bc450865f0c7a1c7435594bf0d9a08c41198891119e01bc9698437127217744e140d9812e07bc237837b06fe278c49180d9254a27bc50488a12c5227ea06cc0d903de025cb14892281b307bc50481ef13f606b44b180971246036423789e3099a590c41e88490fb20c9408a87ef039701bc1869096822b09cc4a340d986fa0dfc35186af26be27ea04bc5390a4e07bc32d831b08de00b40d4809713c603645048727044e458c41f877f022a0b6c0e5813505c9045608a8071012e07bc23789e301b22824113872722c620fc3bf837b06fe4a940d485390a4e196c0e59467026a23d445f8d5f2bbd045623781ef012e2824113872713c603648b1883d10921fbc08a86a306fa0dfc35789fb09920834101883f0efe0dec8a3909722860c3447a813512c6066c88c92a51abd0456113872709ea23b41a98851022a251c851806e822b17742ed89cf086a283a06cc4db1411025e0e1962d0bee025c11389d8812f025cb2885f7137e107c237871d01b224d403781150bb217dc4ee806f08de1c740d482bd1b0e232208ac71d0d5606a41a986fd28a61e143f787e10c7607348a093df0f8a4afa06cc6ab06a6177437e87e1256d025e06c85f7083e11bc38e86ab03520d4c1b89627086e10d449a88c913ba088c06585db0f0e07ec37e94530f0a1eec3f0863b039a450487882a1257e025c01c811504ea094496547878f56276206cc5f7083e11bc38e86ab03520d4c3c389352c4e01bc4df96691b0e13ec3f288c910a20364b0b82bd13b91e1eb07822103524adc3ef8783262a558c4df8437119117de0f7846f0c7a1c7435586cd11221f64ada81c3063617dc1b0834e8bef01bc95b893c896f0a247d041fd83fa01ea0f7c42303dd11b611594e2883f11bc1bd837f12f907be23781ef083e27cc3938435138611b421f88ce88db48a441e884921ba1fbca9b806f29ca24e220fc1ef063600b401180290a6a173421a843f0876107c0378071050e039c1ac8347134e070424c84a3047a220a20fc41f087e234c21a89c70b9a0de41be846d0832132c6bf923488db10fc1b0846f016259f220fc435083e11b421d890f09a226a489a846888db1734b2b88c906965874038441f869a133423788a10e4e10d435784f706a60dec1bf841f2c72242c48892a511fa53ec03788f90bba490220fc349128507be237837b06fe07bc4ee8a0313ea228426689eb254a2574a7d89ec83df58f40f789d513e6107c4e19627086e24e491388ce883f107c86e85d908da0da6a5b88490fde0da2236c06f1272034c8cd441f8bb220f443591252aae245446796492cad07beb1e835308de0dec1bf84f70d5e06b43c3964d13b2510442888550ec221ac41587e3129e271c3e5895b254a27a422292b308da493c25b847111e2107c1c5891902b607bc4d785f711a649641e98a528f9713dcb1e944108de593442a882b10a221ac37e89d912ce27a4a2089b9087a1f2a4dcc8d30882502c9e188f104524a322fbd4412cae10f42e289af0b0a17da4b3c44521b1253ea2084330f974f6c4d74787ac7a11bc3c3894f086e1f2c2ec85db137e24c445084cd00de53ecb3347cbac7a11bc1bd837f0f96259c4bec65f0cc2582a4b3c6af09ee0d4c42893ab107a243ca5b96108f9758f43c3894f0d5e13dc1a984cd0a0620f4428865d06f60dfc21e87ca929f1abc27b835308de232445084cd2c8a198449b8851107a590a49bc5d90bb62314b1388b48f0f06b435784f706a611bc1189557107a1e1c32f8db7126d1e1eaab883d09ee11bc1bd837f0f0e274495289550cc224de42885d90bb648c44df4787aaae20f427b84cd0f0e253c33088510bb2176c4e09627126d253eaab883d046225f442893690cf64094913806f2cc91e1eaab8849107a08c41bd837f129e25f4428865d091e056c3c380cb019a259a4bec5d90bb6259eb3396272cc9253eaab883d0462198442885d90bb6253c037830d2049253eaab8841110a4cfc22689ec92874514038491f8bb217744a048d986f60dfc32f86612cc51f2e716810f0ea112ce85e935288df28142378a0b0f96250c259922711b112ce3e58943129e210c438883d21ba12cc4fb846f1416259cb1e8a05086e27342fe921d0b8a171c1468a13255a595c48f47cb929e11bcb1e8a0b12ce210c43885fd08de282c4a788490fde01bc2e38a1312fa13bc3e5497da342247a4a7ca0513be12cc4fb84cd08de58f428147cb940a277c25989f7099a11bcb1e85030f96210c43885c508de282c4b3963d0bf91f2e50289df096627dc266846f14160de41be8419016202fca0088d9108608c43b380f52476253a259c4b32c52247a259ca050846284c1bf837d23ba25f42378a0b2c7a089c2e3924888df))))) (q (q (q (ReplayFast.packedGroup 6 0x58e08a8423012e0de41bf816309de094413a897512e2072c266904e84eb058c1a2811484a3045404b834512d9058e08a842302c609144ea890f09a22762122c245099a136c48a4245923213544f941fb822a025c1a1897482c707ec0b181cb822a108c0e5809712da25c44728445278625ba0fdc37f06f2413c206840f20a63b241478f768397072c0fd8163086e0454211809708de25d4480897112d225acb3c8841107a209c442880f08d209141618978848b025c4ba846f0e4e1764226847301b107ee0e58115012e11bc1be84ed086e0d14b2b843f12da25d44b8896912f225ac2e2963d099a50042c285d92741072e0e581f5869a04520e5c1cb022a246404b8901121e108c48a84cd067e59820f7d627088107b619f82c4839704540f684412c4e0d0c0e541ed83da045421182ef099611bc394913511a659bc4f941ed822a00a41bc801d06fa07b42e680c3083107b6220962702c6072e04b846f12ea25a44bc88bb03f624a20b1c343022b045450481150396025c1be837f02c6134ca644163839611bc31e871d022a07b427d809706fa0dfc4ba96532c9a47744f986a90d9a225c44888852ba651342ee893d00de0c34188895b11e20b4412d9128822b058c08a806f22b6072a08ac46f0e4e072c0b184d92c86210444281150a72149c32d883f10f607bc13a824503ea0c4442487ef107a43740f6809706fa0dfc151824f071e4774128837920c50e3e6c68928854711bc39386830af608cc17380970546036449488e528c625a4048826e85470df41bf91dd05a244a4439427583ea072c0b184d91a2d07d623781cb02c61364b21883f10f6210444281150e4e07d4122944c83eb11bc393811502c6072c26c9643107e21ec1228071058207d2122c6f50d9907d61bd837f03de4a9417381150a72149c32d837903ea0c4c0bd849d20b907d623787270396058c26c96431082221408a868303da106c13a81ef05ce20f440790dd108a13ec29c85270cb60df41bf87cf0fa242dc86081f523ba0914b38885501a648848f386a9261224b4151424586fe0d5c6e78939088a59920fac09708de0dc4454967712f221542c0857d0d4e1a9442641ef88de072c0b184d92c86210c4388841110a025c0f7894b0cc25134186806f00e224a4160889312f107be23781cb02c61364b21884310e2210444288450e4e07b427d837d06fe47740f783550cc25134186806f00e207d442a86a9058237944fa41f58582247a0f7c37f06fa477423781cb02c61364b21883f10f6045439381ef12ad058e08a846f03960dfc1be8097130247744fd84cd2c8621044428d5b104e23b429c85270cb60dec0b18963254a27bc20e8445210241f423884f107a612740ad8a5282c70c34b398070822b11bc0e5863d06fe0df404b898123ba27ec2669643107a203c4208827109223b431b863f0e4e07b427d837106f6045421e843b11c2283c11880cd1ba617648d983db03ea258c95282d113de11141c7847102c609148058251868213c20fac35512ce21444f784b127864a3447a411588de072c31e837f06fa025c4c091dd13f61334b21884310e214e4293865b06f20dec0fa843f11c21074952896304a219fcb1295c728b60454278441d937607b41bc837b13de12641c5903e84a323b4a598727061a40aa0fac9bb08de072c1bf837d012e26048ee89fb099a590c421887103da283c2ec93da83db072c23781ed0c7a273c1288a0883db025c237837d06fe07b40fa89752ca6593450484350866477438e8a03135e27cca20858509ee1aa486241f583da07d4128d62708de251c21b84350866238450789bb03f71614ae441f588de1c9c0f696270396025c1be837f09b2590c4208843110a21c40fa8435086626ac0fd91dd11b256a44fa41fb812e11bc4bc9535125107d623781cb09b2590c41f887b0e4e07be35486cc83db072c04b846f06fa0dfc4e7896b138e1c748ee84f509b2590c4e18841107a20fc42286a9104e2214416887b2ac207b4b33865f088a11c40fa916683db1c741aa86610d062154a2685f3061a0bbc4e541cb812e11bc1be837f083e25b44f191dd0e3a275427b86a903da072c4df81fb13b1072e04b896d03960d0448741cb86fe0df404b896d23ba275427b846f13c61c744ec84cf2c8620f4354841f03da214441681c3108e13c40e541ed86a20d5c4cb41cb86fe0df404b896d23ba2754267837906f61074820411586f60dfc952896302a6282447a9643045a2084187915c81b30dec1bf896f254a252a04bc115012e11bc06c8919121e18f4b16871d0d56072ca5f86cd03da42920e5c09708de036448c890f04a201bc13988f8822b03640e59263022a27644f984d303dd04560e5926301b211bc25a89d5099e04544aa94fb2cd912d623780d90e3a1aac31e84d92265072e265846f01b21c74355835309d6045425a841f13b2255427a81ca896b132c275846f01b207bc31e84cb0e3a1aac8994275923e3f9449842518d5608cca5f41ef81b211bc31e8251022a1aac29c852703de196c1a9837906f659344f9895b09ee06b413a84b50bee280c21a89c70c761074822463b8e3a1aac1a98851112250c22fbd64d0c7a1c74a208da510a626bc44293c3289a0c3c47842758c7a1c74355882d28a1094608a80d908de094413a89e92c9a27cc4ad82bd92ce) (ReplayFast.packedGroup 6 0x7be0f78137858609d40e58137083f465c5044137839604dc30088d2826f025c1bf841f2bc2072c13a965d026e54dc3f68845102a4ae44f48435138e0e2c8f382b91279107e13a81cb01b223c487688f484eb09d420f8097039604dc06c837f088a22b446b88d32bc210d4119872f11962314a3182b91169111620f80d9088a0b0c47944458586025c1bf95e1086e107c0e581371406272c15b89eb04661cbca31894084eb072c117841f04ea108e8ca8a0284eb072c11780d9012e167c21a844d057209d48ca88f084eb00a429a82830b9a10d421181cb012e04dc1bf95e108e609d4b0e81cb045e04dc1bd837f281627a44ec89f3138e03d4222838b051a41aa239c1cb026e1d843b3880f10864ae44f496351279113607481cb026e0eac04b8023003a0dfc03680932bc2099c15c8dd70bc61d9c42192b913d224f44ad9421138d107e226841e88df10c42204469ac4e0b12226c0e90be207be0e58361026e0eac0f782c4883f072c09b80d9012e0dfc20e88f111a65104af089e9056e24f420f85c5299610dc43a89c7102a45f220fc0d911e20adc49e809706fe57844f481cb02165854b1f9235102e1fbc8d0441da32e072e03882bf083a072c469841f0692238220fc937095a171c9bf441d80e201bc15f82ef11ae2774501823112820da4507940d10861d9c90980b5071f0d1c48e436984620cfc1a389792cf602d426d94ae83970bbc038806f057e072c9138935233a0d244a341cb80e201bc1be837f083e47740e5833d2ab904de09b843d026e0afc0389197135d04de09b88c1135e09dc0378071125e0b0491389b284ef26bcb0e88c0826f025c09b8497247904de06c88f1115a08c421d88f3244e238c8ca806e81b3036413b8137045a0afc8ca807084ef0e3c13b875102f60dec1bf8368826f03644ad830b026d0e3e21e80d884ef043c06c40dbaade126c34e40d9871e036c06c841d0a7200b416d83d306f209dc801443f9bd2025a20ec0290a6a0a14133826d012e058c4cf820d040a086410a841d0e0648bc128441d812e19ac1e9869e871f10fc1a4841d071e01c221fc41d087e03641c7807105820d1c20f844d1302248c4a38a0f23ee2382226d6750e42142c41e883f10861f6443d8871259a25044bc92b7123910fe20e806f071f0c2c115838e883b025c06d85a302f619e40168527005214d41bc801d06f60b9c335841d00e20b0421f85d1068e0c540ac80c30fa61e5c42d94871bde1cfc7b98f7d26a6384a21fc09701b6168c335873500e1107e4ba88d3127a280c8fb83471231107606d80970ea2168c24880d90456107c21f841d089a234c48c83db035204ecb2e8a092c5a45d2226c22b232910fe8ca89d8883f46544ba41fb8bb607ea20ec22b083a46544f4441d84560d4404b837d06fe13e40af919511a6502c1ed965d14121aaca9b87ed0fce1f8c100887b2b66068c4f984c924c61bfc26591db0d310f6e39894d4871f46544ad40db81b6589c9cc4369a54a126a158cdf10a350a8e3e8879284eb0de41bd8fdc81b70dec1bf80db254a008c00e817b0126126c3a842518e721cdc16240db8052036429a8287004614e401683790a5e0b6c13280db00e2094413a88bb116a09cc15182e91f590a8e1bc8fd084eb036406d807104a2008c2978265005a14e416d801d02f6024c0148275125e0d1c03a88f901860a8a13ac0d901b601c412880230a5e0994016853905b600a429a8287003a05ec049827500ea25a41a38907018609cc05a8e9f05d23a3a13ac0290a6a0a1c13a834700520074061827312020a8e05a8df305d237da13ace2705d23882128c023005214d4143801d02f6024c4a58951116e24941a388fd018609cc05a8df481b70c2c4a888b7124a20c43b388432572256a06cc0d90616036c4ad837f06fa47744ab895f12a9036e06c80db06860dfc1be91dd04a227cc1a0962f2269094604b83432c1a056c1bf837d23ba0dec952966b04560944504834103ea2462128c3432cba0da2122c8490fde4a120fdc24f054107d61a881ab2695036e06c822b0616025c06d962703f603340fa895283f70364185822b01b607ec15b88b683f70364185822b01b6025c0fac2d104b6267a06dc1f503f60d0c06d41fb818a025c014853506f60df406580cd12625834168827481b707d406d81f5018a025c014853506f60df40fd8251116a5834168824504eb0834218870b2379094621b893d048b1c8c0fb837f06fa477406989c32cce26fc269844522ce569c41940db812e00a44a388e101a6583416889cf041a036c4cf41fb83f6180206dc0db0e160ac419c41fb83ee0dfc1be91dd03f624e4b3284cf22c220f44169167088a24d20fdc0d306fe0df48ee84371386133c89a41f5924a032c06988b7086e254a0b1c66b060d045606587892ac5036619d8070812f11bc0b1809701b20c4412840d986fe0df404b91dd01b2058c0fd822d08de1c9c27a817b022a00b41bc801d06f607d40ac890f2c7224541228507108222143428fb90946127495288fd02ba10f4458409781b2045404b834d1201036623781fb0e4e058c08a809704ea25b48928423108225c441382a328760c3cae280d88547058c04b815d02be036213ac37f06fa477423781fb0e4e058c128831128d211bc0b1831103f627542688d1684a304540e5c33f00e1)) (q (ReplayFast.packedGroup 6 0x563a46cc0132b050fc600983f091af004cacd466d802619b20dec0130379234e0099232919f004caaa48cb80265562464c01322d905460098150918f004c8f448c5802655d2460c0131d4d22fe00994c09177004c9b948b78026518245ac01321c522ce00992e89163004c90248ad80264082454c01321fd228e009924a9143004c89548978026439a440c013218d21ce00990aa90b3004c8544175802605d2017c013005d14ee009853a90ab0a2c1478e8e90a739d41468f3e909b134472748479f5e0a2474d48338422268a416c22711d5209611783669047176ca5e482180d257723eec54d2a1d1d4615487508fa31cbca5b4329825a0ca23e5c6b528551f162a18d80810305a404042d38466567a0b7c16f05a51efe397950c8f634df46f54789814a49e23c3c013052e06fc8a6478586c22a823a8c5bb21711d261d692c68e6b189470346d3a5ea228a368c57122b11b3e0d692808d97176c7174685837e18fe14b82c48c770b0c4ce4637929218044bd460f8d461aa4355947285e71f9486e87ed06ae032c117888105e60802300c24b048e267a2fccd83133208b447344478e3e111a2c0c4d31219111e2fc9274837f06fc2c08447056a2662223c1bf057206fc15b858113fe06fc22389c50bb22344117951d1c5e02d42e38917069a281a2c0c1bf056e16022f9c16d2aed178e39585d922d648ea2c0d1970b0206fc22382b5117a26242f185d904621cac124940322f2210c2e287671d5202c491d45e3837e111c15c8441056a160445e89890bc617cc4d085a3048e17de1e9826e8be71764118872b04924f24414917910860f642e285c70ece269491d80b1016a3aa448183c52ca9178e0df82b511ce02442238989048e09bc2bd83d11b8206744c6815309b6240a2c0c1bf057223540df82b9056a58744ce451b8a36458a2bec4d9118d14e639195368a6b171c91c452fa26a136c4ed452789b6231a28dc4d9131912d689a84d913b512c61258249271512b625889f1095a245a258c4b11226133448644b189a2136c4e944ad89aa275a239c22f29c511a64e9890d131a278405a8ad2889b08bca91444781ca17b49f54445904a223215ec663057906fe49d8445037e46544954445837e24ac119893a887f1764212c2331c5d107e08580c2871f168c13741bf837e0cec4938349068e251447b86ab03520afc459838f0f06226c20f84238e3e171c365438f816a4ad449d41bf837e0d1c47b41bf837e0d244a241bf8676249c0d48635049624cc26f82e5026a06fc3c1889b071e107e160893e871f1c7cb2341bf9b6a24ea016c1bf00590dfe2f382b286fb1ca4960437b8da61bbc36843798716203c41184250df24eda149c1ad0d5e0c9414987b10fb90dc623a8e3285df16fc9c642998d1a1a4c38d4277a646041c42c805b00b222920f7c6050c1e55920e5cc7716ae135c63641439c660366afe91c0812f199c2bc407189aa137c26d8cb880df089c112822314c900b612582490d820ce2014c72d26d5004e0e5802d005209dc014838f00261cb41b085f101b2234c11794e321ca11a44e3402d85de025c24b802d071e23c2016c09700261cb41b080290be203641bc837f0456538c3f487eb0eee21c401689d92c9e470c162945b2c4e19544e39521141100b600980d91a2e40942114029805214d415b8283057e01c400980d906f24ebca2094fd0285008e33583da803b0eb48084013802601bc15c81ee802700a429a828301b20de4011837b20220a6480d82ef005a00747ea801306e20df41d68e3b083b064c96d437d805a0df21b8c0d906f23f54009802d06e20df616082c304ee01c21b8c37901b20dfc80a8f1902323f54009802306f6404414c901b005a00741d68e3b06e24b6c3088f6302f6521c975437181b20de478c837f202a118c80c861106d3103c69b401381b2025c1be8379202616bc04f8369004614bc1328fb306f6404414c901b0aba0dfc80a82ef005a0dc400e89b3075a38ec08792db26423d8caf08f192a7e00f44f589dd0232111c0094299812e167c4ee8379012e03641bf901506f640441778695203e36141b4859f12ba0d5401689b3004600a429a852f06fa571ca2d8461083a57840a989eb2a12280c48e81650716477411389cb12f21414b1381a9107a250413282870e923ecc14c8fd4883b23cc501836912ba0364a0b402d805a0bbe06c87be805b00b421d8a02805b025c24b843f005a0e3c177402d86d203641be895d13d627744798165005a01c43978d1728761364266891d141e13b44fa402d91e6277406c802d0052007415f834711ae030c48e8159027602d4732438f81b24ed21b4c369083a0e3c161841f11a6036468b84238996590220fc0d9045e4ec404b866b0b3e0dec1bf92a50876036404b88f1281626bcafc80752cba4b021c7c369083a23cc115842286d301bc038841d01b20afc16088f311ae280c4ee8369141e4f641c7441d812e452c6eb816b083a07bc04b866b2c42452c6eb816b083a03640148379003a0df413382c30c220b8488680c30832132c68b891911a602d475c441d80e209d611e82dd2a2507be8cb8a02826f198c4b340d983960d4406c80970a4e14d41bf82752cba04dc2e881ef083e10744788a032bc251042e389e91bca13e4435886d0216574c43d96150dea1b3a20fc41f0395) (q (ReplayFast.packedGroup 6 0x132c109820b0d9207ac05f80b10ff221941fe841107a20ee46ca8dad161e36442d4853f0d8e4d645438c412a3a172243ec3d30809105e32084051062132c109820b0d9207ac0e182190e0a13fc38984fd093612640bd8679000a065c34c83cf05ca105c678861b1b3119063208db09063132c109820b0d9207ac3ef8467081636c23efccdf1a4a118468d8d15079634b2320c4cb0426082c364840b03d5105e309887d0c8e19042a48d57082e34ea3c0c4ff09fa044c22c8ccc880b132c109820b0d9207ac0e18ddd1a3a13fc27e82e51a9633c42a4803d1b8e377c3fa861b0d8e1db46ed8819080a105c68c8d948d9304d40f1834d02a60b8c36487810fbe352c14782891bb635dc2db95b88fbf13fc1e8849a8f0304d43648cfd0e8633ba364c7050e260fd434c911319f91a160a4855525ba33a231bc69507a244b22f4ca7f09b22a422f2c7110e0617a42f282f10d35146e77b82891ffd12ce27e86430caa1cc435a86ed0e3611a62e585cf11950bc632b864f0a750bb6259839683db060c97941cda2be4b82016c02d0a36073446e402d805a07361a481bf03da0a5c9a3402d8a3600b41178223134a0d1c490402d8a3606fc14b82ed12fe00b41a0833b058a27e449081ab016a26940df80cb05e2223c03684690fda1e0c0e64469848e54dc394965f14210bc64fc8921035602d43b1877f039b073426a846885db146c0f682ed035224841a384350d090bb60df8273019618dc17684f5140d0bb60df83570496091c100815b05da0c044b042ed848e092417682eb05e23eaa31bc1bf04e61ee43ef831f853e1bdc90142ed837e0d5c125824704920c7c7d487df04020bb47e7452f81221b2228dc1ed086607b40df84350a5e235446885db0a3608cc2e38e2e8a5f1b1431b8231045e088c29787808c6f06fc06582970c6e27fc31f87a7123518fe05a90a08c6f14a429b86c50ba21c7c0df824b049245dc2e38893242a4b5443a886b01621da486e90a721e201b41448e0f25223d8417486790c0218fc31b4781846226623a6c6b5279d1bbe334869a8d6f0a347d3463f837e0a5c05a82c5067a23ea2c0c223016a47122bec0b529e914be29789fe896b1cac2ff42f3819623920f6c4b505e607b491381be896b15f446e84b5069222f225ac57d118607b40df82f3250a1f9486e921d096a09cc45c457d85e607b42c0851b0afa44d228dc1bf117a146c4579277108621c4449458185e607b40df85db046212c62e3938283db07b4258452f837e281c48b833d120d07b629782f303da0d1c490871f037e45dc2e3889311fe21b4016887b1226160493a452f83da12c41a58916896306fc25882f28a3706fc19e890a896317c431f41ed91a207b41798223096202d448044b185e607b42588223037e032c05a80f50ec24374878834904e62592258c1bf01961cb447b41ed85e612c425a81bf019617c405a92d103da0cec4d241ed837e0a5c0f644b58be206fc14b81ed11b912c601682f3096206fc8f282f289631c7c0df88cd0d52135c2e3924285e7146c25a82f309621bbc2979197120514be11881bf0a5e02d4909876710861fac93b9285134a259435b94728ddf06fc4b98917016a00b4111921313e21d8c0d5877f095a0732307c77f2ac514be11881bf016a1e04909451b896a0bcc45788d1117200b446684d1067644d445e44b5896a146a293c27329d24ada28dc2f3037e22bc46188d1044e06a4139921d0f721ed442287db24061bbc2939162896b0bcc0df84b5138a245c1398223016a48748f69212896b06fc06582f3096a0b0428d890913121cbc47b451b837e09ccb09921d016a43748c7890285e70bcc258c2c109690bce25a81bf05e6230c46888bd250a44d43f6881524420f64258857d11b912c60df834509da22e494788cc85e706fc17984b1232e281c4e2834512e609cc8e7921d07b21ed427687db252627c2258c1bf131226941a2896504e6473c90e83d90f6a13b43ed929313290bce0df82f3096213d4390851b1312183c4a685dd0a5d146e94291350fda1f9426c84cf102a43744de81bf2442479c90e8d8d261220343a6892c896306fc4cc89c50e4654dc3f68769102a20c48f3824704962564a0989e7071626b403685a104dd0bce0df83570a3626644e2872309f617748ea95370fda1f943f3881521ba21ec910921d121e25cc258802d0d4627c4146885124ea12ac179490f84e606fa28dd197046206fc4c4851b12ca00b44ca92bb254620f442190dd0ece4874146923a8a371c84118851b29de06fa486d0dd29c914be0df83570496091ca0986011322268432f90eb283112d6297891b096a0d1c4ce44b593fe272448684b5141924360df834b068a26744bb928504e64a1a297c8d513fe27244868a0d121e14bc4ce490f837e0cfc4bb80b52c3d243605a927e921745dc45c4907a2ee25ca480c1bf242647bc3b4897f10ea224a479c4eb036a23ca47ec54b0ba1165e03392368b23165c2c8853a91f3135c92b48f7816a474a47ac8d303d523ce11b910291e3038c01748ed89fa13a43cf91210e3523ae11894be91cb08c489147a7868e0b12000c001001a05123b5cc3117362f3ca108c428b1f08a403a876b27b516362c7850d0b1915be2b795468ca71e9c3ba444584d20aca09bc445026d004e009865291c7004cae148e18026) (ReplayFast.packedGroup 6 0x39a4c0c78f094125fe5c3830b158125f683293b31c9525ee465869892f302d45a049778316064410e4975946a29645499633153525c678881831fa925be05180c292db2f4c1878ae692d7258c2e8496983063cda4b3c24f19c2087443987f88ebb1d7403e4755a07640dc2338f1c8e9f1c2437f869880cb029403292528a1b1d54286933a80cb029438281db00ca1d3a0bcc1790439259611a888292c7232c36448bd807e289493d8859117925863cd9316874711f41d1495da8be22ca4adc18d032a08724accb93156e0c445d449578da609924aac8d3043903f608480fd0439254e4a98e8b0a7e3a224a9c5430a8e3bca0d9c237036607aa4a8c8810dd9253e2ec9184929b216485f494b949629d41868a5c92934f5c172494786b60d0c197873b0f3d25160ba848e9287190c364494191ae130249fc117127b0ba42d6493b825205e207ccbf7159a03e249ccc3506162f7a49bc163060e15a42d249358a923602498cc23061a2f5a427c5b7283515161888ae88a3f24c428f8ed905123fa228fc28b051e3a9225fc4bf1065084e46b84c6828f04640e2803904261db40a341498a8a16a41ba84a70c36213c28f8807103a05221f7c1bd07de02ba499ce7b1ed6071477d49319cfe3e1c1468f4e925f3d54743828d1f3d24ae26e84cf16a906de0dd81b7005d24a62429246924f49b493b4925840e47aa491c35d02d60872490c5db29b9035606f80d5088105461af816d046a054444181970112234a48fc14d02aa1e1a48ec3b306e1246e26f850092331e1c1594917854a576248ac3b906e1244e0328061043924462a090b0921f1e3c22d490b83a60872484cbd7061e2bb2483cf271e461184795490381560872480c66b0d3123fe35595b491f719a4248869e91cb4e5c70b48dd8cb6165c31086230c0d165ea92865a810b02142cb456f810a15ba13bc08504ed07be04281ee8533021414c48d5810a50b2468c0852be92336042960291870214aeb48bd810a4a6245cc08527ed1d2e042874a915f0214a3f48ad810a5742452c0852b5d040e0428102914702146d44897810a539a447c0852a850546042815090fb0214a424865810a55aa418c0852ac91fee04295488ff3021484d47df810a55ca3d8c0850ff51e7e04293888c0f02143034781810a4d823b8c085243d1d3e04288ac8e37021494e4713810a228a386c08521b51c1604288a48da7021488746c9810a225a342c0850f3d192604286d28c8302143a74007810a001a31bc0850e350876042821c8a031c74a1744ff846a54e227ed2fd07ee468a279c8cb0d3512ae7ae82e91e8912a604285970749113e04282470daa1b7c2e5910f0a7510061a1865a810b100469d844f19de0214680840d051e36b222fc00d0f51113e042840f1a01109601b9218882f0f4425044058b2a14ea200c085080e34021fac03726690c8e15a827e84370094142421985d224b2109d0c110321002105c2e9059906664cd8790829355e4007844e817f15243244085810a02fc0cc8149049e082c94180bf0416021419184ff222e024432a8498841702fc042832309fe195424e4085810a36720ccc085082e3672042c219080a082c212845f0332021410d821319ae34740c18d8a810b0fd4042937488bf4c1c05f442585c602fa202c7b1017d0fd605f84ff080a118c21283f508be0f2c6a7445f8aaa368468e43f5817e1094202846307ea1a142058cfc884b101423180bf05c6345220bc637017d101605f92071b3202fc9038555080a346c0248687078e102c1fa8cf6880b117c05fc7050e1a132c19186ed07f602fa191c0850646105c9bb432389fa01c419184cd09a62df2191c4fd00e22ddc26c8b72817f0c8c254840526ca109423380be89531184212c4091b6110162048d988647171404284fd0a02105c9bb85cd080a19045b48b5f16ce2dac25484ab0bb21094a82833f16760d4c2808b5f0bb22da439584ff16ca086427987130bfa48ac43586630fb22ccc92883228c83021420b93770b9a171427e85010c8213441138c7f2c623272320c085082e4ddc2e685c509fa14046408c9b194612a425585d90c82474461d46418c82021420b9377067e303c2e68ca324aa0ad45d84641857e2a0220bc08509fa105c71c8b68882f13f48aa4405881236521eac0cd0bb2478a05fc7df1a3902163648405240e021405f8d111a3902fe1058347069a132c10986c903d602fc27e841707aa326c61c91930bd1105e1a3834d194e465c62043d5880a086410580852b5a1c4c16f830506820d1c26582130d9207ac05f84ff09e614042678a811876303c6408c9917c62bfc11483510e4654dc0d680cd02ca4d22042c4cb0426082c36481eb018202fc01680bd0432101416f9207026600bc1a681c309fe0f545878cdf029233143c080850cf219042a184170f520eac9a8464184321c4c18284fd1a66351469a846305d22fa45f084cf17c5105e01e9218810b08641059113225a02140cb43d58432082c34a9113225a0f540cb44058d92086427f820b080a105c66f86410936065c1e78d148c831b2420b8cdf07a2101220bc405082e190401a803d0ee221f46684771879a332a320c417080a1b2432083cd07963352320c641080a20c40e184ff09fa1fe43b881470fea044c22c8d988ff3105c43e8cd10c8210144188347069a)))) (q (q (ReplayFast.packedGroup 6 0x1dbe3b780049ba74ac48688dd2a0171fac4388fe29fd30aa4a404fe58cd238527eacfd51bc93f8e2e385fa9fab1bdc2114fd18bb64e0a6ddc0b51b750d9ea7183671f9f035c65e4b7780e213645bb407380e6534a69acee71a6a4232753c5331d4d3ea67d483a698e3133426c8c709f73150c2af9190826f2f3c6248c43026e2ffa7d9c54921292c8e2ed85d916453eae395871f194d3ea6879856e9f4307840ec821c9eef06f42644f7583c656526fbc4c708b937ce0ef81d7043929363888a4c98b704a46fb49079be6241c2338c5a9ee71c5438386989eaf154446886d50ba13d5625f8df09e9f1cc434c4ea59d4a3ca22ded45f106116e62dc85bc9e971cc44bd4f3f840e10c24fbc35d13ed3c8e88488aa9e2316fc14c4ef3a432416276cc2f116752e165c282e49d93136c26c8b5c9ccf00ec01e8e669d5b0d0411f46338e221c2c31988b49d4f14942e84ea5a0ce119c82f4ea1844204ec26f91c89d3f3164b198c009d37190c4cb4e8fa95a00e47424bdf84d62f7a032d32700c93a2e01b873e889f173c22741ed88ca07b213bc3d304ed01561b9805483eb08940fa41038142040a4aec60312b911162f68444917719d445d49cb8e4a272a73fc16b14a539d639391249c9f0f24a6b4e398116021c047802d005d1b4e12786d2822b088c08a4e2789f243320fac4f703e9040e00f81029c43512419c4e0fa0ae41742338f2491430b0c01688a09c170ca41724ddf8c4e377a704c30528aa21ca62dc46320a92fce3938c5a918f51544634acf86220c34567498d97e62632703cb1506162fd26fec30b17c537ee009869a9bef04b410e4df58e6e1a6265cc14d033522864508cb89be7418c89f89069be31c6c4614deb8e4251ec8b14de9871257ba4f3c9e70c6d377e31281329bbb0b941a182da9bb708941b34dcf84e253b26e3c14f02ae00ba6bfc155029a00ba4c9c0d31325100e20185c28bc3234c6bf45df8bbe1784178940e8da733843694db78ade280a6dac1bd098536c65a39504828f118c0a34dad841a02bc4394da988b622aa6cec5511b39369626e8b5297a730a461b8bd3188e50845d04b05a42e093257ecafd15fe133c582493b865224ea6d0c00702b105e638681789b3b20c432d4d999fe653347724d95815e234c0dd834e94133f5475c82891ec51a8601b86a09257078c50441cb839624aca508b5c9b230a2c7044b77899a2dda423c8471e8d0ce61a782d10671362e69a8ee69b130a2c1478eac9b071a6496f869e94130b745044d7f836e0d3a6bbc5210a5a196a6afc5230d0d07b601a81ec9abb0a2c7094d5b90b200bc003819a9aaf16fc1404d4f8b7e18da6a5cdf91c220a3c71f4d45851e407269dcc1d232e318a69ac28f1f2d34ce744828d1ead0e8e04283a3043934b663b9197185134964f78fdd051a25f268ec4a31d51346e70b8d15851e37f2688ce57211a3e64a2590709a03383c680828d1e95340673d828b1d4133f68198f751ed133de0b6867699e34ff44be828f13dd20ce19b8832861305dc33a82d106112f5e11d8bd722612bc6140827f0a5651c2562cbd915e22b141868ada97b34cb4185831117b133be6499221177d33a65708c53280a310a574d49115d1337e1148a3299af0124aa04cd58b661b0a668c0ab277533360c184671c91332e0c18e4c97bf08f41ac90010ee62f7a662c02504fd32e62e1853a989f082410b819697ef02ac1424be18a962a82344c7250d11272e393871d197d223e2a686d9111d1aee19c86bb13952f7e2b687f897af055445b4b998b6e4e146ae88cb0dca1a6a5c3c54b2ab6546437286db111d2e16168834e96cb19a4a224b3b8e221c0c34d4b0f8d761afc4714acdabda42ea526c709149926764ce88ae9583256c9ce4ab78cfe3f8a557c4dd29712a8646885d09523454c34c866b04c928362df8a0c949b170c3374a138d824f3247dc73911f5284629b85290ba1283e5c28813173128361978280941721948844a0986720d3a503c5210ff12816773867f1dd5240639c8900940702141d349ff804a039a4e0c23703d51b7636e89c093f7501c22b49f98a861ea24fbc66f0c6d27d6321834e93e714b488449f18e621f7a4f7cec71d9e0eb46fd49ed9ef6119c7c049eb826600ba4f4ca61143e0c2c52649e7a44619c429d49e5949e0c3453249e38e3a23e24f0c4a32ade126a4b6c96d18b51bd611888eb0dea2aba4efc4d3189127765308a85061a29324ecd4b11bf926365e7898d18a5275e1aa80cd28f12756611807515c1274e241821c93a3133426c8c4e8bd317a426684cf150d273e1168a1c939b136489d42ed8cfe0bb24e5c6bf0a7525a64b48e56939343dc6fe49c7816a2dfa4e2c86513871c6c88449c18dce18da4dfc1e1047d26f619681d7069d26ee80c8467203d26e66528cad09ba2db24d9cb8309b22dea4d7c56f074926ae7948e0b075a3c7a337c6730cde14ea4d4c297037e0d7c13c832d10b208724d3ce5d1c620a2c70d49a591ae268e0de84c693430a1430ec53305b516f62de8636839b18740e6447f88fe12824cfc32d0156348a4cec32d0439266e14b81bf06be1b942e585cf10ca14ea4cbc6db0dca18da317c62f0d85265623d86369323556c32085b312d524ee49d821c931b0c3c570491f840e085448f81969253179c1a0828480cf019c49449898152) (ReplayFast.packedGroup 6 0x494e71982b320da526a7abc7090dfe3d5a503ca0704dd494669982b1075a147a927d0ab157738cc137461d864e1874a0d41f581a607d23fec6af157514fe2a185410a7e3e9a3aec75d0ff93ece2c2954e9b13323c5dd8bf1284232ba699d5031a663624a814bb98e7e4b0c7d94b7198862dc4ab88bb8939f0b4c4e7524985a649241148a64a497085409988f0a1a308848684eaf85163aba924c2d3139e2b82923c7210a152abe5579496a48730ec4e78cba93db27b477e49e3987e31045308c3913c62d124e7c231139d490605080e6970702d45c1523d8ce62292563cac715b902be3b990b9015d382670487091eed322627a84f909f6322291bc215287948d63698264a46704cc101819a93d7234c4f542af855e2622828d05120bd48c6392871f170548be20683fb0985488e8aa84f0a43f04642318d72a38b168c34e4f95a8ee3e540ac4b37931a4e0c07c4939966e24e21eac71f07a93a2e2a48e8a9c4f02f494a427d81ba09f2222c0e5088936561e390128c7718ec01649b1805a0b0c4d849db805a0b0c4ed4d65803e365245ec02d117923b639888ec999b088c8e2411586ae0452447c6e3111d332e6668cca925324a4a404967848e259a0a4c461029123762a688dc896713a42594b7786aa389a470c55111c12dce6b28b7716e517a62f48d65255e02d463f8ca124fe326a8f5cfe923d5485e906833f270948562ec8c8595ea32049dc8c84a41f468c35a925f1a4532ee6158c3d2c6230ea5baccbb16f62e0c2678b74966f0c4459b497f92fe2e7a903c5d9175948168bb8b3c9eab43342854edd841a08547aa4c119cda3bc42328edc976b2ed46088cad22ee32a28f6c25f056546ee1e994f0a18f3fa431b4cbba18e13742688cba9b5b16d447e435d86ba46ea182cdad06091216242821ca3d7086c31b51e9a706433611690cca3c7096c16251dd84b61e3a488c67f122145663809158945b08c45164b3396662db41868b449c9b3934724515184d2454413250e184d21e3a845c3c704dd41ee87083a905653cd60d880ae826f04dc61d49b99e6a422c232907a8bd317a44dc51db9742488461b51cf83ba075438651c980324f92833d0671f0215047be509f88f211dc84f51c3a07e1dd47dd41878cc205740c351bd837a45528d8c05f077a48fa4e9c71b13a54576380915d0ae61fc2336c66d24cd018e03180e68edf1dbc03d519b8dee45ca4dcc9b91501431e8638cc0a32b089c28549b9952e134c54649b3937226cc26d84df1981464e39285fc98c3318463440e381c609928c8ce330f8635aa58dd10b236214b41094a7f98fe29fc61c844d19392ab658d84dd1559463e5919382a2ff272c390872b198523c606f88f0a2fb316c4565179843a3d56057817493a7274c38884811415274e46894b514163d544e94b5f96d62d14518844d16bd45d6aa7846ca0cf15242a19066a2db31046558c87089a2a1a8b5d4250985459e8b38f7aa09b413482b5167aad23e02828d05108c2419a726ce4508c23932826d04d20b931862678c60a2bf1c048ae49df93be31525b9cb7d09a62dca237c3fb08dd4576384871113cd3a061ab95b09cef3a049848e76a2b31c24388871513cd4136230904ca24700b4891433596d202d4540421b8b7e0cd410d88aca2ab235c2645153a2064432498c93118e945368cb8c3e810b3ea400f80210109451e598830d16b5450e2788906a27f25f414793fc8c7f08c431f505592f244d482a513da15a5062899cc3b17c60c34652513195a6326a229c3ed08a614ea896c727274a1c9c34144a9885612a2895d2fd0d8252a2337c66f2381448e8818a52a22f0d3c16e8a1290b3216488649038152240a889c91f0565354e6a98794a21f00649d45107a8522672881c0c1017a216287fc18b21ef21f49294837906e48220f6c67f0a8207b25f3cbe7061630fa466c477119943c64be8fdd05164ff283ac66720e925e64bc8a5ca1d701d41189107278d439e39195aa9c0f381c62a48a18cce2282872d5d90831370e390896c8ca719846e143958ca60e524ddc9bb1e31438e97a8d4f1ba1406ea498c22965f02d43c2c785165e2a8c1878b4c95d7319c57583111839007680d801d1c75436e30a826e904b20948cc93909b5b08546d650d985725762868c2231441433611882271429431e26b8cb6a11353f480e4f9581ce001a151c31905461cfa1d0d56d0741019e03384309dcb42247ca828f1dc943162b584309d1b092474650bf9d960a3c82d48a18e12199445047058492011405292f510b21c1285ec36d141a18da85cc207227942c63989518a15715ac50150a9984e465c63a4f519fba0a2c4be4e839ea23a0c1468f9084fb09f415950a58bda0024072953ca143032c883509f9eaa087284dc66f060d0e863c783a1266215cc183506d8bda41b2840c117059541d633483a6a0e342349aa8e569c2f385c1d68f82a0db0394159506b886a0e824c5c98b1c8d415653880b516ad413e88a94a905c9412e00a958a9eb319bc1814e8da04a0bc235bce8d0d6e3d62815c5c7163540962dd85bf0d09243e48792fc973309245cc412183ce51da07ed44728ee048c09080fd24a540861b6836b141a349ca36909f0c6e0bfc4ce501f98b60b6a042c1c10109404e024954aa0230cec13f49478b8e31da325c33b128d191632585110c89)) (q (ReplayFast.packedGroup 6 0x394836930b02a2024c9ce815703a2348a65dc611081a15442a5869d0aa614942e28433012203ec65d816f0f1e44248269243232e328c16992151c5d32ee50c80f9131a08c465d919d232e25b265dccbb089a3212856c54b0aa609bc1528e9a93e3021c02f80090881008e4f886b10d66238c011458f8196176c2c7506f862245d21bcc0cd21920de43b04e71a27a11220a4c55f029135167b18d451d71398e93c90c69cc3398c738828b1cc140f63e983149047533c4114dfb8e6211a42e58dfa9fdf01ac16194de9d3f3a7c5a549458cd225122cbc54d0b2d3f1e2188fbfa5c62aea7bbd0ad01e521e62a589632ab504763088fbf10f23ddc2db8249132e3f1c004915d003e04727e3c5b704924a24a14801f22ba10c27dfc5ed242e10dc1624f77886a4e12728c69507a223725afc05901cd08ee11d8fbf20dd12361ce848c8edf00d43b74b51841e492a41bca7f22da20dc5af4a2f96b228bc5a8844d1681050672881411bfd20de4f184d70d5220da683c5b7241a0a0c0dd87f89973440420c485d8946517424e407980f221749a94bd38b7e0a0a5ccc6f91a0d270e5a486cb164d268637286db0b96279a3accb4724cd1d262508ea88acb01ac25144ad8a3e34cc3a482b088f3324490e8bbc84b311e44e1423b8aba15947e342178abe0962046c4810ae618a433b406b895a0234035823b042e443211dc06b02a6268411d808d056e01ac161952b124a06740b683d109321a5c34a8341086e1d624d0c08d021601ac0a9806b2232270420383f929b608ec15b806b0f4a0d041378d27134112b60a9806a8103059c65c406b810201ac67c4081821e042c035819d01023654256806b140f0b8c0ce44ad80d606740aa843d010208ec3b9819f0586281c2a58b87081a0fec5cc8905117e131c2568d98940f01ac227d0bf1ef10206085806b033a08ec0cf816b21aa1dcc15b843d089e2f4c040444f8476281cacb4081887a01ac15f823b056e067c0b590d50ee642e4161826f0ff214b42ba89c301021034a8c9445089e413487e8bd5202d0206295806b04de091c15b819d02aa020469b95d9141a0a0420c8f77068613c22b7c56f074d3a6e92b8eca8d13449c3444e45879e360a716c45b05c938668be82e480d702340354d899fde42ea035c10b00d534ee2998ddc98cb0d6c1a74be998822fa41868cac97ab30745ea830d18cd313e63e8c29061a2f6a5b8cf7b05163f824b5c26f12bb091c034802e8eb31e940cb82e502ce45f4a2f82da866f1554acb406b96e20f44035824902020cdc2db8879086e25743ac8c4e92bb01ac5b883370b6e10dc43c83d1049208eca7587598a960b0c15b859312ba25aa19bc10100d62dc41e88759189e1d0c11d82b719d6062c4bb88af01560cdc7f4874a989f0b0ca7f82b705020a0c1ad80ab12ed1d665b883d100d608eca7586950d1e1a5c15f84370476065c0b494eb02da059c62787a50202319420383f90096092411d82c3056e16642c98759237a13c4a6386c898cb252437686b11bb92f5e612919718e52e9681e8e4496e301ac15b8101058609bc21b939f087a4c9c11d8b71174a283414c4ba5a64e2e94a754b7184de08ec9938b71174b062c4ce4b718f4a07446934a11849e33843d291190ff126864d0819692af17648e849438f1e375c24c47599386517c50544c9974a301c632917718d101ae21e806b057e0b0c26485510dd20b8c1a7951914224464360c2df0d7513260358101057e0adc11d843705c61e940cb9119189e53ac0ad816d26621a5432a926d0e6a0d3c1aac6c1099101ae21e82bf06aa1d6403589430e861a3c34b854b0586255c1a7835b1541255e6758e9a8ebb1d745ab494386aa062c080823b00d63dcc10e84950eb20554aa0826f1c66040411d8f73000e503c15b82bf081a255c026906713de250a4abc24715221cc42f04943857e03a44a1911716e1250e3988a0b128634ea035c75906aa062c16192910932255c134955b2a3e19c42b595191c5a01ac20691150d6a497c5eb495786aa05540c58101047609bc1278ce1043a1d6424c840920ce0b0c94882b7057e03a420682dd217620844f789570bc2445c0268b71839638643ab8f7a92af093c670823b01d21b9436d864312ae427c69d804d1287459c3ab8e4c8eb30d544a18759092a19e40bd80e904de38cc69982b10a3e494429f925926a51d661aa875912871d0c69b475989321d641aa475da32e2d023acc46b056e05ec07482dd04de208469982b10a3e49443ae839686ab0adc11d82c30f4a065c88c8c4f29d605a41aa87590a961a3c34b8e9b15411d66858826e86ab08eca758679032e05b40b4815b189e44643d282b7057e05ec927857b25c616642c9868f1bde0b94125845b12860d3c16c832b0e9613242e988b506aa0b0c0748d010562147c02880770eb21f4c18c91971b122dc48c2838b16c1493e11d94eb0e9e065c0b6816902b6313c88c87a5249e09bc1728a9108b61cc41a784c9086e49b2264d2c507f21322936d25106a942c654890b10ff1268602588be866702ac62d83331341499ea4f8b48a4c74564247525990ba01f2725ce4b051638aa5e9c4372661264e140852b27950d560fa919717922f4c60d8b9318422d041aa899283eb308c62e8ba716ae31b40fa8c7693df4ff47ee828913dd495e7ef82891ef1) (q (ReplayFast.packedGroup 6 0x30c0edc1db02b2242a516c233291e01ac51649758d8a25d26b2c0171ac90d9e84b8366860b515418248cd919a282a85ec35921790fbe00f83ee91db1ad4476520f89d2483a4efc9d113bd43de0ac90f684371c2c10d40fd82b203f27c9c0132aa5177e1d092688b3f167c2ef4f09845a4842771c3d1265110162cd84049cd31c9438f8c7c982330447348e7308c63b8a734c46108ce39a277fd49d1dfe3c242318f929dff11842338efea45f46940e55217856e0a02906c2b70b6e0a0c90692171ac601aca3b81d0a42f0adc1a0920ca42b16c42f751e9abfe1a1a049c043079a024a8e8c23511e946f68de87270e52308a8decc750e5e309a8d4c4d91839431696b84489fbf15442e84f3da1ea57a42e14f2b85ca074497e4e739e563c242048f3d08160a3c7394f7587f20022329c30f0ca53426107820703d532163128258925738cc836953b24a518ce31984308b4b513c86285a48e3302f4017417382e60c0238acabd162a45dc56a45f78e6e2a422bcd51d19090566684815925ea1c3c10883591fbd056697a81590e1e1c1c10883591256103c376415982164be467c8ce1049e17dc670824f0e321c540228cf904de064c08281591eea024c02f85790936128c9e8865708a64b620acc04502b204148e4519d821e0f349768743032601048e4809302b2473c7b984a297c3152ca8c91510b49180e38c87030e22180c5f0519180d600b48815179950244d4530516d80d600b438988c0a2d30b148afc2a504dd454634b868f17c144f6809826ea2572dac1608b44a1ff0aa4a8350d7841a08444ce4485890a18da0dec1bd08b9386639c8359281e240470c4e2b9c5609e416887110e165162785c53b115209f26b3c7391e15133e3558721099e559c8e3461b8c36359a863c24f0f1d42b6471874ea0df11c407e4487a2be121a7f0c207042a066a7efc5cd125538ae012801704f22462410c8211c6519062a6932a876f017c1db80928aa7154c96e44598ad6049c972847508b2149435c95a108521902415c04103264bea238c1911c5502564158201012a11c22c4c3ad0b113eb63358f4e829701ac0a5910e9c5701ac87f4e09821e4c82254c1df095237ca6f8c9e70add341e0a593949977176ca7b4acda4a600224ffc25d058927c65b8906093c73eb41458fbc93a70b140ddc2ab04dd03ee37680fb0375267e45482c4932b002483685ed132a38ca41bc25904390e6e2c2906e83771d3c37640fb8d661ac447140e78a924c1439f4067842a019a034c61100d246f422085510a9642b4208855301ce03ec8de861100d211041fd80e7058a039497385cf215a15444f8826720da06ec9ce80931a4601040e841bb933e1ec44a440fb858a1a74294826f04ba096c15280fb0ee606748d48d7e81f703ec3c28a19016a3b2a073c36b01cd048e9858aba81cf06ec15a8611237a4b9c03483fb0b9e10342a590ad08220e6c4e9826f04c2039c0918159002e4a242a585cf081a154434e90ad0822154c41b41238aa6154429485250a4200640128123024a2b340938a031c120cec8ce90c681cf152c13782610c2201a48de85cf0882103485684110aa6012c4f18acd1c66467482b80e70395278e2a9804b0b9e14a401788f113c6469490683ee93c7154c292845d232246740e5905693a715442a5869d0aa64e749448837906e26cc6cc439b83760ad430891bd00d20fec2208551215a1044292839b23924a6ca08439ba5ce15442a5869d0aa614842e2826f0ff235ac683820f233a10c42e9883718f247a463a41bb856a18448de92e70a96148411e81bb04de400489e41bb856a18448de92e700d20fec2e78441081a15442a5869d0822154c29485250112020c0dd89d3047a020447884310e16268c19d839a93a710442a985510a960cec9068836837708f4220869d0a521494290930b085605b44418d5b0336048c0de81bb01560e6c41bc0fb2bce3f7c1448eca873711748268bb480d3173c034435f844602d48b440698c2210cc1fd840d00d20d7c2a8854b0d3a42b48de84110aa614a429285c513a6278c4ff83d704de0ad41cd82a5055608fc1a791a31976012c88a8836997717848bc49ffa37a01a415a82671975278e048816d0d3a435c0cf819d043e0d3c8d19115209a29fc4f1916d0bd238d24e9c4330aa6152c4e9809127020f5a4e9c61108660fec20680690aa2152c34e90ad237a154c29285c5056a0d3c8d18457106f413441b484f9982496c5bd43a985123f82034c611237a0b142a8854b0a42154c8a8836d06d64b9c2e7843329121034856852500d20ef4043808b1f2a039c1d4904d08ba27fc6f843a98bd2415a073c3fb081a154429481bd245e268c172912b24d2116a034c611237a0b142a8854b0a42154c8a8836d06d64b9c219840d215a10441eb826f1ad60ea403490bb0f86213c4e980e728ee383c55288e513920a244b8c9711c554546048900122a209ba8dec43d0a96043c13782b70aa21a7415f806b215a18442e284372ada523c8ce80fb17ae1d744ac91f91fa2308a8cec54b0aa643f28bad109209942b62a990ad22ea148c1a082b705023a6a8bac10b215944f63b987f8a24f08c485350ad868e42b2863c457209a132285fc157009542b62e790aca163429416250ad8c221544294852108220fec16290ad04ce32ec4f884410012) (ReplayFast.packedGroup 6 0x13d4abe4dbf99da37b46df8d929bdb119c2068d9e9b7f13dc27a840d2afe56446cf4dafaafe36fa6acc437186934366868ded081236ba686cd5921fe0a3c68650ff881636ba67bc28121fe225c295853302d633da883c46907b5427e275909ea157255488c500b9422436a5dbc67f16092ece117952c97633cf4178495580d600b4044808312a92e5e035802d0856017c4aa4b25a01614e2520d0ab20e20b141a48bb1176e41c4520910717664784592911b068e2e5a88dd0712c3a2902471c8e321e9441e16090ed172d0e3e048838ea1cb102c1eb50bd845202d40d480f30306071a855cbb10582465c5cb509f9b12126a838c2b720e137f66fe8afea0e32ec48cb9070a0fb171c8b95071857e0adc5cb4f37a3ba0d6278bd071051e525277cc2ad05892cbe5978a189cc33984146828f1df13c067308f1705123c1a5dcc24d177139ae79b8e6b051e3c02837d12107b5409679882c49c0738349248e029e6317ac8f647779dfe3044144828f0eed26e683e89b91ce611847985021a62e00dc992501f920649e23bbcf171ff2118c7f8420984121dda7d4c209203d32161048c849f4308248a84485841212126d0c2091b413e56104916c958308245604be184122f8222cc20908b13dce10491ce9eaf082483744a9841212a2481c209120537c61048df0890f08242434f11841240824cac2091329398e1048e62934308244d04879841221e2728c2091ca115be104856e866708241994259841209626cec2091b393a361048f949be708248f54db7841245726adc209213d353e104917c919b082446640858412021210dc209043534c61048fa8941708245054d1b841242aa650c2091d19316e1049024970f082462d4b7384123e82550c20915412cc61048f56940708246f945b9841216e22dec2090b79265e104899693cf08244f3499d8412267249dc209127505e61048178938b08246db43a384120e8a36ec2090db9223e104888e935f08245014977841225da4adc20912b525961048b8692c708244d7491384122592476c20912c52376104891291ab082446e48d1841223b2259c209096507be10481ee8533082414c48c38412235245cc20911a122be10488c2915b082445c474b84121d2a44bc209115d220e10488ac90fb082444b4865841221f2426c20910c920c610488308ff708243fd47f984121fe241bc20911051ec610487b08f3f08243cf478184121e023b8c2090ee11c6e104871a8e270824389470d84121c32364c2090d911a161048684800f08240034637841218da10ec2090439188e10489c48c0f06ac42645a1841220da177c3e700110a0e2d0828322be09bc9c6852b014a09fc1778fe9065a0d0408487df02160942084c20904ca1fe4084936e85071684052934322be0a0a2d0c20904921684812869111c620c4154938c8b430824ad286230c42168430385968b4308242d095a50c42188c9a180a51ba20a0c154833b0e7618da494c30d166101c65b992af00e234c465048a5841222949a18dd100d624a468d833b0cb61884052927b0ac6398c86d873a9a3701ac052892924f622949a182830a9a457a494c8a526860d046e848a58412029412488a5046a440c1a081531252066c7888284914b01ac052911b24f60674349868d041222942dd8d4e914b0294124828305e21e244524cf9a5e24392675cdd11971319611491fe84eb05ac6eb914b04ea3192670c2352a2531968a582df0cd6375c035962123c5179e2f38ed897cf346c72b4b99a93216145cc4bcd8ca2196429d49918412240c6ad4955841208d44aa4735841211d439a40138412152c348868b0b2623440098aa08d831b041a7460b8412182c4c84b03886e4d1a57dc209054a0dac506836d0da6341c3fc9021064e42ec160899d12460bfc85e939f08661282564c209220d22ce04181968e1f22cca0747078c1252d22b2d5e71ed10d6e0418089036d0d661ac8bcd15920c3456f435997ce2c0a104cceb080e0822108c67f1ce508261ad925919d63384127870f0e0e09bc02192ed2a821bb4104930102a63dca104c56524b233ac1ad8ce1049e09bc97687070e1e010caa086ed041208441ac81eb18c9186e3cb88690c3515962058cea86b70d6c67c86950ac90d6e67592f904224c4c92d8afb13821c3c1ad870706b21024376834ea4b7101c6754afba4b2404c6754ac783060714002493992722b1c57d525999d60f1467c5257810602240175253821e09ba2b2c3d10aca4be2927c117027d376e3968dda805700ac010814f11e93dce19b8f73094633e2925c67f26a549260e28e58a39b1cac93e507d9372119c231907c80f30eb40288078a2cb08b4a7b50ffa8da42f25e3cde50b8e1c7c8b2497380963b723bbd5d9115e355ca3680670c6d088615f806b15aa2cf411082c318262ffc4fa834f23421fa43bb8973178e057418590fe92e725cc01150ff830a04ec60750d78b8e305a785d2dd0a424c32350d2eb001a1a821f7c02707dd3c260138f0a9a0f083c86b44718b7643fa0acc15908e12b360728acc84371bfc10d470580d61c1213bc15904ed040e0ac810297a72f4c8e6467189b23c221dbc043076d12360b38d0680cf1c4403343f38ce2123206fc0df07e5490e4e79248a1a3089c86842af80c20aba906c5b722ad09f62f3827c92170b0c90640c3808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c1c0ed83ab066e112c20383dd07e60a3c6a6881b1a810fce6f0881b1b890f760ed855507561a1c00c84e103b6118c1ee84510c4a4424244847507e60eb414795a289130a3c6ec4451851e37321f9c28f1b710f760ed8cc91a92350c1d68625221211d469e43919bce0a3c6a8423983e60fdc0f981db00fe0eac19b82ed0472101c40e81db09f613dc27a9357051e20246878d4d1072071427286c51ca2352211cc61503b608e4009d3870a6e004ca7f423983b6376434a888f1ca107ce176862d1b36076c2a8861103e62cc40ffd45705324d020f9c6e903b5023e2a886df0b961b546f8407f87ba10cc176839100fe0f741f984511a26076c31a86fb09f613dc0f981ff0de613d464581b5011e29e4275943303d62bdc11c8c312a6e1fb43b480f70306366c4459598811f0e4403f83dd09ea13ec689806b011e2bdc66781831b09114668984fb09ea10cc5b081db038a13ec27a8d9f0dd6324c206843b087a11421f9c48907bb13e427a8c6b072201fc68982ed07e612f46cf81c507b912f61f984f503b601fc1768b570dd631dc27d8c5d081a10d421b84518b6236aa1f9d58700fe076c27d84f709ea0fcc6368c5d135a13140da8427073a238420c43f380fe0e4498d82ed03b613ec27b84f518da31744d684c5036a50cc0f5820707e6154431643f387e222d429583f30862498c25184bd053101fe1c881db09f613dc27c84f50aaa114427184cb07ee01fc6368c5d18d626b426281b507e222d40f5839d1e7d01fe265931b03b60ec41e2807f091310cc644407f8aaa122403f834d25fd138e20384e2890f121c417934289c70bb46a68409051e3782228c2ed0812101c22883dd038a13862718de087bb13ec27a83dd08662d82228c4090897112c69043dd89ea2d5a1c8c1db05da0e441ee862d03b60e441ee8d3903b60a246ea8d7087bb0ec419b43918722363c204879d1b710e461ee83910a1e13842288daa8a1f18a43bc860489c30f74305439187ba18b41ee8da30722114622883fb1b2511463fb88072afd0f760ed937d066e0fdc1e383c907ba1fdc4038dae87bb0e443bc8cd8823f187c08f845085db0bb466e82e303b50bb609a81db19f60bb468283d10a9a394434a86c50dd2342c676930707ee338c67984a30a8e143c03585f1088224942d243998fee201c1ee42ed85da331c67683f7081233cc6718d291a150bb60ed930719d9076e1cc81db19b60bb42038cfe85db0e6466d84e119ba0bb468581db1a1a119cac683f719e5138666d8399105633d41768d0b03b6343420384e119fd20ae0ed839905da336c6858d0d09ee13d46718d2f198e101c1fb8cff19e61b1c1ee8cfb101220ac41c81c309c934be1cc8cdb03b6365468282ed1a160fdc6798d2987ba25844064cdb8816076a3bcc4fb09f2430a0edc39905da34340ed8ced1b5634e43bc87911d151de686083fd07bf0f746c941db87be0e641768d0d19da36ac6cf81db2b1a0ff46c941db999e0f7c6cf839919da1de4686846708c2366c6898d97264220ac02d805903b51de61cc810b19d90e4e05380a507250f7e1cc840f19d90e661ef877907320fdc40ec28f1a810e663bc8d93073256741f395928ef30e6468683df09f64d5c40488392b021de46cf84fb09ee13d46408c9b086a13a465185c7194d1de620384fb26ae202441c958109c50e661ef83990c1518a627d84f90ef116c62e380b515250e661cc83df080e138e1478d4c873334341ef846108ce16c41cc828f1a850e661ef84cb0c5202c41cc84e30896565c29292e50f3b0a3c69e44e385da363c3ce84188733132c30583f70732112e1478d0e873313ec27c90132b2e148c292911523460a3c6a08d5126ae1574402828d0d5a34bc1cc888700ae34a21efc62905da343427d84f709f236ac6ec844b080e378423084671b9a3484acb83f7202614946e28de725ca02641ef8db9100a15743568399072e01347048cda88970bb46ec8dab0c52138c6dc83f71b8a112c2038de0889702641768d0d09f613dc40d83df1a422024024881d0d0e112c292958889c70bb46df8de71bb236ac2038de109c60fdc6e244e385da343427d84f709f213d404c881b07be34844048805103a20e4356844b09c60e5c6e681c31056336a40dc09909f613dc40d4dbf85da37646d584fb09ee1d0c69084071bc20fdc6e28099103755ec6f6479d88ea109c644462985da18a41e2862d8c1636aa314c2ed0b623762305c28f1a7116c61478d488ab310cc64042ed88120bb21f2c4bb0b410e4e6b883e51b250bb66cd83931a1a13e41e883b907a6368c6c78ccf0a820bb46c243938812446c68683fb21fe10446768dbf1a2610346cf957f101a2024402879b103a20e435685b10726365c230844a8727182c3148d8f09f613e42ac839107261e746d180510c0b35841358cce8b6309246b882891a7115663148d8f1b3e18142ac85b08c17152c6d18d39007609322d8c12708ba18a46c7853b11ae16c48da860b1056368c1d68cce8ab313ec27c855907320134028841d199d181627b84f50a661494316881b199e064c41581c309ca1b142e886050f01206e27d84f9075a014440d8da28c534b9423a906b0c52173422c83db0931446e2048d9a883b010420e50ff87f610246c9506ba5ca11d4296906b1d4d36fe686841107f610246df4ded89ee) (ReplayFast.packedGroup 6 0x2bea1d9c26f23762b020bcc90b0c220b142db833f0501047630885b70812092415a82a5055210342d080690ba2047413783b30b46165444086e902f21b944cd89f7209a0d6480b41798c2216dc2d080690ba20924152811d04de0ecc37483bb0866168c1fd920f081a0ad4204890b0b8a3554337866d0ee609bc2bd8b1b209a0d3480b89dd166644cc5f280b522e2178c2688c7e823b0aa4308920d056a168403483fb0b6e17441a185b700d2174448582491a462fdc012811d01221b9436d89a113ee05e41a6823e823b01a4485811d26e11686152920d121616dc8dd83b322be16846918bf71581168615286110b420fec2db85d10aa246ec1d9915f12161104004805f2b0a07422ddcc39254631022d0c2a523760ecc8af85cf05520fec2db890b04924dc4004805f1b6e265a1d9c2a9121616dc12495b907660fec0049370896f3fec25b8ef088e33dd4220435587ee10c2181c303021610dc16184711d521c0c38882c300261a6ca2143038ace0b0c21b82bf02160adc859948929165294a2f921508e20404088826d00d60ac4680864906ae0d54181919718662b8c069817f0c861e7462c87bf16961374a3787ab1896068c2d0915486070d54161843708e2159c15f810b056e4854680948b04d21c447f783030f3a17e21aac2c3086e11c40858567057e16ec15b92150c92340413682b12916517c08081110ba615ec03594f7104630c4570817f0c861e7462a89f51692224c43a9315034606ac62485a106a919261618437057e16ec15b948b0ba615ec32494f7173646143ce8b268c932eec8cb8b9c8bf30b444fa45bb857e09a403585f9291e0b0c3ee810b020204442b3826d086e11c43fa86490e860adc2dd46498e2201ac32487df1c1608723fac2c30f3a547a3efd31b07f2101c4b9849a8c931924183479d886e09a416187dd02160adc2cc945f0b761d0c203931b138217be49b8e0a8b77042c2b382c3242a17bc2dd8d368f171b7407d4649a6364f2c84f43c38572402a1d8cf77283109de3ef8175a46a09ba0acc3b102b20f0c205840f086a10ec30a82770c12192404b861107fa0b0c0168175176210ec3c54175881618441e1840f086a10ec30a82770c12192404b83fd05864e7493d8175005a2ec2324c6110586029415c8b5f19f2192445e427784ee0ec60ac90da84ef18442058615081e0ff42ab82b90e6e1a6434e88a104ee074467c41f580c249020acc6150c2e10ec161802d04ce07d434e83b113c2005400f936f02b221620fac2670c2218541fe82c3005a195414181f51c2a3cf433382f083eb185430883c30816103c1fe843b0caa099c14182c1058600b40fa849502b244648a982c3221e4cbc2618071058643c43ae8393072107d630a86090c22185c1e1840b081e10d41fe843b0d1a0a64351865504ce0a0c31a82c105720b0c24d817526de08fc9208d5b091e45ac0ad90f11a5a1d74ada81f48f170b0c86d8451031a0b0c93d843505860ae45af895482eb02f406084350586126c0ba862921b505d6161802d02ea280c1618061055649023bcc72917650f0e21d84352ada0b0c86d83c30732396c24a8e152bee436a39ad2ed0d391bf62a489350e7e00dc6c88e0c8df7016421846f3974e209453840c3a73a0f7c939805901851b7e2a389350d8e354a36ac18f13211ab601b94268c5b08d4a7544d785ca0d0444142139a3e084a25fc03d09ad084e4668a0b115e084c23b84be88c311842318e7289af24d43cc86130f22206443f95b709ae1fd2314d39d007e28949e2883b0e19189646988c28c3f0bfc10e415983160644432802d02b2030c03088b08c1708c485094188c0b029493d45f7888a440400445cda0da2c0a2d8d23d1e111696153827e8a6f182431b450f92aa294a27dc06b0f4d025604a85c289f30a5c0df88a889ef0aa4a364095a2be349a023c047012913d60238e8089cb011c9154115808e0452271c0472519138602392d2898b011c91644bd808e1e2a100c047040112a602386fc8913011c428444b8dc61b6431b43f3846a07ac98d820f215503ee39880fa87bf016c93943b38b9617342b5887887630ae42fb439380de415489a8c2914ba49dc31f883f03ee49121c8cc7714e22d5c61182ed8e4609ae47b81f71b0d076e0ed8c7716ae137c63141db9d923694634411f94060d3a03fc1d70951011e0ed80470a9a01fc2b582ed0d2a0efc99b407f84d6047c03f404784d601fc023811f8816363a023c3b100da0bb402383911b3e047c6cb891504dd047e17680471b460ec469c85431b0a0f746898393024a35f41d9811e87270bb40238d1300fe01146d183b11a7201b498b879121820e4c4b543dd8306046423192ea8767258440f404780fe076c02383b3241508e61e98238876309ac03f81db05da0ec496f8d8f1a72017c1ef9323101a344c3cd87c51b450ec6135807f03b6334c6678555076247c21ccc3bd00be2892176c3f31b3509ae1cc82ed07e636ac1ef880d100a1e6c35686291ac209ac6678d39006e4b0a1ccc07f073210441f98daa8733112c1f98d9307320f721efc07f08220ff41ef8daa88a302840518ac088970ff403f43f3881601fa1eec6291ac213ec6d1935904ce333a1c8c40f00fd0bb6208807e847311d472d842b0e6907ce9ae8e6280ff0bb403f81f30472076c1fb84090722)) (q (ReplayFast.packedGroup 6 0x1ac0a98235005a06d4b02834d188631543558275179e198c0ac8c510b8e1c7c27291770bb22e6c61880e522060872280c15307e507660a983f30682054c11a84cb03b2581413a84eb026d07660ec84cb069a31541a08bff0d5630ec0a98c530a02226c44887e30fb213ac62481ad287222347da92030886310c1638b9b091a05b448987870112443227fc15309fd336e38484c085eb439422041618592058417a497f818a07dc81a82b2925f24bc4bf828b051e3aaa66cd135187d335e3088ea897df2c2c1858bee99a730ec1f98dfc999f4eb442a4cc9a09a335c4dc4cc783263682306c1532745004e3068012916705a4459402b803200aa644c541249527ce1528f1087df005c1f749ad825627ca41ac01713591fd639688348b4b02a42d243998ad61fd2083c107073132161018d068667083c1994c7fa0963a32013c0271ac911661dc845886cf0d841b346239ab6188a635c21519090cce101833298730b441804bf7869e0cac1724bf39ee6412a458c8b114e92ee614c865a955b2ab45894bb1aa523ca24f9c48313e6553231fce3321b5183e31f927703ee183c41f4b6f816a46248b7923a96371c849144afb844e13742e3907d0dee57ea55bc4a3047a53aa558c0491b41282e0e8827e94130ac46808183105d16e629585b922a927de15a826493eb06741e7869c9113222493c49ad804a029448c41d381964e448e987610de2469a0a5c0bd129a08d40e9814b1f2907ee06595c92aae15ec0fd883c9343032c117872d2a6e208c3f2857b03f743740fd826e933f428c8cf8fce92ff3bbc1448ff888d308fc10e43df8cd6166436443cda69e384c0198e7c83d70fa4218405d8e6211a431b403b83120f7a01cc96b080e00e46f7896b12e64b7429492df079e1d3c291897f0a423e4c292803107ee267c24a940700e2474402e8973133e37bc4b583f725ba149496f83cf0e9e1254a0385290a4625fc2908f93007201c40ca81eb079a250c7054039807200f401d8e6c80733a1c01c8f02933f37bc4b58973021e0fdc96f83cf281e0f344cf89a112d637bc4b983cd09352686ab786170881267e21b86fb012525fe4b58def0aa625cea56803d1d1d096638d8259037a08721aac02d06aa11024b5ce671cfa00e477e4961a1ba1f6418f493786763ab2499cdcb005a49ec01f894d0c5124563468693154123f631b90f519421a6a463c66b118d20ee00f8015107604149e2870c91c334042048a08919b0f6c9ae95cc917b1a5c27e868f21c52276391889d1c490c165268304812f57a404b461b8c3624d237dc05f0df50fae22083eb08610d564788354916331f463a8b5b23c231e22f7c56b0bdd22be55b8fe6906722e48ab89031a460aa4419821c91532bf458584d3162922862d18fac90ff128c42a4859945a01bc5a4485590aa33f4205901690ab10447b48ebd19fa0a2408e8fd68b231d3c35e86b90b2114562a7851485df0bbc22045ef877e4f2a0eac1d503ba0872247c03d2779115629595d4860f115424641418d2a18543a183c70a9e0b94125814106760cac16c874b0606267a0a0c6950e860b9434b868f0c2a0fdc2048407078e102c2a783cf04d21a1c00a80170032398c48785ef060e220c181923f10aa1254247844126361114581807110b2050242ac6790eee20bc24d83f300e20d3c7c6836102322152183c2e5121e4704183931b069e0ac442ccd010eee20bc0c18aa48bdf0b941258941098614b410685ee90ab37bc1588d01105e060c18c81450c261f52428d31b22191e7e3a5879f266d20e689a8abd10462c4241ac7290e46330a417ce611e0120ae4818df2904b371c0f5412f825e50da230c461210a119c799481f8ff209ba40ed17f0a15206e9038e2e901b55145cd480981221dca403c2c504d20dfa402c98d01f2461c49c47559e263c0c1458f38817702ec05280a1204913f6587874a89cf443c3a98918897f0cac1a74243809e07f20a4c855108d02fe0a480bf081639ea05fc407081602fc3fb81491d7e3aec23184bf260e201205fc7f702920f2413383cf1c9e4bb4402824309ce1e5c434840b1d7e119c36380bf1d6252a422d878f09f9139e01e8bb88487393c2058ec282930f240878267079e393c3fb80b1007205249768805080e090c2a483870a46149414790391f6e40dc3aa9033049a071478587911ae6408c85b8d0102261dd4668915708ba0a5c5608bd28487101c7278f6f07ee05241e492ed100a02c408783cf0fee3db47b589331eca119c3638099070e149412191c908ba1294abc883509cd090e1e492ed01620f3c72783f316de2d4c8908f4f16d22db4a88858522550526983880704ce0f3c402840707ee20241478f6b1eda3d047b28243029120261478f66900f1fdc727902d080e0fdc81b8147205120167b8840b1d8a1024147903a89531eec25447f7900a399477d828f0fee3c72402c40b1e311fde144811d1e1d190630a86408feb0efc320407fa79601fa3efc72f1b851f76397872117e51eae3a183370d351e7601680fa8cdf0f24845466d84c205ca1bcc97f15624c0a18fc1a904e60c7a0afc15f045201d41bc4649961e43d22fcc57b003b043c00e45b78dee38ba2d0c5c724110ece87792a682f325dc6d0411d823a4a24055801f1216184416285b7241a05e42e888fd0aa201a41b683b31522) (q (ReplayFast.packedGroup 6 0x804138897f159a24ac12782f708e20ff466945a182a608d4355822f03ee068c912821d01624c6c26585a09463452c0b582c714a64af4036926e8f5b18d4211479d8ab20c1c1a7830718761dcc2ac8c0f15022da40d4872d005a195419a8d872a3a132c640879d2aa6171402e87ad0bda29023cec6db0f3915661838a310ab20d0c6534559950230ec3b985c7089a1562518cc6315020c1c61d87730e5a0d045b4826b2a66132c64091a5068601c2183c307068e2c045b48a310ee60d248f28ca696031dcc5f28a31868e28c4540834916022a1a34dc66b11421a6434d90e109352f9615a922714812dae59d869b120a01748904b0195f61dca541d25515011dce651877317c9276e24b91c48ee71dcc1a48caa837306e43b9cc1116d62984541860f194506e66548c1116d6298454180b50446276c6558b01069230f439495370fda21143c1876919461dcc91d8c9d19061ad466384cb2356497c0d181b924ae071c09a9118998f328c5308a8318222dac1119162960332ac5808ca919460d249dc8c3c8ee7328c4228c110ee62daa608cca3232e0d1c61e4be9a4ae065a5f2d19718792c6e7bb922894c30afc61e9197194523ee2d188fa91a34efc27c41fb8c2a15ec61e81fb14c201ac8388adf0bb6459461d41fb8c2a30f42bd8c3b046207ec2199187185507ee58d8adf0c2a03a42208c3b187a15ec13681fb168a08d40a9819d223253ac24a8d1b068257242fb8a4083f709b430a80e9088230ec61e81c303f62904222811d0c1e31048c584410bda132ca8282ef234a23441da845519d507ee0fd8c3a9637185460e8c3d18761cac58d91f5016a2d1258dc615187a15ec1a68c411fc621d44228b1b1875129e4878906836b06d4a6284a71c692f565c993b5174d2d765a08b5d1c6a2d525b3c05f0add2cce86890cd19bd0ed62a783b5267129ee85284408d631acc35890ac944b3bfc1478c108727076c1c883931a2e2d0233dc8b508dd076639c81d88c0b065448192568b2b04143024013802618542ca85a3087a00b49a085cb17990c5e85a83168ab719ec2ad921893bb0ff4218460f89ba183a3b9c22509a24522274ca4109d2490c065962b09f730ec57f8311194913a65428a1f062229821f9d13306b201ac4ee84fb00da13a43b9872f1a8e2ccc0a983f3112b132c89a477386b201ac4ee84fb00da080c5f28c3f0c160ae452044e986b201ac4ee84fb00da02c427483b1187d13ee1ac806b13ba080c5f282b9148213ec61f872704621dcc59980b524261d9c42191948ee7080c5f2835902a608d421d94ea89f713a41ac806b13ba08c427d8be9236e1fb442280b1016a2ccc0a983f30996458227dc35900d627741a68b33016a13a61018be50e5e0d6403589dd0572475452042038406465c899420386b201ac4ee913309d22ccc8f08be904060d64035931889d317c41ac84fb06b244cc03589dd144a080e10184331856162c05a834d1689080e1ac806b13ba44cc1188a25187e1c945ea9403293220fc42185d90efe1d9c615834d1666080c24c877309d21ad41f384c108ea00223b9d5052315080e61f80b5076201b43b9820323560674a828135114d1dce61f81c3016a43141d881f700da53ac3b981352356541444a4a2597d2289489985c706b201acb1d89dc944b2fa42e38c3f06b201ac4ee85d9185644ccaab884310e217ec2c2843317a927e64fc8a77057e28924fcc9f9144b05ec51249f998ee0b0463d955710921fbc4fc4a2598ee2bcc9dc8c2893f3528c61482b5244e2eaa4c4c02d031a06540448083112e06dc4c4895a91eb1764395882891c72a6c53d8a45146a149c52c46bd8946383a12cc6b90d7a238a0a3d32f1c59043601080ff8d6e0a3c75740938e7255ba010cfa720d20f3c0498105211e41a40498ce3212a0084021802d2b0a11445128e73005e05ec089931113f1024e83483f720d2423c20390931dee338c0109079021a42140a3958501fe024a0a3c1471ce5024e83c90690086423c2039093021a42142538ef70042024c67192dd0a5236d412c841d11e909668478cc71ce611840e28b66821b423c01090690126010c96e85230a4a14a4676825881270654086809299db3bdc14491571ffd06f610e871b03790086010840b20d1008683483f719da39cc77b8cf30996008400f908f20f2051c842828925ba3ffc291852524f233446fb4cf3880e424a676d08f03262fca671c3d3211d337689a913b186e58c462c49df89221a72489cdfd11c1224600f8d231255223603582c3157e2e741888bc08e330d34aca4187861e061a366c36b05891abe8158b168c4b39cc0c18e5e891b19fc8344307856a29020ecc8cb0d3d06d69c793dd235d052e3128091036a30ec357848d088618d4035802d03b200fc0418c53069a0d0416f8c55291a2ffc35580bd029600bc24c83071892277c36691ad28711236357862500d600b40ec803f01060b7c24687188d5f189404181d9007e06d46298153038601ac016817b069a315417281e9017a052c0178113026230ec31e89071dfe39cc96e853d0f5118960ec806b22450a4e0168624836b054c9d181d902b201ac5328c5106822ffc0da8c490d5e0d4c0ec80b102a608d4b02834d188609d462a85c70d9e2f3c38f82931736198c13884e50bb230c41fe8acc836b0d045ff835303b2) (ReplayFast.packedGroup 6 0x102c1fb8409087a043c241854f017238fc8148ec30066565c76180e90915120e203840b07ee102421e810f0172120c33c8409087a01ac2518cce8907101c20583f7081210f4087848301730cdc0748e3f20523b0c81b87f7013200cc0e280b90ebe1e6442a8e3f1d8600cc1cc9039049a3dba241c40708160fdc2048437087a043c0748e3f20523b0c019885509161d0cacb90390a7a01e4241826e8917026481b903b0fee071405c875f0f3224d47b74483aada408a240c80d186111a62ec85db175d109e84883ad20e50f961f2845c875f09bcab68d108293211c0a48852860f0afc18343a5820a35b21ced35b110e0d04a3b436f83c63d5a1acc54f0ada4cda16ac54f266d07be8798bb8837315a42b389972a31041e6bb8264811f043c1de805f239249cc1c4806d10aa041c206808f05ca1af40dc924306b213ec57583a1086a1dcc1d7914c83730ef48d88349067601a4160836d11061744afe88b8811f041c08783bd00be46c4016808f03720b049a041b9820e15448d883bd00be043c016808f0cb636740f7873a820f041c08783bd00be47241d28427083210d4215927323620e741d381b905aa0b9445586310902120c22e84bb09724a7c10e863706de08fa16ac10f077a0e9421a842b020e0b5415a939d05e7404475442d5899621548e4806d08d203e416a82f288d305dc3e1943d08ba12ec94f846885e7263450c82f306f10b569218635099621548ee898d0a0a20fc43d86eb232e4a9c4b641b980be0ef40878107273a0e941ce83a710aa01b40dc82d509163cdc274448b8dd60cec9a1864085ab017c1de810f2362041c1d2839d074e132c213885524e600b4172860d0a4a18c431582d509161b741ac820d068e488a306c10f077a06e442a805f24e60e248e4806d04ce18843c79410873b132c42a939d00be4724939838900da1484295852d073a183479181b90c420cec320c2851d51188692184fb15d60ebc66c460d8cb61b8436b856e874b043c1de939d020e017c22083a50a565824754432386460d3a2f2c06b058631e461293b915dd145e4c98896812f098c04b41ff966215440ff4047808e21d2212c543084a145c32345e3875a40822d0c2e506764bf22cbc0830312063c020819300d6099c162844100d600b4072899120d915663988b6a8a9b185c39d44e1a46a00bc021826e899f22ac183425990fa26e2009c2590c2a15642a682590c2a09a430683990af6004c1e384cf0f1e215421e898d01f2286439584331272370406685e30996463427044cf886615ec30682590c2a153432683c704da0e6421e86352486165c26782e31315165e921859710de21d443b8885108a1fbca01899f1886314c32f80d70d05165e92185970bb20c94a7b85ff0e5a314a2cbc597186230d4aa88a5e8b2f465c64883110b41156644788d48a9b0d2415a82590c2a15342cb836d0ab1165e21983490b2d16f697f865b0c42122a2cbc61504b2165a267cb11162e2c2432f912c863b1cac2ed85ff2b9e53da12cc61505c60c741cc826d0026168c326896911ca19542de84cf005a09a422085e50b9a1a141a3825909e201c41458ff28b7b133c0168c5b0732164c348868b1db223f2267c2e3063a164c13680130216328450444b595ce2bec551431d8c1a168c2de84b5057e15ec15b84cf0caa0c7457388e7156a45dc5688b0f06061a1218ec65504660c7465d8ac2863b08cc21b831c899f2b8c32a90ed163112d601685bd0b26168c345860d0732153431a84410c92198c25a8b1914462afc581860f15560cf456b8273099e2c3412c91fa896b168c2de84410cc615343458593005a1924306857b0c82289c50b85db096a21d44229277142a1a54921833d22ee286a34ac57b0c1a198c65d8a168c8316f42d184410c82198e2c9868b0d220e6422285ed11f919062a6868b0b2600b4324860d0c6a15ec97b922715862bec3208a9f067a2aca324c8c50d9119067f186ab10da21ec21145bd8b4618342bd8b110b7a0afc15a8a2108822af43248ad5067a0cfc554864116291926367917723ee2c2c58a91fd155116f62d1860d162223bc2c9826d0d160e642a6857b15c216f415b8303157a1a14351864925162b522decb1115c21cb44778a21134254dc55e87eb0b7a21c47f18b14863b1c8c85187eb10e2208c18e85d9157119361cc88548c8319045928ae08c830ad48f28abc8c1b09b41cc8a068b7b193427c86c88b432bdc1928b1287330f441cc45598b7a196a226c6610cbe2f72192c5d906490e663208569089a18541cc8de289c3176486991b2891f123c77e444d8d2a153497f861507a2223a1a8cb4718450c9639285fe824f45d482681271c1d0bde00f8061209607044bb41ad8f3a0d343ce8559181e1dcc1838c3b150200b465386ab0a721fb43f3881510f60bdc0d68c9b0f5a0fb4192941d23f60f648c48c80864b1ae485642f7860e15646078ca70f3a0bdc5408c3b0ee61aac29c87e50fb24af416387e710f6078c1a842f78ab2303c65386ab060e30ec54085390fca1f64192827105ee1dcc54185c714821134640906d23c6244a1a8c4230c6a0b9217bc30718762a042ac8c0f194e14e43f287d90fda1da43f487c90d561e743b9872d045e0d4411a81530c1a28c4b028c6317c63264a9981650cc6320427085d30bb6290407285a1064a)))) (q (q (ReplayFast.packedGroup 6 0x20f442190dd101e21c407491da8497079c087810b0236092c4e4828f11c90c863df81470e461cb465f424b82022dcc2658341057e01ac00e834d058610f424d8177056e0c840a387bf04950c8689a83588497092c21b82c3028e140c41e884321ba21c423680e99126300444994e501d1092e21b82c306b24f1c89a883d08da30144868c3682370074125834d06820e7408582bf056e0b0c0a3830b0456006c1618483177632fc60991b704e61aac3f287e721ce1f643d7920306420a4408d93e92679120e21b81c4828f051c628443f845a0b0c8388fd10ee50e768cb834d049608b415b82bf05860e745d08fd118b10e761a0824b045a0adc15f82c3073a300435589cd0ee50e7611693830bb2176c140c4371729092e15f834d04960d0411982b70361092e15b806b057e0a04161913504950a061a682bf068208ca125cae324ca2ad211bc2bf00d60b0c89a82b709062b8a119c06b05862c4458a8ae115aa0adca8d8abc836301ac1a682c303622c6426c8772836301ac1a682bf03622ad4573917706822b420d8c06b04661b2c21f84371571007600e810b11c1007615b801d0216242c00d806b2bb210f421b841900260d040f38af10366427c80b401d8036242c15b8101046e01ac1618855069a0d0450684f7050209fc67c843d0a6600940f384a30a2e0f9414c801d2b8e132203cd48f00f21d72097c12f0362494a123cfef11c106c632a86430e9601ac358824b0e320b92097c12f0caa091c32186b10e9504be398865500d610f44f0407990ea21dc42287ef28064684611401b821e01ac21e843707ee102c03c801b0e860124acb84a30a4614a424d810102222ac40978edd073a09ba097c5290a4a08740d8812f09d22512256cc8f0b8e324a236cba10b8e2e72074cc3321da325a00dc0790816102421b843d021e01ac0748def00360e6424d846b08da12b4274d56d04dd11b600d8079087a01ac251920b002e3fa493c82988037006c203840b081210dc21e810f00d60b0c2368a09105e24bc07f82bf0d8e119c25d834d09d22b845548aed16222bdc4a7857b0b0a41bc58944e9a32e2b7a25dcb15232e2b9a236c2b700f2101c2058409087a0afc64289c1141a01ac4a49553094506ce17281d1198a187203cc07910a9025e03582c315da308c5d38c7318ba4a1c23640798036101c20583f70812025c15f82b700f215ec00981b3120a554c25d83591d523b9464286c7098e465c4e88c4089773bac1478f9a86b301ac7f785c71c0d06ce2058409086e01ac1618379127203e44c685db01a61cac2ff886b21ba0a7c1388ea880f3043c15f80970816102421b843d00d601e4562826f2ada02e678b89d880f3043c00d840b081210dc21e80e90d3a0cdc13786792ada37bc5f3835928ca01e46c54097812e06cc05c43599daa0a3c7c141b3887a552c00b9013056e10242c9840b1d5232845054097817219aca2a843d086e177c1d0840708160fdc204806b0d3a43d4afc8555056e025c080811111464cbc2608687002e0bc479e827f068201c477240b9857e10f42058409058602e42a7853108aa0d6415b8f5905a20a0475440b9821e10f421b83a10bbe006c2058409056e02e40d9834d075e276469a828f1c2d0ebe2e38d2c836710f421b83a10bbe0adc05c806b0036523c0d9901b12b2500c2e3883d21ba0ebc62f854518350ebea7291971a5a0d0c5fd41b3821e10f421b83a1081627642048f168173006c2058437087a043c03582c3111a02e44ec828d0366325457c8311186506ce03582c3243a1ee4422881523ce54bc9ea8cb3279232ba05cc06b0bca406a00dc0b90036102421b843d021e01ac07484a3075d02e600d843d03661a7419b95cd017106ce25d81b3087a01ac24d83850a52148c20583f70202044405c8ab10682075490b8edc8977006c245c40708120b5632a906e836710f4acb80b9880e102c21b806b057e02e40d988f3056e0b548cb8417084e08b4241cab515ce45dc56844279fa258c45ca441780d60b0cb008c592546312a16ac40b080e270464281b3081210dc087806b058609645048b1084b3051c0e2822b0e290716365881a828f31545cd917717fd02e621b80b9057e01aca4782c3056e051c4e18b78828f463c5c090ed169502e615f806b291e02e4203840b07ee102421b810f0586380c15b834f2346051c8cb8aaf19ba3ce437b818327062b8a0a3c10f0816101c2048e03057e02e40358147295607145704147887a0b0c0a38c7323f22e9a0a3c4070816102415f801b017210dc21e810f028e0e847f791f912ae2eb20e2c1831e71051e9f18e03084e0714796401b857e102c204843d00d60b0c24582b70036115416a84171dd23e641448ff70c960a0200dc48b056e09a40098111020202e4203840b081210f4087806b2a96404c24d801b12d21564482814713824c6c4798c8502c609642418afe828f10f4aa5801900d6126c809840707ee12ec0a384c0897701aca478013022204042bd82c300e2096441c81fa891709a421e954b0036006480980b9080e102c204806b056e1e3c00982e50c3a120c245898c8907004c21e954b00360c0c05c84070816102421b806b0586120c07c848b81f6050475444838af617ec395887510d621dc42290dd0fde4f1c9428add156a48741398ea915a213f425140b9880e) (ReplayFast.packedGroup 6 0x48746ac40d780d60b0c08d85db01d2314c57080d70b0a4f6c437886b110a437442a93f1053a12848638bce81d30b0c1b387e51f6604ba03cc029016e006c138801d00d60afca4782c300f20adc21b80e880f300a405b82bf00d60b0c9da8c5715c6035c9e382b7107a437415f82c300524ed400d8271173a48740884029816e0afc00e806b058600a4085810f232e315c6008b4b15c606a4a33877280530adc014801b016e09c400e806b057e523c09b940300f220f417390dd06f2487421b8938826f01aca47811b0bb604dc62993db10d6437421b921d186104de3968823214616143f2812fa1ba10dc23c411b977a2e6c1cd8abc80f300a405b801b04e2007403582bf291e01e4a01883d21ba176c18e9499053e0a740688217232e40f43d040298036043c88080b704e210f400e806b057e523c014901b056e500c8cb827f107a2fec05587d9238e1f2c610410f868600a205bc01b021e242c01482490caa03ec26580b7025e511432e857b00d60d0c5b28643004609c400e82bf291e0b0c08d8137086e12cc89b936d063a17648388bfd185a2b745a19031185d04de48582490caa03ec2658643004612cc09b411b84e2092400e806b291e00a48cb8fef0442467c3f284b30fb2471c5f7410f805204bc42a410b8586051c628407980d6523ca01884310e2465c5cf8585064a0a0200dc01b0216238403c85c5056e10f400e806b057e523c01482c3021e06c408d81b51fa24fbc4ac41b5a036161462941b180d6465c80d81470d964fd20a3c06b0586051a087c01b0216238403c85c5003a01ac15f948f0586043c8cb8101028f32f41888b10821f006c08588e100f20adc15f8029003a01ac161810f023722345a58c5118ae2b8c1a193c9180220f44b080d3022310dc619410f8036171415b801d00d60afca4780290bf621d4435884521ba500c5cd834317fe539421b8c3080f300a42e282b7087a007403582bf291e190c09780230e62195405b86ef120a15ec08781110bf621d403c8845280610dc3b541118c760172087d1971fde0406a6785fa8037042c014801b025e3aa200dc101056e042c21e801d057e238421b806b291e006c08782c3131a03e43c2837912722014562872b232a15ec6928de91079040615b810b087a0afc0148643003a006c087806b0686008c21b83a111c2040469291bd12b2406c3ae9197232a2fec60d883d01a62582011c6010045040603590e10e9103a65dd8c8f18a2487486f8366816f00a409795cc80530afc01440b3ac6649dc41f877f09ba460c146909c805310f408580e90586040465f801d00d6523c6288437191e46dc3f290dd005209c490e8110805302cc265801d00d6523c01480e902020b0c65f8b7918a246dc3f687e3036a32d43f287d91622043c05b8c13256e044615b8bba816f468c1fd9117141102ce00e806b291e00a40748101058632fc5bc8c51086e31cc64791b70fda1f8c0da8cb50fce21ec3d7881513fa2804904837b0d461bdc35386a5022202c405980b702360a441388e21048d046e2a4873f0f22430442583e3071a1082088d2090d4e1bdc8db87e710f60dec3f687e3036a20543c18723052a4d140e78549007a1cfc0fb81a71005040621b843d003a03a4014806b291e006c0878101169231546118c3113322b8438f85d90bfa21d443b8815056e08ac5cd848101a64884a97824f07b2310c1848bcf1a56138c62981ab1892468c137840d060613f482d4101856e0712074c029003a03a48cb806b291e10dc0808afb2c6230da080d631168503a616187bf0052007400d811101d24f1c8768e9f107a2d2c86e8417086e30cc15b8b9d124e48741ec8271234610341b44029803a0adc014810105861efc08880e921da4f1c5a5846d107a20fc26e843721ba1dfc619921d051a507c53041118586465c62c4101858600a43df82b70b8a0074035801b021e04042e38111096a11b49e384370bb620f461b916521ba203c90e91e70af609c41c4810b1a4904468cb80288203171c21e8029003a30a40ed9134805310f408d894702360b0c21b801d056e00a425685c716fa2efc62a91a10fda20541a7952f282a32c2014c35902360b0c21b843d056e0074035948f003612b42e385d916fa2efc58a8c5517ea00a408081111bb6057442a85f90fda4c540d183a282370b0c21b843d056e00745dd8cbf16f2323c6288c73271e149c3f687e51826205486e92212a5e48741ec8caf04e20a34a0a8ad306b232d48d1840f11c103a603582c315562c448ef8ae2803b006c08782c3003a0d3415f811b0b8a10f448584370682051c5f082b701d208ac7f78bbb182631cc1d082731fb903a61a682bf058610dc1a082b703621efc119822d0a1620f442190dd10e2465c5ce80e918b108ce08d84370b8a0afc0d8822d232e109a115c06b04b1051e15b81b1069a0b0c08d80690ba20fb415f8341064210dc2e28233028e08ac0e290a31776304ca798cb4846708cc08d810b081a242c6cc4233856e06c41a682c3023601a42e883ed0b8a0afc21f919713a106c608d834d0682171415f8233036208da08dc2bf069a046c125834100d60b0c25d82330b8e465c571424b84960d0408d810b057e0d3400d82c3086e10641ec82b706420e740a384ad0456428c3f68815244233bc2e38bba873b08b48cb850b08da)) (q (ReplayFast.packedGroup 6 0x19a41158e63046508de02086d48467184469b4103857206ca061c0c302a600ec081927a84571cdc6c14225854a349a0b4c54f07962224343874b002e05a2110c1a909be1c8405a91808403089485141f98d56246a0e4c01b14b906fe1ab80d329ca1edc25e4143828609b40a1845500060a5c06381bf2036096c0b593a7123e30e43888285252d06fe001825b02860adc8ee80c9003e38ac9718a7a8287000c12d826f0006096c0b78297018e06fc0e482b7052e06fc0a1939c8393495c80d416988aa0a12063c1bf0392000c8ee825b01920adc06389cf02d20d34696834103f243b45eb83af2c62306a0fcc9cf237a42941c4850b232e42a44208adb2be6307a0b4c2b7019207e41a1816883f346f44e7850b232e1d7441f884314ba2b6c5fd877f0ece42f2063c00304b605ac9d38c390e22050c88980c7050a115413741698eba2f5c57d8d2c818f000c9d387110286247c06482b723ba007c06383ea8287000c12d816f01924e9c38882b723ba02240a192570f0e0faa064c0c902d20ae40e4d197172505a606482b9174d03260b491bd000603240b582c30196072411781f900da46e485341f982d246f406582c30192000c0b581c911ee294c8cb8b56839346f461182310a16210c3b380f701ea01b4529897882d30b0c52e919714e1032615c89590192465c80d40c9a03646f461380c9183e197c56d82c314ba0d5c065843521d21e349e48c1b0346110c41e85dd105212241ec84af0d46530a064c435019205a400191dd12b21e3c1278ae91b1a1ee442287d1203505a600180c923ba25641618c27086a05a480d40c98006477416180c9184e2e4c611843502d329743c7824f183636343dc88452831032600182c3019219d430b86090c6e10d41d08d890d6a04e60ed80efa32e0e42064c78f02ee054c67040c79c660e9c2b991c08007031c00180ef01922b14035894b000646f413540c9818e000c06480ef869a451a064c2471261031e0018c4f018e451c06484df07e503266278ac500d6252c00180c705da451a063c003158a0884562806b005a031c881850e818f02c4562815300061c8c035894b018a249403680ee800708ac5c980c70006313c064811f96822bec61140c980062b1408f814a80070d3400140c785723092001cb41158a01ac4a5816904562e4c6138bc9130626145ec89790572309410081f9183624c4a0c83b1019220fc421877f0ece03d40fb80c70006090c1f9813909b607220fccc25158a01ac4a5858b184503265a081690cc2260c4c294190762210441f88430f921dfc3b380f503ee07e406380c900060be40fe82c9022e2fec0e491a529a108064988ac500d6309c4a5820109962d04284883f10861dfc3b388a7158a01ac4a58d7b130626145ec83f3239a04f409c80c7019207f208fcac500d6252c1188c27189e08ac5c9811f0466308208fc15300d600b4275943306820ae40589103023e30942c580e5183508ae6138ac500d6252c065824902960d3411b8727189e2b140a984eb286608ac26c83f284932b14035894b0196309c5a08201237a24c493e824789b60fca11bcc21158a01ac4a58c27029608c41a68c4f04671aa4a5f83f284572b1411a8153116601ac4a58231005a02c406080bd116e01b49f042218a022254498420192f202d449441c58aa218443748d632a321b020dac25b213506c60a9885082d3088c1178b40828f08bc29c9199219104de724961920bd04be0a9862c824b032c0668ba282230f0431b847b16cd043e1728dc7069d042e8248e431b663c82074c5431609035e2048f5a815f02dc0c880d7009202dc0c78191047a01ac016814d078e102c1fb826f13fe0b14017915f015d02de05b93a3016e168c05b849705c61a7205bc10b229601ac22083f7016e035cacb874303261484074820f01ca207a074c7430326125419b940f157610c206bc3370092145434e40b781ae01ac1fb8441021602dc07492df021d03a624a80e9032e05a47df40e9821601ac22083f7016e452c016800908621c0c3858111073203a49054111880e01ac1fb8441021602dc218870b092a00b4088810f0c664464263887c816f1254203806b005a249402192dd25be0f3c5a88525016d042e092810b05c2276a092c10b0092404cacb95ff03261254092943500d62aec1aa411b8a92186a085c10b13ea4c1c0ce410b821601ac0168495092e11041fb811b241615543139307002a22d47e3411b80d6101c24b84410812042c5c3810f0236554c3d2914e8237042c03584970882043c1fb8495170e065c3d2814100d611040338169281e1a6421887390fe214b416d81d12049044603584970882043c88c84950a42153c1c289af281e0fac6de410f87ee125496e83cf281e148421886fb0fe1042e203806b005a083c10a8fe1092a125c205845b0812110406a83f71a12130c072819725ba4b7c92b852301f60b5c0388287125d03a600a80170032138206bc19d079e1cd205bc74f13f5025e0d4820080f3466c6f540298942215200ec2791cc5006e21e82bf058601e45eb80790052006c138843d057e007415b8437012d007603c8029003609c421e801d00d60afca4780b7056e2f5205bd403107a43749da921d086e306a03cc029016e006c138843d003a01ac15f948f00f20adc06b9403276a2e6441e8b9f21ba) (q (ReplayFast.packedGroup 6 0x1446f78a0922090a862698c7681df185439b86990cce1a744f082f9044203bc0818153046a0f0a077c2c1058603bc26586150c220b540ed422185f20b046118c2923520b0c1608a5d0462088430a8435183617740658c29242220f442190dd0ece0a8499990c885f30b041a682f9060630746108351168206ac11082c305822974065834d0b022d02181c34d05f20c0c5ab8b5312be2d52181c2c304420c240658302861329b48a28a7086070be418181ab016a181c66684d518c50c0e63694a122690be6308873705db19543a642218be20b0415c8b93174e44d403582b904422eac1a68b2105c3136c520422180d60ae426c8a4080d731cc3b9822116b201ac8a28c2480d731cc03582e115de1dcc1108b590276136c1168671107e1dfc8a082ec84430d1c3b9834d18f6136489a8c2480d701ac1a38bd680d731cc0358a730ee62d645eb8349067631ec1108c0a85db0cec60542e1869231ea16bce6d1d7e060c6ff42cb89be507a164c61108dd0afe009826e85770db44f042b78eb2541214ec6b30d7e0d3a14acc7118c10416082845124f50a468d18bd31aae4972140cb4914662de411781008133026408c874519c9090e17395c0846f00b401d8236846706344aa417387a62152081c43b018503461338679018616740ac83d3077a0f2434e80d105c625ca068c6110be208ec69a80e91ef1030e0b981030326185406180d1032a1844699818d058600b415c889705020742086cf5f1d6e0a3c80741038c2218540618d3501a304340688103018605cc15c824303660b0c308803b031e2b24291822bab2e113a086c0c319ae034630880c301a234dc0b9819302060ae412181b281a305cc068818d032a240c0218d5f2c1103460b98193032a08cc08180c304ce08ac0bd8611058617c4121853f0292157c086867f0b0e0344160885710be43043eb831925ba0b9441785251c160fcc2338465125e3a0c89a83ff026252a4b0390f904d7129473b42338206030c30a81730c220b0c12485f31bea1a743a784350cca06340ca81930466010c203838707ee554c4fd8523280e09ac3bb892f0a0217a2135c90304d6455c4d482848467030c11981730206185434e8195031a10d416182b904d7240c5af899c82070b8c30a8103058600b40b982b904d60a0404480d123d23de2081c10304d50a065068c85031a065430287511592225c6ef82990a461002135c0c30c22092a081c2b905c60b7c0b982c3005a3214081818d032a181456488970266148c135410381a24bb47bc40d1818605cc161802d0c22034408182df05c620bc735818d032a1d4480f89030532022415c9609131209fc4ce852316a209ae1a192fe8207034412180c30c2209ac081882e84d7030c0b982c3005a18440c9803b031e053492b820192063aa2068c2430186099c30a822b02e605ec308813504020a3c0688d3302060b7c807908d022e4b7ca43826b25d50346133861104020a3c144803d026a090c11585f10a860344010867f176e046c2af8fc51e563eba068c22b0f8a1e4c40587970fa61e6430987910f7a42dc2a182670c221854100828f048605cc0bd85f105be0a042af85870d02034480692df200d0a06308828f02f63ec47e492ef25be09aa100c2430186099c30a822b0c22080474c814905023a5c96f8e90850304d474e8f2b0cfe046c74a42018c2218540618953045600f412181730be20a042af8bb704020b7c77b8eeb01fe0a1e0c6819506660c9c2d2821c840305ec6c08791216e1ef43cc86130f2e1f4c3c9880b0be2157c2c3868101a204d41728eb525be0802140c6110c2a030c12181731a660a0419983270b4a256c77342818c2218540618953045604d40b982e525da3b3c100cd810f26202c3cb87d30f32184c3c887bd216e05ec2f8855f0b0e1a0475980d1807a045c92782e90b5a085c165831301a225843f2820084d71844a438d810f321e5c30987d3051e18447de828f007a05ec30882c3200e493c17480b506264514527424b9d524b7c69b42438186099c0b982c3005a1844036816b02c647043c791290ce61c040b78c3905ba0b7c12185a504960ae4287860528362e1429189510996101c7658da9066a29048bc860b1a7d092e15d8247847a33da121c61104ce05cc06189431d51030e205824304ce18540b982c3005a184406191c122520ff452682df0aad030e16082430586030c01f822b048e49ec4b78451014e0564161910f0c22103c125826b0f963de41f995eb1e4a416c82b828b08c63fb2135c40f069e468c12cc07120ad092e70783f2848f05cc41d803f05864f1415c8435046a0b0c01691031185090e01f82c30ea6029421a8242845708ac01f82c3278a05cc04182b9086a4904123422b84560ae421a81730586262442a424982e657dc21a8e15092a396a123c95b10a9090e0b98153058600b44a682b9131108ae3088d0082e708ac16182b904ce0b04308806d0c52090c123878f02e61284227417380da0b0c16082b90456090c123862904ce4e7430893d3094605cc6b48ea8848f490c1bc8a19131a032c89387610ece437442187eb250a182c28586f10fbe0a7c1a182731805090e43f822b82b208ac161861505720b048e4939d0c223f944c3946b16062d7c1218ea92bb226744df84188487185439a422b89360b0c30a8737273a) (ReplayFast.packedGroup 6 0x39e201ac053006a1ab2067c23d01224352029c2a106f60c349da82d4806b0dec18687ef006a0a8484b82d4806b0b541a382f9067612040d4837b061a0de43e68161044e00d4210823d0fc21eec16082b5064a114467b8b9904e60c7c490840100a602441d88e29227204f4067403586f20b543bd87cd06f60c34950815d25564f9c1168185009e0d1c01a811705f20cec24081a909c6033e2568489056a0b042288325019e2e643a0430d86f20c3415085e70d5b0de41a382f910920b5473a83b08bcf0cec240834705f206a416083250bce0ad422845e78fc21eec13994d91241123e117835281ff1ab4247402d805a179a00dc01b01fd0b2600d82c88503006c1404237803608da370c01b204906d601681b4821f00b408741c5805a071236ec02d13d51b5e00d88b0899f006c26746d5805a2fa20ecc02d03b11b3e00d8b328d9b00b492b41ad803606b233dc01b005a19ea365c01b27a5156601685588d6300b435842f580360bd20dec02d03791b2600d88e28d8300b45e646bf80361b3235dc01b13c90a4e00d82928b7300b42dc4305805a0c1202ec02d00b90f7e01683de8d73006c49946b7805a22f2359c01b126d0fae00d83ea8d53006c42c44f3805a13ca353c02d10491646016859089fb00b427e46a5803634fa273c01b09cd1a5600d880688e3006c23842ef80360bba348c01b25ed18a600d86288d1700b43c541f5803607d2109c02d042511be00d846e8077006c01d468580362cba1c8c01b07211a0e00d8ef8866b006c19a4487805a121a340c02d220d03ee01680fa8ceb00b43874673805a371a1adc02d06b5167e016859e880b00b420241b7805a06da338c01b23c5198e00d8a2e8c9b006c560464b803649ca324c01b2905191e0168b0e8c87006c4e94641805a35fa1dbc01b076d18fe0168f4a8c77006c4ff463380361e9a316c01b216118ae0168dfa8c4f006c9b84621805a21e230ec01b2485186e00d90d08c1b006c63f460b805a3b72302c01b1ea9180601689a28bff00b46da42af80360aba2fcc02d11e117a600d8a7e8bcb00b48ac45e18036443a2efc01b21ed16b600d90cc88a700b4229459d803625e22c6c02d0d75161e00d90f88b03006c9b74573803625d22b6c02d13cd15a601685e08acf00b44d2455f803627a22a2c02d12f5150e016894082a300b40a8453b805a23b2032c01b00c914c600d896e85e300b4178406f803601ba128c01b04a114a601688d885a7006c16943f1805a0fc2293c02d11ad079600d81e48a4b00b4469451b805a233a28ac02d1191143e01688c08a0700b445f44fb80362862274c02d1169138600d92ce89ab00b438944d3805a2202263c01b0ea512f60168872858b006c16244418036110211fc01b047d12d600d8a1e8967006c51144af803628ea256c01b11bd122600d88da805f00b4017448580362962241c01b14ad120600d8a5a88db00b429d445b803628a2228c01b148d110e00d8a3c887f006c521443d803629f221bc01b14f1109e00d8a5e8843006c513441780362a52200c01b14ed0ffe00d8a4a87cb006c53743cb803628fa1e1c01b14e10f0600d8a888763006c54343af80362a121d3c01b15250e8e00d8a66873b006c527439b803629d21c9c01b15010e3600d8a2086f7006c52a437980362a721b4c01b14910d9e00d8a3486bb006c5154359803628521aac01b146d0d4e00d8a3286a3006c54c433380362942192c01b15350c8600d8a44863b006c50e43118036298a184c01b14c90c0e00d8a6885f3006c51c42d580362a5a161c01b15150a8600d8a6a852b006c547424980362a32016c01b0059088642a89bb2b8e1c6c1f2409786a6025a10bcc3f226a32920f7c5c7024905d600d9168824b00a4035405785d2015c10b40ff858a0cf497840ef849218fa068c6b701fe146a031c40f0876184430a840b0052018c3a38789018643c430a80c3086a13a2031c609081600a4399843505720b0c22586d901a20d1405e81df03ae09fc031810301dd018e3fd8063090903be30a861121e1034636c82c30e664dbc4b1815901860b0c9b780290e660ae430a90fd093219d40ba40b98c2a184405c40c982d6040c5294029886a088406880ef06c20324161802914e2345c26c8a6c80530ae4077836101a2032411086c503de1c8c092965b176602c41a086170c22185406880ef06c2032411086c503de01b414a86150c2209bc0148d010c120894506835c852b39fc1378d010682349a110c221057203440778361237a0324161829516ae29c405a86f2852b03bc068836101924ed2110c34d01a203bc1b080c90c2a31f463b8221212e054c11a87e901861e940cb87c904de2f6c0ad824f2551088663e89f915e507be161839281df0b0c07782c114ba308c0688c271852032437a8c1c827308c461140ef85820ae45c982c314ba032c0688c27184608c421a8c1b283220f442190dd0ece539407a8bfb068a25e2068c22105f20b0416181390c2a17c44d880ef0cae1cdc2cf883102b20be415c80d104de0a541a08153046a14040ce8a1109d607ba14ac0ef0c6a088417c82c10586490c1508295232e31dc44e8c6c8543185439b84350be226c4068826f2ada03bc32b859f02b219e41f688cb1e36221c16a4295852a31b41508c6285ab185430885f1056234cc28f82e30b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x8f427880711f42021405b813703c2393401b9166838b13c412c40e181ba06e40da8611068e0c1c2788cc881bb184416280dd0c220fec220811d1599037606e8679037206d430883ab1d4e546446885a301c2099c15582a50c760714219907b081a0fec2048411079a07840388f350ce507867bd905f27f641020e2c4330c2203749d1861d01c218ec33882ab04ce06e475381b50b46115ca8c85c5057607fc172893b047e07842048907035a1dcc0ddc5e9232e58c49518c3681c3037407091bb238903860dc86111d4e54642a88fdf270a3c241bf820f040e038420684110d4e071206ec1b90c221cec14080dd1d4e54640098551166213e49c28aa10cee096c0b792970b6238e40dd42818c220a0471982ab055a11ba140c1b90c22546417840dd8372184439d8ea72a32047414083310e121c4433b82b302de037417743318c222a848dd8068850306e408e841107f61844a8c8ea70e7606d413382690ce218ec34182ab057619dc45c8637004e1b0c198832b05020b92177c6112a323a9c71c826f0a9656e43018aa10d2a246433b820f07060ce414ac0c1217d0a062b38641115906e636d86e5037218441a48343058a03942f6843308de22442b741c78b8a13ec4c68685247224e20d5c1ab09a24f020dcc1b50c220d241a1834d03721a0403781c70502312c1d18c5118022d2c268857c85031844272919721461fb442281b50c220a545bc406f80de123a0e3c349069a06e434081b5038e0a041778427168630bc1bbc4d123150bbe0da85c50bb236c48b942818b8a314c5a48c3106121c942ec80cd2401071e0da85c50e5a467c3f687e50fd61e0c3ec8871232e4ac41a6834316c2303421b8c8b035202d47da81c7058e04d4a8541b986920d342bd85cb0dd2173c177841d0c220b140dc846d281206d41bb844d080a184427290a30fda21140da85c5052a2dfc140941906cd0a562b9829522220e9a2b9c0b511ee03346468607191d1396394872f197911366258c57074630cc6288c4517a2275c5a5437786920d342bd84050b96173c3088349058a06e423694090af60d341a185c50bf6040443a884528062d246188bff18862f3c18480cd02ca025a177c61106920b142e785cb037211b4a04857b069a171431085d3080a0bbc0928e2f22f50bbe2e282ef06ed101630885c500de28b414043778c220ddc8cb83a3186631144098bd086ef2fc464783a7102232ba177ce2f27da0c246188c432a2e2f3a0dac2ef081a18442e283fb080a1ba42e585cf0f96483c1bb8349083a083410782c5036a3cc44cd85d30d0646ec404861d166e2152202c2ef08220fec2068611080a14041f691b50ba23f7c2c8849d00d110163088ea7081a0fec177844d0b661012226c40d05de0fec21991a3069e0dac15a86112a323a9c20483ab0ae6154403491bb07a60ee412794070e121a8c2c8849d02f6284416e910b02aa47642ff804d089a459c72690510bc64b24822444d8c221714520877306ae3eac2ed87b3176a1394069844c821716d439f87910f2e43043e9810b062a4c2445745738c223a9c1fd85728b6b3df47098f811ef63bf47b1867f03062ab22d9c5b3280d15cea8a9406883b168c31f42ef85de09a420e82ef0c2225942b983491f4115ce20682ef0a9618440dc852712ca18ac7538dad280d0bbe1778349081a184475385730b6616d4a0345738c22546417782b50ba24e1c2718573093201a2177c611058a01041378e3305dd123e516848f0d510af604882bc84ef186c308917f22c644d441f877f04ee184405a918b2306315c19d8c1884ef18441a88afb06f1094612882768b73240433845738082503c30882c51202024c1378e3301c507c6308806b1cd254642e283cb05e2176c12785fd0f664b5443a81f10786211440e456783220dac0ee823e8aa7047447044ad85ce0c4c3e987970e7e3dea1e0c23f04390bc6020932904dd0aee20490fa8337111434840818c2219c2020c611078254641368ea7057611042068e4f07f601a4256945706d60db419d83470df62a8403382f1010256b40cd869d008217e42b381bd00e20ad4826830d17690bc617884ad0c220c1a178c3fb0c2211041e082bb00d2515c37d864b095a0db45508347023a393c208840d2a323a9c707934120ea0bc40388d9889c718442204489858a099c1bf42bb857a099c136848905761072256c2670839122624483c10c22154448a4489857a128a20ec611088204742e642bd878207fc15e43f187ce17fa15ec195031a0f0413386112a320fc415a82bd26164e6c23d849520da1cec41943f18326099c30882c505ca0cec48783f087972eac5d383cb23c22c821f8c40d0c220b140c98553120e0c1a1e0c2670c22110408e83490b990e4e20e819320950c7e5028ebc861b40bca3a908683ff18440ff40ab81561932178c6110cf6083c1f840e38c220a44071846e849310fc124929309050b2630885c50ae60c9215ec61105221102016c5eb00590a462f680e505910a36aec829084230b8c0ce839904de125c1e1849507820b7c8a5839d0d1a1a4c49291190726195416a86570682443411a848318d60af412485b905e2084420391f10361084671993fd044a1b843088f5083d7067405783d6830b08443fb416188da13a40f5415da26230ea09ecb73043a51242784053851a) (ReplayFast.packedGroup 6 0x3ec4668407004603bc69b81b586860d2432a822504de165c14382e481df195401580fb06861cc403180290b3e185406180232ade101c13780ef044a34920d7ca2508c23ce483f8465212506ae05a81aa812b0d0c01586551142168c1ed81af281e1ac433383d3078a0fe4a7c853b012a09ba0d7c6550e621bb428d906e832f059c919417985820c1a0bbca0316e610620a6c0210c49035622580d48273275418440cf8926033a099c22f027104c6308874681af035c7b0411d8042397a085c17b0d9d038e1028c6a81ab265c34540c583064baa042c59307bd02061d5806b8bda1102034c6170a6d012e06a83ea805718440cb806900562f8401583d100d101065ab80b5078500ae0358611009611040208197023a104420483fb081a01a4015808503fe076c03889ef08ea0e7c26083f10dfe07844f0406b809601040cb8069010a18440ff806b0f1e19c485d85b905ba2ada035c069032e07fc308804b0882104408e8409081a3a9c015808508d601ac33c849501260b1411f85cd05560a4423e847520ce12dc7c6821d065202040e690048103459c1d48ecc80d701a40cb81ff0c22012c2208041023a0fec015806b156e0b1439d8bf7132901ae025861108820104204840d032e00ac042806b073e0a4409b81f080d701a402584a3032200ac3088441029a05542fc817900d602140b6817b032e07fc208811d11c23a9c0de81b701020fcc06280e30b0a0ad45da40e38822103401585c529c20cd477640c58056065c2e28c0716a631a4b198c628103012c0208411023a2384204840d1d9a393482880810cfe12da040c0330056065c30886d70b0e160c8cb82a31ef501ae02580690946065c0ff861108820104208811d11c21024206802b010a1dcc035813708ea0e7c21589071d9a41444bb8155036e418c164867f138d012e2088197023a2384308951900d200ac042849109260f4c219804b20960b7485d826f04ca0ad4071404b80d2065c04281ff0c22124421983b908220474470840907f6103401585c5009601c44d991a313960d3c1b6836b01ba11dc2d08aa10f1e02043b980c50c460ab4a4440c5849e031415587b314810206752867f0101037666d916a809701a40cb808503fe18442488493082204744708409081a012c3b9890701ba168407c40dd810a01a42068409032e07fc308804b0ee63a942488411023a2384015810b096e19fc5bf404b80d2065c0428611092210cc1e983b9082210241fd840d1d4e00ac2e28131246203743c7867102ee3624952824f06d6012c130825b037a180459180c50d464dfc3d98bc7177d03760348197010a07fc24884330926104408e88e10812103401581c70b42241c55286cf01b904c60348197010a07fc24884330926104408e88e108121034015861b0216071c06e85a1120d03760348197010a124421983d30926104408e88e1081a00ac2e28aa505ae0cd4352963129c219fc06e410b80d2065c04281ff0c2212441e983b909260eac208811d11c210241fd840d00560b9c3c786711b120d8425283cd20ce042c0cb811d08221034034808503fe124425b83d3092623842048ea50cfe09dc7938ccb162502067698f8105123f9a034c4110812065c3088069270a3a6a015c3410c2218cc2068081023a021430883fb08121044098802b0aa2152c03489df07a60a541a3860b0c8607548ee826f04ba3cd417288e1005e4bf40998f36805702140408411005604c624984fe8057065c3089519010a114c040811d1d4e04c40d7802b03fe413a0d7c131032e184420880850ee606bc47081b509220d1c79b41b591c21f0c8e28347040500ae0cb86112a32021422984331d4e10440cb80850c2217143b9845d222a52a40b8802b05ca0d1c2de821f037606b2098c131082210241fd8197010a06bc483851502ae182c0ea41af882210241fd86111d4e07fc32d84872bca0ef414a860a826705c40a781af02660b7c4834131832e1844a8c808508a610442048ea7222a52a417281ff1d35020608e8611010a01040dc82ad05560fec2048411088211bc0d88f35073e19cc98d834701020a544ae825102620b7c36e83711d3504c60cb86112a320214229861d0b8a0b9409881b5120e081a128c0850c2211041cf804108120a54292841103620d1c30e81970b8a154403484750946241c8df8207835a465c2dd41b9a0da138a0dac1970c223a9c32d86bd07e621fa0cbc6db0dca172c2e780850ada18441a482c50d0617b43138fdb0c4e0d348dd8197077a0eec13741978c4e02142e585cf069222ec2f2861128fa2154071c1c701f1037630885c50b5a39545b1843d2316325a042c1b90c223a9c06e81b9036a184422b80e3068e0c1c278808503fe10244834085810a06e407181ff032e12743088fa10e9e03741a3867520960f4c30881b91f42037415a8250832f06e40da80dd010a038c0ff8611092e0d1c03884f1067633541b6823d057a05eca8c836107f61024208811d1dc6419c1e6901903c2140c0cb814d056a09bc17b84ad246907860aa804a81c7102406e81b503720d1c0e240e18d3a01c41868b6d195a0ebc8f08ca4810b06d422b80dd0372184402080850026154432d80e12bd20764ae5852b04de38cc071844081c306e40ff4085808203740dc81b50c22038424c849b0cf21ce41a383070676)) (q (ReplayFast.packedGroup 6 0x17621d82c101320c2404e831d0c3a0ae4221809b0186185486d824f1b1a1ee442293c9248e141418182a10996017204ec2c101320c2415c8443013610ec0618029013a28b452980c902da0da4a108310813b184430a843b0052030c04d82b90582026422181b1107a0c2406691e7102e1eec04e8d8c819b0e241c583110a1617cc39383028133026c21d80c300520ae416086150c2203340838b9b021a05ec0a581b1013201bc3b08d74821b187409c90a70ec24374407921d23ce09c41c490f108160ac2083c09b019a10ec061802905720b0400786110462041c0e6810d248e506491481dd0fba2b9c0ac815f00ea311c1588669141a01a20eec0cd0c22018c00c8ae500ea31941588dcf0ec1073655a90eb0e4e1c845cf80191741041e04d80cd0876030c01482b90582041c0e68b1f0c1e02d45d08e7100322e7a0e6ca53019205b450741078462026c066843b018600a4160800f0c2a1844083810d28321414265809f03621d8407a80b5169e00645a641b1a1ba203c90e91e704e20e24095d0f108164942086c83d1086203c3b391e7075a449a083c09b0bba08c4066843b018600a4160800f0c1e1c840839379075a327a083c4cb09b22d1404fca53232206c204dc435058230c404d8c37013e1364615409b886a0b0421d802918620ae45ca84270196026c1a68b42813f0b0421a82b9172a10ec01480c31862109c065809b16860d045fe827309c230dc908883d21ba0a6c04ec24f21b5026e213860f016a30dc738801918690266570814b169101de2ee91e708260a7a02ac72f163500ce15788dd0c3e48d2018ce05023a0a3c70f40118a7e340406882b10a3e19fc44f400f887610d400885f1024a003c30a80c321b655b4744840b27f9004600880c321b50046ab68267001e18547cb80b1006217c4092800f0c2a184415c86170c123e1470d93fd06e6014401983f7080e3e2c7ce85a903e201a4369805500ee3e3c67290c10022218478285c926fa1b1c7d240118132118c28c851d002101de426847713f501567ce85130a7a4dec1098f0501323e3a018c00f0c2a18447d1400f806207fc04d807700aa18540078611057200c421d8609080e140484681f10f01026e02a82b90876101c1a18d5704fe04c400b920a80ef015430a800f0c220ae42039091051a01c202ac00f03c100c6031803100ee56fc2ca82c100a901de16080310c22003c30a8063069e01dc04d82df1426027420a9064813b00c4031800f0c2a184403890908137003c30a86111e76018c0188159207242545c29065082a424423383f280ef018c0ac86111eae0b8c88b8ccf081e2dd484840318c2a003c30881031cba00dc10f82b9040e436c06080bd038640e40f481e303ae077c8488f3b11ba026c0c1802f1ffa044c04f87a9027e14443b690c110320f8468c841b210604ac149400f8c2a151c145800f0062070c08180bd0182078c0eb81df21b60ae446e802f0226026c03b8fd88137030405e85630a56259c21a81f480ef38c478a81830f5100c608186110c2a003c03182c100ee0a2c018809b2b7e0b747e9409b8c2218540078063058201dc018834f0572436c2c0828b00aa3f4c16884bf0c2e48d203bc9a72b7e0156141894880630b1c00780630c2a0b041a7831b02b20ae486d8581051600dc96187910f7a00c402a95bf1eae3fd202acf1505060b92018c2c7026a420417282e7020d003e2f8821f0b521854147854706ea090430881ff1a063b0416082b9001e39bc01e8d810f221e643ca87bd0c261d6c43185c90d8a00c44a4834f05be0c6c086811721020b9c17482eb1d32099c6b58e011dae060c0288055249e1cf403b8223013a1312018c5470c2a087c1478ec1001e39bc6c087990c2600f40ff82b9141a0f640e18103283a38040c1809b249e3b7ca548eb6801f07fc15c8a0d001e040c0ee834121b6225c69382ff00d1003e30a821f0b5217c414781ff0c220ae412882c105ba04341718ef50a8e0d3c18d80310f221e543de90c110c60b3c2e4800f0d8e55e477684a509e100c6147861505c63bd415c82c125863a2c0188203018610e404881cc84a30b8c77a8c850a8e17c4362834d0686172413f85a510ce51dc3d8879b1d16380210fc615043e18441289076843f087c128d0d907fa07fa10fc5470c2a409c147828b1db63fac16082b900c64bc4adf89bd271a0c6c1938f2f0a5640246c087910f7a420417382e91f8604240ef87f8840f169c2d793f28407386c1478e0083ff18543088d3283e3283469941e18c2a184483241cd847e18320e3c0bd0ce506f615a8baa803702fc093801b0822154a00dcf632a7e3514844803f074a02942ca840f0fee070c08181df1076406400d802f054e1c6c90f9014817f049c05f919d10a9049e71d8127081238fa093c1271c2106ee71d840b1a95049e71d828f081637e2001c3f30006049c87e89af135a35dc8264127aa3e235409341b9816a3ba20dbd36728061be43444019803200ac32a80230ab206d6207844e80330eac32a873109160f3c2a780232026552c0ce80190d3634ec27940efa32e06b202ec65520de1d3ca07805c812b195407d406b88820fdc004402386920254077802300d60b12011c0950caa1ac439886370cce1d2c01580fb119a101ca7c853b004603bc0da8403012a1954358874b0056) (q (ReplayFast.packedGroup 6 0x3572070c2eb09e2217407041c18056155c29382eb2285028e19d86d1068e1784441402980960b941b5836d06760ad4014821d05f61b446a74029881e075c02582e506d62e1c19d80a303820ad4134836d041a00a4548864904ce446417a83110ba61c2c2608631069210442ab84e90822012c172833b0c620ad4978826901620c741108ea5064227b45b8828b115e26ca190d061091a26ca18ec2af154a0b14520810b0b8e45dc9c18c0e8623012c172833b1a9e098c17e86370a4e10442ab42f587f6245c1fe83f71a6d0ab61f38202838b15dc2b8852d0a420e6497f845d265e0a6424884b9005643c40f781db20c1042639c940f05e9037e2ed91ef21ae432a025c3471eae0114263841f05c603f405085310f620d240e2840b056a1c2c050823d106e248c0bd802b0b020cec0258bdf021235ac87980df0559012e0d0826f1ef20c341d592e3009507161a38f57008a107c05383490b02102c0e2840f0c010c3672590af13c50c264838178860f1c7c2e38dd2820b0f4c08240e181c20aba180c36b10c906c659680c396fa489c05c409b8602026c061814703fe183c0d840c3860e06c41a3913501850c1e180809b055e13640d84301855e06c418084db028e0d2c8cb80c2860306c489a8349018507fe0ff84b5071a0c041ac8349228a0c720ffc30106b20e340ff8afb08410c061a3831d069a108425a915b07190b2e16582ae85ff0f4c133898085ef05cc09340978446025a17ac901110506f60de864085e352a485d887d246e115a177d5db057d0baea5495eb05c90566629830302b20bac5a691fd09da30d41ec88f485d7056462983032316136c61f42d792da2b3c5fc42d387a60b441e48f7885a305cc1e982d10792416433f905c85a30f4c1d583c920b2529ca69898e859f027c05a8136814b35ac137405d840e029405e80bb069e163419582d909f20172031c65100c50b2625d8afd09b222a2163c8310ced0b161578c87194e162c1d842c182be171c17c41ef83de020215ec0f9131a1e148c584fa837b005400f80830a1d020663b840104620494a01872b1a5a486c0de400f801e02020bac00f02e90aee00784888007003c00140ef801e03ba0f5c00f03d501ae007806a815f003c05740b7801e02da15cc00f0b2d0ace00784ce855f003c3b941ad801e06b2156c00f05e90a8600786c8853f003c35f429b801e1aba14ac00f133d012e007804a8527003c3fa4291801e207205dc00f01750a0e00784708503003c3414277801e19c2132c00f0cc50986007845884bb003ca83425b801e190a12cc00f0c7509460078632849f003c3164249801e1322122c00f2a3d0896007917e843f003c4e540f9801e03e2109c00f0f7d08460078bec840f003c1624203801e11020ffc00f096507c6007848483c3003c59f41dd801e30620e9c00f157d07360078b788363003c5884167801e0e9a0afc00f06cd05660078c568297003c6284147801e2aaa09cc00f178104de00783508263003c199412b801e0c92086c00f0641041e0078b8e8207003c60940f7801e2eea07ac00f165103a60078b3481b7003c50040cd801e27f2064c00f1979030e0078ae28173003c5c0409f801e2dfa04dc00f163102660078cbe80ef003c5e14069801e330a032cb8306f1018e269805d8b8611b202ac4bd060100ce4d4834e80630cdc06d40299406160200cc32d0439003e21d80c90c2a184401480c30256003c87e840b0171003e0618435001e0abc86d400f8572321413880c30052032402e8099045e10d415c86150c222834034865d00624ed400c913f080e00cc00791210c6a222c1a68586801f0ae421a805d013228340188033276a52ec007837d2cb63302007c6110c2a003c15c843500ba02640648029018628340188033058209c49da8019227e101ca5d80690cba08bc03a83ad06c61f9486e809b0c6a01dc4bb809f129100ce15c80690186182414c86670cd6436c3fc82250ace074200cd4bb045e03d43bc8bb30ec21bc439190dd053e11e400c8bbe8063018c21a86170572003c02e80990052030c506806921b600cc117860905820eb402a8567232e52ec07b876121ba033401986110ace08141388103020e0434018867f08f10156014800f075a157406190db0192026402e8435057218542f880b10816019402a93fd01fe52eca9380e880c7030c86d8271086a00a4064809900ba0ae400786150c2217c409880b100c60564205840f271a0194a43897d13564ff409b85a70a461b7c8cb81d302722eb40a38bbe82730f7482292ff174904c621a86170572184430a80c90052030c506806921b600cc10286090582159c0668103020e0434098840719e1043616f849921760d0c1124107869e25241938499217648d49a1801f26b5040e52984a2819b0a6433581b280ef2bdc03b8abc8193032421a843b2ada436a064c3bd0185026e117888b08f1026604c8435086e0ae421f809b00ba185416080c91b1a093c08190da81930d4c03790dd0fca4e3c85182d50e52105c04ec0232b99026e04c84350572026c1a28483086e10fca9894e507b21ed427687db0491026e04e809b0fca437404c82b9087e53941a08482813b026421a84368137026416a810301320174304861705821c8c8db836505a6054c52980c902ce1aec26b8211082d026602e82450fa2) (ReplayFast.packedGroup 6 0x80a004c12500de00f2003c081024a00244498007076500f601e85b721cd00f608f812480230044136800d00561d3ca07869d020a00f4103804100720124398809502220a0a024c207020a00ac00281ef27f2252469981491232534c0218f7e80830e4c34e403d802200341368125056a027401e401180220ad41a48125007b0f2c19d800901010046103802f001a166400980110056001401e9597008207bc398802309e609f40f2844e8083166401e959700560104011905a8083081c265802b069e01240cd85ed2b7e13f47748041226a1672024c081024a05c4132403d840e004c002802d1292009a016c01305ca081c39880230d6200b40ce86ef010a1dc411f8329138a0a0a017c00504dd009e836820280230034002826f005615ec00980fb03de049400882b50796176c013828d03b600ac0028f9f1cb23f2c81b9093125e013c2a4804b263a1d52013c08103de04940e5844718da2d548f083e480230494040871f03de00ac002806f069e00440e58b5d1f3e39647e59093009e15243ab917111f231b2008c2ad234500366338011001a31d41cd8231024a1cac284921b17520ad41cd8231024a1cac284921b184e031c68b401198ea0e6c11889b7136a04940f7808109b245c483e80790bae17542a086392499003663a84cd09b631bc5ad86b523f6080a004c12522ee302457d8b38800f132c917400584ce00440068679000a001c0138008805300ac69b4027878a2ada008c06100510026030802b001234da006c26700220024030802b000e20bc680800506d60d8417a82b1141237bc18c87cf0faa1f4c86086130eb61e5c0138ce700f601f428f800d009a15dc09f89f7016a0bc42528e77126a093406880131a65009e13483ab00c200ac00492511c6611d47544011804e0024030802b000e20bc680800506c2004418c87d50fa6184c3cb802f04ce4262017c14502323a0c9618ff105123b82013c00900c200ac69b800900c200ac01380d1002634cc003882f1a0200141b0801106321f4c3cb87c51d06118c203892e804f0024030802b000e20bc680800506c21194741803d0a920a8c008c00700c200ac0048267141100160038061005600240248d37004e004400284070eed009e030802b001234041348d330092034433f82670562001c41781ed05ca37bc10382ab04ee0bd401280271bba1b1430c863101ce3a0a002c02b00c20024003826904ce01246808d3301a219fc69b82b1105e07b429f8def1412081c12f825905ea00447418e8b0546031435087990f2e465c089861310d200bc0028645080e0e1405a854302b9004601580610012001c1348267009234cc69b8def1412004448e8ea880930024030802b1a6e081c12f828100c200ac17a855500c60122029cf4900a6035a024c28100e2081c12f806100560bd42aa846d00920a742e140719062193c2a640498aaa001c004820704be11b41f68049080e4c6a024c0610056001c00482671412081c1558a5316e60b24497400780c200ac0048ea9000e01840158009080e34da003c071040e0aac2b380070056002417a80611a020b8c06882691a6619fc13b8259125e10641e28049040600bc71383ef004e0adc04e9197223e0fca038c07105ce0d84004806100560b8c0688d0105ba0bd41348267056a34cc158867f062a1f4c42d8c891a6e147c024882107020c12038c00900c200ac17180d11a0209a413382b51a660ac46b5867f0a7e147c69b935310ae1fcc9ac841b1d520f141014061854a081c19d89f2805300ac7548009805200241b6833b13e601841b7840b0c6a0bd4207807f04ce03042f080710a5614b42b885750aee098c369844b0d461b0c0e2833b0162130c06e81a3041e44644ee80e302ea11a40698bbf175e162c22840d381a607fc92a8ad881a7042c0d682d5087a0dec161872b01a62dda0d6c4f5244e2faa0bac09b0542084403b810b09e9038e071809b0542084408584f501ea20b407b40e38b8e1c7c211889b1132211443886051126481c2fe407180120dac03f826700c20dbc50882f50052102c19d89f30822103c06085e105be16044fb90bb265e127432a8d6f041a130c03840c1868e002203fc2b500131044014820705be097c152826704b20a04030840b00260bd4071807f0182284c00490f1081e3efc23d844b00e1002610381250eba080c566800908f6112c04081cb02e32bec1c8407f840e01fc077c0090405038e205806106de099c07f820704be0a94155827704b20a04014801301620bd41d58175018207a450180bd0772038c8c8843302e203bc3718655058e112a077c49d0cf203bc5d8912f27f6586c4f840efa11206b415782c50abe03bc29a8c2a82eb0d0410382a500520b7c205840f14260d0c038c07113e103061a7865900c5018601484110026099c03082a502ea0cec97840618816028a014c26704d200a412c825b00c2078c50182e5025202f606080bd005d0186205806106de00a410382a501c300ac051ce9320b501862f08029040e0a9412f8277050209a417a840b00560b94030834f11064bf404e86e7120e0fcc844406185ca0cac16c85c30aae11b2014c2b5005207d4216834700960b9415a836d06d600a410780a305fa18dc131826900c22a440508267124a08542f086490692070401585570a4e03820ebc9710306)))) (q (q (ReplayFast.packedGroup 6 0x1c2437f864724f21eac8808048805301b40018005001209bc10382a90e960afc17295bf0b3200ac115401185aa171c0b340098012012c00880310051012609084188063000c39c836b056a080c19d8208802300241b580030e7202dc8098030801300241b580030e72012400882e5064e169427b8d4f1c3205a46b340118022006a024c01100120dac0018005057e102c05b836100560ac46808a09105e03441fb8319080e0d241a387cf0faa1f4c49790c10c261e5c2338aa7158e1bf4135401186d6000c00480b70e7200ac00280431c8a1b2c31495db118e199402d80590e1a0ad44ce832904960b92004c0110006002432a80130676195c1a3804900be00ac69b883b020a14a479e81d880bf0ad41b580030e7201361048202809300ac01285e1064634da008c01b0013000c00280091bae1e3c24d8d6680130b94001833b06d61ce401585a1001208546a784f71a6e103c1844009856a0b9400180090b420acc347873906d620ac1a3802b002250442f08d36802300241b5952b0006004410e82b305ca1ce4299877104ba10bcb2c401185ca000c19d836b00121ce4002820d041e04b40b18fa9110616842998b3b056a54ac383820d2cb100261b580030e7200aca07874f01261a6448086650cce155c172854506522714101816107d203940d985c2800f02a4055400380060d0c004800700060124008804d223201041389101069a1f2c02f8303189a314c0d58b4c80bf465c0648b7b196e1ff460a404d840e00141378455007a0a9c6688976806700ac227401b800a0afa001c0490006006c00380110012081c002804d00260d3c48f8033064e009a019c20700560b947ab819102aa26cc09e8033125d0136002801104dd012600482070022001c0ce8049217200ac002820320da1c142274049800a09bc1da806a8007001c0088009009201340ce816d02d60814106805f0006405a02fc005227901360248407005606d2024c0070022062c5e5401b800e004409740078406001c00d80110012081c00285ed01ca41b48528431064e0124a0983f907ce0d041a18b75057a38f2024c009040e006c00380110bda03944ee802b09422f9a003c009000e012403a8ae5232e2c4a024c0090606465c20b401b8012081c008800504de115400f856b266e0ed42bd80070036200200fc0050f1e24ac7df801f26c619b200dc38901f213ec00d807504521ffc4c6401b89f603e4103802b000a2b9411781012a660a6c58989390686447483684cb19d500460248009002201341a7832d0406081c153801b291e18a4aed8d79047e153438684d5043a398c365894908fe019c31a8f791d960ab40328587051e2dd472a404d8406002400d80050686093c1db84a3011d01260048041840e00f60028026803700440048207000e0014044801b001e139a00dc009040e001401380090106081c153801b032608da00dc01b002209b4004803d008201240158cb88093081c153817b06b609e44ad86cd02260d0c01594871d963de479282cf00ca161c57d87a88083081c15382a90112020c00286eb0ad20d3c16f895b065e09e489486cd0a9a065c31b808d050500f600d800900560014172849f064e080c127841901b2132c48782871156085a00dc26d001201b41038005003601ac10180d920da101c97682b900563cac0d783f280230024103801101060d0401e850104060a0c27780e509d615340a88d30807b02241038015840617b407289dd23222e5a008c0090022005402183410c52576c6bc826d040e00ac006803d1a020a9c142910110aa14ac9e58176807b081c002834d007a41b4142852b0a4614cc091878f05b6196c087403d87120e8407c82d709f60c1c49c400d800a0032008c009000a4b6c02f8341001b093c1014009856a00241a3800d082e0d5457d834906f100361a38009001a176c0658011109e1cac118921b1366458a008c347001a00240088b7b23ee0cfc60a4011868e00349138008801b00245de8b2b05c2462a004c0c902720d1c09b80cb059e027c224860f0ec201a44b0833f03b9001e0068007069a0d1c103829703de070c01580050012004c136801105ca0d0401e804103763edc3fb903b009e046c49a902d0f22090c97e4041800e070c006834d03de0024009826d002200ac1a0803d068e081c14b8005008204747e6814d009e42bc28683f48083001c0e1800d069a07bc004801304da00440158341007a0b942bd8347000a0104706811b121e394a020c549040e0a5c01580051d161e4485b80411e1a060c22f931c808304940279501215e094c12b830b0ac24d9c611403d85ca00ac0028e1d1e8e3dbc7838fa7009e060c3b78465121e3e42008c599068e081c015800502ae053c34381e70682078c0088cb912310046103802b055234da004c007068e081c002826f001200ec28a81d4801300340038347069a081c14b81ef005600240088235016e521c01e807320c900f601580051f7900460048007001a0d34002826f068207bc0158629007200449fd94d31f820edc7de4011abb600ac69982850a460e1c8324009800e00341a3834d000a09bc0f7802b1f46002411a80b71efd00260158f6f000a3d1c10382970012008432b83871efd00264888857216e1dd47c383b71efd001e00680110caa02040f78635024a002415a83cb000e) (q (ReplayFast.packedGroup 6 0x9e04d81ff244e003200fc059001a007c00b8d550a5e04d419d806100be0abc26d8027005a04aa030c1cd0172009601282ae80bf024411e801f002e067c0ad8d550036012c09a800500560eac0068167019a036c06480cb016a0c7c01e8ea9079a576420c84cb077604540788717034a069c0fe401f8676003402f801f001a024400b9001244e00d200fc00d00be018400b852f003d01868bb800c80bf024402f80172001017e067802b00be018424180170b8e3554297804b03722cf2030d17700bf0b546588bf5182e032c0b29261002e1ee4297809716f90036006820680b3168c13a8497012202940f5400d86760d240064049800a19e4034400d868e003402481ff03a62af456191e1153d0126002804900060e3c0328bbc8093018433c805f00b22efc21f80f7164e088c05a85c70092472a031c23d00560014894816b112e0b7c0b782dd0daa433ca958865002e340402dc0d11a6619fc001400d80b60d245df805b00c6003433c80770caa000c00b91c4801b018c006806300cf19e4001400d8b46027402d817b068e29040068b2c80b70184033805b0cf2000c00b91c50c6a49ac520406780c2019c0358347164d01ae2e3871f1d422902033c0f700b619e40018017238a18d447f834701e901860308063171901860308067172101a61c7800280c300ac39882ed00c2094458e4061971a01842574067895e2e34033860f1639019e5c683471712456c520406580b62f12031c20700bf0d2402d8a4100be0d1c596405f80be016c1a4807709b6462a030c10706ee2e2a02fc05b08a20d24103405b80b6081c1a3810d15f6116a02dc207068e183c59580f50462290431e84d90b8e01e202cc7250e3a01da024c4df148100f61e3840b0056404c00982e5007a001c001867908aa506c75440418cf21154a0d403d807a0ed480983cf00d62adc103403d8732101c20480fb028100ee10f8293044a314a01cc42b27fd00c60038206805b089c05a80cb039e1df43bf8961107e141c0ee4027855e009493b883f10f6183c09b81f903e100960f0809f02be1aac475402183620be2006c72b09b644948c5800d107e120409d9422803f2bec00ec35d244e2c7200cc5db06ae1c7c35584a924c1005e00291ba801b136c006400f828e07fc9138aa8801b026c8c581fe80131e1427d80f905ae47844c64007800e002414b800d001e000c0158d3510aa0014137867f00320b7c00b82e31cd625cc08b801d1f3224f47e4401d802e00ac73589730006001469a88550afe3aa400e8f4509563a1412a87a30f4219f43e09081063644047c493570836080a00ec005051e012200cc02b0aca0084147831e802f00b47ae400f801a001c0158ea9000e003400790130065003e0018679002d00360018679001e1154009800d2b7e07446e8400d801a003e0038009000a00bc35c800f106900362228202800f00f40018679000e115466882a7003225dc15a800d0bde07541e0400d800619e4003845519a20a9c00c8977056a00741a186b30a9a003200ec0070bee080a00cc0030cf2001c00bc45505520a9c009824504da0b940e8849f050a009416d801f0862080a003c005000e009a006c2a7065a007423f821c80130ad400186790286215410180030cf2050c004857b001a000c092954f276a11cc1e1400d800615ec09281c9026606dc6114009800a41b4003c02f054e001c119930f0005001e15a8007000619e4004800d050a0d0c2a6400d8b2a00ac29185c104f60d3c37383870831002600392790552044400485c101dd00261538cd112b6001c0f940038012000c0068207000a005c137809d0112020c2b48041054e00644ad95f08033003400480050006005c1378089013a020c2b4817b040e0a5c01582a70032256c172885523d22294a43896b1cd63de439f8049005a1e5c14787d30f8e3f2200bc009000600340bd8207052e00ac009826d00820aa401882e5015e00e40d08016806309d416e821b0e960672016c02b201a0a3c75a4023804613f41a74017879a00ac0028d45002e00b439f87970fa61f1c748828f1f7900b67098f43009e0ba418b8252802f00ac8038eb3051e3d6a006c003002e00341368031081600ec01686b71c8d00ee00482070bda080a01cc0052b7a0dbc59d883480630024006826d002e000c2cc85930026081c0158be705621a5c34782a90f3e398c06a801d015a00c41a782e503ce565c20c400d801200141378d792bb6010400c8039064e0a14295853305b61e3c091800c8033002410382a7000a000c137809d05c600ec34e81d50ace00641a7403980060014004826f2bb618a40209279040e0aa414b802b00720b9414c88551cd64bb47bc8049051e403449f8fc880933ad449f8e9680830024020402d801200a200bc06d0012001413780170053066c1014017800a0024036800304de00ac01482dd002e0d340168094802f0024001800500da09bc10382a9057e164c2cc8029064e00c43a5885505ba0a9c2bd834f002e14cc0248a0303be04a47d480bd0cd6475a024c02b1cd616ac0c181ff013612ec2e38b251f32423c2a482a2802f000c002800900da09bc10382a9057e164c2cc832700621d2c42a802b1ba20a1473580170306026c25d85c72a96416a018c6b10b7e149c3174029800a01b400182bf04de00ac17295bf0052) (ReplayFast.packedGroup 6 0xa5c00e403b852e018a000c00100a500e614b8246806f00042b2403380023a0a016c0012bc500a614b8896804f0a5c13f402380023dba00dc0011ea50036017800d00020f4c7bc401380023e62006c3c9005d002e0008f78800f3e5c000c00b0002001c00680171c8d0006006802f0036000400982e52b7e012c014401b80560034013803d269e09a400981a10e7e1e4485b801b077600b200dc01b000e00cc013800d0026080c214800105ca15ac01c85ef0ace008c15a833b06da013415840238046066a019c027007a09a4006934f0026068439f8791216e00b60068007024e00047118e370432390200dc007001a345472b40078056001c00d802d08160dbc82d402d801600b4003905a805b002c016802704d200dc1cc81a10e7e1e443de800700360004130901d200e3ef41059052805b002c0038037000200b41cc826903421cfc3c890b7203a401c82182191f7900b60038037001a0904a43897d0e7e1e443cc8793203a369c768904320ca1fcc3ad880b00a2512c2c4931f26b24fec1cb80ed01d6156c0bf85d9008e464a003c0070016006c013826900660a5c000803725861e4485b802c8067081c02588e8805b21547dd80332005001e00d80270016001c000836f04d200dc9618791216e081c14f833b051e00b401d83bf0a2d00ee7488ec71d720864759402383aa159c011821d08aa3342019c04f05d2094a016c28b1d45006e006800100360b9200ac01700610006000800b807a009a003c017000d000616e82df005a0054005800d000202c4019800d033a07fc04d802b034210cc002830d03a2243c4558af52a3a2b7a016c00b000200b401840339e9a391a00ac00b00020054016c33b056a4bc4070400b80021044000800b081e009c13483d100620cec15a8349094e092200ac3ab0061002e01382690002009c1d581a1001a03fc39f87910f2e00c40038003068e42dc3e98361067619e42c085e125e20914a08908913c60b9c3c7892d06263efc82181d71e3d0006015802d0756003407f81a10e7e1e643ad803b00663d341fa8fbb04d200347a681a101fe1cfc3cc875b075601ec005879710d2184c3c890c10aae0f5c82c826f0aee00fc0008014807f383c45583f9295250fc25285a707c6411a01dc017005b00ac016802680670034723402d800e000c0208d36804f003401740159ce60614212400d801a00540c9802b0312063c0a985df040206f200ac01507920054043800d004e071c07e4027802a0f4c0194015801a2fcc325400d802a0f240064015801a0eac13682d10c6a0f4c015806d05ee099c1de8027056a007c82c948700da529c792903f20b63eec00a873f1f7206042fa81870331009e00683bd04ce09b41e9802b290e081c14b94a7269a470a00ad4a704763bca006c01508160054976803104da0054013800d056a01b405f802b0676091c02d4027856a4bb4aed8d7900560b9419d8027005900560158043002a0cec00392f1068e04140514015808600ec1038267007e080c2e68015098d010e018833b04060db401d823d00560ad41048d36807718a403395db00620ad4251802b05e500b613f8d1c804f0cec084400d808647a40ca80b680130024002826f038600b40068055004e005c05a802b044600f4009859b0076103c70782af058a183c1ea8c808077012c02295bd0a62029c02e402d816a009c00b80050cde3b2a006c433004d0026004803b004d0026030805f001201b402a833b007e00340168c16801b02d4079876910ea001411181c324e2379400685d309cd018603680b501e61d8c3bf805f001201540138099056a0b2c00c405f80da015405a822301e61d9c4218291004e02440048027002e168cae581c311f600ec2f0939328d60c0201dc0b5002e0f24765400980da015405a82230012084c8f94009804e005c036809102e600248e2863500aa02d407987630ece1da443d87eb10ea00ec8d08539013100ee62a8fd502950026103829700aa009c00b83ab016a00140158223038600ec0048d470f1e03cc3b28767104e210c2858c5519d2052c1ea83950b8e3f2202ac027002e02d4002802b0446070c02a8349040e017c0368091011609b48e282d3026a0d7c07981f70ec61d9c078877f10861fac2658dc909ce0c7c1e4806100ca0a54629405f800a09bc02f8027002e02d401e8eca80bf0154015805f081e372202fc1c30692081c02a8027002e02d400284e700be0e0c8e2826f033a103c70782af086615e40fd405f800a20d4add405580be1b6416f86eb0dc619540098027016a0014137806d02e60d241038091011603cc1e487630ece1dfc42187eb00c201944c6940900aa19642d84065a7924a146dd815918990186013802b0446026c20c8433233e0f6456e8b6f15c1017e0098005038609bc1a485952726028405d82bb0d8100b60168059856a0032016c0b50446032c90989610ec1009e01383490061009e001821f000e00340658031016a088c909802d0ec2258419d8026805b02d4003800d019639c400140278196037c081401f8692006600f8027013607fc0069227000a026c2ed81ff01962c54589871f0b8e00643c78acb0cc200b200cc09b162a07fc583865f00320cec56a4027801a007c04d85db03fe032c39c85a3002e1a7c32e8027162a1c7c2e3802d80322b5419e955f1551))) (q (ReplayFast.packedGroup 4 0x4c00d85c704e607c2002c00d0056000400a80590022007c42a8013000a003411680070cfe0d1c19d802d058205f4010812b11fe07c2010c5c7090210cc0d481bf087900160158001002a004400f817b001a00140178037068e0cec31482ef06463aa200fc00d00b2000c00f822d00420de409b85db09610086006869d068e05e431a8013058204ec0164011802200661a4800c802300ac0088012802b00340008059002a00341a48009003200349138009068e0cec0128020803300341a4800d0056004c1a380210b8e0732007c00d068e0cec1a4800f0041005600680090002016433c869d013a0d1c00181790c6a00640618015244e49ac19d81e0802b002401581cd0b8e004a007d20503990006006801500b200ac007817b047a007c0138005068e00bc082818d006200fc0148d0100b6052416f800105d20c4c3e790b70f7a015c166851f047200ca01fc33b001900c60068d33067600e2013c049001f003402c802b0062001400b834704de000caed810505fe009c007830f007a04c400480e8801f07fc004800e807b176c001810b061e00f4a4c858f0739009e0068d010676009a01ec003061e242491383fe806319e400b8002802b0d84006c015001a002e01e800a801b00340184021852e008200fc297003d006614b8018803b) (q (ReplayFast.packedGroup 2 0x45dc57d801c8013003400b80030cf20d1c2bd805902f6128487080090256057c09884dd0ca50026116817b000600ac2ed9499007a07bc0114007801a059c16a91770676120a002c00d000619e402c80090186003cae4833b0049000600c800d00b2000400a80110056007c33c800503fe0cec01d8039006a) (ReplayFast.packedGroup 1 0x6002c0004003801a000400c857b00b20d1c00b8003000a001c00481ff0676003c0f8812b0166057a007c00d0cf2006419d803b006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R (R Z7573 u44 44) u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4711 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z5660,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6728,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z172,Z3854,Z7839,Z172⟩,⟨(R Z1071 u86 86),(R (R Z4885 u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2229,(R (R Z5819 u106 106) u112 112),Z2229,Z2229⟩,⟨Z3089,(R Z6909 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4144,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1388 u92 92),(R Z5039 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z577,Z4512,Z577,Z577⟩,⟨(R u102 Z1750 102),Z5191,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2658,Z6416,Z2658,Z2658⟩,⟨Z3455,(R (R Z7256 u34 34) u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7655 u44 44) u92 92),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4747 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1998 u40 40),Z5712,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2940 113),Z6764,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z4908,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2293 u112 112),(R Z5846 u106 106),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3123 u92 92),(R Z6934 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),Z5092,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),Z6163,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z7129 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4546,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1812,Z5463,Z1812,Z1812⟩,⟨(R u84 Z2692 84),(R Z6556 u34 34),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3503,(R Z7289 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7737 u34 34),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5737 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2986,(R Z6839 u34 34),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z291 102),Z4012,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4964,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2342,(R Z5871 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6979 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,Z4360,Z481,Z481⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5138,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2543 49),(R Z6203 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R (R Z7176 u82 82) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z669,Z4628,Z669,Z669⟩,⟨Z1853,Z5506,Z1853,Z1853⟩,⟨(R u113 Z2745 113),(R Z6612 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7368,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7764 u34 34),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),(R Z4852 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2142,(R Z5769 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z6884 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1324 90),(R Z5008 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2369 u38 38),(R Z6034 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3215,Z7025,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z524 15),Z4466,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,(R Z5168 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2607 49),(R Z6255 u34 34),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R Z7225 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z713 94),(R Z4670 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1894 u38 38),(R Z5633 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z6695,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z7449 u34 34),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z7609,(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R Z4720 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5668 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6733,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z181 84),Z3863,(R Z7844 u44 44),(R u84 Z181 84)⟩,⟨(R u22 Z1082 22),(R Z4890 u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2237,(R Z5824 u112 112),Z2237,Z2237⟩,⟨(R Z3096 u44 44),(R Z6914 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z393 88),Z4158,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,Z5044,Z1393,Z1393⟩,⟨(R Z2478 u40 40),Z6094,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7052 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z593,Z4522,Z593,Z593⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R Z2670 u20 20),(R Z6460 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,(R (R Z7267 u44 44) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7665 u92 92),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4753,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2009 104),Z5716,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),(R Z6781 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3926,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4917 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2303,(R Z5850 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R Z6941 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),Z5099,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z6171 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z7134 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4564 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z5471,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6562 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7294,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7745 u34 34),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2087,(R Z5743 u112 112),Z2087,Z2087⟩,⟨(R Z2990 u26 26),(R Z6844 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4024 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,(R Z4984 u106 106),Z1247,Z1247⟩,⟨Z2347,(R Z5963 u82 82),Z2347,Z2347⟩,⟨Z3198,(R Z6995 u34 34),Z3198,Z3198⟩⟩,⟨⟨(R Z485 u26 26),Z4422,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5144 u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2550 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R Z7189 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4638,Z693,Z693⟩,⟨(R u104 Z1857 104),Z5598,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2774 u38 38),Z6660,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3575,(R Z7390 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7768 u34 34),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4857,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5773 u106 106),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3050 127),Z6895,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4080,Z353,Z353⟩,⟨Z1343,Z5013,Z1343,Z1343⟩,⟨(R u102 Z2382 102),Z6042,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3221 94),(R Z7029 u44 44),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4476,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5174 u106 106) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R Z6276 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z717 94),(R Z4680 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1900 102),(R Z5637 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6704,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,Z7459,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R (R Z7643 u34 34) u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z749 79),Z4730,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5691 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6752 u82 82) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u84 Z187 84),Z3873,Z7849,(R u84 Z187 84)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4897,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2276,(R Z5833 u112 112),Z2276,Z2276⟩,⟨Z3108,(R Z6922 u34 34),Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4168,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1413,(R Z5051 u112 112),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6108,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7072 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z604,Z4530,Z604,Z604⟩,⟨Z1786,Z5453,Z1786,Z1786⟩,⟨Z2681,(R Z6536 u34 34),Z2681,Z2681⟩,⟨Z3488,(R Z7281 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R (R Z7679 u44 44) u92 92),Z35⟩,⟨(R u15 Z767 15),(R Z4761 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z5728 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6790,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3980,Z247,Z247⟩,⟨Z1168,Z4953,Z1168,Z1168⟩,⟨Z2315,(R Z5859 u112 112),Z2315,Z2315⟩,⟨(R u127 Z3151 127),(R Z6959 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4340,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),Z5117,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),(R Z6176 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7158 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4578,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1845 104),(R (R Z5490 u106 106) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2727 113),(R Z6568 u34 34),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z7330,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R Z7756 u34 34),(R u1 Z92 1)⟩,⟨Z937,Z4835,Z937,Z937⟩,⟨Z2109,(R Z5747 u112 112),Z2109,Z2109⟩,⟨(R u90 Z2998 90),Z6870,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4034 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),Z4991,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,(R Z5992 u34 34),Z2352,Z2352⟩,⟨(R Z3202 u30 30),(R Z6999 u34 34),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z496,Z4432,Z496,Z496⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5149,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6223 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3335,(R Z7196 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z697 u30 30),(R Z4652 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z1861 104),Z5605,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2801 u86 86),Z6672,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3582,(R Z7413 u34 34),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z152,Z3829,(R Z7789 u44 44),Z152⟩,⟨Z1023,(R Z4864 u112 112),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z5782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z6899,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4108 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,Z5019,Z1355,Z1355⟩,⟨(R (R Z2397 u106 106) u112 112),Z6068,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z7033,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,(R Z5179 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6311 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R (R Z7237 u82 82) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R Z4694 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5647 u112 112),Z1911,Z1911⟩,⟨Z2859,(R Z6714 u82 82),Z2859,Z2859⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R (R Z7648 u34 34) u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4738,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1975 102),Z5705,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2912,(R Z6760 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z3877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5839 u106 106) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3119 u92 92),Z6929,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4176 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5055,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2517 49),Z6140,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3261 127),(R (R Z7108 u34 34) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z613,(R Z4538 u112 112),Z613,Z613⟩,⟨Z1791,Z5458,Z1791,Z1791⟩,⟨(R u84 Z2688 84),(R Z6548 u34 34),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,(R (R Z7285 u44 44) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7685 u92 92),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z4767,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2062 104),(R Z5733 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2971,Z6817,Z2971,Z2971⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4958,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2327,(R Z5865 u112 112),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z6972 u34 34) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z466,Z4352,Z466,Z466⟩,⟨Z1499,Z5128,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z6195 u34 34) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7168,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4584,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1849 104),(R Z5495 u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2738 113),Z6595,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7356 u34 34),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7760 u34 34) u44 44),(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4846,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),Z5751,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3009 90),Z6879,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4044,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),Z5001,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,Z6019,Z2360,Z2360⟩,⟨(R u94 Z3210 94),Z7007,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4454 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5154,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6231 u82 82),Z2594,Z2594⟩,⟨Z3355,(R Z7201 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4660 u106 106) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6683 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7431 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3842,Z7817,(R Z164 u20 20)⟩,⟨Z1063,(R Z4879 u112 112),Z1063,Z1063⟩,⟨Z2219,Z5786,Z2219,Z2219⟩,⟨Z3071,(R Z6904 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4132,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1367,Z5033,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6082 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7038 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z562,Z4504,Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5187 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6342,Z2645,Z2645⟩,⟨Z3437,(R (R (R Z7252 u34 34) u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),Z4706,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5652,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2881 u24 24),(R Z6719 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3647,Z7484,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R (R Z7592 u34 34) u44 44),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4712 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),Z5661,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2886,Z6729,Z2886,Z2886⟩⟩,⟨⟨(R u84 Z175 84),Z3859,Z7840,(R u84 Z175 84)⟩,⟨(R Z1072 u86 86),(R Z4886 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,(R Z5820 u106 106),Z2230,Z2230⟩,⟨(R Z3092 u44 44),(R Z6911 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z390,Z4146,Z390,Z390⟩,⟨(R Z1389 u92 92),(R Z5040 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6089,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R Z7049 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,Z4513,Z579,Z579⟩,⟨(R u102 Z1751 102),Z5192,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2659,Z6428,Z2659,Z2659⟩,⟨Z3456,(R (R Z7260 u44 44) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7658 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4748,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R Z5713 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z6769 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,Z4910,Z1155,Z1155⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z5847 u106 106) u112 112),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3124,(R Z6936 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),Z5094,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),Z6164,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7131 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1813,Z5465,Z1813,Z1813⟩,⟨(R u84 Z2693 84),(R Z6559 u34 34),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3505,(R Z7290 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7739 u34 34),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4809 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z5739 u112 112),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6840 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z4018,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4965,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2343,Z5872,Z2343,Z2343⟩,⟨Z3175,(R Z6980 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u26 26),Z4364,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5140,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2545 49),(R Z6211 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z7178 u34 34) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨Z1854,Z5507,Z1854,Z1854⟩,⟨Z2750,Z6620,Z2750,Z2750⟩,⟨Z3559,Z7374,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7765 u34 34),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z4853,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2143,(R (R Z5770 u106 106) u112 112),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z6886,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5009,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2370 u38 38),(R Z6035 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3216 94),Z7026,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z525 15),Z4468,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5171,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2609 49),(R Z6256 u34 34),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R (R Z7228 u34 34) u82 82) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u94 Z714 94),(R Z4672 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1896 u38 38),(R (R Z5634 u106 106) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z6696,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7450 u34 34),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7619,(R u1 Z8 1)⟩,⟨(R u79 Z746 79),Z4724,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5669,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6738 u34 34),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u84 Z183 84),Z3864,(R Z7845 u44 44),(R u84 Z183 84)⟩,⟨(R u22 Z1083 22),Z4893,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2238,(R Z5828 u112 112),Z2238,Z2238⟩,⟨Z3099,(R Z6915 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4160,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1400,(R Z5047 u112 112),Z1400,Z1400⟩,⟨(R (R Z2479 u40 40) u44 44),Z6095,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7058 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z595,Z4524,Z595,Z595⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R Z2671 u20 20),(R (R Z6474 u44 44) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,(R Z7269 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R (R Z7673 u44 44) u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4756,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2010 104),(R Z5725 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),(R Z6783 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3930,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z4918,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2304,(R Z5851 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z6942,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),Z5100,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z6172 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z7136 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4572,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z6563 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7295 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,(R Z7747 u34 34),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4828,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,Z5744,Z2104,Z2104⟩,⟨(R Z2991 u26 26),(R Z6846 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),(R Z4987 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,(R Z5964 u82 82),Z2348,Z2348⟩,⟨(R Z3199 u30 30),(R (R Z6996 u34 34) u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z486,Z4424,Z486,Z486⟩,⟨(R u94 Z1542 94),Z5145,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2568 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R (R Z7190 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),Z4640,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1858,Z5600,Z1858,Z1858⟩,⟨(R u102 Z2787 102),Z6664,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,Z7393,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z7785,Z139⟩,⟨(R u84 Z1006 84),Z4858,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2189,(R Z5775 u112 112),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6896 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,Z4084,Z354,Z354⟩,⟨Z1344,(R Z5014 u106 106),Z1344,Z1344⟩,⟨(R u102 Z2383 102),(R Z6062 u34 34),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3222 94),(R Z7030 u44 44),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4484,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5175 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2623 113),Z6286,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z7234 u82 82) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨(R u102 Z1901 102),(R Z5639 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6708,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,Z7465,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z7644 u34 34) u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4732,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1967 102),(R Z5702 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u88 Z2903 88),(R (R Z6754 u34 34) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z189,Z3874,Z7851,Z189⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4898 u112 112),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2277,(R Z5834 u112 112),Z2277,Z2277⟩,⟨Z3109,Z6923,Z3109,Z3109⟩⟩,⟨⟨Z406,Z4170,Z406,Z406⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5052 u112 112),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2513 49),(R Z6131 u34 34),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3258 127),Z7078,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z606,Z4532,Z606,Z606⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨(R u84 Z2682 84),(R Z6539 u34 34),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,(R Z7282 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R (R Z7680 u44 44) u92 92),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4764 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5729,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2961,Z6791,Z2961,Z2961⟩⟩,⟨⟨(R u22 Z255 22),Z3990,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1181,Z4954,Z1181,Z1181⟩,⟨Z2318,Z5860,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6961 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R Z4342 u106 106),Z455,Z455⟩,⟨Z1490,(R Z5120 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z6184 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7161,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1846,(R Z5491 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R (R Z7333 u34 34) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7757 u34 34),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),Z4836,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2121,(R Z5748 u112 112),Z2121,Z2121⟩,⟨Z3002,Z6872,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),(R Z4036 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R Z4995 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z5995,Z2354,Z2354⟩,⟨(R Z3203 u30 30),(R Z7000 u34 34),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u90 Z497 90),Z4440,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5150 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6224 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3341,(R (R Z7197 u44 44) u82 82),Z3341,Z3341⟩⟩,⟨⟨Z702,(R Z4654 u106 106),Z702,Z702⟩,⟨(R u104 Z1862 104),Z5607,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2806,(R Z6676 u44 44),Z2806,Z2806⟩,⟨Z3585,Z7420,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z154,Z3830,Z7792,Z154⟩,⟨(R u22 Z1025 22),Z4865,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2214 u44 44),(R Z5783 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4112,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1361,Z5020,Z1361,Z1361⟩,⟨Z2401,Z6071,Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z7034,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4498 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6312 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R (R Z7248 u34 34) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),(R Z4696 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z5648 u112 112),Z1912,Z1912⟩,⟨Z2860,Z6715,Z2860,Z2860⟩,⟨Z3642,(R Z7479 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R (R Z7649 u34 34) u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4739,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z5709,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6761 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3878,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1150 u24 24),Z4902,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5843 u106 106) u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3120 u92 92),Z6930,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z423 1),Z4178,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,Z5056,Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4540 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1800,(R Z5460 u112 112),Z1800,Z1800⟩,⟨(R u84 Z2689 84),(R (R Z6551 u34 34) u44 44),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,(R (R Z7286 u44 44) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7687 u92 92),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),Z4801,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5734 u106 106) u112 112),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2976,(R (R Z6819 u34 34) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z277 102),Z4004,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1217 88),(R Z4959 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2328,Z5868,Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6976 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R Z4354 u112 112),Z472,Z472⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5131 u106 106),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2540 113),(R (R Z6196 u34 34) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u112 112),Z7170,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z658 79),Z4588,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1850 104),(R Z5503 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2739 113),Z6596,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R (R Z7357 u34 34) u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R (R Z7761 u34 34) u44 44),(R u65 Z116 65)⟩,⟨(R u84 Z948 84),Z4848,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2133 u106 106),Z5752,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z6880,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4045,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,Z5002,Z1287,Z1287⟩,⟨Z2361,Z6023,Z2361,Z2361⟩,⟨(R u94 Z3212 94),Z7013,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z512,(R Z4456 u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5155,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6244,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R (R Z7217 u34 34) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z708,(R Z4662 u106 106),Z708,Z708⟩,⟨Z1885,Z5616,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6684 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R Z7432 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3847,(R Z7833 u44 44),(R Z165 u20 20)⟩,⟨Z1064,Z4880,Z1064,Z1064⟩,⟨Z2223,Z5787,Z2223,Z2223⟩,⟨Z3080,(R (R Z6905 u82 82) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6083 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5188 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6344,Z2647,Z2647⟩,⟨Z3439,(R (R Z7253 u34 34) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),Z4708,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5653,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6721 u34 34),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3649,Z7485,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7593 u34 34),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4716 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),Z5662,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 Z2888 104),Z6730,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z176,Z3860,Z7842,Z176⟩,⟨(R Z1074 u86 86),(R Z4887 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2235,(R Z5821 u106 106),Z2235,Z2235⟩,⟨(R Z3094 u44 44),(R (R Z6912 u44 44) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),Z4148,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1390 u92 92),(R Z5041 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6091,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z7050 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4515,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1757 102),Z5432,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2664,(R (R Z6455 u34 34) u92 92),Z2664,Z2664⟩,⟨Z3458,(R Z7262 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R (R Z7662 u44 44) u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4749,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z5714,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6773,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4914 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,(R (R Z5848 u106 106) u112 112),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6937,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),(R Z5095 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7132 u34 34) u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4550,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1814,(R Z5466 u106 106),Z1814,Z1814⟩,⟨Z2694,(R Z6560 u34 34),Z2694,Z2694⟩,⟨Z3506,(R Z7291 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7740 u34 34),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4810,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5740,Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6842 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4981,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2344,Z5918,Z2344,Z2344⟩,⟨Z3177,(R Z6981 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u26 26),Z4366,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1536 94),(R Z5141 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),(R Z6212 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R (R Z7183 u44 44) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4634 u112 112),Z689,Z689⟩,⟨(R u104 Z1855 104),Z5508,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2753,Z6623,Z2753,Z2753⟩,⟨Z3560,Z7386,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R Z7766 u34 34),(R u65 Z128 65)⟩,⟨Z969,(R Z4855 u112 112),Z969,Z969⟩,⟨Z2146,(R Z5771 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6889 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4076,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5010,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2372 u38 38),Z6038,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u94 Z3218 94),(R Z7027 u44 44),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5172 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7230 u82 82) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨Z1897,(R Z5635 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z7451 u34 34),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7625 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4726,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5683 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u88 Z2898 88),Z6746,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u84 Z184 84),Z3866,(R Z7846 u44 44),(R u84 Z184 84)⟩,⟨(R u22 Z1086 22),(R Z4894 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2240,Z5829,Z2240,Z2240⟩,⟨Z3100,(R Z6916 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u104 Z397 104),(R Z4162 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1401,Z5048,Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z7066,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z600,(R Z4526 u106 106),Z600,Z600⟩,⟨Z1771,(R Z5450 u112 112),Z1771,Z1771⟩,⟨(R Z2672 u20 20),(R (R Z6476 u44 44) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,(R Z7279 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7676 u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4757,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2013 104),Z5726,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),(R Z6788 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),Z4919,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2312,(R Z5852 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3137 63),Z6943,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),Z5101,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R Z6174 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7143,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4574 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,(R Z5484 u112 112),Z1828,Z1828⟩,⟨(R u49 Z2713 49),(R Z6564 u34 34),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3527,(R Z7297 u34 34),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R (R Z7754 u34 34) u44 44),Z88⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4831 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2107,Z5745,Z2107,Z2107⟩,⟨Z2992,(R Z6847 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z4988,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z5968,Z2349,Z2349⟩,⟨(R Z3200 u30 30),(R Z6997 u34 34),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u90 Z488 90),Z4426,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5146,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R (R Z7192 u34 34) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z695 u30 30),Z4644,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1859,(R Z5601 u106 106),Z1859,Z1859⟩,⟨(R u102 Z2793 102),Z6667,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3579,Z7397,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7786,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4861 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2210 u44 44),(R Z5779 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3056 127),Z6897,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z364,Z4104,Z364,Z364⟩,⟨Z1349,(R Z5017 u112 112),Z1349,Z1349⟩,⟨Z2384,(R Z6063 u34 34),Z2384,Z2384⟩,⟨Z3224,Z7031,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z545 79),(R Z4488 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5176 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R (R Z7235 u82 82) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),Z5640,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6711,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R Z7474 u44 44),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R (R Z7646 u34 34) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4733,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1968 102),(R Z5703 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6756 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,Z7852,(R u1 Z199 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4899 u112 112),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2278,Z5835,Z2278,Z2278⟩,⟨Z3111,Z6926,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z408 1),Z4172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5053 u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),(R Z6132 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z7079,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z609,Z4534,Z609,Z609⟩,⟨Z1788,Z5456,Z1788,Z1788⟩,⟨(R u84 Z2683 84),(R Z6540 u34 34),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3491,(R (R Z7283 u44 44) u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R (R Z7681 u44 44) u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4765,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5730,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2965,Z6792,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z261 22),Z3992,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4955,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2319,(R Z5863 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z6966 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4344 u106 106),Z459,Z459⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z7163 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4581,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1847,(R Z5492 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2732 113),(R Z6584 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R (R Z7338 u44 44) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7758 u34 34),(R u1 Z101 1)⟩,⟨(R Z939 u20 20),Z4837,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2122,(R Z5749 u112 112),Z2122,Z2122⟩,⟨(R u90 Z3004 90),Z6873,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R Z4998 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,Z5996,Z2355,Z2355⟩,⟨Z3208,(R Z7004 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u90 Z499 90),(R Z4444 u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5152,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6226 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R Z7198 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z703 94),(R Z4656 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1864,(R Z5610 u106 106),Z1864,Z1864⟩,⟨(R u63 Z2808 63),(R Z6680 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3586,(R (R Z7424 u34 34) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z7807,Z159⟩,⟨Z1038,Z4866,Z1038,Z1038⟩,⟨Z2217,(R Z5784 u112 112),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R Z6901 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4120,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,(R Z5029 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7035,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4500 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6330 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R (R Z7249 u34 34) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),Z4700,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z5649 u112 112),Z1923,Z1923⟩,⟨Z2870,Z6716,Z2870,Z2870⟩,⟨Z3644,(R Z7480 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R (R Z7650 u34 34) u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4740,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,(R Z5710 u106 106),Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6762 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3879,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),Z4903,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5844 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3121 u92 92),Z6931,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z424 1),Z4180,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1465,Z5090,Z1465,Z1465⟩,⟨(R u49 Z2522 49),(R Z6152 u44 44),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),(R Z7116 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4542,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨Z2690,(R (R Z6552 u34 34) u44 44),Z2690,Z2690⟩,⟨Z3498,(R Z7287 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7735 u34 34),(R u1 Z43 1)⟩,⟨(R u79 Z790 79),Z4802,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5735 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2977,(R Z6825 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u102 Z282 102),Z4006,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1218 88),(R Z4962 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2338,(R Z5869 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z477,(R Z4356 u112 112),Z477,Z477⟩,⟨(R u94 Z1529 94),(R Z5134 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,(R Z6199 u82 82),Z2541,Z2541⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4622 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1851 104),(R Z5504 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),Z6600,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R Z7360 u34 34),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R (R Z7762 u34 34) u44 44),(R u65 Z117 65)⟩,⟨(R u84 Z949 84),Z4849,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2134 u106 106),(R Z5764 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5004,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R u94 Z3213 94),Z7023,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4460,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5156,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6248 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R (R Z7222 u44 44) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z709 94),(R Z4664 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1892 u38 38),Z5626,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6688 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R Z7444 u34 34),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3848,(R Z7836 u44 44),(R Z166 u20 20)⟩,⟨Z1065,Z4882,Z1065,Z1065⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨Z3084,(R (R Z6907 u34 34) u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u88 Z382 88),Z4140,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,(R Z5037 u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7043 u34 34) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z568,Z4508,Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5189 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z6411 u34 34),Z2652,Z2652⟩,⟨Z3451,(R (R Z7254 u34 34) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z738 15),(R Z4709 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5655,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6726 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3651,Z7486,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7595 u34 34),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4718 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5665 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6731 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u84 Z177 84),Z3861,(R Z7843 u44 44),(R u84 Z177 84)⟩,⟨Z1075,(R Z4888 u106 106),Z1075,Z1075⟩,⟨Z2236,(R Z5822 u106 106),Z2236,Z2236⟩,⟨(R Z3095 u44 44),(R Z6913 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4152,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1392 u92 92),(R Z5043 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2477 u44 44),Z6092,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7051 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4516,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1762 u106 106),Z5441,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2669 u20 20),(R (R Z6456 u34 34) u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z7263 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7664 u92 92),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4750,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z5715,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6780,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z4916,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,(R (R Z5849 u106 106) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6940,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),(R Z5098 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2528 113),(R Z6170 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z7133 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4552,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1815,(R Z5469 u112 112),Z1815,Z1815⟩,⟨Z2700,(R Z6561 u34 34),Z2700,Z2700⟩,⟨Z3519,(R Z7292 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7743 u34 34) u44 44),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4812,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2086,Z5742,Z2086,Z2086⟩,⟨(R Z2989 u26 26),(R (R Z6843 u34 34) u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4022 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z4983,Z1235,Z1235⟩,⟨Z2345,Z5955,Z2345,Z2345⟩,⟨Z3194,(R Z6992 u34 34),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u26 26),Z4368,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5143,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z7186 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),(R Z4636 u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z1856 104),(R Z5594 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u22 Z2768 22),(R Z6656 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3561,(R Z7389 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7767 u34 34),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4856,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2155,(R Z5772 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z6891 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4078,Z349,Z349⟩,⟨Z1341,Z5011,Z1341,Z1341⟩,⟨(R Z2373 u38 38),Z6040,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3219 94),(R Z7028 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4472,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1629 u30 30),(R Z5173 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z6272,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R Z7232 u82 82) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z716 94),(R Z4678 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1899 102),(R Z5636 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z6703,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R Z7452 u34 34),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7630,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4728,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5689 u106 106) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6749 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3868,(R Z7848 u44 44),(R u84 Z186 84)⟩,⟨(R u22 Z1095 22),Z4895,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2241,(R Z5832 u112 112),Z2241,Z2241⟩,⟨Z3105,Z6917,Z3105,Z3105⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4164 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1404,Z5050,Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R Z6103 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z7070 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,(R Z4528 u106 106),Z602,Z602⟩,⟨Z1782,Z5451,Z1782,Z1782⟩,⟨(R Z2673 u20 20),(R Z6535 u34 34),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z7280 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7678 u44 44) u92 92),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4758,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,Z5727,Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6789,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3978,Z244,Z244⟩,⟨Z1167,Z4920,Z1167,Z1167⟩,⟨Z2313,(R Z5857 u112 112),Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z6945,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4332,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),Z5116,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),(R Z6175 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z7149,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4576 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5487,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),(R Z6567 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7305,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R Z7755 u34 34),(R u1 Z91 1)⟩,⟨Z917,(R Z4834 u112 112),Z917,Z917⟩,⟨Z2108,Z5746,Z2108,Z2108⟩,⟨(R u90 Z2995 90),Z6862,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4032,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),Z4990,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,(R Z5991 u34 34),Z2351,Z2351⟩,⟨(R Z3201 u30 30),(R Z6998 u34 34),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u90 Z491 90),Z4428,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5147,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2570 113),(R Z6220 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3331,(R Z7193 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z696 u30 30),Z4648,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1860,(R Z5604 u112 112),Z1860,Z1860⟩,⟨(R u102 Z2796 102),Z6669,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3581,(R Z7411 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R Z7788 u44 44),Z146⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4863,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2211 u44 44),Z5781,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3057 127),Z6898,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4106 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1350,Z5018,Z1350,Z1350⟩,⟨(R u102 Z2394 102),(R Z6064 u34 34),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z7032,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1648 94),(R Z5177 u106 106),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2632 113),(R Z6310 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R (R Z7236 u82 82) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1906 102),(R Z5643 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,Z6713,Z2855,Z2855⟩,⟨Z3619,Z7475,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R (R (R Z7647 u34 34) u44 44) u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4736,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1969 102),(R Z5704 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6759 u44 44) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z4900 u112 112),Z1129,Z1129⟩,⟨Z2288,Z5836,Z2288,Z2288⟩,⟨Z3114,(R Z6927 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z414 1),(R Z4174 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5054,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4536,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1789,(R Z5457 u106 106),Z1789,Z1789⟩,⟨Z2687,(R Z6547 u34 34),Z2687,Z2687⟩,⟨Z3493,(R (R Z7284 u44 44) u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R Z7683 u92 92),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5731,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2968,(R Z6808 u34 34),Z2968,Z2968⟩⟩,⟨⟨(R u22 Z264 22),Z4000,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4956,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2321,(R Z5864 u112 112),Z2321,Z2321⟩,⟨(R u127 Z3154 127),Z6968,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,Z4348,Z463,Z463⟩,⟨Z1493,Z5125,Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R (R Z6194 u34 34) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z7165 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4583,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,(R Z5493 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2733 113),Z6588,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R Z7341 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7759 u34 34) u44 44),(R u1 Z104 1)⟩,⟨(R Z940 u20 20),(R Z4845 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),Z5750,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3006 90),(R Z6876 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4040,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),Z4999,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z6012 u44 44),Z2358,Z2358⟩,⟨Z3209,Z7006,Z3209,Z3209⟩⟩,⟨⟨(R u90 Z502 90),Z4452,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5153 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6228 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3352,(R Z7199 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4658 u106 106) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1868,(R Z5613 u112 112),Z1868,Z1868⟩,⟨(R u63 Z2811 63),(R Z6682 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3587,(R (R Z7429 u44 44) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,Z7815,(R Z162 u20 20)⟩,⟨Z1049,Z4867,Z1049,Z1049⟩,⟨Z2218,(R Z5785 u112 112),Z2218,Z2218⟩,⟨Z3068,(R Z6902 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4130,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R Z5032 u112 112),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6332 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R (R Z7251 u34 34) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),Z4704,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5650,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2880 u40 40),Z6718,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3645,(R Z7481 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R (R Z7651 u34 34) u92 92),(R u65 Z24 65)⟩,⟨Z758,(R Z4744 u106 106),Z758,Z758⟩,⟨Z1990,Z5711,Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R Z6763 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4906,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2292 u106 106),(R Z5845 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3122 u92 92),Z6933,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z5091,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z7128 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4544,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1809,Z5462,Z1809,Z1809⟩,⟨(R u84 Z2691 84),(R Z6555 u34 34),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3500,(R Z7288 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7736 u34 34) u44 44),(R u65 Z62 65)⟩,⟨(R Z810 u112 112),Z4803,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5736 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2979,(R Z6827 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u102 Z288 102),Z4008,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4963,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2340,(R Z5870 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3165 127),(R Z6978 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4358,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1530 94),Z5135,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2542 49),(R Z6200 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7173 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4624 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1852,(R Z5505 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2744 113),(R Z6611 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z7365 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R Z7763 u34 34),(R u65 Z118 65)⟩,⟨(R u84 Z950 84),Z4851,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2135,Z5766,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6883,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4047,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5005 u106 106),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨Z3214,Z7024,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6254 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7224 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z711 94),(R Z4668 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1893 u38 38),Z5630,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z6692,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,(R (R Z7448 u34 34) u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3849,Z7838,(R Z167 u20 20)⟩,⟨(R Z1070 u86 86),(R Z4884 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2225,(R Z5818 u106 106),Z2225,Z2225⟩,⟨Z3086,(R Z6908 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u104 Z386 104),Z4142,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1387,(R (R Z5038 u106 106) u112 112),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6087,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7047 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,Z4510,Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2655,(R Z6412 u34 34),Z2655,Z2655⟩,⟨Z3452,(R (R Z7255 u34 34) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R Z4710 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1955 102),(R Z5659 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6727,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3654,Z7488,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
