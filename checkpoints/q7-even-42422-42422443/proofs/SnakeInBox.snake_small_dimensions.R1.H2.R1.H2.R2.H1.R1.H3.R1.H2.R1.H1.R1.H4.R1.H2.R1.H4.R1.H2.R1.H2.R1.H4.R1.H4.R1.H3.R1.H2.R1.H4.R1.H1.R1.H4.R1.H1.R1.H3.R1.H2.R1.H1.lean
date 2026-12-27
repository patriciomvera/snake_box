import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s31995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1062942977796014122) (lf 57349)) (node (lf 1466531) (lf 8043483061248158040088) (lf 1466531) (lf 1466531)) (node (lf 7584096335) (lf 127558314950719) (lf 7584096335) (lf 7584096335)) (node (lf 16980582645) (lf 97860293378056) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624270987) (lf 136350381572112) (lf 1098999263142838328) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 85769423536156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029675210) (lf 990873288056496148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 801717703244398604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6641530511650192507012) (lf 102265521045562) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136281) (lf 123152819290156) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 1004406082942500914) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 81369766494228) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 136347495268368) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1098989367538212938) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 1062939679261130788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3342701) (lf 8707908131370195288106) (lf 1335443)) (node (lf 12282290311) (lf 1008889885857529880) (lf 12282290311) (lf 12282290311)) (node (lf 14430134419) (lf 115455096930312) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 1062952873400696840) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 819744752848519196) (lf 9003002003250161090620) (lf 5301739535)) (node (lf 64325524332597) (lf 927827292662120476) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810651) (lf 90166329376804) (lf 1810651) (lf 1810651)) (node (lf 139104664527037) (lf 8707709956493916209164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159239) (lf 1008926174237950042) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 13422690350) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443613413) (lf 6376063032) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 8707754996888236507156) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730829) (lf 927840484519739408) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466154191170060422) (lf 9150593969139103825978) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371817700) (lf 1062972122370768988) (lf 138554371817700) (lf 138554371817700)) (node (lf 3547567) (lf 1044925280483475492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1062947375842623538) (lf 1105927)) (node (lf 128655344099490) (lf 963880281621315608) (lf 128655344099490) (lf 128655344099490)) (node (lf 16376365204) (lf 765688908842614796) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445950943288) (lf 6936642381429482881036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 7516553251) (lf 1062970465587003480) (lf 5570453523)) (node (lf 134702322573461) (lf 963869282075574316) (lf 134702322573461) (lf 134702322573461)) (node (lf 778327) (lf 1099000915631702052) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 6567779561946705330196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 819738698689216528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661785629) (lf 8264961099116549947444) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 1099000917242314812) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 747687704002871332) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 963872580610506768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 123158725001312) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 1062926485121237000) (lf 7852679251) (lf 7852679251)) (node (lf 3178833) (lf 7453286337776762372134) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 111055641018424) (lf 9739988966106397196292)) (node (lf 11068532865973856010252) (lf 981868289167409176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1108007568553853078) (lf 1099000914021089292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 6272640659568023879692) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931263069331474) (lf 7516741678) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 30239992635415) (lf 13422690348) (lf 30239992635415) (lf 30239992635415)) (node (lf 827427) (lf 122606955462698) (lf 827427) (lf 827427)) (node (lf 8658034785) (lf 765693305077186580) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 927827290380009488) (lf 6107389979) (lf 6107389979)) (node (lf 1548449) (lf 9150593965840568942644) (lf 1548449) (lf 1548449)) (node (lf 16712016103) (lf 134155384815684) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 801730898189238308) (lf 3391789) (lf 3391789))) (node (node (lf 6509830169) (lf 1135020364117164048) (lf 6509830169) (lf 6509830169)) (node (lf 15839494284) (lf 9298167937122211463254) (lf 15839494284) (lf 15839494284)) (node (lf 68727597867123) (lf 891802890870751240) (lf 68727597867123) (lf 68727597867123)) (node (lf 3227993) (lf 909818390100131878) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 8117414162626811232298) (lf 155655)) (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 184725470445646) (lf 122605478772744) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712114357) (lf 1062947375842476040) (lf 16712114357) (lf 16712114357))) (node (node (lf 7453250302387237781643) (lf 734172511369134104) (lf 990895278289092668) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 819740901605031964) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 1044957719029415956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 9002812825677532119052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 123158725419104) (lf 5838675991) (lf 5838675991)) (node (lf 11511308765289750364184) (lf 138546787516460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852597349) (lf 1004413779524010034) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 846758098370002964) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 102258474074128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 981894682412531770) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 1044957723190165586) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 846766895805202468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 97862440910898) (lf 2483101701)) (node (lf 15637733541) (lf 7896017195049270280216) (lf 15637733541) (lf 15637733541)) (node (lf 133605361377491) (lf 122610311200776) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 127550328700936) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 89620667564060) (lf 1062958370958917700) (lf 5301985295)) (node (lf 33538661720085) (lf 9150566931048665137180) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853149) (lf 1004413778584485924) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 1044912086343778316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 1135026963804553306) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 117655261069358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892455) (lf 129757338239032) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 1098959680724205588) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 98963563118608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15570903238) (lf 963883583377424462) (lf 15570903238) (lf 15570903238)) (node (lf 7584210991) (lf 1062977070374420584) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 9003001990056021557284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1044932977064869938) (lf 4764803079)) (node (lf 33538124898341) (lf 1117002668952191000) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106488855) (lf 122604942295052) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 9002677717688710758412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 136352529055788) (lf 1099008059235991640) (lf 14161191059)) (node (lf 134702322458773) (lf 109963377033260) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827031) (lf 1004406082137194534) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 738671708655091732) (lf 2105567) (lf 2105567))) (node (node (lf 10268885140) (lf 963853888912556048) (lf 10268885140) (lf 10268885140)) (node (lf 12685107381) (lf 981894682009878580) (lf 12685107381) (lf 12685107381)) (node (lf 16577781927) (lf 122609103093828) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 6567806592340562624548) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 1116994970222805008) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 138551887888496) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 81367618715656) (lf 7718199347) (lf 7718199347)) (node (lf 3342673) (lf 846767993437749286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496839159814) (lf 10939105296) (lf 129749620391992) (lf 1188963496839159814)) (node (lf 11142328850567594819598) (lf 9150593950447406153752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882073) (lf 1004396185324437524) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 747674509863337996) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 837768497676632116) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 113257214492716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942147) (lf 1004411579963850794) (lf 942147) (lf 942147)) (node (lf 2105597) (lf 9002776801278559600660) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 1116978477548142608) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 8264979114614571089974) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1004423676470984774) (lf 15638241481) (lf 15638241481)) (node (lf 3408175) (lf 801730899531415588) (lf 3408175) (lf 3408175))) (node (node (lf 15100813469) (lf 1135024762163740688) (lf 15100813469) (lf 15100813469)) (node (lf 7449731143) (lf 1008926170815397978) (lf 7449731143) (lf 7449731143)) (node (lf 66528306044981) (lf 1062939679260966920) (lf 66528306044981) (lf 66528306044981)) (node (lf 3391835) (lf 9003001991155533185062) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 93464394498090) (lf 1138821)) (node (lf 15369412773) (lf 109961363685400) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 122606955347976) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 5906038792) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887652990688889487364) (lf 837759151089598488) (lf 891816086218522684) (lf 9887652990688889487364)) (node (lf 33538661834789) (lf 9150422815860589019164) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 1004393987374891044) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 990868890009927692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 13422690371) (lf 5838921751) (lf 5838921751)) (node (lf 67623924883483) (lf 1008906378532012078) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 1044957721042681906) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 8560136008302017871892) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 119852807602192) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986823) (lf 1135017069743407162) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722662957) (lf 127558314950744) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326265) (lf 9002857874867945439268) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 1098976173398360114) (lf 4630618117)) (node (lf 1400875) (lf 9150395792063801491480) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 129757338238984) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 127550328864776) (lf 2039929) (lf 2039929))) (node (node (lf 1140973577) (lf 98966985670700) (lf 134148203937860) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 1116978477548830748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101304989) (lf 990882084351082532) (lf 15101304989) (lf 15101304989)) (node (lf 9445872510601273245884) (lf 909804096448970764) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 48929945346057) (lf 136350381572208) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 119854284357678) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274535) (lf 122608163520572) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 6272640672762163413028) (lf 3375389) (lf 3375389))) (node (node (lf 516129) (lf 927841584031383568) (lf 516129) (lf 516129)) (node (lf 1663051) (lf 1117005970708299854) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 666609712007053320) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 6567806593440074252326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 9003074055346641010738) (lf 11208351879)) (node (lf 59927477723179) (lf 927825093638864920) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038939215151126) (lf 990868890009985036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437736) (lf 738667308461096972) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161240211) (lf 102265520603182) (lf 9003074085033454960744) (lf 14161240211)) (node (lf 1098977826827436180) (lf 109963645501484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 106390194929471084095537184) (lf 1004418176765280294) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 1116976278524854288) (lf 1946378259) (lf 1946378259)) (node (lf 12685058205) (lf 8265069185507607035956) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642343) (lf 14965997636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 7305676355290286866468) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 119860189937680) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 9150593980134220103758) (lf 14832722061) (lf 14832722061)) (node (lf 16443662515) (lf 1062930883167813640) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 1098969576328593446) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033271307) (lf 102265520603152) (lf 111056580591672) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 9298275989428408090648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510616) (lf 1004406080929234964) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250171) (lf 765688906225369100) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339658901) (lf 1135006073083625524) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 1008923970718318636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 990885382885965866) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 801722103438393364) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 100059182366736) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 109963377508406) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1098987168514957382) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 9002812838871671652388) (lf 3522863) (lf 3522863))) (node (node (lf 1335331) (lf 123152819290128) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 9298276025712291807322) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 91265370996744) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3244381) (lf 8707664936990316838954) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8707755008982864412714) (lf 1204359)) (node (lf 56628540203047) (lf 83570400264216) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 6375899144) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798647) (lf 103358656905224) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771370446980) (lf 1134996726496591896) (lf 1062952873400926268) (lf 85771370446980)) (node (lf 64324987412517) (lf 109961632677916) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441861148) (lf 90164181794852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 846753700323491852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282175639) (lf 1008919579315667022) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 102262098051118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 14965833784) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 990873288056537108) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638229) (lf 138546786975760) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 8265123232001670463546) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429734148749317144620) (lf 134155384815704) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473723) (lf 1044925280483311652) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 8560136024794692288562) (lf 10000375941)) (node (lf 58827831894059) (lf 8264979098121896673304) (lf 58827831894059) (lf 58827831894059)) (node (lf 14765670548) (lf 1004384090159480844) (lf 14765670548) (lf 14765670548)) (node (lf 66528305946681) (lf 1098999263142838280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 13423370284) (lf 1099005860212703300) (lf 1204243)) (node (lf 103915996995733) (lf 123151745138732) (lf 103915996995733) (lf 103915996995733)) (node (lf 16980353181) (lf 1062939679261188132) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 8707908114877520871436) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846101) (lf 702645106632753168) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860085) (lf 136347495825454) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118569510) (lf 990895278490615868) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490077) (lf 747687702660694052) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 1116992771199516688) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 1008926176720978010) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 846753699786227720) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 765703202024013862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 1044938474622779448) (lf 13356032135)) (node (lf 59926403915789) (lf 963853890657894424) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 1044957718492545036) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 738667310608580620) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 119857706909742) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772796967) (lf 1135009369000722476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 1062972118746890278) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 9002758786880050085908) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 810733698323546128) (lf 3959644179) (lf 3959644179)) (node (lf 1135011022429913244) (lf 963869283820683316) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621361843598311524) (lf 127558314950724) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309863) (lf 8707628904894762926116) (lf 3309863) (lf 3309863))) (node (node (lf 2214830105) (lf 138551887888400) (lf 2214830105) (lf 2214830105)) (node (lf 14765605004) (lf 9298276019115222040654) (lf 14765605004) (lf 14765605004)) (node (lf 16846315699) (lf 801730896981164040) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 9002857875967457067046) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403029131) (lf 117658683621392) (lf 129749620555832) (lf 10403029131)) (node (lf 133603213615283) (lf 1008892084880769052) (lf 133603213615283) (lf 133603213615283)) (node (lf 104575551798932480008470554) (lf 909808494965243924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 765688908372852748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 99516339626117) (lf 99516339626117)) (node (lf 135252212498582) (lf 1008926169741606956) (lf 135252212498582) (lf 135252212498582)) (node (lf 1990887) (lf 1062972119015325738) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 846758097833099284) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 117653515894800) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 8265123229802647207990) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846266603) (lf 1004423676739420234) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 909817289648832548) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 138546787516432) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 1135043453861691504) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 93463052107784) (lf 16980549875) (lf 16980549875)) (node (lf 3375457) (lf 891806189405798442) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 1098971775351849002) (lf 90117)) (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 6510206993) (lf 76972189384712) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028021) (lf 846774590507466760) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476885643) (lf 138546786885648) (lf 1062977062656868408) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 8264952078723155656732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191345281055680184474) (lf 990873288258060308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 6936777489418304241676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1117015860944044076) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 97862910771250) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 1044916484390191124) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 138546786959376) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 1116992771199991862) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 122609640079442) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 1098968476816965668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9003074050948594499626) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 83570400280600) (lf 15503646887) (lf 15503646887)) (node (lf 16309248211) (lf 122609640030216) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 1098981670956531720) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 8707908141265799938108) (lf 3154239499)) (node (lf 31339638464533) (lf 8265105201110486532124) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 122606552907812) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 9002857861673805905932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429642887) (lf 1008926176385433690) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 1008919572671741998) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676901) (lf 14965997624) (lf 15906676901) (lf 15906676901)) (node (lf 3326229) (lf 990873288056700948) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 963869282075574288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 1098999263142862940) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1062939679261392932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1098976173398458418) (lf 1006706695)) (node (lf 128654337392778) (lf 981894680130830360) (lf 128654337392778) (lf 128654337392778)) (node (lf 48934106587207) (lf 1004400582834143244) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 666609715228344332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 10939662380) (lf 1098999263142838360) (lf 10134659219)) (node (lf 103915996881045) (lf 1008905279020367916) (lf 103915996881045) (lf 103915996881045)) (node (lf 778319) (lf 1004396186532397094) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 738671706507608084) (lf 2105595) (lf 2105595))) (node (node (lf 87971199107220) (lf 837753097467133968) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570810925) (lf 819754095744565300) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 108858027065412) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 8117315080136474017828) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 981886979388424208) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 1117015866312949856) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 738671705165299720) (lf 7852679219) (lf 7852679219)) (node (lf 3211601) (lf 7748434242956652068902) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 10939293740) (lf 5906137144) (lf 9739988966106397196292)) (node (lf 61026049810447) (lf 9150566928849641881624) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 747674507715854348) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836929063844724740) (lf 136350381572142) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 136352864600108) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 1004406082405629994) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 765693306419363860) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 981870486713761808) (lf 10537361555) (lf 10537361555)) (node (lf 2105533) (lf 9298167918430513791028) (lf 2105533) (lf 2105533)) (node (lf 15638257865) (lf 1004413780866187334) (lf 15638257865) (lf 15638257865)) (node (lf 3457325) (lf 7305712384087305895972) (lf 3457325) (lf 3457325))) (node (node (lf 6509830161) (lf 1008923970718318608) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1117010363386036310) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 945846087204503560) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277145) (lf 1044926379995103270) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 8560136020396645777450) (lf 155659)) (node (lf 10773348927598900822020) (lf 83565971079192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 184724396556304) (lf 90166329114632) (lf 184724396556304) (lf 184724396556304)) (node (lf 16980549861) (lf 1098976173398310920) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 89620398571544) (lf 1044938474622844988) (lf 1155085)) (node (lf 31339638579237) (lf 900822190524940316) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 1062972117538930708) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 846753699786588172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 123158725681248) (lf 3691175955) (lf 3691175955)) (node (lf 1405189058262892568) (lf 1135043453861691436) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 7047258181) (lf 1004418177570586674) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 7305757411287486660628) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 13422149648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 1008916280176803898) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1098993765584724050) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 8117414159328276348964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 990889780730855474) (lf 4630585349)) (node (lf 1908903) (lf 8043591147639215128600) (lf 1908903) (lf 1908903)) (node (lf 133605361344659) (lf 127550328922120) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 129749620391944) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1116982328255512604) (lf 1062964968028782660) (lf 13892706443)) (node (lf 64325524299813) (lf 1008892085954936860) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766813) (lf 1004418176631062564) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 1062926485121695756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 123156241973344) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450858) (lf 1117010363385823278) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7449944167) (lf 134148203995192) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537))) (node (node (lf 8117414155484147122316) (lf 1116991671687872528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15570903238) (lf 981897981886939214) (lf 15570903238) (lf 15570903238)) (node (lf 7449927727) (lf 1099005860212703327) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 8707908128071660404772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 1098976173398622258) (lf 2617368583)) (node (lf 24741897609229) (lf 1135017067461705752) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 1004411577950584844) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 6125057699778824273932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013723795) (lf 138549404860460) (lf 8707908158857985982556) (lf 12013723795)) (node (lf 846776247694688404) (lf 1008906378532012076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827023) (lf 122606687125542) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8117306064141126238228) (lf 2056439) (lf 2056439))) (node (node (lf 10738671766) (lf 981868287690473488) (lf 10738671766) (lf 10738671766)) (node (lf 12685107357) (lf 1008916279774150708) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 115455096930372) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 765702100364902436) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 1135009369000722448) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 1135043458961997944) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 846758097832804360) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 91264028966950) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188963496839159812) (lf 10939121680) (lf 134148203774008) (lf 1188963496839159812)) (node (lf 1466419) (lf 9298167903037351002136) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1004400583371014164) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 8707610877302113878028) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 981883685752750132) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 1117005965339246636) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 909820589593149482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 801722101290909716) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 1134992876326060048) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 837769593765707830) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 1044957722384859206) (lf 16712016073) (lf 16712016073)) (node (lf 3440943) (lf 8117369123332002562084) (lf 3440943) (lf 3440943))) (node (node (lf 1319065) (lf 1008926169741606928) (lf 1319065) (lf 1319065)) (node (lf 61028197556295) (lf 9150593986731289870426) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329300533) (lf 1098968476816801800) (lf 68727329300533) (lf 68727329300533)) (node (lf 3440987) (lf 801734195918815274) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1044928579018194986) (lf 1204357)) (node (lf 1026919682161262724) (lf 963853888912719896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 63228026216531) (lf 122607492284424) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 127550328602632) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 109961363611672) (lf 8560199080687033729084) (lf 9887652997285959254020)) (node (lf 33538661834773) (lf 9297996768450533867548) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 765702102982148132) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 1044912086343680012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84023517546404981246148614) (lf 13423370352) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94902964506261946789871642) (lf 100063074762798) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 1099000916571226162) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 8707709960891962720276) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 123151745138704) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023060679) (lf 8265069188806141919290) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 129749620613208) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 891802890871013412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 846774591044419634) (lf 2483200005)) (node (lf 32438747504683) (lf 9297969744653746339864) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443400341) (lf 134148203995144) (lf 16443400341) (lf 16443400341)) (node (lf 70926621122617) (lf 129749620555784) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1140957193) (lf 100066497314860) (lf 1062970465587003460) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 1134992876326748188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980386013) (lf 1004423674189283364) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 1044912086343942156) (lf 1056891) (lf 1056891))) (node (node (lf 48930482233365) (lf 138549404860528) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548349) (lf 123152819290158) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 1004411581171810364) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 6567788577942053109796) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 963870381587218448) (lf 778273) (lf 778273)) (node (lf 50033081278475) (lf 1008923977697722454) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877774) (lf 738667307118723080) (lf 131407344877774) (lf 131407344877774)) (node (lf 3227975) (lf 765703199876530214) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 103358656905272) (lf 13355835527)) (node (lf 59926403964941) (lf 9150512885654113337368) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215052822) (lf 990868890211549196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200477928) (lf 6936714439023520940044) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161436819) (lf 13423108142) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 981886979388424236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589668572) (lf 122606687289382) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 747678905762365460) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 1134990677302771728) (lf 1946378251) (lf 1946378251)) (node (lf 16980091061) (lf 927840486801653812) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642341) (lf 120952655151172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 765702102512386084) (lf 3326245) (lf 3326245))) (node (node (lf 1826967) (lf 123158724870160) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 9298167932724164952142) (lf 15906463885) (lf 15906463885)) (node (lf 16577880275) (lf 1098959680723648520) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 846767995316830246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885804043) (lf 13423108112) (lf 115454627168312) (lf 2885804043)) (node (lf 102816619602099) (lf 810733698323677212) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248956297240) (lf 81370236354580) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846119099) (lf 6936741460621285212172) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 837769597188259894) (lf 10537345173) (lf 10537345173)) (node (lf 100617260679318) (lf 117655261069356) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876163) (lf 1004423674591936554) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 102258474057744) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 8265069186607118663734) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1099000917913403462) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 846766893926121508) (lf 3162419) (lf 3162419))) (node (node (lf 303139) (lf 1117015860944044048) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 1117015860944175200) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 801734195516096520) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277149) (lf 9002812842170206535722) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1044928579018358826) (lf 1335431)) (node (lf 10847144912193109418018) (lf 1116976278525018136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12470512453668770955282) (lf 14965833736) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 103359999082504) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 89620667007004) (lf 1098981670956761148) (lf 1171471)) (node (lf 64324987412501) (lf 1117002669220626460) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846287716380) (lf 122606552809508) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719037) (lf 846753701665669132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429659287) (lf 113260637323342) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648939) (lf 1116994970222805038) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906709733) (lf 122608834625592) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 1044916484390289428) (lf 3178773) (lf 3178773))) (node (node (lf 103914386137229) (lf 819754091852234768) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489772093634) (lf 9150566947541339553850) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 1044956066809110620) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 1062939679261229092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8707709977384637136946) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 837753101091291160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134155184259220) (lf 738667311078342668) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926621024345) (lf 6051198665889813790732) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3422724115) (lf 117658683621420) (lf 1099008059235991620) (lf 3422724115)) (node (lf 134702859460787) (lf 7516569644) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826911) (lf 1062939679261450276) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 9003056020057410568204) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846089) (lf 83565836697616) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064438813) (lf 138546787516462) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 1004423675799896124) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 1135007169977434128) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 119860190117978) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 76970377445384) (lf 7584194665) (lf 7584194665)) (node (lf 3162443) (lf 8707628905994274553894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 891803995751956615) (lf 3408255) (lf 1062952873400696888) (lf 891803995751956615)) (node (lf 59927477723149) (lf 9150548914451132366872) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951430) (lf 1062926485121916940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 8560027917512914272268) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 123156241842222) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796951) (lf 117661166649388) (lf 31339772796951) (lf 31339772796951)) (node (lf 140752589668512) (lf 1098969576328912934) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067569) (lf 6567806583544469602324) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127827) (lf 819740897712504848) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 8265123228703135580212) (lf 516155) (lf 516155)) (node (lf 1621361844068098150) (lf 129749620613188) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162411) (lf 9002776810074652622884) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 1008919572671741968) (lf 2214830097) (lf 2214830097)) (node (lf 15839346828) (lf 8265123247394833252438) (lf 15839346828) (lf 15839346828)) (node (lf 16309182643) (lf 90163711868936) (lf 16309182643) (lf 16309182643)) (node (lf 3539287) (lf 91265371242534) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11476770955) (lf 119857706909712) (lf 134148203937848) (lf 11476770955)) (node (lf 102816619585683) (lf 85769423519772) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 8560054939110678544396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537312389) (lf 109963646361658) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 119854284357676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 1098971775352168490) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 81368424316948) (lf 3260675) (lf 3260675))) (node (node (lf 51129237069845) (lf 119852807585808) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 981884781841825846) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1044946171204460618) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 90165859516452) (lf 3326259) (lf 3326259))) (node (node (lf 1351843) (lf 1135043453861691408) (lf 1351843) (lf 1351843)) (node (lf 1071978770998050958) (lf 14965792776) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 891806189405683720) (lf 139104664576181) (lf 139104664576181)) (node (lf 3408225) (lf 93464394399786) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 846770192997908522) (lf 155653)) (node (lf 10773132750418740527108) (lf 702645112269930520) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7583948817) (lf 122604941836296) (lf 7583948817) (lf 7583948817)) (node (lf 16712114405) (lf 97861098684424) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624369291) (lf 138549404860432) (lf 1099008059235991608) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 810733702350274588) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 801717704049704972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910023) (lf 1135009371618508858) (lf 1677910023) (lf 1677910023)) (node (lf 1405154423445291032) (lf 1135030259721961516) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1876069) (lf 122607492431922) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1062930883168108564) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 98959536537616) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 1135007169977909302) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 1004423677276291154) (lf 16846250155) (lf 16846250155)) (node (lf 3408183) (lf 846766894463025188) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3375473) (lf 846774590507515954) (lf 872488965)) (node (lf 1035927981061849222) (lf 1116976278525034520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 14965997576) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 108856349327368) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 981874339434151964) (lf 9003056046445689634876) (lf 5301723147)) (node (lf 64325255864357) (lf 963856089681149980) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853149) (lf 1004411579561197604) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 891789696731480076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429905047) (lf 119857707090010) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 113257214492718) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 122610311200824) (lf 16443547813) (lf 16443547813)) (node (lf 3326231) (lf 1044916484390453268) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 981883680853491728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15570903238) (lf 1116994970223247418) (lf 15570903238) (lf 15570903238)) (node (lf 7584211047) (lf 1099000919389798492) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 1098968476817227812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 9002902918560800620594) (lf 1543577607)) (node (lf 1053944578863022218) (lf 1008916277895102488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426915254355) (lf 122604942196748) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 666609716570521612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 7516741676) (lf 1062977062656868440) (lf 10403094675)) (node (lf 134702859460773) (lf 98963563118636) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 6936714443421567451156) (lf 2105591) (lf 2105591))) (node (node (lf 87971199107220) (lf 109961363521552) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570810909) (lf 8264979113515059462196) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 122608834625604) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 8707610890496253411364) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 1008908577555300368) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 1135030264822464608) (lf 14698504331) (lf 14698504331)) (node (lf 7986896979) (lf 765693303332175880) (lf 7986896979) (lf 7986896979)) (node (lf 3244369) (lf 8117369124431514189862) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188959098322862084) (lf 89620398407696) (lf 120952453627960) (lf 1188959098322862084)) (node (lf 61026049777679) (lf 9298140881439586730008) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 1004392886789505044) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 6936723446222775697420) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931262867980292) (lf 138549404860462) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 138551887888428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 93464864260138) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8560054943508725055508) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1008892084880637968) (lf 10537361547) (lf 10537361547)) (node (lf 2105505) (lf 1116991671688364084) (lf 2105505) (lf 2105505)) (node (lf 136904835899593) (lf 1004418178912763974) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506477) (lf 7453286336677250744356) (lf 3506477) (lf 3506477))) (node (node (lf 10805813401) (lf 117655261069328) (lf 10805813401) (lf 10805813401)) (node (lf 5302214727) (lf 1135024762163953750) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867109) (lf 90165859352584) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342681) (lf 1062940778773020710) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 810731499300421656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 184725470298128) (lf 122606552645640) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104664461493) (lf 103358120001544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 24740957921293) (lf 89620398587928) (lf 1062952873400762428) (lf 24740957921293)) (node (lf 31339638579221) (lf 8264979100320919928860) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 1098959680724262932) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 76970377805836) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175943) (lf 13422690339) (lf 3691175943) (lf 3691175943)) (node (lf 1531963) (lf 1008905279020367918) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 122607492595762) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7453331363877431509012) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 113254932529168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 109963645943866) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722712109) (lf 122610311200856) (lf 62129722712109) (lf 62129722712109)) (node (lf 3211577) (lf 8560136017098110894116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1044932977064607794) (lf 1409392645)) (node (lf 1908901) (lf 8264952076524132401176) (lf 1908901) (lf 1908901)) (node (lf 8929206034056095482002) (lf 127558314950664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 134148203773960) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 127550328864836) (lf 13892706439)) (node (lf 64325524299797) (lf 9150593952646429409308) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843421) (lf 90166329540644) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 1098955282677530636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48929945346069) (lf 1135030262339436640) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126003273486450842) (lf 1135024762163740718) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7986815079) (lf 134155384815672) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 9003056024455457079316) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615890572) (lf 1135006070465789968) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15570903238) (lf 1008919579651211342) (lf 15570903238) (lf 15570903238)) (node (lf 7449731119) (lf 1099005867393450088) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 9003056033251550101540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 9003001997752602951730) (lf 4764917767)) (node (lf 59926403964965) (lf 8043708241229526974488) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 945832893937762316) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284712) (lf 6272631652368769122316) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 98966985670702) (lf 9003056064037875679324) (lf 14161207443)) (node (lf 1098981675319574692) (lf 100063074762796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843297) (lf 1004411579695415334) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 8560027921910960783380) (lf 2056431) (lf 2056431))) (node (node (lf 10738671764) (lf 1008889885857349648) (lf 10738671764) (lf 10738671764)) (node (lf 16980091067) (lf 109963243290676) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 122609640030276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 6936741473815424745508) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 113263120072720) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 81368424022024) (lf 16846332147) (lf 16846332147)) (node (lf 3227987) (lf 91265371144230) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1138699) (lf 98966985670672) (lf 108857557303352) (lf 1138699)) (node (lf 32439284441139) (lf 1116976278525575192) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956297302) (lf 81368088772628) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 9002758782482003574796) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 1008905283517022260) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 1135020364117164076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 1004418177033715754) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 6936777493816350752788) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 3087368208) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 963880283634581558) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 1062958370959122502) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 8560090981101837107236) (lf 3457327) (lf 3457327))) (node (node (lf 15100813465) (lf 1117012562409111568) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 1117012562409291866) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 91263223513096) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490139) (lf 6936777505910978658346) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1062942977796112426) (lf 1335429)) (node (lf 1368103) (lf 981868287690637336) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 14965735432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 129749620293640) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 89620399128600) (lf 945859281747066940) (lf 10537246859)) (node (lf 64325524299827) (lf 981894680399265820) (lf 64325524299827) (lf 64325524299827)) (node (lf 1567320846489067610) (lf 1004396186398179364) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245757) (lf 1062926485121597452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893331) (lf 138551888207996) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 1135007169977434158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564549) (lf 122608163455032) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 9002857866071852417044) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 7516569616) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497927) (lf 927843785336537146) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792429613) (lf 129757338239064) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 945846087204765732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 846774592386596914) (lf 4630683653)) (node (lf 58827026571307) (lf 8264961083723387158552) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443482261) (lf 134155384815624) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077785) (lf 134148203937800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214731785) (lf 102265520603180) (lf 1098999263142838340) (lf 2214731785)) (node (lf 93091568025198314593337364) (lf 9298275991627431346204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2072797) (lf 1044925280483532836) (lf 2072797) (lf 2072797)) (node (lf 1056863) (lf 1062926485121859596) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 1135043456478969976) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504365) (lf 1117015860944044078) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449927719) (lf 1004413780195098684) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 747687701855387684) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 1008906378532012048) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 117661166862422) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 765688905285599240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 6936741474914936373286) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 103359999082552) (lf 11208417415)) (node (lf 33538124849165) (lf 9298086838244058185752) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116164807) (lf 1004423672578670604) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200461544) (lf 738667309266403340) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 7748434236364146507923) (lf 113260637044782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 1008908577555300396) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709958095008) (lf 1004423674323501094) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 85764859985936) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 8043744285419708792884) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 122610311200836) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 8117333094534983532580) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 13422690320) (lf 1826959) (lf 1826959)) (node (lf 15906611341) (lf 1117005965339525198) (lf 15906611341) (lf 15906611341)) (node (lf 16577880243) (lf 747687700647411720) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 8560136018197622521894) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 13423370256) (lf 120952453791800) (lf 5033517067)) (node (lf 100617462112403) (lf 109961632120860) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 122605479165972) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 765688907030675468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876933) (lf 100066497790006) (lf 10268876933) (lf 10268876933)) (node (lf 135252212596902) (lf 1117010363385823276) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876131) (lf 1044957720505810986) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 8707664924895688933396) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 13422133264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 122609103208522) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 90164517339172) (lf 3195187) (lf 3195187))) (node (node (lf 319523) (lf 1135030259721961488) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 1135030259722092640) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114419) (lf 93462246801416) (lf 16712114419) (lf 16712114419)) (node (lf 3293533) (lf 846770192461004842) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1062942977796276266) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1134990677302935576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 122608834625544) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 990895278289027080) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 89620667023388) (lf 8560280145480326545468) (lf 1140973575)) (node (lf 33538930286629) (lf 1135017067730141212) (lf 33538930286629) (lf 33538930286629)) (node (lf 1567320846489067548) (lf 846766896274964516) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224653501) (lf 8117414146134136815628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159251) (lf 1008923975214694486) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 119860189937710) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 122609103093816) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 1062930883168206868) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 837768490630152208) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 9298140900131284402234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484331) (lf 1044957723861254236) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 1098968476817063972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 9002857882564526833714) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 9150422813661565763608) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16376283284) (lf 1004392886252634124) (lf 16376283284) (lf 16376283284)) (node (lf 66527500640313) (lf 6272559594774731063308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 119857706909740) (lf 1044943972181147718) (lf 5570207763)) (node (lf 99517816152213) (lf 837768490630152236) (lf 99517816152213) (lf 99517816152213)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 974943) (lf 9003074034455920082956) (lf 974943) (lf 974943))) (node (node (lf 84628054144109948558278664) (lf 83565970915344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860077) (lf 1135043453861691438) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 1044957721713770556) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 7453232293481722200100) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 109963645501456) (lf 516111) (lf 516111)) (node (lf 14698537163) (lf 1117012567778066522) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 76971719622664) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 801731996895559718) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 1098981670956531768) (lf 13745036271623)) (node (lf 11068532865973856059428) (lf 9298122867041077215256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 999917328870719638) (lf 1062972117002059788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332443) (lf 8707601870102859120652) (lf 8255332443) (lf 8255332443))) (node (node (lf 29139004497941) (lf 7516569635) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 119860189937708) (lf 31339772698647) (lf 31339772698647)) (node (lf 843877) (lf 1099000915765919782) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 765693304271880212) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 837755296490422288) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 981883682330198068) (lf 516151) (lf 516151)) (node (lf 1621361844068098148) (lf 129757338239044) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309867) (lf 801730897383931940) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 113257214492688) (lf 6509830173) (lf 6509830173)) (node (lf 129757137682572) (lf 9150566962934502342742) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 846766893925957640) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178841) (lf 1062940778772856870) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13624254603) (lf 123156241842192) (lf 1044956066809086008) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 1134992876326191132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 1004418175557320724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 8707628891700623392780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147990677) (lf 981886984287633466) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813337) (lf 1117012562409111596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 891794094777892884) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 123151745122320) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 1008906379606097974) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 1044957722653294666) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 990882084149461028) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 122606687084582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662517) (lf 93464394285064) (lf 16443662517) (lf 16443662517)) (node (lf 3440993) (lf 990885382684344362) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 846770194340085802) (lf 90119)) (node (lf 10773348927599370608674) (lf 9150287705672744402968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7584096273) (lf 81370235961352) (lf 7584096273) (lf 7584096273)) (node (lf 136905641205941) (lf 97862440861704) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 138546787147792) (lf 103359999148092) (lf 13624500363)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 1044916484390510612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 8707664920497642422284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691192343) (lf 117661166649379) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908980) (lf 136347495825452) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 1098959680723943444) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 100059182383120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 9298276005921082507318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 1044950569250971730) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 7748479277853414228004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 97861098733618) (lf 1409359877)) (node (lf 1368229) (lf 7600869289869380583448) (lf 1368229) (lf 1368229)) (node (lf 16309182611) (lf 120952655151112) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 5906137096) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 1008895937198424092) (lf 9003074060844199149628) (lf 5301723143)) (node (lf 64325255864341) (lf 981870488190664732) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 909817291058266148) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 76971720081420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026202252887867526) (lf 1117012565295038554) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 1008923970718318638) (lf 138001260109995) (lf 138001260109995)) (node (lf 1099008067021611172) (lf 127558314950712) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375385) (lf 1062930883168370708) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939732) (lf 1008905279020367888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646790) (lf 9298276008120105762874) (lf 1646790) (lf 1646790)) (node (lf 7584211023) (lf 1062977062656868447) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 8707854084876131860516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 9002920932959310135346) (lf 2617319431)) (node (lf 1053944578863022218) (lf 109961364242456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587159) (lf 76972189843468) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 8707529812508821061644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 136350381572140) (lf 1099005860212703320) (lf 12013707411)) (node (lf 134702859460757) (lf 1135006070465789996) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827035) (lf 122606687027238) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 738671707312914452) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 927825091356721168) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570745373) (lf 837768494254080052) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 111057050353732) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 9002758795676143108132) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 102262098051088) (lf 1319055) (lf 1319055)) (node (lf 15772246155) (lf 136352864600176) (lf 15772246155) (lf 15772246155)) (node (lf 8255332403) (lf 801722100888010760) (lf 8255332403) (lf 8255332403)) (node (lf 3260753) (lf 9002812839971183280166) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1188963496369373188) (lf 89620666875920) (lf 127550328700984) (lf 1188963496369373188)) (node (lf 11142328850567594852366) (lf 1008889886931681304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348761) (lf 1004393986301149204) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 747674508521160716) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331460) (lf 819754099167117364) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 1008919572671741996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 122606955561002) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 8707628896098669903892) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 85769423388688) (lf 12550643867) (lf 12550643867)) (node (lf 17181409440) (lf 1135006070466281524) (lf 17181409440) (lf 17181409440)) (node (lf 16712016101) (lf 122608834773062) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 7748434241857140441124) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 1117010363385823248) (lf 1319069) (lf 1319069)) (node (lf 7449731147) (lf 9298276023513268551766) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867061) (lf 1044925280483049480) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359067) (lf 8707854085975643488294) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 9002857878166480322602) (lf 1106053)) (node (lf 12148056197) (lf 819738698689380376) (lf 12148056197) (lf 12148056197)) (node (lf 184725470445584) (lf 122606686879752) (lf 184725470445584) (lf 184725470445584)) (node (lf 16980549813) (lf 4563861512) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887580933094851559428) (lf 819744752580083736) (lf 1098981670956597308) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 837755300114546716) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 76971719983116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838659591) (lf 13423108208) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 98963563118638) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 846758099712180244) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 117653515911184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 1117002671233892410) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792478765) (lf 127550328922200) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277113) (lf 8707709969688055742500) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 1062947375842525234) (lf 2483134469)) (node (lf 15570616484) (lf 810731503327019032) (lf 15570616484) (lf 15570616484)) (node (lf 16443482323) (lf 129749620613128) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 120952453791752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113259295359110) (lf 10939121708) (lf 129749620555844) (lf 113259295359110)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 122606553071652) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 8707754992490189996044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759301641) (lf 136347495825443) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126003273486385306) (lf 1008926169741606958) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047274567) (lf 103360468910140) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 9003074038853966594068) (lf 3522841) (lf 3522841))) (node (node (lf 270363) (lf 109963377033232) (lf 270363) (lf 270363)) (node (lf 1900745) (lf 113263120351310) (lf 1900745) (lf 1900745)) (node (lf 16040943823) (lf 1099008066416705644) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 9003074047650059616292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 9003056040948131495986) (lf 4765048839)) (node (lf 33538124898317) (lf 8265069170114444247064) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215151174) (lf 122604942458892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200477940) (lf 6567779557548658819084) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013756563) (lf 100066497314862) (lf 9003074078436385194076) (lf 12013756563)) (node (lf 1098981675319574676) (lf 1116992771199516716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321753) (lf 1004413778718703654) (lf 6510321753) (lf 6510321753)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 83570400100368) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 1135017069340753972) (lf 103916399665309) (lf 103916399665309)) (node (lf 1908841) (lf 6376063044) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 765702101170208804) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 117661166649360) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 8265123242996786741326) (lf 15906611403) (lf 15906611403)) (node (lf 16443662547) (lf 990873288056143880) (lf 16443662547) (lf 16443662547)) (node (lf 3277139) (lf 1062940778772758566) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2885787659) (lf 100066497314832) (lf 1062958370958917688) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 1134990677303492632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549291054346977304) (lf 122605479067668) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846250203) (lf 6567806579146423091212) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 98966986162228) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 981902372551442476) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925349) (lf 122606955724842) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 801722102096216084) (lf 2105569) (lf 2105569))) (node (node (lf 12550627467) (lf 98959536521232) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1008916279908368438) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1062972120894373958) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 8707664933691781955620) (lf 3506479) (lf 3506479))) (node (node (lf 1843361) (lf 1135026961187029008) (lf 1843361) (lf 1843361)) (node (lf 61028197556239) (lf 1135026961187209306) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724918087124272316468) (lf 846767993437601800) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3539291) (lf 801734196724121642) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1098971775351947306) (lf 1138823)) (node (lf 30239724199943) (lf 1008889885857513496) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078690807826) (lf 122608163454984) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 134148203675656) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 1116999920173121560) (lf 1044938474623008828) (lf 10537246853)) (node (lf 29140480991253) (lf 1008916278163537948) (lf 29140480991253) (lf 29140480991253)) (node (lf 1567305453124927516) (lf 1004400584444756004) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067180221) (lf 1098955282677432332) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893319) (lf 1008919577168183374) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 1008908577555300398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 6375899192) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 81369766592532) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 136347495284752) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 963872582355566650) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 134148203995224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 90165859614756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8117414167024857743410) (lf 4630814725)) (node (lf 58827831877675) (lf 819738702581776408) (lf 58827831877675) (lf 58827831877675)) (node (lf 16376365266) (lf 666609717040283660) (lf 16376365266) (lf 16376365266)) (node (lf 66528306077753) (lf 1062970465587003400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 13423108140) (lf 1062977062656868420) (lf 10035172900632860393480)) (node (lf 103915996995749) (lf 13422149676) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810589) (lf 1044957720103157796) (lf 1810589) (lf 1810589)) (node (lf 1007735) (lf 1098955282677694476) (lf 1007735) (lf 1007735))) (node (node (lf 48929945329673) (lf 1135043453861691459) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504349) (lf 1135030259721961518) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 1004418178241675324) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 6936723459416915230756) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 100063074762768) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 1117010368754810966) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211049) (lf 76969572139016) (lf 7584211049) (lf 7584211049)) (node (lf 3293511) (lf 765703200681836582) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 990895278289027128) (lf 13355901063)) (node (lf 59927477723173) (lf 8265105198911463276568) (lf 59927477723173) (lf 59927477723173)) (node (lf 118211661586583) (lf 1044912086343999500) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 7305649320498383061004) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 117658683621422) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 102262098051116) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 1044957720237375526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153058960071049438) (lf 747678906567671828) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6107144219) (lf 85764994203664) (lf 6107144219) (lf 6107144219)) (node (lf 139100905971869) (lf 8265105214304626065460) (lf 139100905971869) (lf 139100905971869)) (node (lf 1621357445551800420) (lf 127550328922180) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211559) (lf 8560054952304818077732) (lf 3211559) (lf 3211559))) (node (node (lf 999887088542466190) (lf 136352864600080) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15839494346) (lf 1135020364117442638) (lf 15839494346) (lf 15839494346)) (node (lf 16846315731) (lf 765702099425329160) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 8707709970787567370278) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 113260637044752) (lf 127550328864824) (lf 9597722763)) (node (lf 133602945179827) (lf 981870486713892892) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278171) (lf 1004411578487455764) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 7305676342096147333132) (lf 2072701) (lf 2072701))) (node (node (lf 12147957909) (lf 1116992774085738550) (lf 12147957909) (lf 12147957909)) (node (lf 135252212596886) (lf 1135024762163740716) (lf 135252212596886) (lf 135252212596886)) (node (lf 1925351) (lf 1062942977796333610) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 9002812830075578630164) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 113254932512784) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 963870383332311094) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040960235) (lf 990902975072010314) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 891802890870915108) (lf 3277107) (lf 3277107))) (node (node (lf 352291) (lf 136347495825424) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 9298276029010826690656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 846770192460890120) (lf 136905641320629) (lf 136905641320629)) (node (lf 3318163) (lf 93463052222506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3260781) (lf 8707854088174666743850) (lf 1335435)) (node (lf 10847144912192639614982) (lf 963853888912736280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 111057050353672) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 1044938474622779400) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 810737553593761820) (lf 8707854098070271393852) (lf 3154255887)) (node (lf 33538930286613) (lf 8265069172313467502620) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101305051) (lf 1004406082002976804) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 8560136003903971360780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 123158724870190) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241445) (lf 122609640030264) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 1098959680724041748) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730837) (lf 109963242799120) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486430125394151096454) (lf 1008908578629353530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 1062970465587028060) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 8707755005684329529380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 90169886736517) (lf 3449251) (lf 97862441009202) (lf 90169886736517)) (node (lf 102266058326154) (lf 927851484602286104) (lf 102266058326154) (lf 102266058326154)) (node (lf 134155184259220) (lf 1004393985764278284) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950943320) (lf 666609714423037964) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570224147) (lf 123156241842220) (lf 1044956066809086040) (lf 5570224147)) (node (lf 134702322573477) (lf 109963242799148) (lf 134702322573477) (lf 134702322573477)) (node (lf 778331) (lf 1098968476817285156) (lf 778331) (lf 778331)) (node (lf 909407) (lf 6272631656766815633428) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107210772) (lf 810731499300257808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 7896026217641687826484) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1098981670956818492) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 7748380198661611896868) (lf 3408159) (lf 3408159))) (node (node (lf 778255) (lf 927843783054671888) (lf 778255) (lf 778255)) (node (lf 15772278987) (lf 1135026966287581274) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 990868890009567240) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 801731997700866086) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 108856349327416) (lf 13745036271621)) (node (lf 11068532865973856059404) (lf 8265123213309972791320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951382) (lf 1098955282677751820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 9002749775282748817420) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 10939662382) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424767508519) (lf 123158724870188) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 1004400584847409194) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 6936741465019331723284) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107127819) (lf 109961631989776) (lf 6107127819) (lf 6107127819)) (node (lf 516143) (lf 1008905280094470196) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 134148203995204) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 6936777502612443775012) (lf 3375405) (lf 3375405))) (node (node (lf 2214797329) (lf 1117005965339246608) (lf 2214797329) (lf 2214797329)) (node (lf 129757137682572) (lf 1008923971792142422) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 90164517175304) (lf 2007157) (lf 2007157)) (node (lf 3211609) (lf 891803991590617126) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11476787339) (lf 10939662352) (lf 1062970465587003448) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 1008892084880785436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855819) (lf 122605479329812) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 9002776796880513089548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925125) (lf 1008908582051905594) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136309) (lf 1135026961187029036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 909808493555810324) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 7516553232) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 9150593966940080570422) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 1062960569982378058) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 1044925280483213348) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 7895909108658213191704) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 122609640030271) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 1062942977795899400) (lf 139104933028069) (lf 139104933028069)) (node (lf 3490145) (lf 1044928579018096682) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p31995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac1a98366a33f027c134519d8cd20cba8cdc167035109162c380870489466636c85e70d15084e0fd8525057e084a8cbc50b0ab111c62218470a32b07dc037823c8eb7094c3ad519388d2119c5e14e459c8a04ec09b8e3e9c8b3a3c09a8e44a323142c1be49ed93da25a424889faa31f00f4080518d8d961b0c329518b8db61a2a1bdc03106f546260e19187839605128c2c5cd0ba20caa8c1c1f700ea08f28bdc1fb22f546062e784388eb714442b9836903ee01bc018875a8f571fdc3d5517f8386072c0a5517d8a4a1842390c7f70e4145ee01d8212a2f314843508610a2ef1eb4391c79f0e4545d627b84f90ce945ce37781ef06cd45c637486aca2df16a41af809f04cd45b6425884d104d45ae1b4837b8a220dea8b4c50f0d02166a8b3c7bd0e91459689386e50dad458e1b884cb09920e8a8b0c6ef09b5457e09d81371df5457603a823a8ee721143b944db898a07bc26d414d829a145c28990ba829b3e6c2878f9c829305240e2814ca2b7034c21642e786ba0b9a8a6c40d0f49452e015837a8ecf21643b351378ff61cce4268732a26307ac897c11b0295449e33286630a0544962bf85b2a217199c25586aca1df055c23e50738cd6108c24247ff90021ffa40ec1190de5204e3308161062d1ebe30086aa835b176c0698280835706ac0e181ac8eab13ac8a6859a8e130a6c05d80e48e03143410546fd8a6e013c1c546f9a1ae019437bc74b081b211c384420984121032279c2ab04ae0832104c20920ee1d4438087ab20c6147c1b48f7b006e449a206c20920ee418c28f8f7b006e07cc28e907b0a3641e428284f509de435c105824d224a44da104c54f0dee08bc70886f71ef607cc8ac913120f6141427a84f120c613cc206820b050e0abc15582991e02415481480c705060a0418d81251ff60824747803903360404379c1eb02951036708906322b21034838836d0a0a1bf2279c54f09e613b437c86f28dfb1d4438087ab06f91bce708906322b21034838836d0a0a44bc3798e1120da01248ac840d20e20db43d783e521e51be602c83af07411bde708906322b21034838836d0a0a148c83c837b0f4e1be440e85710dee1bf42cb46f78a0a44c483d8e1122b21034838852320f2418c1b6837b0f461bcc40287a50dee204c87781f50a62452c2f085588dfb456c37e46558f4a1bdc409910a8ca3195436286508dfb148c83c8e1120c64564206907106da14141bd87a30de620143aa913120f613d42788211044e1bf47e68551008e087c8a582d70b8641cc1409028a2b707d4877c2271f991bf62828e1122b21034838836d20c60dec3d486fd10661e9437b8813226243bc83d51598056418a206c40d06d2418a206c40d20c544a689c874c881b44c483d8505224e1e943d387ab0dee1be43808813103a1d4420690752252148c83c867f0b7644242cb5129a26241ec2a7850509ea13c47bd852703e6082c1e98287055e0aac14c8e8f1e0241548148209018e0a0c18d8ffa881b449c3d286f70f8612848948e1109e613bc1e683cf07a20f8c83c8e8f016616ec20651299c22141403e8e8f004a418c1b4837d0f4e1be43888e1100fa3a3c0438ffb225201b48aa51578cfe166a8aac02522a702cc04851518f4e16ec37c881d0b310dde1b48376a29f13ac8a6c81b108a20128a5c36d0ae213aa839c5c10b8641cc0699028a29307cc01782590419451e2b8859886ff0da41bf51458ae6094c2cc514383d6051a8a0c1e5028d44fe04c8191032e075a89ec37b0b3644ee3d39139906e207289bc257053244e47fd5131a26214947bd9063006e141486b91370a4a3dec290907909ea13bc12682431ff544e61229055063640a289bc5251ef6418c01b83690a0a0dec2928f7b0a4241e48929063006e141489ac7ab0e0244ce3a890d6a2631d4438087ab0a4a3dec831803706d2449a3adc23d0eb61bcc897c7a306fd44b6316812505ed44ae27a84f1056e0c6c141512984a6092c83c85231ef5449e282837e8f771eec42287a2a24b093412c8ffb00f63a3a104c03103ee092c28c8208a247145401a837ea24317643398282a23f145c157820ca23b18b4092845ea23707740e084d10e7a21643fc51198e9e1c7e411871ea22f07043f4884d0e7d445632386490dad444e39688011081444603d8098a21f131426d510d8bde442e2728558a213138c2ab510780f6090a882c0c50186075a87ac773108a20c27aad0f50ea91ac61288f548d5f1abc36186b0a207015c01150dd84020b0486e51018232050a1fdc4cb07f51ede3ac87f70f6d43fe42287baa1fb0b2487dc52521d543e637987aea1ef1ebc87ac84510211ef6422875a8f631ec43de47918236075a382c7050f211f3e37e87cea1e714bc1c450f18dee204a877c55909ca17b23bbc6fd0eed1ec637b87b08eaf211c3ab50ed908a1d52875c1fb042543a629885588e2f20b438b50e7823e048c011411d8242047401150e5822e045401150e3898e0ef41fd41bd837a06dc32d83190d1a1e4c42c8848a1c3023405b50df83fa08fa86ec0c70ba20a0286cd08105563df286bc1f30411435686b90d521b23e44145903ca1af435c1508289053a3dc286dc6c302ce0cb286cc28f054a3d7a86ad0d521af435c14a82ab1eb9435e7c18291206143567b9902505324172869c05100aa075a1bcc36906f1) (ReplayFast.packedGroup 6 0x1e920f4c1e909a9492e8ab84d0a3e7161c1fd4b618cce47ca269c3bd09aa134c0e186c3090d26ae5b089aa96cb1ccc0c54b6196ca101c8b08b60a493153c1d7520d848608fc2c3920ca48f148c8755245896a0f82921d21906fd48a60aa9228a483058c0b28022a4530cfc914523f82c603b40d3523d8c4a1b5a91dc5d50dad48e62d68266a337079c8cd5237807a43aa91ac559246743c43a552318b861d1a917c671065d12be37384aea45b0d1c7504619867e1862915c1552453196c18c52278afa474a3c8c4c90f2148961198318a44703cc0a4522182d247ca90fc09701f6069290ec6e70966134a90dc20b24331d4c3d65217823a0be290ac673091105460a88188a427186c08884528c33196c0aa835b09261b740ee84bd0ff21fec3c9873310460c6418b818903161a34345885d00de15cc2e180bb0b32206c3de87730e8e08ec13786190b56201a908c4f10501483e3f38730a41b05cc243520b8e661cfa904c73b10a9481e0b086610631481673c82592039480e0b0847ca403071c0e88144a3ff046417c51fd871e140a8fdc3bd090547e60b48486a3ef152c1d051f582ae124432c847c896307a425884d4a3e70ef424351f18d4211028f7c1e501e606928f6c3c1011106f632d868d037a21243b38266a3d70ef48f4c1730ce6121a8f3c38d07f147961c683fd0da211828f1c5a304cd47862cf860b0d4d477e89b818aa3bb05540c551db8cce121a8ecc6f10f451ca63998728a3af1ffc41751d583da1362134c5ad04d1468e3e787a8a33f196423d519183a2052a8aec4d10d1a455e41187faa21f07b4887514b8f561d0a89fc6ff0e8544f60e0880aa23f145441a511b88624472883c095004543ce1c68460a1df196441650e18dba218624984d090bf034c2ed828284bb1d8412e485d8d16143c346485b807244fa42cc4bd2235215e1b4913c8df300a437c484d84ae468a425c50f22ad211e0ed90e0895f1314257484580564642120c1fd048120fe1af919e906f0da48a548338aea4572416c4bf21dd20061b590f28fef00cc88f470183e61c02384c0350e111ebe37287ae8fdb07fc883420583e60812133c35f04cd08f60fb823c847707dc11d438586d60e121c5c36b07150ba61ae82e8843f07d410f421b83ea086a10ec1f5043909a61af826887730db41dc42e586ba0b9218ac35b0629082e0f9820a840f07cc103420d83e60832138c1f904e11e8601a837888330dbc20c438786d60e1a1c4c36b071110561b78414882f0dbc20b4479897e11e223ec4bf08f91cf63d0873c8f3b1e843ce478b8f421e2a3b8c7a10ee11cbe3d0872e838320040e0473990021ce23cfc8010fd91c6640087188e5b200439641138f3e044a006c79f00191d4e3cf87528e2b1e7c38a470f8f3e1c3a3bdc79f0ef51bfe3fb86fe8feb1fdc3fa47138fee1c4a415c82d10551db6416876c8ec720b43b14781907e1e023ebc83f0fad208e426884a8fd321343f44795909a1e523bfc84d0efd1d864268760900f2164403470390b21c0a3f3c8590fcd1f4e42c87d28f2721643c9478390b21e0a407c82310651fce41187f28fc7208c3f1478f90461e3a3f8c8370fe11f1641b87c48e2320dc38847df908e1f7a3e1c8470f851e36423878c8e8f21143a346f1908a1bc23e5c8450f951b0643086c0901b216c360480b90be1b02404c85d0d81201e42b86c08a73203c29c44eb901213aa402c80709d51d1e40284ea8e8b20342754743901613aa0e0c74503811d063a181c08e7b1d1c0e047258e820702381c73d0381044e3928112801b1c0c00646ff8dfe003237dc6fb00191bd637a800c8de31bc400644f383e6143c279431386b60c4a18bc35b062d0c661ad831888f712fc23d444f8982113a228c4c108a1114e2608452876f0db41db43bb86da0eea1dac36d0769106e1b7841a89a312f426851bf83fe46fa8d6c1ff2359460e2ba9182a2b7176c8ad512386d2448a8a4c51322914486100912090270d6c40946fd86d61bf2839c4c720e50ffe26583fe847f07fc11f424383fe090a8e9c1ff048112062638480879b0dcc1e643f989960fe21fbc4cb07ed0ff626583fc844b07f411250df80fe437a13ec20104f90a061008280885b0dd421643a186e20e82231c4c908c51186264846088bf132422f428584020a1213fc20104fd0a0e1008282848f07fc12343a386e20e8a1cfc371073d0e6e1b8839a873b0dc41ce445b8992116a22ec4c908b912262638488890b131c2424483898e120a243c4c7090d135626284d489a7131426944d9898a136226bc37109ad09160ff8244a23b132488e41ad840206b28e8c51d0c21473e3fe872b907e1caa39fc73f0381473601a837ea39745dc1bf51c9817a0df28e3c4f90c2147163c487d990021f623c3c83f0f0d470e02881d6906b17bc1bf87ab1069470605d837ca37f01fc12151bd8a92150432651bb80b20eaa26bc0590a960e8a257c4af09ad46e60aa81888e771e8439d51b78cd20caa8dac11905e546ce3fe883d907e20f28d8d1b12366060c0c28db0a367373c0bf8dbea363372c6dc81811c3946be36286cb0d4d0df61b4803501c645dc1be51ad86e6161c28151ab807244428a0d14103ca072c0d351a98a92151436b426f83f209ba8d3c6e906cd469640b870d8fee1c328d1c25104b63d6c03d8e5ea343)) (q (ReplayFast.packedGroup 6 0x4f16064842ca7670da49d988170f56211460253c388d22d5a9e0c0c7231d4efe1ba915aa77b1e9487893bb8f5a1c3c3d190f910014ee662584d7187d4ede2919236a76b148c1619236a767142c26484cb25f6312c26b90e9187d4ec636e8690a57b19cc0b9832e8b8f171c32d8270a3ef01648fb4a0194024af450153af86ee4eb6926855693cf142c9a949e393c6279a10ec04f04394eae12c87f6a753092c6ff53a78776139c20d51338e2644ca9d2d34905054e8e8a79398a74318d4236539f8cce12029cec50d21ad4e6e0388090a73316ec2cc53978a62011c10e539586360a0a9c9c52f00920e229a8c52f26a14e462b9825323294e3e33486a8a71b14c4946538b8a5e15629c4c72301c54e1e36586c50c1a1aa29c2c3af07354e0e01b820ca70300bc0148dbaa6ff468c1bf537d8a32486a9bdc24d26ed4dd60609374a6f3146401b90d6a6ef146489a53758b92106a9b9c2d906114dc609b8066973b002c1384a938c62156240fcb9d1746123c5494073901e207a006c1f500e6012c006536f84fa09fc00984f121d54db609a837ca6d715cc2cc5369808e4d129b3c28724354d960238066a6c718dc2f7536184b2435a425c57310954d7e0599330900314bc0248800a6bb0a1c380535b840e44a68948598a6a301249a853598b324cbc41053578a5e4d562dd8556a6a718f42ac535187ca0e228aac71322a94d3e29785568f631ec41dc534d817a038a9a5c13b25cd4d2627e8246a68f0a94105534580560dfc8a68064a68743e43d1837ea68300ac3d687a50e1e43c40338301232d4cfe3878066a62f474c98b823ea67b031c1425113a22604fa99dc04900cd4ce6019813525c94cde27e8610a43700dc90d5335809204d4033533384fe09f427c801904494cc603780908e8b1d14997c75321ad4cb63a887ab22d520064008065080a155a995c02905321c02929d2530ab14ca69198556a64f15cc3a352ed8bde4bb438053258aea0ee2991c46b17b54c36284829b26194c863e787b4a46b143491a8700a63f119c5f5531d8a2e0a6410549e388d211ac4f149e793ce254423389f28def1bdc86b530181760a5c980530d8b864c3298dc54b00b2089298cc033054604d4980531789ee005c112521ba4360dfa921c519006e490a98ac13b00cd490e921820ca62701d42ba83baa6230a1c105530f8f560dfa986c6350bdd4c2e06985db0509166e89c859a8e2308143888090a613174413f53078a4645ea982c06f01251d3601e90fa8e231c443a6530380f608fa980c0e322321c0297fc04907154bf601980e32232082a97dc52f232d4be601b92cea5ef14fc1d052f58b92030420c52f38272038a978ca2d1456123451952ef841a17bc976c80f0e9d47168e28452a5ab11a496a4baf86b6196c40349cd975e27345d6840513a52736203840113992ebe4ea8baf08062f0289ac037226a0dda91dc5d924754bae32d868ca5d3046c0a252e78052145c15292e580ce1bdc1055103808e00ac033914d06f103360eb80cd22054b8e1c0854f07514b860b9867309094b7e37286010c9d455e36e9156a5bb1bac32744af83da12ba96dc1550cb60c5a0f7c1ef09a90ba630d811105d14b661a3823324554b5e249818aa5ab042430a8450901b1e5440652d38ea61d12968c26b0bbe0b4a967c51906fd4b363c5880297cf11ac2338be6a5970474011827505ed4b264158736a58f185c180864097632f1c2008bb0a3bf07740ab848f23be13428fec1dd23f94b1618081072587185c17450d1a586420c31c90d0a58718d431e9084a583291495fd193176529f653b8aff091e29f253bc48d092629da95ec48d141105060f08140a5774ae45db846b14814ae623284671491034630a8642819b034406681d693ff11944ff52b7883a116a95ac16703ad4ace0b3832ea56305a41e18486a55f12dc04b83e097b327ec2018bd8a55b1b8c2c98659091a1a32955c1e7234d4aa611583aea3e7090c2d791f2a54f4a9c5f989f708062f52953d2a7080e10145e852a793e610044ef5299a5322c1a951c9d725462f1a952c16523db02ac8f65275822249d2903c233240d4a8e2038bc2a5430af491b529f850e4a0486a529d80f64a5a94dc1e706aa469a94ccb03080e2602927d24f06fd4a5e2be8242a40719849015295a4e205cc906832ea52707348df832ea4f7198493d51fd82aa1984247831924ba062a07ac4b50cce0ef45b091e109020f5c0e684230b3a47f41fc40eb81d603d40115291883a117a947c5210c214a36023821ea5171614123528981ba07640c452878cb21a32942c2a705360b9a941c26d10254a06063827ca4ff0494230515789a2455c34541bd846606f2939d273083a1b2c242527d86ea0dcc241527b846645bc92d8318a4f308cc8b752778ba245e28f7c167034d441e25b81cb022e04548f7921f220d49d630d82e6a4e71074241845f078a439a938c3c524df05c4243526d8296052407a90e4a4d700640805265877a4992394c729030d49a6088861b2279499e39c8188a4cb1b0c3639263890e49860e683fa9737196c32c8b9aa4bf48240c551eb894247aa92ec7390f35496e3ca87688e4b1cac3925259a416062292bc039013149560e68486a4a743c44025251883a44723aec7150f59054611e80470dfe1d7206dc0db02a1493e2ac924da1e2) (ReplayFast.packedGroup 6 0x1eb43a987a30f9643fc0bc804b0252293421980391b1228545518cb70b8e2ec4080819b15ee0f4c6be8475082e105400584e707752ec66ac85192621171e0bc84331b1202e406385c695ef36a424586cf0d92132469e86ad0d0a095c57b4aa3a79605e250aca151ab129566ac817906f21e841bb80371912144465b8da905924c1a526cc890e12012a425cd910fd73224384c13718591bee02785370711171e68885c9083105e60bc8d5884371f3c37d41799b2205e401b8cb7006a32240188c591b5a145436486d30c960ddc3d4880f1a4e18e410d82a110961faa10dc5ef1356170c15e8d1082f336b428a837f0f52203c2e385c102f21c2410d85ee8e1336b42e3870902f128760f086e109a246cc32247098096170428a837f0f461f2c05e8a4d08310fbe15b836682f336b41f781791b210fbe6448dad0b8e170452a851506fe1ea440787ad0e2a1e8c3e583690096300436484c509761b4c26585ed0bde1c246ce83ef1b521a0469e819f1b22192c50e80b9018e1064688810908ce07e45e88aad014a07640ab9258943b0a1c28a804b025204048c78039196e316412c91348fd70a1c0258129051e0a949e043ef991236b41f78d268e13131c2658475092219fc6be8da908960f4c2bd83cd19ea316403684130125171e52a8dad0a2a0dfc3d4880f0f461dcc3d6804b18021b2426284c909761b4c2638d8906ea456c68885c3001a32240648431085a36443258d9d09e2171c2f685ef0922123433f828705322ab46d493d1196d171e6ce8dad0b86012c234846b0b8e0a1c50e45c7898a13242f88b57092203f4551400d8b861c8c28a836905361c2405d85f10bde07640ab85c704e209bc248847b067e041c3f587ef0f0e1e7439e92c5001a48aa52ac04b0d92131426486d3098e36443258a53263e2f72529c4c50992131c2349322949b11a46c8404ba79a012a50ec299246e32da50ac02b1859212e0cd8d3c8e9b28cc21b43ef854a0a841f745ad89f20a0229ac253109511f627e842c889b4e243d6444b898e132c0438587079911162e882828827093c12583ef9a7a4ed465b43ed97622f0a1f5c44d08960fb41f5913c8097012c6c8421b854e349a053c0170131012e3a684b7143a122c9d98c010d9212ec3698d59009636b450a864b0a2a1964053821b0dba1194503889706ee055c0ee87a9101e104c2f783450a6a362421e8447088a035c0c487310fce1c0c40383ef08f914d626484c722b610c4688829b1911104e26484c70826170c6c4915b1a21086e0258dad0da61b2432584c514d205e631c8d26809735643a68a1d09164ecc60084c5099212ec26384cb0bbe10d42178c891b1200d405e8443088e11146b584d719ae294c3d087a30f5a1ea43d390ed0e461c543f1913901c60d140258a4f14be11cc32c86d92332213c424883d100e19042d6853505fe086a025cd59006a1d3426484c70996012c6be83cf07a24e146d48c5909ee14441e6808719ea094c2b99331080e1662025c1dd143a1b7426584c909ae335c0fa80bd1ab200d41b4874d0916300425d83b1149a316403881790de2012c381884907b6162c3484a4d8996132426b8cd703ea35641b4874d2766131c1ea93851b5214a428885710e8e104c526840114c1294e01a80df0e3e1ea43d040a7898a132c52940a5814a029c3784a53949e11945294a15898a131c52f93b30d921b4c6c8864b142928763a684b5098a132c52a8a1d14d54f460e481cf279f4edc98381a4a79314948bd52f181fa2802532c4c5098e4bc2519c4c9098e4efa518c01d0032031c8b18d1109ee4dd41e684751af928ae9e586a6942b119453149fd8c1e1aaa3a6c6cf0d921d344fe86ab06a62852513c2f705f209dc1118502942b1d344fe8dad1a4e13145138a151459289e15393cf191128562658a27080228ba4fecd9d098a1b24369874d0c9a36b46938a15145627f45344a2b8996123452a8a1d8806254a50ac4c70d921b4c3a6864d1b5a349c53189fd8c7236423a6cd9d098a131c3a689fd142a183c500ca01143a297c2498a64943b123c2488a6a942b1d344fe81c9039e0d4407e81a693fb36749d984c5098e28b4515848d1466180451884651b211d366938d9d098a131c14389fd27921d3465b829d05460a2c69e8c891a22066c2e880c718b20a0c18d8cf50496285c50a848d14391d366ce89fd27920a1c693852527a20a1c3a653c9850e4ecc26284c714024f2465b852522f631640c0923719114f2669381d309921b4c26593c893fb349c6ce93b303a6132436984cb27aa27f465b93c985460a2c6448d1121ba364421993d305f127f6693828703a61b4c292917b18b21d3464481810c02281c17f93c913f94f0668893c1196d4f561438d270d9e1b240e481cf06aa34f40d486ad053a4c1c65b53d389ae36242218d6aa7a307240e78c89034a45ec9e85239815248e29e8c2a3196d4f3e36786c90bbe1a9c15293b7196d4f360e981c902954f2e01e90fca793089c17c5177a2ee037a9e3c7df0f494ece1d784c5099613244e78bb308062ea295fc661101a4a0a627c631098a132423592be989731642858c4f27664f1c1bf87ad0f4a43c43878c590992132c60293c909ae4ef462553c9980a316426284c9099630fc29880470aae019c032846b08d210145e653c7805630129d9d3b318b1))) (q (q (ReplayFast.packedGroup 6 0x141c53bd15106fd14d6225800b14ee18d46778d511b1a0da429a913b06f529de225800b14ee33bc6a88d9904a600c416485730c62141c42b85510cee16fc8be4a77801618f4692800b08964f2c53b45518ae607dc283836906fe1e8c3d38747227215442cc4a778a0e358467e803106fe094c2b987ad10ae1c54982817714ed1bfe00586ff15d7142c6ae46ff95d6002c91887a521e21bfc66f855899f317042f74cdf9b2a18f469448218bda002c66f882119f11bfe26484cb0a6214bc37f4cf98a1a112c67c802f21ae1d443d5923186fe3572915c01d020136262b987bd0e8e4e442e485c1061a34140968d60904317b466f88211b112fbe5f7848f17e920860058573089633e42869399005e14344104a77898a131c2488a7715f136262f68cdf089633e46c4482190421d4c9b04d8980161434225913519cd33e612c824b19f1337e01785ed1b12092c12a800b0a1a112c673837f0f5a1d4c67186c90da633849ae820b054a0a2c67e8cdf21f717446d6c65322f13626017800b0a1a36b43d6837f1b1136b6017800b0a1a4cba6d4cc85030a31c26c4c4c70bda132c2bd83cd00da00bc005850d22662ec4017850d0122349c6b5d32921ad349e26284cb080a101c5734c31818e040260bc3e50df52bae0128c3093cf142c1bf46ff9ade135c66c45ed8bda022c1ed45ed93ce012c5758d910016367437f85ed007a148c9db90fd25420a1c1bf82270f461ea43d290ed101e43c460b8d2d1a26337461a82d92719305e0058d9d177a002c8cb8c1189ca17ba3bccc17049e30422f6c7790dfe002c6ce8431195617b40cf86a5086a326c6608d6b177a170441a8287051e0d6418d8c968bdb1bfc3bc84311956002c6ce8c9f086a0dfc66087a90b82203c69385ef068617b2693c635195d1de621a825504961bfc0058d9d06fe1e948788779177a4bec8cb853110951de63d4880f0f5a1d4c0058d9d08621b24369864d26ba1de469b8d271a291de60cf86a506b22ef44d582a50532338418d8cfe8dff002c6ce84311a9235341b680710dfe328c21a8d611aa2170431a92ed054a346237fcd4d0406148c95082271a0a36246658c1b03f203043bc80470dfd3676286850b0a12328c9e58d609b2300c40128c1a95d7012c4f3843500161b2426286d3099619345de8aeb1606100c4c04d899a9a328c68280c10b924edc14382271a3209bc16c8cca9afb002c36486d306fe328c9e58d610c9a346460d8637016626026b5c4c90996328c6608cab195232541b4850b006217041bf81f70aea1e8c3a38d598a6214bc69ecc9109ae3292693c5c1054a4d8a688c2b7058a31ac64781f9246133d62ac863518fd29560238a54996f1b240e4836693cf31d40058c7f1912142c018837f0f4a43c44f38c6e9913132426585310a5e319c26b8c7698b3131c26583e517552ef65de86370c6a348a5decd990c7a34b25dbc4c50992131c5de8bc3176e4ae424780f3153530b626484cb0a6214bc66784d71ac5300627185589763132426585310a5e2bde66584d71a892a8e1c083a884370db41dd80c1043529560599344949b13242658cd309ae359a518c3ab1771285628584e50a6214bc42584370062132426384cb06ea456c1bf87a9101e17b42f7867f0d06285426b8d331ade341c9da82991949285666c8cc9198a4ed414c8c90909713242658cdd09ae35ca416c4c9098e4f12404c0c705051c2626484cb0a6214bc2e3ccd509ae35a2209cc7d077631aa106c50d005e08321ddc47526e905e62be85a082670b14875412d8ba2031c160828280bb18c48cb404b81160f62005c17907763164005804b191210d49e58cb7049633d422583d880970174025400b9ab2002c9bb8cb68017012c096800b109501763848d90801701746ac83bb18b200c40bc804b086610d46c48d9d1b220de43d187ad0f521f2c38a87f30126125c0058467082d04b602e8d59077631640188179009604a40bb812d191210cc164918f1b12031c688837923464dd2096c05d077631640bc804b098a132426380dd02fe34f41628d9116aa119c5ad409d8a324e0a02ec05d1b3a05e42e38d9080bb35641dd8c59006201741bc87ad0e4605e426484c708ea36241ba915b0866173c6888c89085a02ec0c0801301ca0a1c50a405d9ab20eec62c803102f2132426384cb1afa112c67a806f00ba362421985cf085e32242168d9d030200741bc83cd0f5a15ec38a8da904a6024a02ec3bb18b235f42258cf500de07dc6ac803106d205e40258c01097601746ce843519123644099812d017a0f3c6d4916b0f461eb4378871500de00c4129875b012602440b08661105a027488b405d877631642258cf500de356401883790f461eb438a805d1912104c6d4851104a615cc049849110ad104e1dd8c59089633d40378d59006205e40258129098e132c2bd8413079a024c008801d02ee061408082c71a7901761dd8c5900de07dc6ac803106d2012c0c080bd011e1bc402e8c2c87770eec6c847eb8c7e20f440443bb82f20eec6ce85c7886a29321ddcd5902f2012c09484c7099629543d187ad0f961d4c1dd85c7149a10cc01c8aa31b1232dc2218037176235ac51881008b8f012c1dd846714aa1ea43f98177092e12742e387ea942b0a5c87d8cb68b8f05e4219819b1b1234f423a86851afa0f4c6d443bb94aa) (ReplayFast.packedGroup 6 0x11942358a288bdb104c219849b1a9a132c26484d70936104c0488c491a3235141e98d49001610d46aa84751aa21324263863d08862f7224dc00b0a1a486a209c0930122002c61c8c650a1a17b464586ff18ea00dc1bf87ad0ea6126c209820a8937002c644809318ca143463a803706fe1e948788a9288270f4c63d8c750a1a00dc1bf87a30f960f5464284130f521fcc3d687530936435a209c5cf0ba2104a24dc2870a4245e43088c710cee0a441a08c6b093628cc23a8c7c8dff323c0488c390bda322c005809318ca31d438483d318f60db428681f3191200dc1bf87a30f5a1d1c3a9856f0aea31a403d824704160a6415586ff18d51d0e26384cb00fa0f322f6c09318ca002c2f68c748dff0c6c63845ed8a1a322401b837f0f4a43c49aa40938016024c2f6803b0d0a322437f8525085e31f463a850b07aa322c1e88c7b0ae243ac1b782bf18d607e42e487430f5620dc60447098992131c2e085c318fa4efc63546ff8d0a17b404983d50ef2322a342c5ed01260f5400580930bda1bfc36486d30e124f2c32687550d0a34a46d78637100b14d41bb4755801617b404986ff0e121b24369864d0d0a1d523bcc6c90da619340058bbd075e16ec5e346858016132426585290a5e4e141d286848eab16ec1bb87a521e22ef42aa47098d920f4400586ff08621b4c6ae8bb11a3235346a485bb06de15c421a864d1ac218dc2e0892f0e8e20442aa46ff8a0e2baa342cd6f1ae6359c2dd8635178d17b604884e689d315c43a344e7989631220c2c1f70a0e4c9a049c6cf0d92024c0c28a2b030a024c04884e909ce315462e867f27963182273c1d30da6089c17c86c9039217b42788367007a0b0c27345ed8d92072491b82c306cd13a60c2809109d1154606382bd24224a82274c6c90da600f487e864d0016074c65b82c3246e1414278822705f2139c6308c49187e30142988047106e311431b9341170d139e36781cf03360d6492b9111003a13961408330830b32140498c8b030a323c33f86cf0d921a9c00586d309961394637864d0c6e2f62272cc8f00161b2426286d318de193431b8bf686f72fbc55941858126322c0488c390076321436786c9098a07240e784c72792084c1628c6b065a069c63886ad0d0a207c187930318d1024e048809318724c1c1e98c7b253a06141bd86c903920fba1bdc00b191e1424634857503ee0db46448c6b0b8620148788cf4830b024461c93070d92072416283668127148c36786c9276a024c2be93cb0d561682049c1850016312c049930700560a1c1648bbd186a08de28583770f521e9440790f1221906169da81cf0d9e0cbc00586c90da6339c6aa8c491a624c1c16482bd1ac219343558d051a321a0c1878637174d024e00589e718961e9498390f1050e0b245de850b232e4bec2728531106a212a048c00b098e132c2f6844b104202441e7857b079a004403682371b220dec64a8cf319ce4ed44f38ce30f5a061438a8093011e02cc3bc437b86f6131c265857b079a00441e7844b0016139c4f387ad0f4a1c5487884e9266230349da877889d3142c60693b50ef243f46938c150aba18dc61a44e7994635549da8d31049e061498287150f5a002c6ce8d7c86f70f3c045800b0392073c1bd87150f5a279c6518d55276a02cc69881a9049e06144aa437b8166131c265857b079a01b400883cf00161324998808f049e05dc6ce837b19460dfc3d187ad0f4a43e438790f110020194652804709ae32421bdc00b0d9e1b2436984c7276a43f46a08d3b0d56193468a863713d908de36781cf191231a46328c750a460da4285803106fe1e8c3d68715181202cc998808f1b5243ac68882b7046a08dc19889888123024437f85ed089631a40058cdf18e9024637f88210bda002c048844b192a15cc1298507194600c453b409180161bfc28385ed089613a421884e70122339c5d88d4d03ee094c2b9836f2745024600585ed0dfe13a41bd8091089610d42a88cfc8b7304ec88145518a0e00c41bf87a521e218d42dd855c8123002c37f8507006217b4274837f0f4e44e43d687150f461ef41b484e709161b2425d86d3098e07dc03782530ae610d42a893910122215c98285990e8e192c1ad830d1736055419f81db0b6a16e429681890e761b02273c4310a0e112c27385bf0e1200c41bf87a30f7a1d542e085c9086a344c67e80c7057a4e4418682828eab141c018837f0f4e44e42258ced04a64e621bdc43106f6360c2e084351b311c262188d4d0b8210d46b0437b9aa2112c67783690a0e07dc2b9837b0f461d1c33ec5310a5e293229ad24d232d13a6005844b0a6a13a467380310a0e1324265837f0f4a43c492792fb0a6233a426b8cc289d314d4005850703ee19f427484e50b7e20b43848d891a991c2627285070062493a33ec5350016141c36786c90da619f4353864b0eaa452c50a87088eab15cc12981f70a0e2ec46aa8d610cfe24dc3aa467d8ae607dc2839151105a19f49184d899b1220442ac467d8ae6094c0378507097600c4929852b0a5a14c4384837f10ae1d6c3d187ad0cfa19ec1ad87bd0e2a1b0411d93310ee220fa8a8c57303ee141c26384cb09f213f42e783cd002e458c91892530a6214bc8a852538a0e452a918cd4d17620dbc9295151844e33328a5c3690ae607dc6c6d14b06f5337e2b982530062)) (q (ReplayFast.packedGroup 6 0x123c21c80df0b9e02e4216483580ba0e040e984c509920724263854f1aa220d406b8c1b0756051409b8a411486291422192b91a9a18042178a4b091a3552422c0bd25f920d66a8805d0702153c20984331a9a110c21a8d550756131426484cf17651d0e2e886108d9f066c8d5465d8a4215f44f6463b8546082a2e2c52122f21a8427e85a08aab1d1c2b7874289cf2d745af83e98dc2477a174c2e906fd0e2e18d930285d31e948789356809b0134669417f86360d62026cccb05d201741ce86c90da6153c28586cf009a104c1c58cd1086210cc66a864b02fe2eda1c5c44306fe1e8c87c8844809b153c367850b05d201745fe836b073a131426484bb09960dfc3d187ad0f521e9487c87cb0e46203c3f190f1106a335450a84e719a2110c20c8417120e2ea45d9838b0b8a1974052804d0aaa037c238863b02ae07740e083e91015139e26484c706ea456c21784e6942b132426380bd017633449df8cc48aab0ba402e839d098a1324265854f189e155450a8ba908022eca50ac6c9098a1b4c221919319a210bc32548358a9e1b3c02e850b06fe1e8c87c839d106a21161c58049181d20d6245854f0d9e0174285837f0f5a1c8c06b82e9098a1324263844319a20dd48ad8cc5088202ec41a8845142a0df414382972792324250ac467232603743048b4a908b02ec06f8137181d20d624580d7098a07240e78c3f034a060454b846701bd1dd600e801301311b3e01a803701263242273ccc5261a3372174d2e300b905fe66e863519a504ae013933480bb01742858a4880bb1d5c2a786cf125e024c01384c9099629241b488450f5a1c8c51584d700ba1ddc1748525085e293466a813714ed017652483690eae21143d4880f0a9e1b3c4978093142a05fc3dc805d10964c34095405d945629241b48757108a1eb438787230a9e1b3c4978093142a009c526813706fa037c143805d09f21dd20bfca4906d21d5c42287ad0e46153c367892f0126285401382e9057e174402e8a9301bd01763ab86cf125e153c0498a4906d221143d687230996132451584d715d614943d290f1004e037453b8cd500ba20d40bf93c909cd0176367892f073a1a8c02e917c95d72854549837c85d3212c367892f0eae153c04982e9152704d42f642e99492153c367892f012628541be82a70bd904ae1b488450f461f2c3b9829b26da0df409582e894ef28541be80df050e06048bd84e6945729241b48757108a1e94878854f0d9e24bc04980d7073a074c26284c90392132c5268145075604dc5208a3f148a11942008554925f13242658d3c8d9f143426484c70a9e28ac20986cf0eee0dd48ad84330f72212c524829924351b3e2a78a2b0122139c3ab80290a1a07cc1ce836f1526212c2e08a77125e1d1c3a486cf041524be2b78743125e358a53bca93109617041b78a2b0a9e0244273850d03e61d5c1ce84c90996135c53b83d3199e2bdc3a3856f0aea330c03d8247170e1d443d58aea970f1d5c014850d04164cac15587b9063620d257bc7570f462bae4228a4894ef2a4c42585c106de153c515809109ce14340f9839d19b22bac3a3881114ed2bae2b785710e86333a549c36f149228ac2a787570a1a0e7426484cb108a000c3d290f114ee135c9aa8d6e94ef14341ce935519b1292626484cb15ed0ba62e4826f08320ba430d91c4942b02f405d8a150eee176c3dc48358992132c41a4a2b8eae17b4514c50d05464c640049338942b132426380b9017a10b43bb49ed8d42168249bc19b24ad24be2ba87ed19d11de605e92f2873b14c4297839d0ead19f6216843c873b14c4297867d0f7217b43bc854f05160a341ce467d8cfa1de4143852f0a6214a40e986c90992072436984cb0a9e17b40a58653027624bc31e8a491096174449b89e789ae0eaa49bc1d30da6333417c916300320a023dcc4c909961ee2497c7790a9e0a94153839d81260e7244bc40d0e39215e01980e2906b34cc26b8cc890431e9c89c85968ef3153c3bc8093073a137490d8bb0903f00dc41a47798a6214bc2f68a4d0c7a1b4c2a786c90ca6074c26481c9098e132c06b8139028e225c3bc80bd01761ddc8ad87b99a0e135c66247798a5e14c452685ed027213741be8bb08eef13242658cd109ae35923bad1630082019a3abc4c90996307426b8c0e8d9f0a942f6c4c90996346c26b8cc689cf132426593b8873b13242658d588007104c0498091001610cc0018cab187a0f4c21a8ca9194632cc28583770f461f2c1dd8c9708260b042e8812d0122024c61e86cf039e0e7494e832e873b1b243698dac8007104c36486d300060a1c1ce84351a4a0a2c14e8d0f21f634ea1cec00300161434209809109ce0f4c2f6839d1a9200dc1bf87a521e2347461682870a1a0a2c14e85591a1234d431892768bdb0a1c21986c90da6194c68f828b053a342c93b8d36873b11d4005850d098a132426384cb075e2ee45d585ed073a01042678d51184a100c9a245ed88ea133c62c8d6689371c3c3dc40038826024400585ed093631243188433086a35346aa83d31a9211d45d8850d0ab2204440c90ff0f961d4c1058003000a4e9a2f6c49b0bda104c005850d0866074c3698bb11a9a332c17c8d1921ba34142e480c105b209bc3ba87770eae1d3c10f800104151d56014804725c91c2626284c90dff1bfc9e18a2c8dff) (q (ReplayFast.packedGroup 6 0x44ca9d8c35b0c2e0bfc13686c10f161e740dacbdd036a0c5a9d5c04f043d4b6e07e92da90c31b642358860a74f0c0c2359106a7471c8c40c40a18142027c5915209868a4822965cef9204a0a5c7b951c38bfa0b3236ac6d52596470c112532984e64ca41964d3383b2037469946f78dee019a9cec615136519f6250867ca52b1b4494a8a929657119c595539988d611a459349e38252278a9c4c0c9086d4e1642f812d0871492e0e282f8a1fb124c9254bdfa1fa2f7c9c28a6697bf11ac2348bdea70b119452c53838a860e8a99cc5d105014b2e02a9338969f2e1c9654b49969e2d2c2468b48a7032ffc95d536d89da4db202dc01b002e003c110811d00b54dce1499030a583417477c829b20494aee95d92c09fbf14c47ef536d89de16ca5bac61716e92cfe30a8b3ea6c714449a253398d9a1b543639338a2fb17448be536180f201dc0eb535d801e0044057535b819e0c7413e53578b02090a93ac26d24e94d5604181d6a67346a41125335978e11945da532f88ca0444991532b84d6204a994c1cb05ed430e31b90c2a64f128424052098cb212440ab92088d6f179c37086b6a647123c0ab8858a3c3124c8f08ccaa22716048e946458c2a04248898644a63f00ec8884d63820e185c6b15319a70a0e92988c0f702914c3627c84fd0b6548260c4920923314c1630b924e99c70cac671832ca20f1b7406e8493220d4c0620f845ea5e7072c19852ed88460ef424052e580720402971c5770b414b6e25b81aaa5af07f410082f4a57f16043f6510783b213443fe87fb0e561ccc883813e8d6f1adc26852b98a7615b294ac38d25292a4e2d88a9284f309e419652b184020dd42ed8502a55715ac32948c9918e232428152a18bb610f294ac41f08b549fe05781d68d6f1ff43fd883d1046190c35b9198a4ef19640ab868b24b348240c447958f2a1cfa925d24b25d547e625591f8a4a71e4c96c524fa226190a926c31b23a5484625f921085f709cc8964125824a0bea918c1d90db2124c2359221a4964ec2228c11108a1487e5818301159548461ae92be92ef101c2008976a3c344dc268449b893601928eec349050a0b428e6c0dd027d471636386d10c9946861a68353050535be6b78bc0a32f041c5ee46f580ca103437a519383ba456e19d91dc8e53037439444538c2a114a8a8c107027d1ca60ec8729027d452e30b83010c8944ce1c685b28e4b1c9409f5117824a0be2886c26d12e5087629b821c9a93352457a4d73819e35ca0d7c02f22664cc20c7c15724be4a1a0c6c18d035e063a883c1b5031143f65f98a6d08ce2f8a5a9cb531352100c5af499b896e0f7a4a0d0fd133624fc17f894093370c04181899aa1fb26e44d582fd12a143ee87d89ab16860c0451750fba1f60c0c17f8a36a1f72e0c17e8a6c9eab0aec9ca4d3d80f234f26d6c4a70d4d36a62338bb49b3b05cc1984d91a29a01aa6c4c46b129d35f67aa85569ae70c741414d6f88d62f1a6b2c4a1083a10da6b1c72b0f0e20f45ee813f0536190a1f4c46b07d135762358b009ab3185c083913c814f003c0534a13942e11945094d4988d611a45784af594362c0c2338af49a7b065404c4d098072342269ac0271bbd34ce09f81b5030d34c606382809a4f44140804d118c6e4322684c19b0202007404c4cf58c2e1912574c40315d133be8a6883699db1eac60e42718b8602ec1384ce9a75a0dfa41ac0bb1069339e41c864299c7020c121421b92aa25cc19f898280c300a403041f983f2086a66fc50b249d3366289935a99af14249b14cd18a0e4d52667c5072731333601993009997077496b4cc98ce64a52662c1c5220d2ea629d8ba895d707745754893891e224a661c02f26c118ee019863a93db14844f64cb78a164732654c1f32755322e018837e9913141c9ab4c7b896e487a634c4b523c12e1e0908b8698bb00a49ce4c59806e4e02627c33f25b5312e25492b098930d449554b61894e2d8261fc1ed225d30e62549220906707dc41947f783e61fda342c0d70d0930b637491a0809b013466b4c1d8a1620da607c51506fd30161e080ab07f12ffe316927e97fb14ec29e86d697df0a2c9b94bd9894a2f625eec61705cd2f6620e8bb782d212125d8c2a3054e37aa5d5c3cd07ad2ea62bb851b0a052e6e02981d6970f088417c40618dee018257bd23b05052bae24784d08f9b1fc43e642b584da0ad2549c5af0a05134e24f84d294ef01ec1234a3f8d8e1b343534a2b83ce0d9a50ac6090ca1224e0ab8892920f07740c4489383ba062a11bc637054a08da41ac5c304dd11e626284c717722a542498bbe87db1f2c20c42e988864bd2031c03706fd000e02e83810a9e20d403180930826000c21983a50da6153c36486530a160fb46578d95006e0ba21f6c4c5099611e431e83ec88f3132468f8d29088616ec5da4449817a02ec68543838992131c0a2c5cf0859018e03180a5184a04d469140a5827204dc60a406381ae07240e9814500ba0e042a783ab106a142c01a837f0f5a1c3c39187a30d92131426486d3098e132c5208a43147e29144498383120e285403180bd1b06194c95c406387060dac06f80a50de207740ab83b30892018c6124449897611242218bff222e11e250ac0d70392074c0a284c5148a132c51f803506fe1eb4387842f1852018e2018062920f035c26484c70916) (ReplayFast.packedGroup 6 0x8dc690446f898212f431a8377278e11b220bc4c3097a0ddc3d287c3081216ec6c94415898612fc24c43b786e211bc28d851f0d061e8c3d6849521fe1d4c1db8c2f181630cc01b8cbf183e30841e88431180632a460343b789161e943e187a321fe130c25e83b71866102c059841518760f4465344158f4643fc61985050056105489a937d049a0abc20b8c4d086230da20bc41707a231e220bc41700fa01ec6754417833a495a1dbc4ef098612fc65a84170166316c6af83b700ea1fb467b46838a0a20dc6178c0b006e45aa24ac7a90fe612546178cdb184d125628287a90fe61afc25f81b903661ad425e8c2b18a632d46cf84171a56125424b80b30d06061c96485bc98a700ac3d487f30f5a1d4c3d190ff1866336c67d8cb1190635dc05984f318a634e403e893698571ea43f98c2b19b61fdc6584c2b996a1fde157937c88df141435f84c3097e06e40d986b5097a30ac2378d9b106e33ec3d187ad0f521e9405990ff0ea61fcc3e18c5719b6125424b8409196a369c2de8683105e209c39c876107a6061c6bd87f7076e01d412f446f8a0a00ac20a8d87098212f42188c8706fe1ea43f1846f1b1d32d669f8da70a4632d220ac37f234610526afcd9f18b60f446bf4d3f8a36147c65d4cfb898612f4205944106ed10562e084bf098210523e6c4bf0982170466d87cd0829336e25f84bd19b532fe25f84c10b8232fc8b54cdb8cfe125265fd1a30829323605993408f6b1f8c3da437186e2357a62fc07700fa0fea619c4c3097e15c41da446f826e11ba1b8c371191a130425e8d970f421ea43f1846f026e30ca24cc071076d0dc66af84c3098233ec65f851918660dc46b88049070e43e43d18836882f130c25e8d3e86e333ec65f8c330932336c02c837103fa130c25f84bd25f21e8c3d290ff0f961f0c20580b318be00e420b802300da01f41db8d80882f12fc26080b90192105c6c54d3fa5f251042054d2b898612f4a214cfb986608b46d58d2b183a4a341138cda8933011c28c94550166317c89a937d050e146401584bf097a0dfc3d687a90e1e1fcc03381291a1234fc1a08249068633ec24c91ab033a368aa2ac51926d1514e298938d060215620acc1590de151462e4826ea89f18f42ae5341804a0192946c531008e1e8c9a090ed25195136203840516a1512e889824507f5511631186d68a9701642a544d583da1352869d0d304493bbea2282af05323bba2a5c54b073d51265728abf0bce2b8aa23c62908c14a2e191928aa88b3b1c14d8f60a5df145c97745d78bae174c36b5443a5f25104204440f881e51063e287a6a87f17342e586d6a5db076c1a3808d031509a633592ec815302a41344d239a46075aa1ec51b0ad950ee30f861d0a0550e62be8a76a86f1bb4a17464b8c42192aa1ac62128670e34879943183a20ff2229c10908d2114aa17c351145550b637286a6a85738ec14d8e4e88af40a483d82991ef510ae22b8057074101ae215848880d301ac0008068a7930b149e440f981f2025c0d554298af60f32a13c5470dad50965fe856ca8471bac26c41458882051421c48b99e3a0934770405380a60fda45bc8b71172008aa10c4ed09ee1682a0fc2511f1950761cd80538742014c1fd541b83b60d1c046818ea83315e42d0541786a6183ca0ac4b50d5d504e896885f2239211630786ae81cf000c00540e18a322112002c0e7000a0382a08c02706fd4fce28c93f2a7bf162c9ef53018c4a4c028bec2bf22f9465e1809196a4fb00ac607470180521c02661c513198547e633391f8a22f18b488b4c4b8cde312a1f5c4c307d503361b880cca4e749f49394d4985961a841684af597822eec2478a9894272bd46a48a12a81f09647a553d78dc21342810c59722760dda388c02f0e2139d672693d69ca7394c12c82531e9d394e73a824d1ca939367268e529e9b3eac8108eb89c9b096c12882571c99394e7a68e53049a39ca7a6c2591e99503629d85b2a8170e345ff54099f1a3a7c125900aa80f09141ec54058fe21e9a9fece4b049e3cc29fdd3fb0492095473a5205a40a4ff2a01d40327fd3ffe7bf824d1ffd500e7a582531ca15006809824d1f314ffe7c08e95049640027a6c25304b63d329f6d3ff27d948169028f5304a639629ffc25304b2375a9fed01d1d6a092c7d1532580ea4c929fdcf4f049e39529fcc255049239829fbce9b1f12092c8034db5849236d289fc24f1bad013e027913ea7eb14547d64f3b808e012479d53f38a22142c7d553f18a1a144c28c90b693fb0d4c4fe53ef8056447a7e7cfcf049a3eca3ddc5c30be10ee63dd83b880c3011c03053ed9b6a09346d95021849640829d4cdc1275237a2902c24d24094fae76481351ef544961f891249e2f3c5c09a9062a7d33e6c80a824921194f9e872814a9b2320dc0158d90a7cb092484c471180de092c38853e3806637329f0c51304154f7e288814ca43300ac60e92190e014f766fa824d1bb54f6e7fb824d1ee92e660ab8b98a4731e643b69238a7b33a7c12c8f8ca7af3a84806824b1f1d241e0ab848f120d2dd630a8b74a7ab07f40fd822ea7a703f416a53d1826e3be29e2c6030c994f0e1de83f8944f4b5c51341af849606ba9e0cadf08d628429dcc371074d4ed6069843c8d1b196c0aa868ca4b319640ab849108f51a3692c868ca76714843a151338a86))))) (q (q (q (ReplayFast.packedGroup 6 0xb948cb8bdd0a62040c0dd810b276216d41cd81ef2286299a1cdc49301be4e8c2ab41b58f061e4c0da4245892607748ab420d8fd21f520dfc6050bea140a0d9c53f073505c68b083c9041a130c26084bd179a136c0df8a9f048a12541ca8393092e153c26184bf097a2f3c48c8917082e13045e685df037206cc35a841d223a2dcc0b88a4f097617f42fc85f526022d445e98bd1039603741a292c720e62104245926682e3107448c891702e2121421a814882e305c40759188897712f426189171232140c2608bcd097e2f3c20e911d16e6153c20b85df0d761ad425d8bd1258e20e441d87831046465c13584f302e60e145c9826d16a2183c07f8bd308720cfc245868a89e7246448b8417091212148d6848b09460cc45e98b93067e1a2a25dc41d0976188494881cb222a15fc24444a5894e49c224bc3af09290e160b887be848b130c25e83c9074e2eb20dfc3c9098612fc25e8bcf094a06fc26084bd09860f245e68917097e2f3c0b48245070a079c0d4438582d2066463d9272848b079c0d241bf841a0f2426184bf097a05dc35d81b9036606fc0458ae713b60e142c583d709e6144c12682570f922e4c122831919e233943cd8719016e20dca0284968f93130425e84c3179a12fc3e48bce89e7130425e84c3179a12fc5e784f30f9319cc5ec44f3898612f45738177097e09142798cb11942324c1288c9d0336318c01a8497280a45aa279c4c3097a12fc5e781690f910e1625e84c30792083425f8bcf02d20e1427987c9a7964f240f381a689e7130c25e8ae7012a12fc5e78c4b19760f4c8f48b93048e324c1198b22870b08341e484c3097e12f45e784f302d2136c48c891709822f346258503070a0f4c3e3c41d09050e161e48d5b0a52130425e84c3179a2eb497c83930f4635b487c838489b7083426d84948ddf497c34544958792130c25e8bac879312541e484a124c91b9e25684d4892b0f2425f84c1097a12545ed82711771136e28e83ae892b1bbc1e4446f952e291406e8b4a87930f24250846e879311bc1e484db041a12fc25e842f0f921252237c3c909b612fc25e846f0f920f2410686e70b9e1252373c4db079211bc25f84bd0f9a1f1c490892315260ff40e883bf0dcd1f3610684bf097a147451847c789b612f425f846f1242248c1e4820d0f8e1f3423183f70b9e2a4a3e6c4db08de12fc25e83c90f930e345dc47c7841a14841eb446f87920ef420e846e8f8b0ef493143c98f8a136c25e84c1123a247c25f8bdb041a1f1c13483bd07ae1484549926107911f1e25f84bd09822f6c1de84bf097a13045ed847f071e2eca1e4c4170a060f2424347c589b6130425e84bf09422f6a3d9c38d09291dee1de83d689e717342e78bb6884705cc339832c86eb07ac1b343738b620e5c1fe437186e614841b842718d8e1b14a19420da2c209c43bd84f3074e0dd43d984f304e2083426084bd071a0e3c48e841708462a4c28183c907f6073425084868f831b1c1fb47bf82da008a3d9c271097a130c2608d6517991dee250843687870f0c253859d07ad13ce26184bd09e62eb235fc3c3264d13ce13884f3083a1afa373d4470a051afe26084bd176513ce13883bd04e21284237449588ba116c0e886d107f909c625e84bf09e624842618bcf09822f6c4918495041a1afc13892952862117235fc4f3097e12f45dc46838d8e193a2cdc6eb09b513ce24a84ad086d12568b0849489330e3c2d883fc892b12fc25e8bb9097a12fc49084c3179e13045ed8375041a09c494a83fd03a2511c87986d10c4a0fdc1df850288c70fdc1fc86d103a2118a23fc3f707f21b3492a446f8902120c366926088db05cc90a44178cd619bc2814415a84250f2205d2b90ada14fc1fe43b78a7a18942814387807602621b8c57b0a0509c626184bf098212f45ed838d179d08de1538cd6841b083411b837104e20e1c1e78d46870f148c6508505070e10541ea8c46870f1efc3a983d5188e00bc9a38d1684e3083411b837109de141426184bd1ab60e1c1db87490f82206c20485bb1aae147c65083d11a8e30cc2b887bf0ef6102c69781a1082e09346728a7723560c3418d8c731a063bbc13844179a2e0a94103440b84ae45a21dbd0ff18660f446a34387846e311c11b8d5b06e213c426184bd070e102c3e487150ea60edc28f8ca104b200bc8a48ca9266213cc143829918e633946978d03018e4e521dbc23706e212f4261838708161f1c3f18d571a9e130425e93a0870f08dc20b420d846e0dc46a9820d1aae0e1c623851b1ab6130c25e8417076e102a20bc0b318310e1e11b820d1aae146c1eb8237183208dc1b88d53041a355c28d8d5b0f9a352c33f851f194200a420b8387049a3394122831b1a060a649f087510fea336a1c3c07d1ab613bc26184bd070e0f345768ae708fe1b9c3534387897e13041de838715ba0e3457744179ab6130c25f84bd0d5e34bc12b8b0515da134c57f43b5871a0e9a1c3c4ef0a0a130c2608d4300921fb41c38ce50f6615cc126859a841b08dc1b88d530a0a130c25f84c1097a105c6ad85231942353c31a846d0fba1f943f087e321fe1d4c3e287f1102a102c24b83b5188e023410682a51a2d0ed626184bf07a6351c60083b4882f130c25e85bb08120ede3e387f319b508de1b88505076e08dc2378416846f14142378523195a) (ReplayFast.packedGroup 6 0xccc46b88cd120e044494243e78d22236432c86dd091e08040fd88550fde1a2c87785df07ce238c8cc88cd06920b321f3c3b10d22236425f820103fa07fc3768ce51a56193c19888cf0c261b440e6835d0d820fec1f388d48d2305cc804468f8d221acc34746b788d61ada659c6cb0d8a0d24659832c99eb1b8467a51498c2e041c3958787107a04fc8cb864301ae4b4289ac35522e10c660b086610632097c3b18798a253145401582d919b64c3c3ac510b865a0ca484fc5850fd935ee0b38d7b065d155e2ab83771043138c410501f978a2a5c2488bb8a02b00d48bb837e809f14dc0275009840207fc33983309ddf3dec83c824d1ff539f6119826d1fd512ce9ee8e1483db12cc0f64e538dca4f126dad3ed27511e363c6874a9b571b343554da78ad628523d7c4b50f5d36963768367038a36846d1c22b0f91368631182f8830f1c0c39881869b3f1b742684d9b813e482c9764d97869628aa6c9c1eb1b1f1ba41a6836699d700ac6754d8b8d961aaa6c4d3f927f9361e25a843e990f0cdc2478c869b0b1b845754d81a39e4f5a68bc34b1a2d35fe2f38d469af71b0c5154d79844a08ba6bbc34f23dd35c619f91b89adb070c1974d6b86520cac0e186c306cd35a68d091a69abf123c0ee86dd24ed35760f291870345356e23993c706f1355e2b586509aab03dc1654d538c120b323e0c7c106cd353e3628cf308b9352e311864e9a8f3e0c801824b1d2d350e2b587c89a7f1a9418a4d3b8a324d9a69cc2591f1134be01b851926fe0eea695c62305e934963a482d921da336a690c7a31915345e0b383289a23418c145903e9a1f40a414c907a9a0700a4289935899f71b748f04cf785ea0bcc3628cf3838a0d9a3f4c27305ea0bcc36587e892274a3460e490b8336026243ad3b910ea4ee4489840722c2242a678c43507bd33be152937c99d733bc0334ce58d961b0c327447588ea4c4a66dc5372755335636586a8997f0cf40de4a31896a0f5a4edca3113b532ee083835d24164a2265ac59325d532ce0e1836699634a6c04c4cad8b264ffa654cdb91b6a36ca653cfa91ed60a3c7be4ca184e60b3264ec11b08b907b60f694229927072c0e281a68d631ac484f9009049a3e2a358cc930d623e9a649c24904ae407a643c15503ba1b842328aeb0ffa1fe43fd883d0f261ccc4098189051a0a6c0684c8583ce0d440d34c8383c22184966919698f33e7483582a31e3d31ce63982ab13b531ce6398ed1052a3b02639c293055a3dc2303c6070ca1318e34b942098b72b540858aca98af02141e64c55894249ca629c5770af21b5a0a0c46b020e0c040a04c4da6c249fa623c345274d30ee152829d213530de31192de95d325fc5748b00986713bc99b4c2f81a64472615c2a326f930a636886c70ca50f2e05583ca8bff4fc49f98f9b0a0e3e622f9c5f30bfe140a613cd112189308637687c8983f357450c4c198dd24e3a605c19b25c9301e9e5865098070e8c27b83cc973b36244f8430f8a1614c4674423d861e2e7411e43cb87960fea600d16112f929462018a5097b3188422f4bd1837e192a5e6d16d0b79087e2e1828f043d2ece8e58004824b18b409245358a6a30725d6c1eb22011f7684287dd1d2d2d46338833095ff14c49a94aef82764cea576c0472629161e043858704852b9e27c84f10ad92b7687c939294630a6415582af1dd9276e4ed8297055240f24edcf1505223bda491c62323fd062e0aa833f0315063e248818e86eb1bb41ba491f847e02aca25491da302184248cc29104aa490a44bc26d20492046264923c8feb48ec142442582da109424147f18a4204ca39ec35d020e1cf23f4c1cb06591f96370932e84f319b413c47e18cd245c23eec2532005042e19c810a8fab1bb451544ab82d247e4255910b07a606a23e6c23f00fe4d523e4c6230ca5030606094508f7f1434103477d8ac2159c281475d9cba092473e408f80620dfc3ae808e8d770f64a1483e08d6b13ec27a856c8b8f096c72845b58a164fd2279c4f709de15b226dc62305ed130e92081a2892f394c80a8f9b04963aaa1cdc5132252330a137c5310aad087e29882d90ab220448768773043e002413740719852125c0058d55183a1e9487887ad0e1e1e8c87690f90a1601c46598093004e0e6c400806700ba514c69244bb81c6225c033449780e208b4659404f83ea013a038c0711aa912562028ae6890b20b421b43c9816606ba038c07126ed0e6e26484cb008e01242e342e5906e1eb438a915280e307cc1cd8d5506d200dc28c8c29090a35e424a8c550792024403882e5106e125c8ec4495892a12141eb4497808e039c1158cd4892b4a742428d791852355428c803706d207cc26484cb19e6092412580750aea34ec62a83b9106e0f943d187ad1ad21c3c26b8cd5008e4df403386f1050e04a406c8d09190912162258cf3049a092c6d083d318a90f261cd8259049609546d08cf31a7615f43508314873736941cd83c887730ee497c43c9a6fa35521cdc2a51a490c5628d85a085cb02f405d8d0f14663612159c6dd244106d601b80351d81042e17f826d0c2e196c36c85e7036a1df441c8849056a0acc32086890a0e042c3cb8317062a06e412693b10b6a14ac0198d6a8217179c32d86d904da0bfc0da88490d121a2c245861710721904283877d056a0acc01980d70f0e)) (q (ReplayFast.packedGroup 6 0x234195886f05b209b43f7886c911b2254249888c912b229424688a6911b1244490488989224a2243ec8f30ed6240a171c2e3038121de2d4886b8db622ba3b5c20103fa34aa0a7c2b5040213d427f81ff0656053c3b588f510d6345c47985a11166164c19e8233201921ae0a7876b065622840fd84f5003e13fc0ff80150b42026445983471ce91dae0a7820103f645cc3b58889111a0b2c16680d70bbe21ac43f8895126224ac0ef8107060211ac36c930490d707ec100876b0596222407e888d22e6053c27a801f09fe07fc00a85a101321ca473a8347240a21f444e476b90d61dac477486b8a02080401081fb09ea007c27f81ff002a435430886ed06ea28ac1b3810103860ca42d0809910d639d496582fd11151dae8b9886d080e23b20a7c885065623e44668501040207ec27a8933029e223430890d511e10cae10081fd19ed053e44c81df119a24d415a809f029e24143b588ca829f1b7c15a85a906be08040ff869106560ca44948657029e12fc6ac476b9132233449a830103be1b7c15a81fb046645bc3b58787232e09b4478914922e621dc49648cd840200840fe81ff002a1bb41ba888914560d9c695889911e222b408081c311f2037419482fd10d63be2457cbcd250d22ae451808d10e1227610081ff068e0cf447f8d17114d225e0f591a6911b08040fd8d54911308040fd8d5290fb222423588aa90ef2264235893490d721ac45888e9067a23c2435c86b06720d0c45a486b91960cd448248558c02194241dcecf051a3dba3c2c1fb03fa0b4a3bfc20103fa040c17082f311651ace359887c8e77101c20289168e5321a420388be8d67100443b4641896e03f422044c184963fd21f3c24b1bed0b4e2b5822e856b22bc26088cf0e76223416981fb03fa1ca447186170602215415a88cd06a6239436c83e7107619042a7822e87cf215415a88cd06a623941f388d10cb61acc169882319610ad642a84c1119e1cec446872911c60c0435982d307ce2344136810b232e23943c283550efe227406e82b490ab1304467873b111a1ca447183010d660f9c46882010fde225c46647ef840207ec27a84ff03fe0b347b98ff50c1e09342d0905a8e53130446786b30402007c0fe80150dda21ac3948a2b113a02640468e651d160b64741472990d607f446f84c1119e1cec446820109ea007c27f80150e520bf44668353286e23942d0889d0132164c0468e6b05b23a1a394c1fb0982233c1f388d104021ca4466826d10aa3d72394c1fb11be13d400f84ff03fe00541a9943711ca168404c8cac89831cec446820103fa049446b81090d660f9c468802103f607fc00a8d2b05ea0bcc47186130d8a1b440e281d108d20d9c26088e525360d4c44e8101119a22bc0aa80dd06063b0c394824b1db9130647186b305a60f9c468865b0db2237c2608689115d130639d888d09820f9c468835b109e21243eb880708a6169c1c083fd11a91cee10081fd0e7646d4467473b83d61acc16983e711a21cec46c88cd185a1fbc472889d115e196c0aa886b11b61ce44298cb191be1a2636d85930d11236e04692ed1996122ca1188da91b31cec1ba83e711a209b4169820103f6007c27f81ff002a22bc46f88551ee23d244f68f6f0b26094c4728cb11c9d215646f88af05a6080427a801f09fe07fc00a8855054632d446c85a113da4a6c7f9809904963a2265ac8af0402007c0ff824d0b26096476d88e51cde4a6c92b48d98402007c0ff8ef51fe2092c49b8e8690ab080427f81ff20623fac4f6824d205d1cee35982d307ce2344280820103f607fc4719311119a09b417f9031204a3fac7ae91790e7640ba3f7c20103f603c41a882ca8e77093445746b386660f9c468820103f61cec46682cd0596183c472833f10a90b4e35983330bbe0f9c468820103f61fbc46682d3115e0cec42ac0fd11391fbe359873b87ce234419a88ae8d671cec46686b311ca179c47183e711a208040fd84f509fe07f469588cf04da22bc46f85a10b2640bc1528f6e8d671acc94d889c8e771acc44e85df040207ec1a880fd05a51ace2ef820103f61acc47287ef0e7623323f7c855111a1fbc471817700420054143830301ba0404469c20103f63bac14c8ec290ab1fbc47186b311ca05dc1f388d1040207ec00f81fd03fe005461688cd236a233c45782ff04da3d747f5824b01323a023f7c5df0ca215ac469473b86a60b32359c3e711a21acc3f7888d03b2236406b88af0e7635c439c885310aa237a46cc5df07ce234410081fb03fa34ac16888cf119a0bf413680dd1dd51fbe35986770bbe1fba42ac6db19691fbe1ba83e702ee0d6410081fb0fdd1ace2ef820103f6238c2f388cd0d6622343f7c0f705a11ace359873b89261fba359c1d911c60f9c468820103f60b4406b8d710e661fec43087ee87cf08040ff83e7069235aa1f3c20103fe35ac466820103fe345c44e869111b2055c010801506660d3447284910d662234080928901ba1cc439d87e7233e104442a85df1abe0f9c46d4d5f895a10ea42ac69111b208040ff8d17113a357c3f746b3919a1acc3f7d16111b51ace1a688e5066608040ff8d17113a1a4446c87ef0bbe179c47186b307cd1fbe1a688e5040207fc68b889d0d2223641998d5f01ae0522359c78b0e7608040fe81ff0dda3394695864f0656233c30986211966) (ReplayFast.packedGroup 6 0x7b617186c083730b5c00d85e912120ad4280820109ea13fc0fe84fb03fe1dac464812505ea0bcc11986cb03960cc443e401b8bd20184359814f06660ad4280820109ea007c27f81fd09f607fc00a801b05ae34ac17a82f312621b2c0e5833110fa23243f781b9124e30e404c401b8bd2053c27a801f09fe005400d82fd116607b443e834b069a02642d0880c83db006c17e88b311ea04a44848287029e0ad410081ff046606e44378d09051e0a9c76d401b8bd2242415a820103f607fc0f682df0e52006c461825d11e91ca615a820103f607fc445825d111d0b7e15a8501040207ec27a84ff09f607fc47b88c904bb09b4119886f054a3d2200dc9090036153c328401b8f0a07b40308287029e007c00a801b122a0d5404c81b9029e0d5444c84af029106e60308909029e0ccc15a8233101a45bc437858b0ed20a9412e401b856a16a436d801b104a1d9c8b78233116609b40dc401b8db60ad42d480210036007c00a85bd0b2622da0dcc65b029e0ccc15a87670f2620fc18b82df03722eba0f6c72903da21ee2f482b500c2027c484814f06be231c46188b51d060d8c2d4834b069a12fc44d88cb03b6055c36d865924d222ec195c6210c9d07b62f4814f06c607b46cb89030f0a23ea0f6c5e900c2053c27a801f09fe005404c880d0b420d344818901112207b4195480d840207ec0ff880d054a0a3c72788799e92094c7b7480d921207ec437880d049621ce1298fae901b242410088731d111ca62f480611212053c27a801f09fe005443e8879101a245c1a5834d0e5202642d08ebc90f3018410081fb054a0a3c1538ec110ca393c4598729829e02341a588a08bd301840a782b5040207ec0ff872905fe0c0c1b1880d10f2179c152828f054e3d24760823310ca21ec2f48e4f011a228243cc72905fe0c0c406814f06c6242415a81fb09ea007c27f81ff002a21bc119887b122e23cc6cb834d27aa02642d08879275121ee10081fd03fe0bd48da82f30d964bcc448487992121ca4437830305fe053c15a820109fe07f4406823310f20c541a688f3236a224243cc72905fe0c0c406890910de018410081fb016621cc7b8824d20a121ce48481fb051a0a2c76888651cbd21be10081fb03fe3fcc1458f5a901b08040fe88b3236a222a394c80d118645843944865829e007c00a890a901b24240a7820103f6007c0ff8015101a40c47c18d47052e02640cd8f06901b0ad4484814f024a08cc1b181fb09ea007c27f80150bce115c2f480991ca2238c455834d0b4117a60a78d9706aa241222bc909024a053c100801f002a092c14c82af1d02242c4694125840207ec0ff8feb1e960a648014061829e0ccc15a835f040207f40ff887f0b5221cc44086df00c221ec25f812510de0bd417986130d96072c19888710cc20584434880d24490496030887b10fe21cc44086df056a16a4484814f066607ec00f81ff002a0bfc30b921110e221a41a5834d013235fc442406190e622043488871121208040fd81fd00c22194739830310de049443c846908ad018648482b5040207ec0fe81ff025246d443782ff04da40c47f58fbd1eba17a411980611c0121ce3c288729ce709b415a820103fe219417e8feb046621a2444c1571111246e2568440921f39cc4614909921e166c3c28908921f0a1c0a7850109ea45e430886a3029e007c00a83e106aa0262484c90f10e6101c48446b39d0e1acc48d4fed840207ec7688ef705163c1a48dc91b080645844954e8790fe1ace8b086b29d0722d434888bc8e7708cc91c92d88d671cec3594e73846624025cdc057173539862b2855f0a0536b6248941a93fb1ba44fe4d639f220a6c7af44ab83ce1ba41aa84aa9abf02b401140f5a4ca03d2312c45b17fe1894140400180020024071441b817a106a2aec659091a201c3fc8d9e8ab7157426e855a9ab3009c9b84d558a86509a10ec7b7043921d61a19198884f109c2e880d48be721d42f94bd190ea2f423bec8750ef906fe43a81be882f21d420b43b790ea0eda1c2c8750709130e43a84c29aa721d49204d1790ea50ea67dc875242d331643a93e6944f21d45134cb590ea4a5202dc87500b52d3e43a8b4e952721d45494ba990ea2ea2075c87501d532c643a8cc481eb21d407a4cad90ea49b2639c87522c92f3643a9126823b21d408e493590ea4392499c87521cd008e43a80228a0721d428146ff8dfe26aa496d42b1cbd24a612682591cc1245e0a788f311ea0d3448b49219c96094c79849178b2623e2472cfbb049639aa471c1fb03fe500a46fcfcf1e69236e25b83e091b300c41bc48af83ba22ba46bc1dd19f523561998c7291a3199c6d648cf8a1a4d1a2dac5190b6905b6286863a80d705b40354269894209a2466c07b25150f2e2d783ca801b12fc006467d8cfa1102346c33f0d1922be36e90fc914f0bfc6b148a5868a441a430c1d910c11b562a286d48b2f14442cb489d856a23a411988b08fdf058493d432b880e23fa0a7c32b2536053a257c021002a12bc080432ba2e62264195820103fe053c8db82b5046623fc10081ff029e46dc15a82330fdd0cae195889990d2225645f84071185219e14c85c325dd0cae10081ff029e46dc19588ff040207fc0a791b70fdf21c420389008657007c00a80990656229c433840711510cae10081fd03fe0cec7da8fed1ce6))) (q (q (ReplayFast.packedGroup 6 0x72469180a5267630520d9c6d30d92132426281cf03aa074c0e484791a4606cc0a392bb0c9e182496f8c6f0916131c5a4822d19360a5c3cb8cfe836706cc23c8d1b039e07540e981c91a4608ac66386d305f21b243ca864f0866437468f8cff0f33110c35c932125e91e5623c81cf03aa074c0e487b91a4511e611587950f321e74369847925be1ee223cc4c5098e11e40798a43148a123452547b983a6131426481c902964aea3cec6d303a60be436484c5099204a495d864f25be182426284c9098e2d2417e8b6f08ce2db23ccc7950f3204e409d8c088f331b4c36484c9098a1e540e481d3028e4aec327860925be122c2638a65045a1e64632828d0f2e325a3ccc48b0392131436984c903a6051c95d92df098e1b24327860914ca0a8c1458c6b0f2f4efc21c479583a61b2426281c9098e1e540a38c7f0f2e08b465782a309f62804a178a648f2f1e5c1168cae8f2f1b4c3ca8c7f0392074c1158cd30366359c17c86c900660a8c3cb85f90c1e0d9c1a686a104fe36546868d2527c11e5e24584408f2b08b411586d303a60be4657876b1b320a9428b921b1aa11e160ea81d30392073c691876b195d1dfe304864e8ed743743b4cd511a1a1464145921a89f707540e981c9039e13ea3a2c4c9098e132c00b801908fb11f41e641b38992132c0d947298a16201237ec03517651af614b921a8d77158c28146b988861bf2359c48b098e132c29f9163002e1aea23cc4c5098e407c23c848f091a2a7232fc51506ee1ea4407865f18261ee4881921b02520a1c1558d091a01197e32f867706291a4624584371466110466e8cc11ac230d468985192206486c0948287052234246a0465f8a2e0a643dd462589160f5a2f5c5c10b8617ac655461b891610ea2f5ca33192d17a64b58963091a25922f1c5250ba216de140801321d514066098c1d1a0913ee6918c25026a31fa269c00b1226039a25ec515103d12be16184ae8153204c92d80a8895f48dc28f8684890b1e54912445781fa321202ec04700b911461298cbc87bb060c69b4313890a1102173c70d1ab10b8e284850d19810b865198d0485bf12d430091ae85bb36247da8e6504963cda16dc61b08a10ad6659932905ee1b0c679425d8dba12f48c5884f109220f440385b70c7d08f675e824b204508e62ce859f1a2d07ee2e1850f0d0215cc2f888310f7a1dcc11e41bd815602b407541b9818e302a08fc625023e11720b9c1730ce64af41968587003706b423640158036053c0dc8015110a0d4c43640158372006c15a835f029e080400f81fd03fe005404f81bd116223c41a68355113a23a444f809902aa076c04681fb1cde31040e08e7102060b6c17988e6837b053c1a981b9029e06f40ed8238837b06e40a781bd069224120dec1b91196053c0de815504730d4445641bd856a08cc04f81fb02e20ad41af820103fa070408181bd05e623e20dec1fd03fe06f416d82e11f6507ee15a8233029e0ccc3b7879b03e3099c35c9224837b053c19982b506be08040fe81ff06263ec43cd81c105ba3faa0dcc1b910fe21a42c986db056a16a400d886d029e0ccc1a4835110e207c40de41b980361acc0a78333056a06e41a8834b11de22c447487ef080e23ac26988ec8373006c359814f056a07c411c834903721b6c46188a91202076c04692d924ba062a0dcc2b503720974269889503f622a4480892b011a4b6492e919283f7053c19982b50b52164c20381bd11fd06e615a809f029e0ccc1af84bf0cb20b7c461889b116a16a40ed815705c6204c0dc87670e061dfc41f41b9829e0ccc10081fb0e6206e2171c14f066608040fd879b0f261ce40dcc8490312462c06b81b885bf0ad416f8dad02ae164c976890124a61cc216fc14f06660ad445487ef114509760a78333056a249447e88bd0b52164c0de42398cee053c47788b106b2227c36d85930d2236b447541f1803e005404c86770d6613d427f848b03de22341de85a107b906ee20e83a08373177c16841259e6a3f4414c8fbc80c3394474b82991d01006e00d8909029e0ad403081b9024a230c1738233069a24020dcc061003624240a782b506c6365c487812480c306e400d8909029e08040fd836300c2365c1aa81bb20623e0c257829710ca3fb20ddc01b040207ec0dd886511a60a6c1578f5c837713d427f85a11212006c09281b9056a08040fd81f103fa0b8c45988b510c6232c13682390bc617ac7ae8e811f7a40bc10c92d3198501860a782b50b5206e400d8061121207ec00f801501320b7c173834d095e06ec45a88ab08ae39420ddc125056a08040fd81f103fa08cc11c825d1166218c44d81e304da05547ae8e811f7a06ec01785170432197c3a244af840207ec0ff90311a8e22cc13688b485cf007c00a80991212006c0928287029e07ec27a84ff0b420d6418682e71f06421474b939122ce330a173c287029e0d6418684f509fe168400f8015013206e400d82e310f622ca16fc01f002a02640dc801b121213d427f81ff0dc61b6c12e82df0b42232c3ee82e388ae238a16fc01f002a02644848287029e08040fd81ff069a22d447f88ab1a8e115c257892c84bb0494143814f056a08040fd830d04660d6445988bf04da12bc8188f5d03db0abc77541bb856a027c0a7833306be0c5c3cb879b0f321e743c3876d107e07b40dd86bd05cd) (ReplayFast.packedGroup 6 0x1b2426481c90da604cc32784430c72052c606813b14b50c4e17180e5054a212c0998d610a3200dc1bf87ad0e1e2bbc61a42e381ca039c28e80b900e210bc14381d30992072426580c107ba051c35182e309ae0e0c63f8c7d18ca31dc604828b088604ec1898c6a8707039407380c1017201c41ee86a30392074c0a3851d085e0a1c26482a3051a32bc655892f192e029422183138e8615ac52042e398ce0a8c64840e5850e02e403881d30da6085417c80e5037210bc17182a30516104c63f8c7d18d61744140801918ea1f7428c803718ee4d0c35c42e38da6074c10a82f901ca0f7405c807103721a8c2178287195e32ac6328139051a325c2e8828100320b8c28e87dd0e863294318838285c703946328ca3006a32bc005839d0c7a337a0dcc1b919820a9c63241b985460a9464740e58da6030436481330c9e1b4c0e9821505f203043cb80e505c60c4c9e680c10f2e325c66082a1193e0a1c940831b192a031c14084fd03720d3461e831508a10e0e35c87b508e10c4e0e984c5099207240a58a1285c70a1c152829d1a263504940831b19fa0b8c9bb8d6085c702e4038824d049636bc1ea8c6081cb074c060879701ae0a1c0e4809101ca0a9414e8c611a263504170c14b0371039606b8091017201c40e981c9187a325c01c819d029630c2060c0b9086a01c205cc0b901ca030407382150d0a08ba072c48b01ca10da099cd99054a32ba072c0c101721a1407281330f2e0a1c06b809105c204a451980c921aa302c621413381ca030405c86850916326c6968437053214d2072c0c100162ef405c86850916039464d8d2d1a320c4c2df84bc81cb02e4060800b177a1a14171839d09160c4c2df8559018202e4342800b05c6205c40a87ab101e0ddc66b8d6081730b840608413017204e427d40b98182104c005848b0992131c68c850b087211040a28a33002602e467f80e50d7a326a072c52502661b4c0e980c101ce085417c800b1a3232dc3d68723006a34540c180e5050e0a4c2f18cfe85c30e0c26980c100160b846668cff01ae131c26493bf0cbd0b861c186d303a6030417080e7042a0be400584d30a1a07cc1ce8413012210cc86e8c451a32347c67f836900c634bc2e487a30aaa34721c1c6d303a6030417080e7042a0be400584d3073a0e0c209861b21ba1da431e83bb13560a2c682803719bd0eee17084c5098e183c07b92f087071b4c0e980c105c2039c10a82f90016134c286863b05464bf43a880b90e420e0c22483bb0ba2112a170c0c10016134c286848b0e9a1d1406b82a3199a10fc90d82e08e8b1d3426980c10916132426384130eae0a9414587451a251d5e060800b09a61d3436986c90c9a143426284c72436358431b89ab01ee03f45038a63091e29a23a6c0c10016134c2868d191a5a00dc03187ad0ea61d3498e8cfe8e9b122c3a64745a77e10da29aca3319fd134e2698c1b09a6030429a80350126303229ac4d3181a0304005850b06fe1eb439184d309161a14049853501ce10fc3a28a33182514d606086850916085429a84408e8b02ec071828d053634b229ac6d303a60be406080930016142c1bf87ad0e46134c29a818103061d143ab80bb01c60a3460a47579a024f2462147458da6074c17c82bf0bc51a461408013042514d606f8005017202ec05e828707064ce4685450185364702269c0c10a02024c29a8ca30056134a29ac0c100161a442808413073a074c36980290a1a134c29a8215008e0be403392e70e1e358440c93530ed514d652480e700924b9c6b044d38182002c348839d09a6307429a91030f5a18dc3a246918182002c68c8c1d0056440c3d686910bd91d1642586918e1e4cea30dc0c10d921b4c329450181ae1a4430d8a330182002c2808d1919fe142c05d901506fa06040c1829b052e311468a8d2d2792326a280c0d70d22186c51980270182002c02e870b0e1e1c7c3d685010d6702ec14680e280bb009c033812b00b9186e060861b1a3e134c6a6469181ae104432fc48b087118966968c8f026a30d223cc479006a00ac604447998ea009c60d444b90ae02e422482bb05010f761ee844b18de0a74638444b85460aa468a43dd9936319414f8c9e8777215c00280bd07b906ce655934d18c903060e984c90da6132c1dd8479100a06cc26b87dd05f201042258625086608b432f86910d6600dc97c87a30ee61d146118c1301821d5a3a2d3150f091ace6a88c1b027600a403346918e0e1c3c3b987ad25f229246828d4d01830b6414580c08c4b11e41dd8625045a197e6578ca3125e16e4606462583661f7424584370e8a189418984fd100a1b4c0e984c90996135c17c844b00821acc23c83bb04061a4432f8d512696306a225c48b0992131c225480588f20eec24584c9098e051421c80b9003228cc3ee8d4518ee341c14687bb1acd1f7626484cb0f291eee09c87b9806a113622687a08f3b04e41be4797851e0a2c66043bb877611e61c081b3874e06ca1ddc4790916074c26486d3098e132c68d84d705f20eec67f844ba77e437421b43bb9a32346c3598c150896347424583d700560de43d187cb08f209ac1dd8d1f086620b469684fd0cbe08b464d444b88960f4c6708d29045a4dec64d44798916132426384cb028a006423c8d1b0f2b14fc1d144799a3231bc3d087ad0e1e00d40e781d503a6)) (q (ReplayFast.packedGroup 6 0xc63940c18006445205ec003220902e600186d6814b000c0eb40939a2e193a038cf6905b23d0202ec0030322349a006c00303fa1a4c34c859d2352140a005c5d11ea9000e05e8c1b017a309405280b900e2000c61a8639012610c40064003801600dc05e80a5184a000c05c8071085e308c96787ad0e461de402e4093817a30d461185c1012502f606080a5017a002c001813b26fa3584052800b00064df428b92e70eaa012452440c18016000c9be8d50817b002c001937d1aa202e4038842f014a002c014800301824df40018d4d017a31d4385871f0ef102f65768aef1491002e00580b900e202f463284350016303465780a5000633042f5863927de328a05ec00b181a32bc05c807101ae02f42178a330392330205ec00b181a0294657813b1946009c06b8003195606cc05e91c90b721c6c26f813307d9024e0058c0d183600dc073400d801630342ef8c1b006e4b3c3d4880f0f461dcc3d68bfb181210f420880e50b86024c073800d14a5072664b8c65194604dc04941b9805248d2071c465135502960058c9b00064df468c402d8b262f7a005c02d039e075400581d3039206e468f8d23182a000c01380a5017a038c38e840d2676356402385ec837306e40058d2d017201c40ea81d30392073c2188a3318de33fc6918d19014a024e28a8500809b170c16c883521ea08da005c04d279a06e436481c90da6131c1b3834906660b0c116800b0c9a024c0fb8229014a13ea114c951144a298c50d8a3d0fde29b20fbc1b9177901369e681b90006074c36486d3045a089c005864d0d0a0be402689ab21f611e431b8553186a3584946837e837302e4038842f000610d40dc8c151812306c61181f7184906e605c8071086a11e4217800303aa074c0e481cf0372347c68c8d2318de029405e844c837302e4038843508f210bc0dc8c7d1a9a360c1148aed02561dda114c70f0f5a1e820dcc0b900e210d423c81c903a6051c00181b90452011c2dc8c7f09f602f425d42298392074c05c8071086a051c23c81b90992132c170824704521c1c3878c6721f21eb426b837f18ee137422192fe85c30dbc00180b900e231fc27d8a4d017a0df402480e309c2137c26e85110e36365487c87cb0de20f3c1c4841b076635d2123c1c903a602e40388435028e06e426484cb0452319c26b8aef18ed08a600181f7817a1eea0dcc0b900e210d40018c751aa204d43bc871b0e3a1f2c20687df15da292423882e90e120afc682418584f2140a073c0031836447c61a40e58992131c60993bf1845024601492cf229a0102031c25926ed017621a8c08808300a49b2400380ba039469680031a2a0aac1568040800701740018cff01ca34b40488c9b055e31bc0638063050e02e403881d30da6061417c828109fa039c69f8d2881cf01740728d2d0122326c1578c6f050e1b4c0018cff03a6061417c9281061a072468c80e719c21d6c1708c44830b08ac03140e780ba0394696809119360abc637800319fe0a1c0e986d306364a0440482f909fa0902048c22d00c7017426384c9000633fc9df8d1f01ca34b42e0836f050e02e4038800b073a14240738063193645ec622809119c207dc0c28d29079e34742ba8d190e8e34820c2c05d01ca34b41ce84c70992000c67f93bf1a3e17041b7818504a615cc40d8cce81230c6c8758011047d018e02e80e51a5a002c284839d098e13240018cff277e347c2e0836f017201c40f982af0122311468c81b907a234a403182291a39039e072805d1a5a000c67f80b900e2039c3528527017201c43528d2909de002c1ce84c709924efc68f85c106de024c68c91230f460614670831b22560074123422989d21e8a073c00b00ba02e403880e70126148c6948d19096e0e7402e84c70992000c67f93bf1a3e039469685c106de0a1c89187a3030a05fc67040e780ba03946968c9b055e024462281b90a4d039602e800319fe0a1c05c807103a61b4c2e880e501ce085417c90dd04fe08a41ee8c9b0d460c6c67083830a4234649bd8d2887071b2436986530e8508a602e800319fe174414386d303a60394073821505f21a42072c05d000633fc14380b900e2147407284b50e85039602e84c70992000c67f93bf1a3e030463781cf03aa074c0e48d230c6234641168c9b0a32305405294110f521f8c23891030bd9000e02e800305260a44020cc9b005b08b4049400380ba34540728297053601740ea81d30392073c6968c9b0006002c691802d0452331a016c05d182a02e4038842f1a3e011c01687991a3500b602e8c15279231143ee8d19001e1fc405993631a51000e02e80b900e20a6c696842f1a3e0a5c64d81d503a607240e78003005a346c3cc8d22805b01749e48c45005a14942a7805d017201c4351828703aa074c36484c90392073c36984cb1a46194c30884f91a320e8c285837f182a0294020933f0f590b8e4a6894908ca2542072c05d01ca31bc02e82e3095e326a189c00f24d50b8e14c80b900e210d402e8d2c837302e41ea807081cb345402ec0e5045a0394005868501260a9c0dc80e71ac232dc3d6870f0c4a017461a41b981ca024c153800b037235844898c3483731b4c0728093051a002c05c80710d92072432983670d4645f460989131a0904ce6558443125d039617181b9017201c41898cc101ca24bc2188cab03a6) (q (ReplayFast.packedGroup 6 0x2b1c19f8abc8f9b0aac92141a3838a068a1bdc4cd06f500362cf800c809b0a9c02641fb852a07ea261c14f09850d5e1ab87cc911b1764519466f8dbe2232335c1dd21c1104e337841287771ba41dd406b8cd601aa57bc1db1b352bbe0ec8cba95830d2c6bd47e586ba1f921cdc25907352a9e15482ab1e0d206e0ec881a952b055494447698ed207f41794489891210c42634a6585e60be4100848694c74b5c67d4a5b83ee117a458ca2d14d228e44588a6a94a717cc32744e5803a05bc2724a4d966e2c4459a8b0d02162c5a3bcc7791789292e213928e949313f42c288b70171290e499845e948309ac6274a3da0c64ddc7bd47b58f6a02e2457c33f115d28de68b871b0d2602e2519c31f04fd28767c49243210d276e5ff893092c71b34356493194222b7c2338ada925f4f0457140e39586038c560492d9c32414c09a8f08889b407c2268a9d091e2efa495d0551ef6095474749279d323e141259004924b4df47c840898396022408e44c19d1613047b94917a7ee245c73c82491cb1245e12782551ea5245636e915c921f124c159490b9fee3a341258f749213092c80848fd91fa095c47e824d201523d647a8de891d323a47a249058a6235f49c648ed91da093412b8fb491eb23d46ff49039fea3dcc126905a91cb23947a2440f881e322a480c24d04b239ea47fc8ff1bae09446ee48ff849a095c6fb48fda83e3d5a47dc2bb0e851d7673a875d049e09547ac48f99cb212f474d48f79ce20944745488f911e331247ac2491c4123ce9f2901c91e30e5401148ef88d628723d8c5750f6123b679882511e6d19fe288867f20411ec603a83e50f62305a475d0010492416a474cfbb04923f5a473cde1049a37ea1b5c58523a5013e1b5804e8977426425d8fa291c736dc6ed82591c29234e12a8e949197095c12c8e8a9193096483448c79cb6094c7ab48c3847e1d1c17448bf917e096c1279000917f416c1298ff4917b4ffc45e8253281d22f6728824d1ce122ee08d862e916f14f431748b58bb20b32459c621024d22c60858a34915b077c4b248ab845224da454c139114704ec6e248a18af60fea44fc1d107f51da624382f68eaf1da43ab47778eee274a44ec2fd16fd226e1808303168122661df8588912b146c431489194424e6459a488f80720522446c6e10db22fd2445ca3714de29b40858a3a910b145428c93df1f5d220628e8695046d1dce198866d0ee521fe28e81d70c211a5e28d943d28421a7434b823686f70dec249848d154d1a0e36886828c5b18b45a7487d8cda19c43be487b985e44b2438c53f288d21be077802290db19b419848578d96215a3a2c74505d121a631b901290cb1a84290886386de168242dd1bd0c9a188c11248138b0a204a42bc589090d212e985843e906b19cc6ce482d8c6e3d6a412c5211866168240fc59f0b3a121a3a3c0170e8d206e06e9208902b4c6c89691f690270c8c8e9481187820fea35bc1e10d6d1de65c58b6f0ef22d2a406c23f23a6004427790ea900b3acc31b8eb68feb023454247f18d8a2d3a3efc00307411f7607381d48f9b1a943e6429b9f063d7414d8ec28e9b3e043a68f04823f06b408f47cd838e07349e747bb8af219b428147b5902218a42814797945a0c045a047778eee267a3c2d0b120c640fc856821f1fb51de60858bc28eef257c4ec8945188e275a3b9c6710a051af635e8dd1027238ca3b5d0d1184d1da67228db1027236f23adcead0c6e3aa23abce451b6d18ae74786351d25121e31586270a050b8e4f182e2870b0e1424345838b0602e23a6c297205d1d1e00e81268e8b0c84052471f8d2e1a7405c46b98d721a4609d86908e171c2c38f90a50c72425a38fc6370c7a426a38ec637211d1c6e68b864c8e17417482c863520a9087e31b8509043d1c2635e90788ddf3b8409a8ff68daf01ec885823e8da701e404c46c9980e05222aac5551d3d1afe07285a08d7b04ec09a8f268d73372c09c8e1a8d2304d478746859c1a4f4482a465f9bfa04d47714185829e08440c24625839a071c0d3461b8d961b0c32645ed8a3a17448d645eba0ba0abc77c40e59a2e03922f1c69903ad175e4af834713b117262858ce88b7f142c9d68c8a8b734c345d44559854e3e422aac6371d45154e72d86371cbd14d606380228a03055c32c86ee89f72f3435344e9882e1202270c2a3054e3e9226fc57d24991376017939a89a706fc04944cb83920a02238c47109963abc12590188997093412c8e76879b160c1e644c981ee0b3a263c417090d0db62b8836d0a1e17048a79146898b217c8f493be897b095c25dc2551d6912be376864e88f30a5c151902888e3395c7cf82531ea111461268f76889b124c2468a9482d705bc0b580228897193c30e828088930464052444393b6358c76242b584e60d2415a441ba35a15f41ed4413883a1afa206c05500a202921f6c40112990b9601582e487bb142487443bb8cd20d3435543b38cb60cfc122439d8c42194a1c4c389073a04ec09b8ec2873b376c09c8dc287134fac6f2400380062e6a1c1c0031aa90df60018c4c86df000c62942e980061f32170c0030fe9091e0018af6846f000ca12422980064d820fbc0030bad075e001943e83ab000c86941d3800651120e7c00317f90726001923a819b000c06641b380064ad2099c00310b5039e00191a881cb) (ReplayFast.packedGroup 6 0x35b62be91be9ac32b144b7840715852b6619b834515b1342e0638d311a1609f24aacd1507f520b620389548aa7154c9be93fb0e3b1c7484545538aa620b41278d611f2120b64168f5688b311640524d67845a0eba663c1e1198d09fe140827f019e46726b1c22d0751356e746937d1ca11ec67e58ff720c21ec482f43dd8c6e0f7256ecf8326ee41aa553cf8b054a42822f5cadd0f450ab615685599ab617ac2ac8ec48bd70a8414f8ed0855b17ac5538f83055a3b0a6b0c6371f19357e86c90568f771eec1974d5b85460a741528f149ab308ac8dd82249aab121c5134d019a024b02667cccf05e5354684090750c6a41f26a7c22b222d35361d4931b045d35165a9827c9a8344cc22d4d39a4c248ba26cc3f707f21b1c26c438f871e16c41fb499f933e2d32446c88d26b61f7269bcd1519b72a4c1fd41a59ae606920dec1bd07f92fee6098bfa8b6b336c2da8f9d0a123e62697d08926fa3e2a68dcd1b13412cfe68a83fc9023008c68a88109657185c59f4a25886e349c2164a1f8e46001226cc1c709b1000e0cb8002912322445958a1f144934b669686fe965722449cc8b2a9a5b0e344d0401b803609fa695c46516b134a63498699046d349e9c484409a4327cc69089a6972b101c2018b949a4b101c5024d23950625642038a848987079c2614cc199822fda690c9f5136a042c4e24a1f88ca11ac50f40c9888210dc064918e9a3f00ac01a8dc29a3b47dc88e931a979f2fa45e7840513d5293e1f68a4f080a299a405c5a910150dee203837a9a3727842f392a69a3319bc36e86e317f116ce2d980b89a2b02ac6af4d138d8e36aa686cb5305c12d2e3628d8a92c310044b047b58f6a117a4cfc99f080e2d2a035c06b04f916ce07385b28d572f343554d0b8bb24aca66dc5b50a2e143485c4cd39f164ddc8444bb7a2422eda567c6c50f691ede3db8cda953f133c6ad4965954225942028a9e8f6b1b2c36887b48b33334c2cc4a0f941e0bf41818ace97230cec1a38b909197235400b80191195341e31c863d1d753416370863e9a033404153828f1dd9340678a828d207933fe01a802b1b9533f65e686a899f706f49004745a37e1d12658c0f31962050a679c22924ad33b62c3846c863308cc18c4ce9803202bc5a94a7587f62dbc05683a08ceb161c1ec4327864e19d247fca75067e2b4247ac8ff11e9286e0f18d9e916b22d46524a0f941e286c17f8a0c99c30aac835421d843a1bea66ecfff2105335e12b937699a744ec1bf408985ea0bcc24381d10af60222667c1d101110a5614a82ad1dd5000e07681910006008a410c37f10421722666c1db1299331e0f181dd12712e9e19d8ba695230d1c19e8a90998312445f54cbda7b641a25e9cf771e963cd43d88f78920741949be8f7c91a7234c5e9890294e33dcc9be905294bb1a948f84a5b94ba29ac2328a708c1717e43058502876f21c428183b714b532ee70b82af1b9132de7b0828f1f3932be65782a5051e3762657ce0b051637aa655d0271eea0a648354ca5859a4cf416a4ca3877e0fea639d05326ee3dca3c6c01918e50c2e185878d041519d62c28674987b4ddc8294c3b987630f2409c363102602e264fc1c72321326e672942c8c3318643354c978b76156a64ac24b1bf932469be8f7a8eb34e5c676875898a709349be901091e7314c4798257049a401a647c24d2021314e6298fa2990b1af412b838898ff10d4633cc6724ad31f6369832e98ef353c22d4c7581720e0c3174c73802e05d42064c7187564aea637c48705e921ce72f88731eb530262be86ed06ce30246b682e097a7094412b8f4a91ef00ac01a8dc891d716042c280c0917f22fc47b8e9491a723ac7c045c78b8e2f4c4698f8085e30d8c1b08813262e444c86f80b905e21d12635cb530509232e0ba80028b8f2f4c46585c698cf01f41eb446997ee11a45f04c658b261b6c6d647c589421f123dcc7b90f5a002499f486f81fe21ba315c62b1d2d31861df83d698af11e47804c539ea609447c44c4d88664472622c59d05bd310e24889ea981b1af41c482a3049a3b8a498cc0d126130ee61d8f8905423e922f5c5eb1ee530f67bd9055055641ea5ebcb5305052f4e7458f7304b2416a211d2e1035a108a5b7ca9307ed23e627e8b6e91ab30f41d044bb8976235447c49e197ae27844fa840517a52786200840713c1310653c815515a9235612d8d388ebb39343ae46bf8a36157c35f444391aa110a61ed1750705300e6018c35871e0efc28141a38396068a563c3f927860f445634a5187da101c52848578da2215a617c4ed238d309e141930d048d2f5e4fc8bf508062f5a612cb0914e60eca611c3d707fa315a3e4d1ad07ad1bae37587c8983f3c0c7bf82972059306e290836f0d26168260bd33916a7033c06580a48b074c340eb457f8afe160a4d0cb53289a268420089a6982b06fc8e24c13818e4ed21f6c94f07da251a606c6ed0655302e34f88249813188c1b74adb95b628442348ae2980f1b9438d4bbf8dca1aaa04ec09d177e08125fed3bf0879106e27b84ef09fa106a5fdd2a10cf92efe01780331c852ef630186ae97671b4436685dd15252e6e4b8840715952e4e2c383da946f1b9451b4b6f89e216825b6c407080a2e4a5a4c37107b12a86550896708062aaa563c42d086d2af654983fc94e7307c5834a3394e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a401c904f03fa3b6c0f2819101e21034885802300ee1124825865117e240c431e89aa81d303a43ba40a98456413c76d8f71206202a4506812b033646ac7f9824d20961944828863d07aa413426a92a9099e2f0a095ca0d2062382c115904f1db63dc477b816d0ea21c340958214941b40c4115904f1db63dc47058a0d1dee05b415181350ea21d3c386878f0256411498d8eed85ae0c12506cedb1ee234241438833a432410a054cedb1ee208ac8278e0b18ba1d4438680a91dee40c416882a3026a04ac5068215a08a2eb498d40a98456413c10a8e0b0072066c1998edb1ee231743a487bd21fe02648d5807d1fe6411c9899325106602a48c14ebb9d7601a2770c93b05fa25c23dcc0270f720de276dd031045a089c705904f1f8e244c8214ebb8276412a759d29b10593abe0598e0a8b3314442cc4005a232001214ac29526e63c1a66acd1523cd23c652188f08def1b1466a4451808e1bda0d5cff908a241ba0d2c1a503553a6e7db824d1fb93a5e562840712dd37e62038aac92030c0448046ef8dde37e2743c2ed0449391e5ce89f681d74aec07592009167074c4594a7b886a07ba53cc3b107b50c46188916e905b29ec8b0882d14f1360623581e11b0204fa68ccd19075d23267ba88c91d1938f696b82f50ba2140a6bed28b1af934fe27f8d3f029d38ee71e8e47049a38ea529c6e50472167452945178a2e14648354a0f850e283a741d21f142d3246648906292c71b1c4b14a7da5ee29f25e8c56517a103ee07d843888470d2c211448586b6027c24240e58a360394a1e451f8a3e45ea73fc02f21ad1bde01486f69cf712d41dd4d8b95c225d4654c40715bd14be2978fdf217903560e680d487cf32a46c5825507cd07ee0fd90c495432a8431a94089cef16141214e7587aa1102739d42102f21eea2a1c543224914de1c68a12824f015c093432783920c9c05c452f8a5e14dc7f145d388aa151c2e9862e9ce33e842dd8fa29cdf426c8488e1b206a415484391291fa522168ee82d4829b22140a64d2b8c06167c6954e5b83fa01640114e579ffa3df4126907e8f77053c3dd4e4d9bde388c706821f1c0535e612d8ddc9a57053c5e68bbe864b020c192934917ad2e4633487ae953b34ac4d54a8b849a37e247fc5f915790f7e1ef8b91153a0cf454543df91fe2b921e2c4a1078a0f7a16fc2df25bd17ae24b849d1b6a11c42f58c1c98373e3c8468e2101223f5a49ac6cb0d86306a0a3c93501d6051a5bcc63d21852a1e27c84f10ada35e253ed1f7045d24065c08a8709222de20fdd01b218e07ec82448c784b6396a24ecf4d118e24047a64181830212722a9ca7d0aa52a8e3eb8aa308a5391630b939c81ab074406a8d14999b07646664e438b0e1d725d3c24d1cfd2a465488ba7156937fe12690049bfb0d1c5354dfb94f22c1419f8ad4948700742108a42823f2ffc08f4dd78ad60eba6e2c50b06ed325664a8de49b63440c7a34c5b98b62c0a6d7c38d16dd36ae5a0921316ad2f6e5f58a5f08a62f6a6cfc1930201367625a84409b3701dc0574d99868e24526cad20915f116ce1b785b29abf41ac14c90269a5b34b44d54b6d894249c2073c0e70449281e5b68b9e8d0f1b6434349ff940627fc5034d2d934e11944d14d198f2a0e9a670cd170ca6157c2694ca59f1640dc1459056954f357c55382a1053a3ea2618c5630c15306614e8ce08d6f0c0c35b4bf1a53e0ab20fdc25103f52d2e04a92a495ef0d2c8cd4ae9899a34622aec34d183114d62c091be8403080429a45578a16155a244c417091112fe25f855c95530d7c57b4a498b022922440c69b11011c6e376871a8a031244280405d83860172550caa91d45190615290528aa72c1457c849114f1016e6b3805a82df0d1c4b0405b82de2ba416a82cd018e2a8447c80150c8203fc02d83d32356029c369855286270c4c24a455385aa0b3406383af074e146c1158b4b1a6e48bc3ca91171949016e0b78ae90c820b5416680c71542458400a83d90af6161c18a805b0aa612525a5c51b0d7525de4bb881095d305bc00a84411a4e2ba421b83d90af60ebc28d8563062a259428186e903ed2ba601c92e5012a000c1d34aa18b3a167c5504aa9a01e092c7c8439597e22ab455a848d155105be6b384b502dd0c4e95389e112c20d1c385416f95d223e418982d5059a031c143916107aa0f3c00a83af074e146c115831502f230c4696816f254e27844b08347169618e4492908e82df0b545099117072a21bc652816f245d34b648b8494986303fc69b4ae98c820c4a3e0c2ad18624352189c3af074e08ac25a851b22c20f541e788f9062a4b8c0bc84b7062645843e0911715d23654696431386261bfc69cc9171ac10c4e15690d50626202469c87949b2b0ab469890d495d330ec4d0497787222cfa24acae912ee12544be4b4b868e36547068fc920a63a2c2f28047011a4d122a9c2d5050e005402d89e112c24a9c1a3855314e12a868d381c50dd20eec6898b4b144e0b824b2cd1325c525865508965080e2a844b0896480b703bc07f83c11a2a21bc1c8805b1a99365674b905d049e400a6c5d13f1bb936262aa8e8a9b07344c1dd86e9048d35fe008922a9afb4d5c05c40ed81f603b40114cc18eea4b925f8ccc10926123c5f84d7b8af60c522dbc5230b6d1f068f3838d038e1f026bac6c706cd) (ReplayFast.packedGroup 6 0x172419181392206249a29ac5870a690e6e1cd923319851726784839f9b9600ac1cf8f1322d61724762822d1e22089c76a928d1df117261cf8f130a2217247888c1d0f4a43c4787839f1e263be42dd944e8b933be4348822b01223b52294c24d26d50e7e6e58f090a523c442858ef90b920e7c3488d908b93089c77c89131da914a6784822b045a3b5476285191b96011c67586911df10e7e762839f1a163b521cfcdcb073e02cc720439f9d8a4be42a787a521e21e8c87f851919fe4a7476f8d2b0b924d3c2948f0b00b20f4c786932507c60ebc1cf4d2b9dbe0f4c7868d29880a4c92685cdcb183a33fc3d190ff061e515420280b31c820f4c94e8f0d264a3b7a520ca411a163e4412c90a69a17095412d8fae9483397c75e82571d450a2614e8289053e3b02346d2eb0d1a212406b879314820b4267ec03907c1202e1af880a999b18dc0d7426f8b7609ba64ec5130ea9322e2858c8a98e34be41bf850b1efd319e31b938a84a3094412b82491dcd094676782511d7d308e61193e8988734541fc4b9588ca4f5a503cb95140d30fe39e88432295308e61182571bfd308e7a782511f09302625a87e09027444c4094bcb9b6635e46f44bbd9a562ef2262c11f09892f0e28d83ae8b031604a064bab80562bb2521c01314851b262b586c880bb073402e4b699cee48323f0c34d0fc12bfe0ee8ccc95a715e46044ac7839a308a410c507104129d65498a74800700e400144bf8dba12fa3dbc14f19f91bee3db86fa946f071c63d8d14941b39449bb8e8c841b11ec10692d493af483c90146bb8ad21aea4a2c6df0db62f2a480d439280d22c654382809137491c117489584660cec8fe42158db60852419c7a31b891e1672183da8acb18142b286508efb16ec6814625948a25142038a468bbb0934801452f849a3b92282c4b70c49135e29085a088db46346148588835f06bc7978f1f09ae3b442828dd30a5e3cb426b8ed10bba1eb43a9846d18b917767968c1d1e3d14be26b8ed11e523c7c1158dd31db23c1c09d809088db135c7688f1f26fa06bc79784d71da2095c78a824d08da3ba226bcf2909ae3c7c0d78f2f0a22374c1138ed9045a3cb42978f0689af3c7c0158dd288db4c0c26b8f06835f3c7c0d78dd3045a089c796846d1db106be78f8ed10a32374c783937d055a0a2c0028e751c9202cc0d784df1dd114be57f91a515d914160318e4889af0a2c18d8004873714342dd9109073511b64898f0680d70a2c002401b835a006c236806a89930e544808a00866b196424689148627055c56941fb866a1fba0f4c4931885030e8b093cb018608b432840c383f6030c0f482c3279608440538775002a00e4264896510220c4a264c1fb03d2319a1c2c4d705e90c4e06181e905864f2c15e84c924ae01f40fd83d70413016c4e641fb818607a416193cb057a084492b843107aa12d403e931f002a17740fd822d062507ee5d98c5e83d303f4061419d82420bca0cbcba106022da2061c0c3246e13bc3f64127928243ec09384071162226c44e41279356101c3cb40c383d202549e59307033a066c35781970322030c91b84f1045a005401c80f301da000c093840d1012194429783ab0a0a08243c28e6f03f645cc67b93af0ef20ca6203894083d34c1c92b807d07ae00e400a93cb246e13c43ba918f014e495c03e807703d213b41168328818748dc27884ed045a4c1c9e580150072030c3ba9257014e463c03b807d03d20f5c194c431075e0ca41d08ac713990ca664e811b08be0e7c3688c5e83d312b461f910f144a1b0c1c240c3845a4f2c0ce877d0ca207a404a822d002a00e40618832824f066c0ce8039257a0ca4512800317fd030e08e89330186049c6384833812a065c0cd8191033a48dc277822d260e4f2c00a8039014a48fc0018d1507564aec6b28baa8efb02540cb80390e011d162888cea8bbb1a0c67286510b12345c2ee877c8e3b148469447138d8e1b4444a4701802a3312194c1671a160ca231dd0dd089514d61fb853507f1116622c80b8818b03146cf44c19c2e0a6470044438e3a414a191c4c118e50c866148a3685e316ec7bf417f850e05fc15642158b52164c65f41fda70e121a0b6c6ed1a9504ae2498d9881e3275c4e7846513a503a61439218815302cca2a4005800a3f1c70580471db63dc405490430a324d149be8ceb01660a1c0948e891a124352054d0431db63dc477b80330a320dfc3d687530c7640c2002ce0b000a3bdc115904f1db63dc45149030800b03a40028e8901e202a476d8f7104aa40f41258ff304b241442be929706460c841a5836106c635fc3a281190fb903c6705903101e23b6c7b8822b209e31743a8870d1d7503c60028eaf1d1103a67058edb059a0a1c115904f1db63dc438087510e260014744834901520bc47f98edb1ee200bc9af40a99db63dc412c824b20a2489c7f940059db602a416680e91c1608ac8278edb1ee202a400280f10e021d2c878874f0f1e1d44386874921f200a42868cc11dee2004822931b20620b5c09a830481e30a1c6608442800b3b6c05490d502ee3b6c7b880a9207a00140c886d71fe6092416691731ac10016705822b209e3bdc00281352061001676d8f71000a1c02074c0a91db603a4221822b209e3dc44198e0a81d302a481e822b01d246ac7f98edb1ee209249bb904281d3)) (q (ReplayFast.packedGroup 6 0x1e8c87f806f000e4a741e980871dba34a477f4087844e4da4769406f80863c1447b8ec300de023c781850b1b9238fc0be92f9277a3bf494e8edd04923be411783d52636110461080e880df010c7828dc9011e3c0c037937726fa3b7412a92971df2021c32e8d5d1dfd023e6e4822d1d86023c71f80a904563b4a047c22d1d86010c782851b1b9205f4060814f1df2092476e807b26ae15f40bc8d6d22c20f4c1fd89cd26fa103c1564043800e16ec781808f1b92030466b8ef8800f0b940038e3f00863c142948f03045a3b0c12b8ef901823722021c0071c7e010c94e8edc881f178c35d4043800e38fc0218ec3006e0b9412682491e0a3be41ea8dc901823c0c63887a521e2156c31880e908810b96021817da6ee3b0a021cdc9045a3c0c015830f044e3b4a003c0071e0637240218edd00de023e1168ec280df01bc28c824b05c9010e6e480b3000e3c0c0218ec328aa4be40608ed30f5a3be42a0871504aa24643e684dd1dd606bc2f68efe8087001c1168f02800f31b46e4850b0166103c64587a521e21eb4387855b268236440038043008a11ac6c081e1011e05f439245299e0a14a477d85bb044e3b4c47b830e8a533bec2dd85070a9e3b0c97c87ad0f4e1d4c89c85291dba37242e58d7884df4ac43b440c184de3b7410180c11b323c12060cefb04de0304101937726fa39d466d426f8182080c77d802b04de3c1428d81790d4a24049be86a3863607b2137c2031df645ac03187ad1c7e1d4c6bc40c18182197435140c19dba3bec0608e3f04964dda060cedd1df600ac060856b09fe3c14126826e81833bec10180c11a761712351c22b1da6080c77d80c1015238fa074c0e90b89030677d8ec3006e3c14137824d1dba172c35180c08b973b0c9be82870a2220dc3d290f1006e3c0c2dd87ed1042156c27784fd0cee18c430840c19e0a3bec01b826f049a3b7403d935726fa0a1c28e80c10c1a14f42e587c881832334060851d12391a8e77d8ec3006e144441b87ad0ea609bc9be8d79049a0a1c3518edd00f623341b19357018221fa6bccec31df64de49be824d1af23b72137c26f1d864cb49bc426f8a2208b47818c1d0f4a43c411682271e0609bc76941a783ce069a6cccec326f63bea6bcc2ad071607b26aec2030df20ab40f68d5d016638fc6cc8f050efa35e26ccc0b31cea38fa6aec2030df20ab40f68d991e0a35741f184df1dba01d42ba83b91df5366610182ad03da0e6c3be8e3f1af30e2c76e4d5d84061be401480491dfa080c2a786f91df651547698d4b875e152a3bec575049a1df265dc60d185d2ec6018802b006e36ca37cc6f9124e32ea37ccddb1762370a2a3c0b30a2639fc37c8751000e45521c2d12d0746151c1c24d3f844206720f8c155046607c2695c1d9060647325b2cb650e7d2f4627684ef17a121f643e918c9a1715ac169917f231a1f7261fc6c306c60cb23bfc6c70da21dfa0fbc43703ee2892607c0511b352be66e08db304ae36e2211c42312e111861fe81d108c127be4c08971084625f22f4c02927c507a62f481e913de123c4fa49278546249a55fcaf9157d23b68898247003a08fa474c8ed11d12f5e1b08bd6977f0aec351834d2709061e3508699145505c60b88186901705c44054baf82e230fa242c17109092bbe0b8913c955305c455448bb82e22bba392c1710e491cf60b8873c8fd705c43f5480782e22eba39fc1710e7d1d060b88740838305c40e0470382e21c0a360c1710d811a6e0b888068c1b1a6c34a80b88bf717ec3068a9281cb167429f80e48c37186c5df48a7a1023df414c902a88471b8449d846b03c2041c1808617114e1ff49eb848b0846260c94d882d091e25ec33389fd12de037409f924f0e4e177c3c183bb221a465a211d3d709160b5c335848d105a25ec0b4845712de108c0858972914f05c430b8301020e1b8423581e10e561e1c41e88a7027e465c321896f01ae09ac2ef82cf06a60d441a48983105a25cc4bf896d0cd6196c3ff880a8dfb14740eb85028307142c09a829f03061bf22bccba90a3a50f42bc85028cab148434c859d0706140a27fc9ed09fe08ec27945798af2030228ac515181e195488f4813a3a6204c17484f709fa046445d4ce981e6357254ac2391ca50f9670793771bb5069e0b3834b034d01261f280488c9f1874327449b83b61402169c6c905a50a6e19b8a9480934e4c024849a84a738ec12982591d7d07b614d81ed035e0a5c00241ed853207b266dcd47055e3b741258e3e830f04bc09a8186999f03742e44cc38eba1252613c0a7044903867c4908701c24252612c28b05463bca57ccae306062842493c2a5035d21de613801d19d11ef6570808d15311d5e3768da312451c460ec91508d3f17ec30685028d23194c2b384d28be730d466d42dd82162ac211dc51b0c92191c2b0836f0be6218a04ec22d096e0f5425684a1086a1a7c0a4822b1a7e0f3c2c5851d0a9e122c2ef88f902f250842d0941925c615bc0608c0b0ada0a1c16e882d07da0e243ab809d26ee1d2437787bd00de4654388823b061a1a446fd8b0115f221dc5824691880e30921f6ca1706472864203893a85bb0e9c143803f02920b7415d8ccf06c631d41c68323254e25844f08a4f07da19bc2038dad14c10c8e1c4875704964df437742dd922e0b741f3832327f64df41c491028647) (ReplayFast.packedGroup 6 0x22ec566448184d609cc6278ad6874b23144608ac50c320e9221fd311103a02a456282ff15990e961a48ad6871f11942338b070eae28621abc3031a8d0bde055857b05ed02ae1fb85af01560bde18a83a483db12040f640ab87ee16bc4b286d107f202ac0e881c7039a0e3c29a80150d4a1364879835719f6005436385650d4a0bdc45583d885ef1a948ed86d1087e4efc17b81d50d7d0d5e3528357070e0f6235fcd490d7e07b45e9937d0f611afe4a090fb080e2d24240c481054a1afa5a4c7971355259600a896517520e924b2c4f111f212d44b241f383e6340257cc52310c52b4e68b8652927b253c4a9893b1286085449e4a7982ae2aa2531c15716c91dee250877a94a31bb42b24151907e05441334a4f89261864046818a9487070c0e58cf32311212e15d884a947b0e9c4e649719886345403e811d014925565fe82ce81a3119406891b3172921e6035806110e60a3c43c47cd8f9a0be2495c407179122de8bf81d48aff13f445b857e92530f041ed476ba1a21dac054491980d6343a2d6c5ad27b122261a2888889eb13d45e842958a12319a0f9c1f3052923ee5df88fa8bd300dc2f44325839a0c92010c0211485017601c805c9203160c28148b3916602e247fc6d11a8115de2bb8ad283fb053c0fe47c780d6357a095c1dd025515962b28ce0864b070c19246a38d460ab23e2c4cb05da091a35fc28f054e3b02240c1af000a0a340f641bb802a27341de847f082e13b41ec86bf0d9a30e424080a703751afe1de90e300a607343e34417877a09a454987c5082e50841eb42f185e23e02030c06100d61afc72f48cd93020bfc4b840f5896a03d2251c667094627f2463c08b14f247d2453d32b059d223e06185c890d304dc00348579b6a22f409a825290432be45e5825904aa38821cfc2a3053a0e7a40bc2a7054a3b3a0f2c09503ca1c023efc8d30c7223ca26ec4dd0fbe012609b80488fbf04d426e47cda36a189c404477d8db61a3235fc28f1c9d157e2af801507c20f642bd8a530e261afa3bcc01518851db65d88c591bbe009472a42398dca08e405c40859a2a008c04283fa8e83329469741f18ece1e4c0f842498492229a392c0a907121c9462986bc8e4b303405447159c2a080c12b84b31c1a1c541c58e01052e1b3c0034715a6fa383a042c08501490ce63118a62862f196c1368339062d026e04d8d448de72b9c8e846d7855a0b544cf4191a35601ec0c882010dad19761df8b6e8bdb17b493e461b8b924b2c151828d1ebd16b612b88c681e307ac1b3814f01e2087c3639173022a331210fc011111d03c667480f0822b317c4e640f181e202a432e81eb06ce1b0c8b98375112e052464f917f0296207408b8115279615441168227213640d484b821f1fa504560548a871f1204541978c6b206a0a2c9be9086822b46ac08a822f09e60c5430d411583aa508430d40f183d644bc988917306ea207444b80f10de604542d640f181e21de420393348a9716a42a5465da2e6225c32e86f1a2e6362a32ec65d0bae101c54b8347178919765e483471531186e25d8d8a8b5b07ac1b386c70d8645cc0e581d1065e161c1ff89cc822b44c40f583670d861b148fb91ff0de6072c08a832d0b5a1f7a2f6c7ad0e1e2eaa28ac6370a29178e3a0876d04cd172e43490168b731a842cf8015234e071c47f40e58b96039444b86e9002a15ac2b185b900b6167437e45cb81ca469c0e388970dd200542b5856300b6172c2bb860a8b970fec2bd86fc81cb172c8d381c7002a12d4072823b0e39039600a8d1301ca0ff22e5d173139915c60f58bad2402305a2adcbb312a9152e37184d123ae16f21e4c2ed01cd0a862b08bbc849301ac65341f385420a7c0d740d98c02186a054ce110093012483b80d920f202a41168f7b147a3244777825720aa1b3c1c58c5681b3012483b80a9045a3dec831851906d20f4c838822b1f9a011c01481f326fa28f441b8ceb050e1e8c094929d1ff6092403a90550de2342406c80068153012483b822b1f9a0f247bd8e8f0152418a1e4c049045a41da024c04920f216ec924855b1f9a089c7bd839b1d1e0f2483885710efa340c7fd825700f6415411f831b102a41b49a890f719110f262c38eef147901262a783af0a963a3c05980250ab63f341138f7b0a1a0f247fd858720e225d4024892b20da137c40a43c987923a3a2a5c54f0ab63f341138f7b0a1a0ebc8318029253a3fec60e87a30f5a1e9487c90ff0e1e43c4400906d0a960f8c99283d320e1156e2e585e320f217b48ac855b20c60c3c60e84050f4643fc992929d1ff5156e02380650e1e1eb42ad45ed808e17b22e5d071008e172c1e985ed9d1e009405980650e1e1eb464590628b9714c42e590788bc714c42e5ccd1102e1eac2adcc1d20c5151e34d8ce68983294452741998982376a0c9c1930332029201ac0371a3d00ce01a80331a69073e8ba81ce8a53101c50b425384a638ec767824b1dcd137670081391c0d103e09a813720e9091e05c831f048d0b9e175822e85cb0ae469841d7926a1a640eb865480d70a940354279839e0e0c1d5417da84223e45a440e984f248bc35d40c190ae0bd2047c92911c9021e97e875100120b9a037c7710d81001e0038efa808709642a340079b92023c781850b00de001c71f80b3010d001e0478f030a16010c7828dc9106e))) (q (q (ReplayFast.packedGroup 6 0x1b4549938303f219c43428f391f7e0a2c7e546858d0a37547a28f3b0e891a169bb92f91f9e1e8c14590ff1f8a3ec47e184751f8119c633891030ace1a149bb828b1c1209346f946859bc637646f087991bc919c63388f611f2a1a7c7cb46719a2219c42898685051638147f7824d08a11a16289856727b611420fcc1290d0a35840fc86a51c4e42bc64e8f968d4b4df48818de48d0b038c0fc868526fa440c6f48de31bb21e6447346858ce21a147b08f950d3f1e647c94685993a2a2a338d0ab20821e6485441f983f23a6c79c41f9a6fa37547a18f331e7a3cfc79d802b03f1192e16087428c8b17f43e4432d8ce20cb230cc8f3260612ea303c95313ea11ac4fd45f794d2280c5358a5f0db2126a2f9c4fd077e36ba2f7cd7f086a24dc1f045dd860622722e9c495098223d4469813504a309442e44579a54e26844b084c101ba0c0c003438780fa0e1a019c0331d8d159e2b38e0f013a08b46ed871526ed159e04e822d1c1e36dc70a853380c6376a27fc5670c0d13a606b9100897f32546de44818a62337a20bc4231301104e0dd844c87d7182416a43cd868a333a1c7caff198e22b21c2cae702a22dba1b6c303015108ee6328bea82fb1bb4569416f8bba421204ec23b06da158c00a809d02fa0f4c1c2838f09ae23e4389816f01fa03e404a8505189610e41fd83cd085a006468c43cd874e1154478416f86da08ec2b1817d071e45842b5931111f2135c1e9808b002a02742c5851d0bbe1dd41e6843307d605146d7816e87d7029c00a8417082634621e6c36d0476158c0be838f22c215ac988851d09ae0f4c0458015013a162c2ef84e90872495c1e5816f82de12521c7c0150b3a1a7a0b7c9e102de278426092a712c21b6457f818f24622f3a1c2c23b06da1a840be851d058e0aec04e84390e260f4c2b5822b074e0d441b180a710c6174c179889f070905f611d809d002a183c0be436d84760e3c1b69421287a17dc2bc436d89fe053a11dc36d09fe0db41c7823b0de50e3e38e86a10477053c11d436d8ad617140728824810f144c09b808727c10d7666085c886ab076c3359137149d0c662468a1a859f1ce43cf88c711250ace25b8af6853727644958bc484cf13bc27e857b16dd0996046831884c727e44ee899512ce1cec4e3421d897629dc479420d82aa196c57741d390e609645d341b78dda192a0c5d0fb17be02a20b2c6b90d09054e0a786aa82a314fca1e413d801e226a06dc53d2879009606d8b0922c22c0401286e1059e2bcc30a838f1432119c0f088c1027a122c25b84a127ae20b457d87fd0ff2311c32c8157041a1f5c3c387e7158a114c8fa8151159a0ad456b83b3115e201c299836c82a3055c32c86e10c2a119c0f0835d0fca4b1425f83eb04ca087209ec13d22c21204580413d81b62c248b08b01004a1b841678af30c2a0e3c50c8467021200541818301158a2b3415a8ad715760d6c09e882d10c2124c0aa87f910b21e4c4038263245104f622b942f06a203e40b287f081b700941c78a19002a12d406d830306022b14566835313fa211440f91a70cca167c0e28a2681b7036c57d84b5004a0e3c50c916116020b3c5798015027a153c57086e10c62119c55187fd15d620b41aa8151030e016a0a8c1e706aa48fc9229135255e258c1eb809512ee0f3209ec0db15f645845808025059e2bcc30a838f143223bc2478eb281b7458458080250dc20b3c579838f1432119c0f081090956128c4168ac501ba0c0c69586450e4e153c3e9845307020ea45704073869a2e42012cb07004a2c24570856b10a9009658385f3105a0b3c579838f14324584580846703c21b7433584930ff21fec3c987331046009414d833f0cb6313c1d988af031648a442e85c30bde01cc8a24025859e2bcc1c78a1908ce19ac3fe87d70dba2b5c0128ac506920ad4566897f06ba0b6c20882cf15e60e3c50c846702122aec04f932315f633b495e402595ae0b3c579838f1432119c33587fb0e661fe43b387fd0e56124c37681e10212231446080dd11120d144529289027a063457d80db15c20bf40db8153004a19cc56681d30ad6168c8e2897f1576099c2ef81510ae60aca2f9d437158a0e3c50c916116022b84376848105fa350c5664481871e28641678af3087f119c054438f8dce0e3a1d2c5f315790e3e0a480f301ee20b4562838f06660d1444b8b08871f07ac079882d01ae2c041678af31b160e94584843f071e119458386ed03d6342a21fc97f0926078c00a866b0ff61ccc65689071ae22bec56b867316d90e961678af3002a0e945838465087d0e965288c4525bd0b3e167913114310b3e1678ae1066f0ed424a42cf8962458419b8b09160220b430c84af160e21843fc87930ffa20f43c3872b025229cc14386dd09022b3426c91970c2e0c0406b826b0c86177c1d282ce8903120489644af8c4218242574619960220b419b8b09158a311c5838ae108f7188437692aa866f0cdc562847b0c061b94195447b88f64874580447b960e0cdc562847b10591366180871088f7136456686190ff21f9c15a84a315ae2bec0aa8661091e11ec208911c8c3311ac6c2925115f51366180846b01510cde30c921d105a04a426c8333066e2b5c33487af14e602a230cc2fd06062b3461b8b0689b325fc5808015092a362c55d80f5013e2beca05848f02ae) (ReplayFast.packedGroup 6 0x1d7424a83a51b15045e0018085059a031c04e91730dda053c3c285651b1502760728577062902168b980850ad6267a042d0d50dda0d9c0e28085013a4a02042c6ed06ce07140e183750faa35fc042809d84563682042c0c71a62132c2ec9357065d01fe11686d680db3da41478fa480231c941c4937d22be1bbc1268e2a8007005403f80031862147403681170022000c03f809d0ac6049c00a8bcd2536458404283530be617bc2bc4127802a4a6c30584fd002a0e9c9228a310786029c60140e19d06101c20b4085896a45c203fc0030dd24584008811700da14742ef854f0d6a08b4279856d0e3a220411b91a70cd239dc0e2802d00fe21c410e8310805b02a4469892e803f00543054003810a02740168003045a045c28e88fb002201b42ef916106c6158c070801f0152159c0fc812705c62f7c0cb819d26ae35f448f8cb310fd067619988bd0116495c203877b000e04dc2fb4197802a147408b822b0f2a2404053819d149222f2093c06d022e000c11680e1010a458400f80a90ace158c00a809d0a3a0cdc1b28c33058e001c09b84c0803f045c0708003010a158c00a9161013a08b428e8011045601b400f9117066e0d9461982c7069208fc24a85cd0e4a130200fc11701c2000c0428563002a0d8c8b0809d005a08b428e88fb002208ac0368423003e31bc35d86fd1202150c1ed91610666177c04585fd04d2250487d8407169217742fb401fa2c223ec2ef8c33050e0b1c1a4823f024e029c68c85af18c2022c00a833309160f4425080c10b12195c0cb8725076e007c49e82450bed065e1718bdf1122101c2fb862f0466065a093d205092e215c6da82e326fa440c00f808d1c9503861d380858006004408b806d0a3a13cc2b686f30a7a14fc8b083630692073c95b92bb094e02a2016c003022e147401681a10336065422b891c805b027446d4003805a021400881170a3a038400186f3081603f42824003829e0e9c1c88003024d0cde29f838d0ad9049e0a78097096e14146a980231926109c1d240e1805a12c44e6802d013a12c4042822d029e004408b806d0a3a158c1d38003096e247432285d2805b0214008806d22c2495c016849512c22784260834702c900b60428117024e1dd4008925709e60e9c61982870456027427e9161066e08b4036838d0ef6108c216802d190a0592016c01f076e0d1c2e480e1005a306a1dbca6f14d6101c4a94127a2c20cdc042822d029e004408b806d0a3a02741219257024e0e9c25392b9159e11842e941278022090c1db9161066e053c08b806d0a3a14fc28185fd230a049a1dbc337029e004428e84870456353c71e853f094d0cde19b822d22c20edc054811700da027446983a7125d0ede0088117074e13cc121433781520214116814f0022045c036851d0a7e15b404e856722c2495c003813703f2234c1218c33050e29c426085f317be0b8c4ff84071bf907e629b8494810b458408b806d013a08b43c28085015224bc19b8a12810b08b404e91610f0a0f6c2c3851d022e0f84217806d0bbe153c1888c770a7e15b41c68cc280ff045c036851d09e64ae41db92ba803f07e4501401180fe0e9c8b0807f003a007c008851d022e4ae459f8a3c8107199c252407fa2c2021424a83c70a3a01b408b801f0a7e02741168085002e1e546a7836522c2173426086110b0201ec041807f0b0a12ec1b0836308b11846902807d07ae10d439245cda54e1304180846b16fa2dcc20289b4878f1474036801f0a7e0274116808506ca45840548567098204dc1e383d7086a001a1b2d1610a0624042e685d106c6338c8e9836511a612521b2c4950c3223d409d84c0810b045c29f822b013a14742b6801f00da0f2c1c685030ba231bc3a38085045224a2042c1170a7e0f2c28e856d071a01b400f822b0a0617446378747010a150c2e69161045a02741b08ce32386444c1eb83650152234c5094365822e01b425a8126810b007c00e801700221bf41b28084894f08b404e84a7022e01b428e83a70ada1bcc8b092bb139a090c479877b06c60d240e744a7a2c2108e08b806d0bbe153c188ca13004a0fb426a835f0b52108c5818e8318022bc436f830303be027c30a81091ac21fac31f82b5108220e456a81c10ece0c42211c5a906be1b8c203898112f20c0c2118e970c2a0ad43f589730cae196c330898312f60d4c253917089ab25b42038ab8822f182408b84d5045a15ac04e806d22c207fc6c586110bf1191e1458ef0822f07fc08b462f9152197a08bc4d5013a15ac08b86bd045a0e2430491611b16267c12682a311463b8a207c139081e38ba308c6110faa33043ae46119a12183645e813b1b6917e64798d09240915fe6da9205027622f20ffc5610c8e19240ff88eb0d21135626a84cd0ad601b431244d58ad601b48b08a4483f3349449c41178ace21a4054406d845a0524036809d01e631fa036c06d0a3a052464f8117139a102c2b0809d002a0f6c1df81be822f10d426a406d822e08ac03641178292027407991ab0b0e33c2036c1490ad645fc2b1809d0a3a01b440e90dd002a1dcc0798129086a03dc0f7861106b241cc08b855311d2308c88188f4822f0d643588741105a2b64519406d8bf205242b581eb234e10d437491d5185a207486e91310866052c08b8563013a0054094851d0d7618bc656857f0c1a)) (q (ReplayFast.packedGroup 6 0x4120a7c13100ea38642858cff021e37741bf87a90fe638342e486310c6e388c15f93b3260e302c33b81871b7238748d88289030104c6087822d1bb9043e7068131021e33bc70c4131826238640b88e211c1a4df4152839f1c4610d40a741719c3200dc09880750406162c2dd916b0f5a1e943d3875321e244e40b888210fda15bc2cb86771c1a325c9f088cf0c620a1c6198e2282e34ddc70c413180ea080c6fb8e19006e04c471088f50b7615cc2cc4131840638349bb937d07ce0a94145839f1c46380c01c812d126a4acc63e411386d23632087c0031c45043631e938a820b089c6f740d9a10a0a6481740bf90e6074c11e409b95c2041404d8a99017e45845e082691776043c44b8a4713aa1ef40898845021a03945c680d906760fa45e341138136041408789d50f7a225c5238ae104d2458457a8a99017e2d341a080dd06ba3a72087cae1020a09a48b0809b15ea2a6405f8bc9068e044c08780f113aa2d3452387bd079a330474e411395c2026c54c8bc9068e45845e086dd04d22eec8ef87bd13a9043e082810f01e2291a087d161178235bc23384af1769043630783ba820b026c4ea87bd004a45845e082691776026c54c810503d604345e48d8f171a2254590410d84d22eec04d8a99066645845e088930e621f9c0ee80bf0dba063c8fa858b07620f5a082c33304d22eec04d8a9902ae45845e08a47021a022c1f48bc7020a0d4c2578da90a21041608682691776026c54c833322c22f040458a4713aa055c0ee8af5017e2d3468480dd1902373c0828006821b291c4ea833304d22eec04d8a9902ae45845e081dd15ea02fc3de8e9118a236fc082c0b102e1026e04d929b1791026e00a8ae103ce32c48b08bc1148e07841348bbb091a19640f380bf13aa026c5a680fd286e0d446bb8d6f171a0c6419e87f922ae1e4c2ef88a68137291c8b08bc104d22eec24683430d6e2f1c376809b1b2e2e3204dd1611782291c1348bbb091a0d0c35b8bc70cb2079c0b0809b020a48945904105891a196436e879310921a2c2ef816c813709a45dd8161061a0d6c14391611782078405f8b712506041c17e826d0f36070404d902a817f09a45dd84b71532055c8b08bc113aa078c25a8bc90dba122c4868911139a2b843de834725da36b428088d70e621cdc39c85950b1e1f9c38b91f524b20ec420885c11642027c5548847020602fc2238105026210645da87d10f9e118c5ec845f022613ac1c08bc70c2608642d586350a7104160878105021a2ed45238b7122362eb2134d161002a27342508269077a49940dd847f273e199c1c1841d08b514ee001822e8a6f095c12a8eaa8a333cd452a8f748a232f0454c88d7179114365c48bbb042a2c7223ece950b763a4a018c031061f16ec18743b98df611c21c8c0f322810a264af8407153108061eb83e100fa1104693843719fa008c1c8847c826745845e24121a3d22da41b5926e80eb04cc09090a307aa42741d78074826708040998f8c82430804090908a8403089c10090a31c3e422c82c82891d3e030c98385c9050e04d43dc42899faa011c05993410e1e1eb446c4201a11641641138e1f0a223f540238a5519d63a7c09a888e82433e349bb812126f901d61e9848b0512424c84583e3253a402c2ba8075264a43fc3d183b90f421432090c12111f904ce74f90592116146470f80b31b2204ec84b41218b5a01ec7c682870a6e00e482c828b054a40e4852820121ba04848d58133253646fc0288339186514de7c685c9054641620c8c039032114364478f8c89e703f416a82d1069e212a253c0a9117a284a252c1eb1025121e18d88ec88eb02a445e8ada88e70d7c2f14469869e1fa222dcc6914e9079604b81e4811302242be8c6e88b313e41118d30805f4de410287bf005e3aa2213c20f169d108e0598a0c883704d449e44179b6e37d41258dda881f26a43fa8024878f26b44d3848d13490a4e5ad8b450fde2c32144c1ef139906d630d8289000e0aa41498f5c809737640258f6d1ed206d40028f5d04563ccc2f68f60836b012c0018f6c80973d84924804b0b3a3d7420786a11ebe06d431e8f68836b1a840c386930c022a6c571833b19c62e3a025d2491eba012c00286371ec206d41ea8e4f19161e9487883dd1e6620541e341b580963d8400281b51ed5103e0028f5d0c6e153c0da8f6b095a194495141b59eba14241bb87a90fc618dc0da8f68878f4bec7b141b5899e11cc09d8dd880973d74290804b1c9e0f4c1ea81791ec23d947b58f49078e11d47b384331d8206d47b4863d02722a7a1e3d0ff1065012e1e38ec1086a012c290857b0b410f1e6ec8f5d016604d4034870f0f5a30747b04147802a007400c8146878705540e040c5801e03121dbd2bb01510d9607e86bc8623158432842cd881e3c8a122ca5b17ce11a211bcd1d08b6447422e86290396075210ec6eb0c46000c96e41f9802e0074459408f91ca023c49041d78a7a14ec38f9420839f18e409d83088373022c0598db4833b152438f419795ca2b444578ade829f4a7433a412790763e0208bc2a305163bd204ec50d182206e2042c0150bf6075c2dc407f8ad645cc042800300fd02161168003010a0b34a1b809d0dda0d9c0e180c7235605b46728683065e0b8204ec003010a0b34063809d0dda0d9c0e39173022e13f4277814f0836) (q (ReplayFast.packedGroup 6 0xe846ce843d08aa2be2080c0cb001a00749db81f322c2148c52e88f90b4215ec1e18a3c819f2974a1040cb803a194400690d503da08bc1b0916106c6205405c80cb018a50842a2819c819744b49c083b700db246403640c5844a03140ea40b9a2fe20743ee8c63116d02ae1b181f6803b007400fc003075d00768b0801d06c6171443286210a421a844f689cd0af623e4a1083e6803b000c290800d003a007c374859d234e07143b480ab09f2173c2c184810b720e8498d813c815714848b0801f0b3a469c0e2801d00060c8434980f1030215d4a238104803f007c3768824803f007c1b381c70a420b3a00fd161139a00760018521003a2094a1088f90dda0e741b381c7074a4c6200ec59d0d261a6413c801e801b00349238013003a4ce42e893b7045a148c61081a51816247200ec00d248e004c9db82270156007447c91170cf902ae00693b71b39007647c85b6801b00740068281267209f473d88f8803350f4117400d803a02ac00c8225266613e40069420815708bc0018c12814713844938ec8803b02e408f81a50156028c009801d0196034c06380cf0672292c21e40ab903a08ac1768c2117864ecc431836300b5028e05c8bc3023e0a0c05c81a5103a090c6d093b300b60d8405c9161023e0a0c0d281791582207413f82431b424ecc88b94210b4215ec02d8d7307062894245810125ca0ccc2c580a5045e153c9ae83e301560e040518bdf048a0b8c44886db080e16a42de886b10521f5c5ed40a38152028c6b083ed06064a62051c76d097e13641bc87a30f5a43fc38780a3008e01940598eb1264a39e213fc11f034a0a0c1218da12766445c5fd424382f250840e582ef0f760d8c43141a58b3e16740c0822314ca07140658d68823f23e42e8831e801b12d400683ba8173458408f929d0171047e08f81a4817302e408fc0030a761744610800d251d02e640e83d307aa05b4121822f0442047c53e8d1d2826176c56091e9077602e422684d6848705b41e9851b070a27320d2c1a502da0694188853d11f206b4698843c834b069413f857d0486005c00e88b084ff0694192827f0afa207412184df1afe1b5a13fc57d237e4a6c0f3831505ce02920d2c27f253623e40d28ac11011069694d88f903ce12dc0d2427f84fe23e418fc4b50bb610da13fc0b901e20dbc25a827f063e360a1b7c0b9284250f414d8d8b133e4a8c48b834315410c7e009887b0f824aec69c40b98d2e08bc6b9836106c6223440e822305d60bb4052836f0302167c1ac831f017216cc1fa811f823e041216ec2dd2545136675389091f2d135e55382dd1355102e2d48bc517161b6c65f439f963e101c4c542f78c56341c40242dd9aa22de48668639217d0b6e25b84f284cf0bdc13384d6859f168497188a084cb162c5f48aab166627c41328b9e853f264c4f589c5240e25f20f0c9d3163e2ee45c587ef15bd050620589cc8243161c090413f859e214a083cccd000d02ee71c90b522063fa2051cfb9264a3f82013d161004e210c3ed880313760a7c4fd89f5014627d4370861708d633d4321850913ea078423593d70916177c08380bb17ba1e24396813f01ae110205dc9f503c211ac9eb848b0bbe1b8416e896b03d22bac22080d709b21c9c3c180bb1aca27a205dc5c305b610449ba92e10f96272c41892750be1009e8b089f513760a7c4fd80270147254c05481eb08ca44bc4f4402793f645844fa872f0f1626ec14f846b0282041c962919703c204fc02382dd004e02ec4b58d2b135a0d244e581550e7a221c441899901461bd216ec351069626b413689ca853f27ec18082ff12a64c444d64035806a0b747be829f1f150b7615482a320ad00d678c8ecb073e001a019c0350bd200ca0fdca2114be07ec51c410f95122acc54282dd151d005600a810e840300541004427802a109a133c01504cd05f600a817c870b00541c24585802a25c211cc0150471087e00a821e8b03005432e40f5802a03d22bbc01510f9024e00a80928ab700542ad40c1802a0302074c01501d115d600a86548adf005454a43a5802a0e922b6c015146d159e00a86ba82d700540b54089802a0222190c0150641159600a8cd48a7f005460340eb802a03aa29ec01514a514e600a8bb289f7005427d40d5802a0352076c01501d914c600a862c8a2300542b2450b802a25da281c01518dd140600a8d5489d7005459f44d3802a20420dec0150379131e00a8d368913005468a4481802a1ed223fc01510dd116e00a8c34883300543b943e7802a29d21e1c01516dd0e0e00a848886e30054263435d802a1c6a186c01509a50a6600a8e60837f00540df428d802a0dc2134c0151969033600a80cc847b005462a41d3802a32b208ec0150239061e00a8932804700540114181802a140a0b8c3af013505be14380dd1a12001a0a7c16f1f0504c61a590db1b2d049e1ad83c2822f1d3408b8126821f16bc2d88c14820b1894951899f06060eda01ec03d1c0604c403a8e0d020a172414680bb1c32142c3ce8e1a820b043c6ee822d007a043c6ee8075044e4f2c726403d821e3774082803d057a053c09880750b76491c710414f821e3774116810f1bba041403a82271bde14c470c85bf018636e2082c13100ea053c7108e1919fe043c6ee830f0209053e09883af1c3233fc0988075029e38640878ddd0902) (ReplayFast.packedGroup 6 0x2146ab81870666353c9888d6501f2162c0558e8309920d24132896113c2050457f877c8157016c04280031aca03e405680850032000c6ab800d00b64c446a780ab01f2331c57481870666162c05c834904c625844f0868d140d02e62038401128e26c418089de8157009420389ee8033273402d800d010a00642be83150a6a08bc98d82fb0481006607f83e3001a4c4402d942111f20a1c04280ab0202122c1e784af287a00640918421086210bc16a888506920b5c6c592a302a202e2080c05b284223e407c800d020235ec14683bd142a113416e41239a3a1172080c3d901ff0034988805b284203e4042858b0116029c2578019044a026c14d82fb24a225141ef81e1198e0a24203818f13a102aea1081d101560f4c1ea82cf07f2148421584368157048c0e591ed015611fc01f40f980b6003404280f9069e059c17d8e730a42148c16d40f980b623e4006808503ce0d4451586c7096e03f496d923f0a0a03e41e9809507f614c414282cb045a03961d789cc80b70034307800d06a6469c0e380e50ade30b4374859f096a02140a9805b06e62732044c38d04cd02160068089010a148c97194210b4215ec07f822d075e507207fc089045a0eac4e68089010a148c2d0857b25c60fda06dc3f10a1502e6913890b01721d6c2e580db0496377a071c35127a5033e6fd84070435022609280850202038c5e192e32832022400f80ce81132f0c07780ff0a1604f46ab8a25030e0f541b182b925520e9c0448c74827b000c4f3853a819f2fec06740e3a6220214080858b027a0ccc1a483510302285495d809b05361134071850d03c2196466389148303021409e834906c60d4408083611196049428d8d7b0786273209ec085027a01fc20a413d824a040411791f7027a14844aa8a25139a03bc07f83cf0ef104f60429421024a16842bd83e71399049647c8085824a04f40068085096a167c0c084f90dd2054a0c0c13d096a00340428101144904f609e9311001904f625a859d0b3e0034092813d0412183c006413d8c060a8429f4101820204f40068181030f4c446ab805a8303007c080413d82021284092813c82a300cc9be83790f461eb487f870502a23de49928f4a82a300cc1838305017204d46f385151bd5050650389c4827b0e9c09e8bc3283104f65e1942125c616842bd8c4b07b2498c05383a2824b0d4c006411f968e2d14203899c8203128400684a30375038e0cb882c81b702cc20d40cf85a20032065c10914c502ee5fb8bf3047627ca05cc1071e364df476640ad86f607a2055c1cb23da061a038c363048d01b62f392a280a70774487401d880e2762006d16100962684038806d0916014c06585630a3600746ab83a7066e00340e683f507e60dc4055400d8196146c029801d1aae0e9c19b804b13564584115800d074a13f428180ad0dfe062c05483290f2d02b6065851b00a600746ab83a7066e012c4d59161045600341d284fd0a062cac03882cf0d3a0e04199806d0916153c2c5814922fe03cc5b08d231cf607dc2d185390a8610441ec808b015a02e427386df0b7902e6414882f0fae1ce42278dab11262d52056c071066601b4029801d1aae012c8b080e31a5a133c149826480e34584065851b00a600746ab804b00b6327c4d08897059d01b602991610196146c00e8d570096268403680e500b6327c167406d80a6458403683a70196146c00e8d5700960034067822b13420cdc1c083d512060f4c04589ab0a9e162c19980710252052464f80f3236a035c1fd8d231656063421b85a30e6a1cdc05d84110fae20ac3198639089e16f45ac407180a6458403683a70196146c00e8d570096033c4d0833707aa240c68480ad0dfe0b32036c04b00a64584065851b003a00346ab822b135601b403880b90f2e0ca487d40b9a25a34fc17a82f30c4e07441d28d1880e301b48b080cb003a08ac02580cf001a04a40a480f3236a02e408f80db134e2b0c5418b41011a01c475b8dbd1cd2040458640db880e036a08fcb43081e01c475b8dbd1cd22c3c080c21725cd036e02580cb0a9e162c4d4895903ba152c4c240b9801a45840658053003a355c11591b5029203cc036804b135618e400280b901b603ae8988a9c8173269c5618a831682023416c8e6c80db4584065801d0456012c06780a900da02b40a480f30172269c5618a83011a36dc7288e630a2e1d5205cc053015201b4056814901e6012c00e8d5722c202e406dc407226234b205cc04b019e103c6ad40ad80964584516893f080e28ba036c053009600746ab89ab22c204a423586ff134e2d7c1d3838d2899012e0299161019e032c28d801d001a43540f681d70096092425a83d5033e05e41ac8419039a45fc16784c11aae4a9c68d83570929012e006801d019e01b40f690d50196014c8b080ad1a1204a40f583630172012c655819922060492056c06d091643540eb851b0abe01841ec822b0af61db40c0804b1956066405983790f5a10dc20f870f13c601a2025c06b195e012c09d828f1b623e72029c0cb00a6036c0a8851b257200340679161003a27340a0899f08c2301405680eb00d9014e00e8ce50d0608e447c801d0622458434180cb0a3606042bd86ed0656014c4e640cf845a032a036c06d0151032e1d780cb22c2267a065c0cb001a00749db81f306c6491c00780cf0202))))) (q (q (q (ReplayFast.packedGroup 6 0x676027808d091e12d40ce87e11462224c51d83b113ad02e61de838d0172118c2148567075106761a0833b002a28ec0b4c60f0ab905168b08a16827f18f431c8eb900063af2099cc490029013e027893a81f719641a2813f2331013e8b0804f127203344a5894d091e2bfc00c80fb12a612d49228a310fc2022c1d889432406483c8ad40fb809e24e4066894b129e0d1c09f92ac819b067400c80ea816f487407a84c0809f013c258894d0032253c200877b128d013e02780cd0962006426084b7016e0f5c30285f508b60efc14c83aa816f130400c80b7096e08041d3404f89620064027894b01d71dec260404f92a203ac4a4861509620b8c02780152536254c2f3894d129e196424680fb10a61ffc5ca893b03620d0c12e40eb809e0054258894d12a212dc94d89530bce0064075894b091a24ec09990c1219e000c865863d20fd03ee258894d2536254c2468659009e00544a88875127503ae25b8169083a03ec11e40cd89621892027c35122e631240f380fd096e115c6bb816903dd00568b0804f004a00540a2804f019a0914517889703d62d9c10681e5150a03ac335420d841a07960f28ce8841b1fec39987f913522c3c04f8a85081e0d1c24980ef041a06345a384e902e509160a280151356013c4d48b0f013e006423582450136268494d8a85048e1fe40778c09168d091e3708aeb01ea2d72122c04f16ce00544d5899f134209140f3804f019a051400c877b11b612dc9578b5d012a48fc1eb8489091a47cc06d8d630d6109164d0804f028a0064542840f068e0fa43bd8b5c802b0334376807f06ce071c4cf89a1093200546ab8ca3037d08d6045825b097608b4113803d210e01d43ac8fd282c31ca484640cd809e26840668177081e26a40a281dd06662c3c1af809f133e05845ae820d02ae225439887330e062d1c3f387fb069a2d9c92c82450631058600c877a819b013c4d48145150a4a6c5b3833306962d1c32d823513420d8458780cd16ba12340b09207090a1e6c3ff879f0632467c4cf82458822111c3d98b58819b12a406640ab98721b34254816923f60ef463d84250155033661c83bd02d204843668483084a31ec5a580ab815603341ff4235828a078c02789a8841b103c542889316b9057e7d19377215d056e9e5853a828b013c5af412b83b6083208fc1db024d017e0b680031841013e027805f1bae26aa05bd43504e213d4134405f809e26ac2cd899e809f45844cf89a1076a013c00c89a10ef626944d3805f016e123c08f40b78032017c51883b1096a013c4d186150c6234b44d0877b134a269c05b85bb02561ff43fc883d0fce341490185df1cf62672095cd85023f4a6c69140b78032430202fc04f0c6234b402f801913421dec1e389a5016e12dc86040b7935a19644d38d23025625ba02fc04f135a164c4b7404fa2c200644d0877b22c226844cf83b522c2101c5ad8019009e017c05b81e511b502de8b0840716b600646918d6118ca2d8c5189245096a01f492b87750289017e203916116ae28b40ef810900be348c56181570032101c6328b63161a12d42d4809f08e61f84119811e80bf101c8b0810903be185436f929b1ac22d8c2c98659161a0d7c2d4809f10161a6c57787d910924b5423b8686809f45842038b570c2a2d6c00c86df0bbe091494d84b711b635845b1808b0cb217942f08247145a077c0848b0d06be16a404f880b0d822bbc3ec87190ee2057c0ad8453016e45bc41f805f046a013a123c0f3088109162ef9161080e2d6c00c8d23048a2d8c6328ac2848b1ba425a81f7947e07da121c8b50d51090674a8ebd1cba33bc755423ba36a47fc5df91ae84733b341538fac843707b414386a32749085e0b58330841f2c3451082fd162108264a789a905fa26da0f9c007035e041c31c8f2483e3101c5fb41ef929a24f44a9848d129507a64b3859312d5075e25b8438834b28242c98a048267254c2c9894e802f00742c9809a801f003c00b8700803b0074099419d893e07ba0ccc4070135007600e809a832f1354012418f85122a5a0c5c39b1c51061e49388171f5d02be00080668103020405741818a0e24120bfc5371ca905e614e803082a7419c7bf908300c63a4a0a8c9cd0292375c2bc4137815204dc01841478006039209ec2af000d00c670780311c2a04f42568018827b00c470a81ef003100c60188147027a030c6ed815119ae00f20a8c13d0186376c2c586cf09664dda0a3c5331b6d00c61138030827b04f40a38031845a00c20a3c227027b001c2c58e0f1bb60f944718257096600f4981831b1c020a5c9be40319bda384c707822f0062030c47b830e8063383c6db8e13006237b2092c5610c3e194a068c6e101a1004e0098146817313bc05c412385760032080c129071d012e143804a81ff05fc0f640f9818e18ea077c33b03e103566578198817313f42c040ab839a15b2044c52f1d9902168b0801880b72a5c04689d2804307740ed897c8033006411683af010a003402d8019139a148c2d0857b041e23e416784c7038e03bc010842101aa1b141f7401980b6021400c808900320ebc00c805b01f2003414380850b16000c28d8d571aca05e41159311030e0ccc05580a912c2278424a84c1254e2bfc337846b0172022c0c78bce8173356c6a38417121617949be851881570064001800d00b6) (ReplayFast.packedGroup 6 0x1ba408d81190da6030c11780930fba13e434a8a24814300541ac80f1003e2fc2049cc27045d01f603b82c7007203f404c807d010a444405086ed0efe13fc67285890125028607e916100ee0d4c042803b01820d8467981030eea00e404c807d058e0ae407b833301ae022c1eb848b0862128405083cb0ab613c407d8625031e04040c687310e661fec0728ae909a211ac95140e58f260a7c58f835f013e1cfc0778b98814325844f092a709822bfc0c687310e661e4c3fd886102820a7c1ad815501421cfa060c0fd00ee03dc15c8039013201f40429161222204540728d8b075e4aa42b480c0822b00e404c807d0eea02a4509892f0aca125207fc5931c8d01de03b80e180fe285203bc0fd010a458401d80ff06ce071407b8039013201f403b9111050e030c1eb8a31086210d408a8025092a362c8f283fb2552284c36882f901c202a208ac14d18464df41bb87a9101e045454887df109a3eba08acf911f0e1f7c67c40ff807203f404c807d00ee02148b09111050e030c36386e901fe10d41fd8961254e12544f087df18460d1c49240ff81fa00e404c807d009302141eb403b806a0d2c1a683490eea029c00a801b0dda01249728577007603fc198805f2672112a07fc6ed024a4c7c07f853b03fe3084613403b8dda0d2400a81cb02d60c7426d803b01ce14ec0f6404980361bb401a834906961d5c0f58775043e15dc369911101320cc427293390c9d006e01a8349069a01246848937018607ac03c80770892006c61781d50a75006e01a83490092342449b807900ee07ac3c8834b22c200e406191ab014e0d3400d8b51042e21b436680fb14fa06f451e40fb8ace0eba00dcd0903d624dc114810300f201dc2249161010a01f40948775018646ac06b8015014e0ccc045826b05ca06b400d84f90baa2a1c21b8225091605341d780710a9e168c07d8025105a063439a87870f020454466840716060bfc5654115804a00c41588b9b2532114496140fb828e045403682ff15122dec5c280fb16f901b6558806d17f1051e0188cbd2206237a08ac333022a1b6c2c985bd104e1d844118261054a1a3a08ac027080e2fdc17f8b808093052402440cba6ee1fdc0a7406d93ee2ce453c8bec809301b4024803506960d248b0807b0a3e0eba03dc01503da10f45fd81ad281615e2036c03506920d34024834b002a45843bb801d013601b40d7840708dd012601a834b014e1dd41a493c900920c7447d93390a3a15c411782eb05da0d84038837d014a45841fa8bff075a0412024c149006a0d341a48c33002a0d2c08a87ed106a032c003804900f620b2024c0152792171408b8031000e01242c99161028e05bc0ce81e88093012406640cb806a0d341a48c330fda20d489680152792171408b85df06960ccc045818502ae164c0668303156227dc59c8bed17c607641af809f0922032a0abc349002a0d341a583330116009441681450db6055c181849b15f9061601a834d069230cc3f680152792171408b834b032206140a283031615061641a801522c206120c8c0cd06062fe20c2c14706062ad405d8151880e27ea0a3c1e50349045601a834927920d34617834b014e089429d407b81ba051201ac03500f6030c074c4b7034d01ee01a81671b2e1b0c19787ed0d8a04c43ea81b101d201ec15a8b8704f6005461981910ab2086a074c03502ce365c361832f0fda13f427784f702621f540d881e703aa03a432582db1a6103a629d81ee806b1dd48b9803524ae46ac03c832f0d861b341b381eb25ca051c0748114828f00d43ba91ab24ae01e419786c306ce07ac97282b50d9a01dc0619173045e4c6c1fe8a3c806b45cc3ba8035263e00ec95e8d6b0da6084c197922f045a1b2c36186cd0cda0d9c11381c505f20a040c2854d028e10b41cb83931399051e22f867c806b1dd40f78003006a1bb41b381c32216051c6109338828f0fac01a40e581c2009201ac1ef01ca1b0c1b381eb038e427c33986cd0362000c8b9822f028e005401a83d107f605420a3c1ef22e60ad498d83fd028d07be15682d500290796027840714d6319452f419d955e101c55940e5a2e6029c0d8800301ca4c7c3f681ef045e30cc36283c919650396053800301ca332400c81b11ad60cbc8be81c30396290c117836719e61b1436381e5006a0054994931b158d00d600c80350aa628041ca830311a503960d883d1033a1b14363800303de0cbc0e683fb01c907be053931f0fda08bc0f2c4f718664ca4112419d814e06c41b380030386442c197917d257e1fb411784a1033a0c9a0d8d21d003230220cec4f71d0d058e15a801482af25ec4c1881b1301051619181448157458426080ab22c2006446d40aba2c203340278529012a033405580db880e013a055c1e7015645840668a2114be055c06d862482af013c199834b0fde28e206dd16100324abc25b81e7247e142c3638a2a819b458453380cd14c200940ab8a050c4a006425b83d7253629bc246865909820efc1d888db255e079c0ce801502c6036c91f834b06c628ec288920314da1f9c424887481b7067400a81e7077e142c06d86c70b0a365c288888a82c7079c0b18d3d1aea142a0cec4b708ae50bc0b186c70a15055e2608a67091e055c027808d003218940ce8a6f0dba0d1c66591df0e621f9c92c84110f66288c52c84471551)) (q (ReplayFast.packedGroup 6 0x8ea06fc3530029036e65587c7196d03664fa859313e1032e1a480148183002429d40bd8c12005202ec0850a6e017412d8f9a817700240ad40b581762ab2058d311002902be07e8014814f02147c28e9904b24232044d417002901968b092a301120192035c06b01b1028615185c881134a6c044808f845a0162044c6ed1b2e50dc00a87d503ce4a6c00b80850012022429d80970336023c04c911306d608fc0fc82e8811f1f540429437002a4a6c00b80090dda365c29d8097033e066c0f39281018e121c42f8bb710ee0b5c88b8623170e023c46a83e30771022600a80850eae03cc04b9309022d01969518065045a016404282de80cb4a8c04480930a9e01fc25a8064813321e445e40658666026c1cf85a90942019204bc1871f0204f48424093801208ba044d2a3001208bc042854f0006326c03f809b06660e7c2d481bb00cb007400b809b089a21ac5dc840713a100169e587070e1e43b440c938d07ba0b5c16c85510009016e15b801480b3273402d848b0826016c2458059002e02143ea81e714560e44363923f0c4a4abc27584d307320edc1b2810480b7005c02d84b70111016e00b801d01360e7c10a805b0076024c205405b80b2005c042800900b60f6c04b8587005622fc1bc80651f7639ac1278fd680cb1eb4387802b008e4a3403280b31d71016e00b809b010a3aac02d908c812f005c04d8085007a370402dc5d7080e016a045c913218901661b18017003a026c02c942f06920e7c045840b042a024e20389bc8117122c209405980b2005c00e8203010a005495185e70116122c1f093c90ed5022e1b18333003a005c04d80850d1e214c428879f0ec6098404583db07620ef4049840703c2365c02d40938136262c4e8821523ea26f46cb895e811302140048fe7219641fc85989131c6d01661b1805904220b1432681b706ba187430f83bf07cd016602c808506b200ec1ed83bf0ca214940be405986c60d441a5880d010a1944092852500b20efc18640818466097c077875e80134584004407d8e421c34057407989da13dc2a085450a9205f465d405d82fe3a6201cc0db0199002600c803900120f6a01cd2a9010a00e401d9302807300e4001800900f211b402e84ff02f9017603c80390006308402e407980f200b401d916102920174a09810480bb01741b1803b005a005401c82272612045c00b929b0d2a029c073407980ba00e4163814905760a1c113803b06c645841a98351102a029c00b8079270201449be8fa280f3039c1129175094206ea02ec03b260600e4016822700ba17440019173003217fc01d8c2311a6094447a8135106e1eb43828079050e287c0bb87751dda0a1203cc03b005a217c22281d70ee9017616581b50029016623681be8073089c01c802d03dd008e04b80950045015685d824d202d01468578c8f1f2d00e61158227001200b401d836306c2011402a81cd03a2303c02c822300720fd42d7805100920f54293850104de361c1ac4051805a01141a881a1098a10ea01cc227005a011402880390342034c21d4051844e00b4022836306c201540e4822b00a2216c3ba8d6922c2006495480170ed64a8a02cc03b26661b541a8877505c10156113802d008a0d841b1803b00aa029417586d51a190156113802d008a0d845a9803b00f206540ba84a100120122022c2d103da0052004c227010a01542c38009008a22e47634045801202641158045216e38ac5148f9a808b161c03e9400801308ac2ff80550066161c1bf8009008a024c04440458b0e015402e82510f4a43c43d68753013208ac2ff80331e56374476793bb04163c841438187022e0164040400980ba08ac2ff805500660dfc3d6872301320f440458c2b01423eac6f48fa7197204d40c18d9119d6098405a80b1001201143b280df02f60702050c05d045617fc04c809318560154019837f0f5a1c8c2c38de711fa04d43598ceb1eda002400080df050e08e40bb8bbf00760d6204cc05d045617fc02a803307a2161c0188cbd1cae0de43d290f10f8633749dd81ab1a960f8c04c8c991e963e04178857319a2325c2ab84090cfe14ac29686d90cf6133c2a340998b0e015402e80330456001c65e83790f4a43c401885ff19ba4eec0d580590f5a1d4c46980cb04160a1c04981170103174401d8bd680b301641f98080812708ac03ec5bb02e101762c38055117a215c6da82530292013c066822b037212742dd8a291cb90156115858722c2006403e83c1005a1d74049805d03260154076405d80fa0f042c39161003200b43ae8361077a01741a4878d08fd0176049858722c201f401680990b0e458400c807d078200b43ae8361017a0d8c1fe805d1cb610d467e409980320f8c2a185ea8127458400c858700fa00b424e83e307e611c46da939321f21e8c60e849680fb4aa48b089cc80bb22f43ae80150f8a21e201cc36306a200543e281ec805b01f4049805d1982079c6848a2b0d8a0054061803b005a08a4076840d170e14ec5f8402d812601f4660929b1a121f548b98085018600ec981802d11e6234c47a813b015500b69818d09018600b46608039012a0472016c01517e2283c29d8c2f1ab200b2049c0f303d633cc08c807d018600ec05080f303d633cc08d8039013202143748083096a024c00181f6812703cc25a80390132020c0f58cf3112e) (ReplayFast.packedGroup 6 0x2b545d085930292488c01680bb151a1dac046822d0481014e05e80d100a62b2c5bf8b7500dd014e0298c5b0161014e119806f2446014c30b8aac81a34c4469040bd93ea2f845c08ba3160a027c08892790ede488c08f8aae815707740558ba517c62e0c0aa83170222049c3cd40ab892607742f380ab172e2dac17f80d08157179c08583b308ca2dda039c9f7136e27e408589c680a745bc92d92288037458400d80bd0156014c1a6807301ca0642039c05300e605bc0cb407380e60582070c56b0eae1b246a640738156006c1a4801500a61bb405e814308f615ac329862300e6119c05482fd1626101c4c340739652101c4c7401b817a01cc00d8da501ea02f403986770156006c07086ed0faa0d9c0b981c302ce03e451181e5141503e600a80ab0036050c1e6851101f20cb20b3ca81080e255a0a1c01b0c6205c2070c0bd00e6038400d40f5817a01cc1ba801a80e702ac05e8053032201cc072c4071331014e05e805301c902f6055899316662ae405e834b069a29fc59b8c65080a2cbc8f58b22817b050c055803b1572264c00c80f514fe02347508341068e00540be81690179050e55c80ab166600642c9817d181202f207ac0ab0076079c0b384b7035103960728b34817b05ec59b40ab815645840cb40ab817a0614055921d253603d461681eb002a05bc072899314fe2cd4046811916220bfc1368149005a4a047404119801204643e6814282df0024318818681eb48740b040ab817a03d491180aa81eb458405e80f502c3013c5118407144103d68b0800901ea01941698183166903d606191610c62014c9888a4c818707ac00491b5023247fc362836706b20ae48a140bd82c2030c05e9161166d030e05e921d157202f490e8b1f02c202f40be921d166a4a6c53f816f01860d4c00a830301ba02ec00340c382de000c0c280bd243a4a6c53f833b02c205f459a80190dd20d9c03a81c50186199425a86ac8187002490e801923a6030c180863d162203d40fe82f8818702a446988bf0062030c0b6416f830a02f490e929b14fe0cec0b0817d166a0064374816f0d521c2c33286630acd05be05e921d13264a6c53f808d02c205f459a812906a6005407a830301ba22440b7800728260bdc940822d00c105f63189161166e18040be8ab8832318c459d8601004a05f66ab8064817b039431880bd02e3019455b40bd8ad6215423d856b02c22cb42338d57184202a458a82fd01790586094818506b619dc32d9161003205f436d81910b260cf40c9801b0c621bb4032856b08f6355c610918d1852194c2ef86130d1221242888a150d36169c2d2817106b2058403a417183ce230c44c81711319064e0c28191067a45840be86db0cb604a41ad81930c621bb4032856b08f6355c6108653164e177c58886130d12213c42487870d36169c591819514fe50dc00a820f24e906564c985930db600646d6877b165d064e8b08993030a06440be85930db600640c98a7f1b5a1014597877b1645064e33b9161166a06140c8833d02fa164c00480190252064c1a8909920b6224418091171621064e59a801503260c0c9cc80a88327504c5264191830a458426a817d9666009400d863100ca15ac23d8d5718422ca42ef8b1308ce0ecc0548a8105fa05f20c2c185032205ec8b08b168323061458d921d00a62c5a0c3c2d300c906164c48b190b36101c58b418380362cf2072c0e5080e014c59c417b81ca006c0bd405381ca006c029817b880e2cea07ac36d0029020e1a8801480a7020c02980148107063c072808325360612041c0e501ea020c6c9817b080e2cc46439131165105ee2038b18810707ac04181d281eb03942038a2281cb25b44cb801b1332060c0c884cd00324a6c4ab80f50ff61ccc3fe872b002a0d0407288972132013c11a83031a65039600484cd00320644054830305fe013c072898681eb26546c2899102f603d44c5418380362664029c4cd0032505a00dc4cd0032060c4ca899712da164c0c88053030e0d4484c833d131203a400d82b50262154425d4187932a164c4ab81dd068e22bc19a817b131247ac4c840538306265c4b68191132a164c00a85e70686061c029895683231194235898f2262013a0c3c015132e02a41819223009d060e0c381832446060c20384cd0032288c235818f002a0d44012800901520c04589846919ee2c6430c833d045a0afc385418f88d60db20c1c183030b101c5404183830600549888183002a06140c3840711ba23845118b1908d60d520c2c349056a006c0c28187880e2ce20c2c1850012101c04683471cca288c5898e8b05b2320a0c2c4cd032d060e203849303c62ce462385e7144644c459480d105fe20745894171880e05c20bfca15002905f6a1b801482f71004203898c82eb30ec00a417188062c920b6c13b10d1028e05180a882d715ac00180150c6201940b68ac905fa284202bc56b045a08ac6a78da100ae29f20adc093157e512456e4157859200520a3c407130503de07b801482830a2c8244125884600c208ec04f08ce279208dc085017e094c15388bc822f0214022802d013104562c98085068e22bc19a877b138504160ce896a8203101c4ae40b794d60cec02780cd0fde02dc52f406f8b520d7c36d865b00de49e207dc77b254d03b60428ddf04b238aa073c0bf117a18e490240e5896a))) (q (q (ReplayFast.packedGroup 6 0x183c0194041807a01d490c892c8067033c012400b801608ac001805100660ae400a804b018e080c1b18487005a010417281ad099613f457388ff002604a42bf8a0f22c2129a020c033005a0ae400a804b0406445c40e8041002615fc9bb91610096080c2538a13054a42c2020c03305720054025820308ea0a9405f8abe80170ebc101822f00a200cc15c80150096031c02b812d21ba002c175843306c220741a58cf30081015e01982b9040608bc22c805726b60d840ea405780660ae400a804b040608bc02880c706c20d8c40e802d090e01042ed8d6902b5014601980c705720144001868300ae0d8c26540578c6215ac032822b00ae0874491816b13b602a2028c0330ca2308486e403380660aec028803b00f501461b18361040600fc019800302920aec2e88d73024614ec243888d18420bac17688fb014a014406983af00810146038848926d901060048203046e2afc23a40338082080c042805100660a1c009937d00a900ce0208203013a00cc028c0150716249c055800726ee0abc0a74033840602740a68033050e082c3a887ab25f2014202ac0990062389c09c8dcc80a300ec981809d040601cc0328051197a18e402a4041810a0104101937d26ee1be449380970146002412c816d0122398a020c09d0156080c019814d04161d44390870d011a02640208067010e08ac040408780023b5a040c0990406053401980ab04161d4438680670e9e203c390808700020202055c203124e04f463c40a19b76062c715409d9236006204cd15f1e2d021e1018033215a42dc0438f1a811b080c019814d006237347168e27027218e41854081835e041c04e407b977e217c0eb835880e745846c5406f853a0282034c203184a307a029d0af0c7a42da01cc615021204aa010c031016611f200fc56b0032009424a9299080e0f6c1df85670ad208ac092801306020c0c565801504ee140a008c01902ee008400f80390022003c5c9857e80230024117853b0ad600b40a4807b050e0524004822f0ad6006401d80532606004201ccd670041007e0108d6700720d4c00a80210026037400d809f0666007c00c855d0dd20234004822f0ac615a427d848b031a1cc439b80ef0e2e211c503891f0afe00b40b680a28073007c00c9414803f007c010c021003205dc4e68c09123e00e403484b500db1ba435786a706a6198c00a811710120a0c3ba811a80d300640bb84b500920e1c1f04039896a0064004817700920f841c3853a8043006c04f808d139a026c00e8017080e0d1c6328081171647ac5dc4013807207ac0a58103029200b4007889701c2364c2528c2d103a004c13e916100324a6c036882d00420054374801b1ace1db403480031a9901a601285a906be234406d80d5029a20dc3d6870f00d2019c04f8047107e1dbc0938313038101b600a881d029200b405d92811ace026201cc00f22c203341f6803900de01b4501406f809e006462484ab097200543f081fa80db19dc00c801b016e302451c400fa2c2003c02780cd00da14a4029c0cd009e006c2038009019a013c5358a6900a6445c51a861700de28e401d82b31406319426080b914bd014e0668a6b0b26013c00c8a570c2a01bc51c803b00a601cc1598a0280e70234916405380320d2c029406d8036003c066804f22c20064376856b07da194c309803914d601bc51c8d9700a7280c07581e4801f0384898801b00a600940a49223103a00b405d800f00da02d4988801506b20d040398bf1013e023411680ab1d1615545fc406da622043a007c053004a0524016917f103a488c89881eb22c200640078aab15622a94544846501520bfc00a83490159003e0298025029202ec016881d001244c48b08019016a003c5fc89f917ca2e14046846505ee02a475a8eb71cd236f411682ff0a1e1d5472c400f83d600940a5810324460064249800f13ee01b4201877b17a9003e0128149017600b406b8c9f03d6003c40e9131017a27944db846501520bfc05840bd89260d1c00d809f011a0bdc0c6822d0e62346407387670462161c8f183fa816b014c0128149017600b48b0801913e22fcc04680d080a7458400c8053007602f407280b5155e27d45fb8b05011a052405d80d181e60bda05ac0e5007600640688149017603d407d80b481eb164c00c876b01e708b45c980e681a30394068882c81cb03cc07440d1807607ac4be81db160600640a481d32622035c00a83c51b2902f6029803b2262458405e80d101ca101c4c0846512f10396203881d0152233405840d1a26207ac00c80090b26052440e80bb01a2101c0548fe51c664324023806925ce3e8c1168005218903460a480bb0b26006420381d32622005406884650bce26cc17f908481a3006449492a6817b44c40f58019028e052440e917f017a101c4f4846513f502f601d8407004e02b61b384bb0aa230fa029c01b22c2014c0568147226202f400c81492446207405d80d102a211942038105004e0cec30c822d0e15034620389e8817b101c4e540ad8036458402980ad017a101c4b940bd815a44c4911810103ba101c20089c9138226fc2328114815b006400d80bd0b26085411992230916133c0568121203902f605e9223105902f640e86e30b5244c40ee8493067e05540a480d703121cc420392991c8a201a029c81d2262006405e8053138a) (ReplayFast.packedGroup 6 0x5fc4fd89f70b2600a48628fe50d7a38cc0168005008e323475a40a180320224004801901b205fc4f9876b13a6004c03a89e3222e26d4180804902ae001a03ac0a9014200a202cc3af00b1017631e805c807b01d484c803d1fa6028c0c040a581d201a409840a3815205947e9806905b240d203ec06902c901360f9813509ba38c46f8804d1c6901be03e806e81431dac0ab86bc813b0064014803b010604142c98aaa80b302540cc8011013a004454b80af02660164000409d813203c4522409981062a5a01dc619007612ea04ac3af1b1501f63628cf700fa0be403480950345025e031814880ab00440cc8a968073009436f911702c62bc401c8ad4802b00546c5403f807e00a401780550bda008a00acda70029024e143811881230a1c104408d84860052043c28701910206071801480ff0a1c243407d884e005203cc2870bf101de143936e80e70a1c6bf400180020e22037d42f002901ae143894080d30af400a4067858a0052031c2c3002901860008f4080bb00047d540578002394202ac0011f35014e0008fa080a30004764404b80023e5a024c0011f0101160008f4a808700047ae40418002379201fc0011e8900de0008f52806b000479a403380023e92018c0011f0500be0008de8805300047d1402380023eba006c0011f11001e09b8006801739c4000c0010052008a000c0230016080c000800d075d00060058203005e08bc40a8000805f008c0058203001b000c016804480030004018800d050e080c2ff8093040e4df43a58e291c4e3894878810c804700bc62c80010062002c1018003004638146dd8e2d01da389c31c8866805f0214101822f00120034143802f0ea21eac00092f9014100a61e983d5009100060428000804734ec0064001800200a400682870016080c019822b0006008a019c001005200341438203045e17fc004820b0e9e1e3c019937d02be41a4029813b06120b5c98d40338052003414382030bfe082c3a590f10ea21c343a490f900024df485b88012151008e0a6820b0e9e1e3c9be906920823f7485790bb05b2073a000c001006608ac001800d050e4df401493e10e9e1e3c0168043004500ce101822f001600cc954881480670004101822f001200341d58033058e1bc2019c029001a0a1c9f08001005a4df43a590f100863ab47468ea9052a3a92011c00b1d5a399c7468e851d4e18e409d8bee80030034143820300160114011800126fa000c85b40018052003414382030016011429d8009040a1d4438680230066019c3d58721183a000478e403382da1c22011c0230066080c0058045040600a400682870a760024102807d0ea100ce0b681350151008e2898029001a0a1c101800b008a14ec00482050ea21eac41b80230406002c022853b04563c6a011c029001a0a1c101800b008a14ec00482050e9643c400682870b7633442718cd8801b00540058203006600fc00a803300aa0034016800b04060d8402080030a7629ec05d8079006a054c011814080670054019917300a2006402540338406153c1178009002a0d840068033005a010453d8079006a2074610802301520ebc55f4035916e0312011c81d1842008a019c037029200cc01a403fa1aa000c01f40558016080c0f6800300d101460bc803c8097080c2a7822f0012012c148828b18e5012e01482030a9e08bc0048c5d0ea21eac005804b053a40cc8b5903a809700240059377204d0106005820300c201ac03180da806f00dc00580310546371a01fc075053a0a44816403785160a5c0034035801611e432380a8806705b40a24023989a284a005c0230066002c1018a2b0faa079c94d86c3006a00b401b853b025a437461982eb252606ca01bd1730032005403793770406015a01ac20303de01440254023806603f4019800b040607bc00180510a7645cc3ea80250292008c98d89ef075632a2011c00b04ea08840118203007e130a019c041018e002c101803321ba0154115805d002a09f4006803700de00d45208cef0b8d017602a8041006643740058203050e01dc0428c59029a082c3a887ab00ba01cc03dc129002603c202ec2031482208493e805d014d01ce8b9807f040627bc00f8d8a80ab00cc101822f2636002400591730756362a019c0410016080c02a8003045600cc00a800d006e00b402bca41054a171a01bc01500de00dc101800d029a05d486b875100ae0a741558adc80af1eac386803d24fa3f64576905c8067015411580030082002c1018287194201dc03f9173010a015c03880331522095412b84bd027e171a038d1a70dee492a02bcc590406053410587510f5600f402b80a724fa290202bc203029a081c3a7878f05ae00f4101937d14e228740e7908e80ab01040058203045e002402a82c1025a00540069173103a308421a843325c21f8488e85531426334c14e80a880ab080c11780090082002c0388203045e088c042852700ae0024016917305ae0a1c6508033040616d462c90d70e9e1e3c3a887ab00a901c600a937700df3064320908e80af1ba43db405580ea01541838d89088618dc03190a680ab00f403a8c1d20a50106005820303de000c028804b00820a1c29d931b02920eac508924300a9014610180c0809700540378007055230f2020c2730016080c0f7800322e62eb410181ef0a76002414383ed0082)) (q (ReplayFast.packedGroup 5 0x4a007c003010a001400d8013001e0bf4003802d001608b4010400b802a02140048005009200d4005858d0b2207d410c85c7117a015c464836300fe044c2e18042801f00540088001001e07c494d8df8801f000400a802b184221542038b8080034584000400b8a7600c2000c677002a000c008800f0002002c0428005019a063c1818aab000e00b446d40018cee000c005800080330054558802b003100060018d670001008e5588aab08f6119c5524019956230845444001801e00540088019019a00540428001005a15fc2c3899a803300540048ab1005608ba007c0031ace005400185930cee003c00b8085009204ec0174017802a021400480a900523f941168e33011642ba001d1610136000c00a8011003a4a6c00b40038136001400a80650bce19dc2c98019011e021401180490006017200fc08f0091006600a85930cee02140478028802f101c54b4015a2c200544be8005003226040c78016803300544be80051b16004c2b5847b025230844bc8ee1087d005e0098974802b009400f8094801704a40074005a2c20064002822d000608ac013800b002a00ac01c8033002e004c094803701fe181a019c0190072009c01980d8807300fc0244037802211ac2038081156100ce0088033002602640788081140500ce00c8001005a18342c3801907b500ae318856b00c900560058019000a08b4001822b004e02a40308041008e0054025802926c6010200ac22d0082012c01583690456018402381f50032006c01d80cb01060ccc0018033005205340088055013a067400981e3080e19e41bb812f151e12143d1815d02b1002e002800b006e0054058804e802b25f4094846b002a260201bc005004a007e203801f00262b7a00fc22d000200b400f8ade802b000c2b5893080170064002822d045600a403080410096011c9b18019000a08b4001822b004e012c020803300c200a400d80250b52153c1af809f080e2c1400a8681160600340059102804f037c37480710aba0232005c1df004a1b6c04180cb105a310401c8baf1595001600c8089012a01640508005001611ac232804f0026273c0f580f725d1002e1d78064800b006c04a805900320014318800b009e01ec04180cb018612940138097005200dc2c98233138d002e00c809500b2028400280a9001201d4180800b009a07a404180a500a600f44fc833d138d014e04180090b2601bc4dd404d81520c04004804d00a6164c02d89b680a700244dd816319ee272c034833b02c9002e029803b0c6e020c06581e9001627e41d989c680b700240268cf7068e01f2026c0a900ce016c031804c800b02a400480650026) (q (ReplayFast.packedGroup 4 0x4a48b08b9c800b001c00a8003000200148b086ed00560e74010805f13e2047404880a8800f4584001800d001e004c003802d000a063c00d80a90002002400589b4801f000c0028303002500368b080150006000400680a90036004c0038009005a02ec6ab89b90017359c005400d8006008400a80030002001402782fd0022006400b8593003a4a6c007834101ba359c00a8085000a0034028834d00e608fc03c401d802a00044fd8025137500660028001009e0bf40018467001201ac23d89b2801300540008009222e00944f14011802a00044f980251369003e00a800112b600944b440038136458400a80650c62006c00080050022000c00c804f03d603c46c984a5012626bc4de8233001e01dc0224019831e274a008c01d002200540428593003d0046000801500ca0014181804f05fe20744d7400f802a39f40024003802a0194000800506060bfc02781eb1b26024c4d74001a2c2000400a8003000a004400780190046063c009402397ea4a6c55540198032003c00a80110002000c002801305fa02a4003802301764a6c6ab8bf88033003c00a80110002006494d8bf9170a00960158c20801f003c00a80110002000c0428005002604a40c78303000e00b405d80252536157403984b5047e021c0364025810a236c55740218252) (ReplayFast.packedGroup 0 0x40018007000a27dc00780a90026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31995 : (runProg 6 (evenMask 217) (s31995,get4 s31995 0) p31995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h84 h86 h88 h92 h96 h98 h102 h104 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7432 u92 92),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4916,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2038 40),Z5942,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3003 106),(R (R Z6806 u68 68) u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u72 72),(R Z7684 u92 92),(R u65 Z233 65)⟩,⟨Z1285,(R (R Z5099 u87 87) u120 120),Z1285,Z1285⟩,⟨Z2342,Z6153,Z2342,Z2342⟩,⟨Z3195,(R Z6959 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z506,(R Z4502 u120 120),Z506,Z506⟩,⟨Z1404,(R (R Z5412 u86 86) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2538 113),Z6408,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7113 u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R Z4797 u72 72) u86 86),Z689,Z689⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6627,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,(R Z7236 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,Z7486,(R u65 Z31 65)⟩,⟨(R u84 Z951 84),(R Z4962 u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2113 106),(R Z6007 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R Z6837 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4138,Z7729,(R u15 Z309 15)⟩,⟨Z1301,(R Z5169 u120 120),Z1301,Z1301⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6195 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3221,Z6990,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z555 79),Z4694,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2572 113),(R (R Z6475 u92 92) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,Z7143,Z3418,Z3418⟩⟩,⟨⟨Z717,(R Z4818 u72 72),Z717,Z717⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R (R Z2801 u86 86) u120 120),Z6696,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3620,(R Z7284 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7595 u98 98),Z88⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5015 u36 36),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6043,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3093,Z6890,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4301 u86 86) u120 120),(R Z7844 u108 108),(R u1 Z426 1)⟩,⟨Z1324,(R Z5334 u86 86),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6232,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7040,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,(R Z4738 u72 72),Z590,Z590⟩,⟨Z1517,Z5517,Z1517,Z1517⟩,⟨(R u113 Z2624 113),Z6532,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R Z7183 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R Z4843 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),(R (R Z5783 u36 36) u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),(R Z6729 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3689,Z7324,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R (R Z7644 u92 92) u98 98),(R Z162 u20 20)⟩,⟨(R Z1102 u24 24),(R Z5048 u120 120),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2240 u108 108),Z6100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6917,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4359 u87 87) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1355,(R (R (R Z5379 u36 36) u86 86) u120 120),Z1355,Z1355⟩,⟨(R u49 Z2513 49),(R Z6304 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3270 63),(R Z7072 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4760 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5582,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u84 Z2682 84),(R Z6568 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3528,(R Z7217 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z765 15),(R Z4882 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5859,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2966,(R Z6755 u68 68),Z2966,Z2966⟩,⟨Z3727,(R Z7372 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,Z7440,(R u1 Z9 1)⟩,⟨(R Z887 u20 20),Z4920,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5960 u68 68),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z3007 106),(R Z6816 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z244,Z4050,(R Z7693 u98 98),Z244⟩,⟨Z1289,(R Z5124 u120 120),Z1289,Z1289⟩,⟨Z2347,Z6160,Z2347,Z2347⟩,⟨Z3199,Z6970,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),(R Z4574 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1418 u20 20),(R (R Z5416 u86 86) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2543 49),Z6420,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7118 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z694,(R (R Z4801 u72 72) u87 87),Z694,Z694⟩,⟨(R Z1788 u36 36),(R Z5667 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z6664,Z2750,Z2750⟩,⟨Z3578,(R Z7243 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R (R Z7573 u92 92) u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),Z4973,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2121,(R Z6016 u68 68),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z6845 u68 68) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u120 120),(R Z7739 u98 98),(R u15 Z320 15)⟩,⟨Z1305,Z5185,Z1305,Z1305⟩,⟨(R u102 Z2383 102),Z6204,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,(R Z6998 u98 98),Z3225,Z3225⟩⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R Z1494 u95 95),(R (R Z5496 u87 87) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2594,(R Z6488 u92 92),Z2594,Z2594⟩,⟨Z3433,(R Z7166 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z721,(R (R Z4823 u72 72) u120 120),Z721,Z721⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5762 u36 36),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u63 Z2815 63),Z6704,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7289,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7624 u108 108),(R u1 Z92 1)⟩,⟨Z1081,(R Z5019 u36 36),Z1081,Z1081⟩,⟨Z2198,(R Z6064 u98 98),Z2198,Z2198⟩,⟨Z3108,Z6900,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u86 86),(R Z7848 u108 108),(R u65 Z441 65)⟩,⟨Z1334,(R (R Z5342 u36 36) u86 86),Z1334,Z1334⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6252,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7048 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4745 u72 72),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u96 Z1527 96),(R Z5546 u36 36),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2635 113),(R Z6540 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,Z7189,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R Z4847 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R (R Z5787 u36 36) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3696,(R Z7332 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z3986 u72 72) u86 86),(R (R Z7650 u92 92) u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z5052,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2252,Z6112,Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R Z6927 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,Z4374,Z486,Z486⟩,⟨Z1366,(R (R Z5394 u86 86) u120 120),Z1366,Z1366⟩,⟨(R u49 Z2521 49),Z6316,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7081,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4766 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5594,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2689 84),Z6588,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3538,(R Z7222 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z788 79),(R Z4893 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1983 40),(R Z5863 u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2980,(R Z6762 u68 68),Z2980,Z2980⟩,⟨Z3735,Z7394,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7448 u98 98) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R (R Z4942 u36 36) u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,(R Z5972 u68 68),Z2083,Z2083⟩,⟨Z3013,(R (R (R Z6824 u68 68) u92 92) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R Z270 u38 38),Z4074,(R Z7700 u108 108),(R Z270 u38 38)⟩,⟨Z1293,Z5136,Z1293,Z1293⟩,⟨Z2358,Z6172,Z2358,Z2358⟩,⟨Z3203,(R Z6978 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4579 u36 36) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1467,(R Z5439 u87 87),Z1467,Z1467⟩,⟨(R u49 Z2547 49),Z6440,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,Z7125,Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z4808 u72 72) u87 87),Z702,Z702⟩,⟨Z1798,(R Z5671 u36 36),Z1798,Z1798⟩,⟨Z2766,(R Z6680 u108 108),Z2766,Z2766⟩,⟨Z3587,Z7247,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R Z7577 u92 92),(R u1 Z42 1)⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R Z6024 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3071,(R (R Z6875 u68 68) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u40 Z360 40),(R Z4258 u86 86),(R (R Z7762 u98 98) u108 108),(R u40 Z360 40)⟩,⟨Z1309,(R Z5190 u120 120),Z1309,Z1309⟩,⟨(R u106 Z2387 106),Z6219,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3229,(R Z7011 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z574,(R Z4722 u120 120),Z574,Z574⟩,⟨(R Z1499 u95 95),(R (R Z5500 u87 87) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2598 49),(R Z6496 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z729 15),(R Z4830 u72 72),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1871,(R Z5766 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6713 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z7294,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,Z7632,(R u65 Z126 65)⟩,⟨Z1085,(R Z5033 u120 120),Z1085,Z1085⟩,⟨Z2212,Z6085,Z2212,Z2212⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z6905 u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4322 u87 87),Z7852,(R u65 Z450 65)⟩,⟨(R Z1338 u92 92),(R (R Z5353 u36 36) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2477,Z6272,Z2477,Z2477⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4749 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1538 96),Z5562,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2652,(R (R Z6552 u98 98) u108 108),Z2652,Z2652⟩,⟨Z3495,Z7193,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4863 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),Z5833,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2947 113),(R Z6746 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,(R Z7342 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R (R Z7662 u92 92) u108 108),(R u1 Z201 1)⟩,⟨Z1260,Z5056,Z1260,Z1260⟩,⟨(R (R Z2266 u36 36) u42 42),Z6128,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6934 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z497,Z4418,Z497,Z497⟩,⟨Z1387,(R Z5404 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2527 113),Z6335,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7102 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4786 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5614 u36 36) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6599,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,Z7226,Z3543,Z3543⟩⟩,⟨⟨Z811,(R (R Z4898 u72 72) u120 120),Z811,Z811⟩,⟨Z2015,Z5868,Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R (R Z6774 u68 68) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3745,Z7421,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7459,(R u65 Z25 65)⟩,⟨Z935,(R (R Z4949 u86 86) u120 120),Z935,Z935⟩,⟨(R Z2107 u42 42),(R (R Z5991 u68 68) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3036 63),(R (R Z6829 u68 68) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4118,(R Z7725 u108 108),(R (R Z294 u72 72) u86 86)⟩,⟨Z1297,(R (R Z5154 u36 36) u120 120),Z1297,Z1297⟩,⟨(R Z2372 u38 38),(R Z6185 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3214,(R Z6982 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z544 79),Z4636,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1471,(R (R Z5451 u87 87) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R (R Z6456 u92 92) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z7133 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z709,(R (R Z4812 u72 72) u87 87),Z709,Z709⟩,⟨Z1809,Z5698,Z1809,Z1809⟩,⟨(R Z2776 u38 38),(R Z6688 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3594,(R Z7254 u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7585,(R u65 Z66 65)⟩,⟨Z1038,Z4998,Z1038,Z1038⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6032,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3087,(R Z6880 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z406,(R (R Z4276 u36 36) u86 86),(R Z7767 u98 98),Z406⟩,⟨Z1320,(R (R Z5323 u86 86) u87 87),Z1320,Z1320⟩,⟨(R u102 Z2394 102),Z6225,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),Z7034,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z581,(R Z4733 u72 72),Z581,Z581⟩,⟨Z1507,(R (R Z5506 u87 87) u120 120),Z1507,Z1507⟩,⟨Z2619,Z6519,Z2619,Z2619⟩,⟨Z3456,(R Z7178 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R Z4836 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R Z5779 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,(R Z6720 u68 68),Z2870,Z2870⟩,⟨Z3651,(R Z7302 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R Z7640 u92 92),(R u65 Z130 65)⟩,⟨Z1095,(R Z5044 u120 120),Z1095,Z1095⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z6912 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,(R Z4350 u87 87),Z462,Z462⟩,⟨Z1343,(R Z5362 u86 86),Z1343,Z1343⟩,⟨(R Z2504 u104 104),Z6288,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),Z7067,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4754 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1551 u86 86),(R Z5574 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6560 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3505,Z7200,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4867 u36 36) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5837,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z6751 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,Z7352,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4026 u72 72),(R (R Z7680 u92 92) u108 108),(R u65 Z225 65)⟩,⟨Z1268,(R Z5084 u86 86),Z1268,Z1268⟩,⟨Z2317,Z6139,Z2317,Z2317⟩,⟨Z3182,(R Z6941 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z502,Z4466,Z502,Z502⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5408 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2531 113),Z6344,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R Z7107 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z676,(R (R Z4793 u72 72) u86 86),Z676,Z676⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5643,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6616,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,(R Z7230 u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4902 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5872 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),(R (R Z6783 u68 68) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3758,(R Z7425 u92 92),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7433 u92 92),(R u1 Z4 1)⟩,⟨Z864,Z4917,Z864,Z864⟩,⟨(R u40 Z2039 40),(R Z5955 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3004,(R Z6807 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z237 65),(R Z4045 u72 72),(R Z7685 u92 92),(R u65 Z237 65)⟩,⟨Z1286,Z5111,Z1286,Z1286⟩,⟨Z2343,Z6155,Z2343,Z2343⟩,⟨Z3196,Z6960,Z3196,Z3196⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1410,(R Z5413 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2540 113),(R Z6411 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z7115 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z690,(R (R Z4798 u72 72) u86 86),Z690,Z690⟩,⟨Z1783,(R Z5650 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6656 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z7237 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7488,(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R (R Z4963 u87 87) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2115 106),(R Z6008 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R Z6838 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4142,Z7730,(R u15 Z314 15)⟩,⟨Z1302,Z5179,Z1302,Z1302⟩,⟨(R u106 Z2380 106),(R Z6196 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3222,Z6991,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z556 79),Z4696,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R Z5484 u87 87),Z1482,Z1482⟩,⟨(R u113 Z2574 113),(R (R Z6476 u92 92) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3420,(R Z7163 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z718,(R Z4820 u72 72),Z718,Z718⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨Z2806,Z6699,Z2806,Z2806⟩,⟨Z3632,(R Z7285 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z7596 u98 98),(R u1 Z89 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5016 u36 36),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2191,Z6052,Z2191,Z2191⟩,⟨Z3094,(R Z6891 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4302 u86 86) u120 120),(R Z7845 u108 108),(R u65 Z434 65)⟩,⟨Z1331,(R Z5336 u86 86),Z1331,Z1331⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6236,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7041 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4739 u72 72),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1518,(R Z5518 u120 120),Z1518,Z1518⟩,⟨(R u113 Z2632 113),(R Z6535 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,Z7184,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R Z4844 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),(R Z5784 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R Z6731 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3690,Z7326,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3911 u86 86),(R (R (R Z7647 u92 92) u98 98) u108 108),(R Z163 u36 36)⟩,⟨Z1145,Z5049,Z1145,Z1145⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6920 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4362 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1361,(R (R Z5380 u36 36) u86 86),Z1361,Z1361⟩,⟨(R u49 Z2514 49),Z6308,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7077 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4763 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5583,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u84 Z2683 84),Z6572,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3531,Z7218,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z767 15),(R Z4890 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z5860 u120 120),Z1977,Z1977⟩,⟨Z2972,(R Z6758 u68 68),Z2972,Z2972⟩,⟨Z3729,(R Z7389 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7441,(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R (R Z4937 u86 86) u87 87),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5963 u68 68),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u106 Z3008 106),(R Z6817 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z247,(R Z4058 u86 86),(R Z7694 u98 98),Z247⟩,⟨Z1290,(R Z5128 u36 36),Z1290,Z1290⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨Z3200,(R Z6971 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),(R Z4576 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5417 u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2544 49),Z6428,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,Z7119,Z3355,Z3355⟩⟩,⟨⟨Z695,(R (R (R Z4803 u36 36) u72 72) u87 87),Z695,Z695⟩,⟨(R Z1789 u36 36),(R Z5668 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z6671,Z2753,Z2753⟩,⟨Z3579,Z7244,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z7574 u92 92),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4974,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2128,(R Z6019 u68 68),Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4182,(R Z7757 u98 98),(R u79 Z341 79)⟩,⟨Z1306,(R Z5187 u120 120),Z1306,Z1306⟩,⟨Z2384,Z6212,Z2384,Z2384⟩,⟨Z3226,(R Z6999 u98 98),Z3226,Z3226⟩⟩,⟨⟨Z567,(R Z4710 u120 120),Z567,Z567⟩,⟨(R Z1495 u95 95),(R Z5497 u87 87),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2595 49),(R Z6491 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7170,Z3434,Z3434⟩⟩,⟨⟨Z722,(R Z4824 u72 72),Z722,Z722⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5763 u36 36),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u63 Z2824 63),Z6707,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,Z7290,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R Z7626 u108 108),(R u1 Z100 1)⟩,⟨Z1082,(R Z5020 u36 36),Z1082,Z1082⟩,⟨Z2203,Z6068,Z2203,Z2203⟩,⟨(R Z3118 u108 108),Z6901,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u86 86),Z7849,(R u65 Z446 65)⟩,⟨(R Z1335 u92 92),(R Z5348 u86 86),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6256 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7049,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4746 u72 72),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u96 Z1529 96),(R Z5547 u36 36),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2636 113),(R Z6547 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R Z7190 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R Z4848 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,(R Z5788 u36 36),Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R Z6737 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,(R (R Z7333 u92 92) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z3990 u72 72) u87 87),(R (R Z7651 u92 92) u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨Z1235,Z5053,Z1235,Z1235⟩,⟨Z2261,Z6120,Z2261,Z2261⟩,⟨(R u127 Z3162 127),Z6930,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4402,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1381,(R Z5395 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2524 49),Z6319,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R Z7095 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4767 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5595 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2693 84),Z6592,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3539,Z7223,Z3539,Z3539⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4894 u72 72),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨Z2983,(R Z6763 u68 68),Z2983,Z2983⟩,⟨Z3737,(R Z7411 u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7450 u98 98),(R u65 Z21 65)⟩,⟨(R Z915 u86 86),(R Z4946 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2095,(R Z5980 u68 68),Z2095,Z2095⟩,⟨Z3018,(R (R Z6826 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R Z4081 u36 36),Z7709,(R Z272 u38 38)⟩,⟨Z1294,Z5137,Z1294,Z1294⟩,⟨Z2364,Z6175,Z2364,Z2364⟩,⟨Z3208,(R Z6979 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z536,(R (R Z4580 u36 36) u120 120),Z536,Z536⟩,⟨Z1468,(R (R Z5440 u87 87) u120 120),Z1468,Z1468⟩,⟨(R u49 Z2548 49),Z6448,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩,⟨⟨Z703,(R (R Z4809 u72 72) u87 87),Z703,Z703⟩,⟨Z1799,Z5683,Z1799,Z1799⟩,⟨Z2768,(R Z6683 u108 108),Z2768,Z2768⟩,⟨Z3589,(R Z7248 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R Z7578 u98 98),(R u1 Z43 1)⟩,⟨Z1025,Z4978,Z1025,Z1025⟩,⟨(R u106 Z2172 106),(R Z6027 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3084,(R (R Z6876 u68 68) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u40 Z366 40),(R Z4262 u86 86),(R Z7764 u98 98),(R u40 Z366 40)⟩,⟨Z1310,(R Z5191 u120 120),Z1310,Z1310⟩,⟨(R u102 Z2388 102),Z6220,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3232 63),(R Z7028 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z578,(R Z4726 u120 120),Z578,Z578⟩,⟨Z1500,(R (R Z5503 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2606 49),Z6500,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3452,Z7175,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z4832 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1886,(R Z5775 u36 36),Z1886,Z1886⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6714 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3645,(R Z7295 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R (R Z7633 u92 92) u98 98),(R u65 Z127 65)⟩,⟨Z1086,Z5034,Z1086,Z1086⟩,⟨Z2214,Z6087,Z2214,Z2214⟩,⟨(R (R Z3122 u92 92) u108 108),Z6906,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4330 u36 36) u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1339,(R Z5358 u86 86),Z1339,Z1339⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6276 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),(R Z7056 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4750 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1539 96),(R Z5563 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2658,(R Z6555 u98 98),Z2658,Z2658⟩,⟨Z3496,(R Z7197 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4864 u36 36) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),Z5834,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2952 113),(R Z6747 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,(R Z7348 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4010 u36 36) u72 72),(R (R Z7673 u92 92) u108 108),(R u1 Z206 1)⟩,⟨Z1262,(R Z5074 u86 86),Z1262,Z1262⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6131 u98 98),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),Z6935,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4422,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5405 u86 86) u120 120),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2528 113),Z6336,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4787 u72 72) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5628,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6600,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7227 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4899 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z5869 u120 120),Z2016,Z2016⟩,⟨Z2992,(R Z6780 u68 68),Z2992,Z2992⟩,⟨Z3746,Z7422,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7480 u108 108),(R u65 Z26 65)⟩,⟨(R Z939 u20 20),(R Z4950 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2108 u42 42),(R (R Z5992 u68 68) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z6834 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4126 u86 86),(R Z7726 u108 108),Z300⟩,⟨Z1298,(R Z5155 u36 36),Z1298,Z1298⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6188 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3216,(R Z6987 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z545 79),(R Z4638 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1478,(R Z5452 u87 87),Z1478,Z1478⟩,⟨(R u113 Z2568 113),(R Z6460 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,(R Z7134 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z714,(R Z4813 u72 72),Z714,Z714⟩,⟨Z1812,Z5700,Z1812,Z1812⟩,⟨(R Z2778 u38 38),Z6691,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7255 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7586,(R u65 Z67 65)⟩,⟨Z1046,(R Z4999 u120 120),Z1046,Z1046⟩,⟨(R (R u106 Z2185 106) u108 108),Z6035,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3088,Z6884,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),(R Z7768 u98 98),(R u1 Z414 1)⟩,⟨Z1321,(R (R (R Z5324 u86 86) u87 87) u120 120),Z1321,Z1321⟩,⟨Z2401,Z6227,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z7035,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z585,(R (R Z4735 u72 72) u86 86),Z585,Z585⟩,⟨Z1508,(R (R Z5507 u87 87) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6520,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7179,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R Z4837 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),(R (R Z5780 u36 36) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2871 40),(R (R Z6721 u68 68) u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3661,Z7305,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3882,(R Z7641 u92 92),(R Z139 u68 68)⟩,⟨Z1096,Z5045,Z1096,Z1096⟩,⟨(R Z2236 u108 108),Z6095,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z6914,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,(R Z4354 u87 87),Z465,Z465⟩,⟨Z1344,(R (R Z5376 u36 36) u86 86),Z1344,Z1344⟩,⟨(R (R Z2505 u104 104) u108 108),Z6291,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z7069,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4755 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5577,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6563 u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z4879 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5853,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z6752 u68 68) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3724,(R (R Z7357 u98 98) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4030 u72 72),(R (R Z7681 u92 92) u108 108),(R u65 Z226 65)⟩,⟨Z1273,(R (R Z5085 u86 86) u120 120),Z1273,Z1273⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨Z3185,Z6943,Z3185,Z3185⟩⟩,⟨⟨(R u106 Z503 106),(R Z4474 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1393 u95 95),(R (R Z5409 u86 86) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2533 113),Z6347,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R (R Z7108 u92 92) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z678,(R (R Z4794 u72 72) u86 86),Z678,Z678⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5644 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z6619,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R (R Z7233 u92 92) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5874 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z6784 u68 68),Z2998,Z2998⟩,⟨Z3759,(R (R Z7429 u92 92) u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R Z7434 u98 98),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4918 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z2040 40),(R Z5956 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3005 106),(R (R Z6808 u68 68) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4046 u72 72),(R Z7687 u92 92),(R u65 Z238 65)⟩,⟨Z1287,(R Z5112 u120 120),Z1287,Z1287⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨Z3197,(R Z6961 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z517 15),Z4510,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5414 u86 86),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2541,(R Z6412 u98 98),Z2541,Z2541⟩,⟨Z3328,(R Z7116 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z691,(R (R Z4799 u72 72) u87 87),Z691,Z691⟩,⟨(R Z1786 u36 36),(R Z5651 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z6660,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3574,(R Z7238 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7567 u92 92),(R u1 Z36 1)⟩,⟨(R Z969 u87 87),(R Z4964 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2116 106),(R (R Z6012 u68 68) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z6839 u68 68) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4170,Z7731,(R u15 Z315 15)⟩,⟨Z1303,(R Z5180 u120 120),Z1303,Z1303⟩,⟨(R u106 Z2381 106),Z6200,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3223,(R Z6992 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z557 79),(R Z4698 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5485 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2576 113),(R Z6480 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3430,(R Z7164 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z719,(R Z4821 u72 72),Z719,Z719⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5705 u120 120),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2811 63),Z6700,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,(R Z7286 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z7604,(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),(R Z5017 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2192,(R Z6056 u92 92),Z2192,Z2192⟩,⟨Z3096,(R Z6896 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4303 u86 86) u120 120),(R Z7846 u108 108),(R u65 Z437 65)⟩,⟨Z1332,(R (R Z5337 u86 86) u120 120),Z1332,Z1332⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7042,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4741 u36 36) u72 72),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1519,Z5528,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z6536 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7186,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4845 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),(R Z5785 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2926 49),(R Z6733 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3691,Z7328,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3974 u72 72),(R (R Z7648 u92 92) u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨Z1148,Z5050,Z1148,Z1148⟩,⟨Z2248,Z6104,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6921,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4366 u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1363,(R (R Z5381 u36 36) u86 86),Z1363,Z1363⟩,⟨(R u49 Z2515 49),(R Z6311 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7079,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4764 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5584 u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2687,Z6580,Z2687,Z2687⟩,⟨Z3533,Z7219,Z3533,Z3533⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4891 u72 72) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z1978 40),(R Z5861 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2976,(R (R Z6759 u68 68) u108 108),Z2976,Z2976⟩,⟨Z3732,(R Z7390 u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,Z7442,(R u1 Z18 1)⟩,⟨Z889,(R Z4938 u86 86),Z889,Z889⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5964 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3009,(R (R Z6818 u68 68) u92 92),Z3009,Z3009⟩⟩,⟨⟨Z261,(R Z4062 u87 87),(R Z7695 u98 98),Z261⟩,⟨Z1291,Z5134,Z1291,Z1291⟩,⟨Z2351,Z6167,Z2351,Z2351⟩,⟨Z3201,(R (R Z6972 u92 92) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4577 u36 36) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1447,(R Z5427 u87 87),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6432 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z7120,Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z4805 u72 72) u87 87),Z696,Z696⟩,⟨Z1796,(R (R Z5669 u36 36) u120 120),Z1796,Z1796⟩,⟨Z2757,(R Z6676 u108 108),Z2757,Z2757⟩,⟨Z3582,Z7245,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7575 u92 92),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4975,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2135,(R Z6020 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R (R Z7760 u98 98) u108 108),(R u79 Z344 79)⟩,⟨Z1307,Z5188,Z1307,Z1307⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6215 u108 108),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3227,(R Z7000 u98 98),Z3227,Z3227⟩⟩,⟨⟨Z569,Z4718,Z569,Z569⟩,⟨(R Z1496 u95 95),(R Z5498 u87 87),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2596 49),(R Z6492 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7171,Z3437,Z3437⟩⟩,⟨⟨Z723,(R Z4825 u72 72),Z723,Z723⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5764 u36 36),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z6708,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z7291,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z7629,(R u1 Z103 1)⟩,⟨Z1083,Z5031,Z1083,Z1083⟩,⟨Z2204,Z6079,Z2204,Z2204⟩,⟨(R Z3119 u92 92),Z6902,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4314 u87 87),Z7850,(R u65 Z447 65)⟩,⟨(R Z1336 u92 92),(R (R Z5349 u86 86) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7050,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4747 u72 72),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u96 Z1530 96),(R (R Z5548 u36 36) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2645,(R Z6548 u98 98),Z2645,Z2645⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4860 u36 36) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R (R Z6738 u68 68) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3701,(R (R Z7338 u92 92) u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z194,(R Z3994 u72 72),(R (R Z7655 u92 92) u108 108),Z194⟩,⟨Z1236,(R Z5054 u120 120),Z1236,Z1236⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6121 u92 92),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z6931,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4406,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,(R Z5396 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2525 113),Z6328,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7096,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5611 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u120 120),Z6595,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3540,Z7224,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z791 79),(R Z4896 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,(R Z5866 u120 120),Z1990,Z1990⟩,⟨(R Z2986 u42 42),(R (R Z6767 u68 68) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3739,Z7412,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R Z7451 u98 98),(R u65 Z22 65)⟩,⟨Z917,(R Z4947 u86 86),Z917,Z917⟩,⟨(R Z2104 u42 42),(R (R Z5984 u68 68) u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4110 u120 120),(R Z7718 u108 108),(R u102 Z282 102)⟩,⟨Z1295,(R Z5152 u36 36),Z1295,Z1295⟩,⟨(R (R Z2369 u38 38) u42 42),Z6176,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3210,(R Z6980 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z539 79),(R Z4586 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1469,(R Z5442 u87 87),Z1469,Z1469⟩,⟨(R u49 Z2549 49),(R Z6452 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7127,Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R (R Z4810 u72 72) u87 87) u120 120),Z705,Z705⟩,⟨Z1800,(R Z5684 u120 120),Z1800,Z1800⟩,⟨Z2771,(R Z6684 u108 108),Z2771,Z2771⟩,⟨Z3591,(R Z7251 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R Z7583 u108 108),(R u1 Z44 1)⟩,⟨Z1027,Z4987,Z1027,Z1027⟩,⟨(R u106 Z2181 106),(R Z6028 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3085,(R (R Z6877 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u40 Z371 40),(R Z4266 u86 86),(R Z7765 u98 98),(R u40 Z371 40)⟩,⟨Z1311,Z5192,Z1311,Z1311⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6223,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3235 63),(R Z7029 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,Z4730,Z579,Z579⟩,⟨Z1505,(R Z5504 u87 87),Z1505,Z1505⟩,⟨(R u49 Z2607 49),Z6504,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3454,(R Z7176 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),(R Z4834 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R (R Z5776 u36 36) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,(R Z6716 u68 68),Z2860,Z2860⟩,⟨Z3647,Z7296,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R (R Z7638 u92 92) u108 108),(R u65 Z128 65)⟩,⟨Z1093,Z5035,Z1093,Z1093⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6907 u98 98),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z455,(R Z4338 u87 87),Z455,Z455⟩,⟨(R Z1340 u92 92),(R Z5359 u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6280,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4752 u72 72) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1542 96),Z5572,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2668 u36 36),(R Z6556 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7198,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1970 102),(R Z5835 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2953 113),(R Z6748 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,Z7350,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4012 u36 36) u72 72),(R (R Z7678 u92 92) u108 108),(R u1 Z213 1)⟩,⟨Z1264,(R (R Z5078 u36 36) u86 86),Z1264,Z1264⟩,⟨Z2300,(R Z6132 u98 98),Z2300,Z2300⟩,⟨Z3175,(R Z6936 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z500 106),(R Z4458 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5406 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2529 113),Z6340,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩,⟨⟨Z669,(R (R (R Z4789 u36 36) u72 72) u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5639,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6612 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R (R Z7228 u92 92) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R Z5870 u120 120),Z2022,Z2022⟩,⟨(R u106 Z2994 106),(R (R Z6781 u68 68) u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3747,(R Z7423 u92 92),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7481 u108 108),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4951 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5996 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R Z6835 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4130 u87 87),Z7727,(R u15 Z305 15)⟩,⟨Z1299,(R Z5156 u36 36),Z1299,Z1299⟩,⟨(R (R Z2374 u38 38) u42 42),Z6191,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3218,Z6988,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z550 79),Z4678,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R (R Z5468 u36 36) u87 87),Z1479,Z1479⟩,⟨(R u113 Z2569 113),(R Z6464 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3413,(R Z7135 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z715,(R Z4814 u72 72),Z715,Z715⟩,⟨Z1813,Z5701,Z1813,Z1813⟩,⟨(R u102 Z2787 102),Z6692,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z7256 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7587,(R u65 Z69 65)⟩,⟨Z1048,Z5000,Z1048,Z1048⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6036,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3091,Z6886,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u86 86),(R Z7788 u108 108),(R u1 Z415 1)⟩,⟨Z1322,(R Z5328 u86 86),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6228,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),Z7036,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z587,(R (R Z4736 u72 72) u87 87),Z587,Z587⟩,⟨Z1509,(R Z5508 u87 87),Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6524,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7180,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4839 u36 36) u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1899 102),(R Z5781 u36 36),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),(R (R Z6726 u68 68) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3663,(R Z7320 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z146,Z3883,(R Z7642 u92 92),Z146⟩,⟨(R Z1098 u24 24),Z5046,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2237 u108 108),Z6096,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3136 63),Z6915,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z471,(R (R Z4357 u87 87) u120 120),Z471,Z471⟩,⟨Z1349,(R (R Z5377 u36 36) u86 86),Z1349,Z1349⟩,⟨(R u49 Z2509 49),Z6292,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7070 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4756 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5578 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6564 u98 98),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3524,(R Z7215 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4880 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5855,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2961,(R Z6753 u68 68),Z2961,Z2961⟩,⟨Z3725,(R Z7360 u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4034 u72 72),(R Z7682 u92 92),(R u65 Z227 65)⟩,⟨Z1282,(R Z5087 u86 86),Z1282,Z1282⟩,⟨Z2319,Z6148,Z2319,Z2319⟩,⟨Z3191,Z6944,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z504 106),Z4494,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1397,(R Z5410 u86 86),Z1397,Z1397⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7109 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z680,(R (R Z4795 u72 72) u86 86),Z680,Z680⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5647 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2733 113),Z6620,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3563,(R Z7234 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),Z5890,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3001 106),(R (R Z6788 u68 68) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3760,(R Z7430 u92 92),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R Z7439 u108 108),(R u1 Z8 1)⟩,⟨(R Z886 u20 20),Z4919,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z2050 40),(R Z5959 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3006,(R (R Z6813 u68 68) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),(R Z4047 u72 72),(R (R Z7692 u98 98) u108 108),(R u65 Z239 65)⟩,⟨Z1288,Z5123,Z1288,Z1288⟩,⟨Z2345,Z6159,Z2345,Z2345⟩,⟨Z3198,Z6969,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z518 15),(R Z4565 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5415 u86 86) u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z7117 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z692,(R (R Z4800 u72 72) u87 87),Z692,Z692⟩,⟨(R Z1787 u36 36),Z5652,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z6663,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z7242,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7568 u92 92) u98 98),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4971,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u106 Z2119 106),(R Z6015 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z6843 u68 68) u98 98) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4174,Z7732,(R u15 Z318 15)⟩,⟨Z1304,(R Z5184 u120 120),Z1304,Z1304⟩,⟨(R u102 Z2382 102),Z6203,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,(R (R Z6996 u98 98) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z562,Z4702,Z562,Z562⟩,⟨Z1491,(R Z5495 u87 87),Z1491,Z1491⟩,⟨(R Z2593 u98 98),(R Z6484 u92 92),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3432,(R Z7165 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z720,(R Z4822 u72 72),Z720,Z720⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5707,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z6703,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z7288,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7611,(R u1 Z91 1)⟩,⟨(R Z1075 u87 87),(R (R Z5018 u36 36) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2193,(R Z6063 u98 98),Z2193,Z2193⟩,⟨Z3099,Z6899,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u86 86),(R Z7847 u108 108),(R u65 Z440 65)⟩,⟨Z1333,(R Z5339 u86 86),Z1333,Z1333⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6248 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7043 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4743 u72 72),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1520,(R Z5529 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R Z6539 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7187,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4846 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1907 102),(R (R Z5786 u36 36) u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2930 49),(R Z6735 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3692,Z7331,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3978 u72 72),(R (R Z7649 u92 92) u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R Z5051 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2249,Z6108,Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R Z6922 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4370,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1364,(R Z5393 u86 86),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z6312 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7080,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4765 u72 72) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5585 u120 120),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u84 Z2688 84),(R Z6584 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3536,Z7221,Z3536,Z3536⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4892 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 Z1980 40),Z5862,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2978,(R Z6761 u68 68),Z2978,Z2978⟩,⟨Z3733,Z7393,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,Z7443,(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z4939 u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5968 u68 68),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u106 Z3010 106),(R (R (R Z6819 u68 68) u92 92) u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z269 u38 38),Z4070,(R Z7696 u98 98),(R Z269 u38 38)⟩,⟨Z1292,(R Z5135 u120 120),Z1292,Z1292⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3202,(R (R Z6977 u92 92) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4578 u36 36) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R (R Z5428 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7123 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R Z4807 u72 72) u87 87),Z697,Z697⟩,⟨Z1797,(R Z5670 u36 36),Z1797,Z1797⟩,⟨Z2762,(R Z6679 u108 108),Z2762,Z2762⟩,⟨Z3585,Z7246,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R Z7576 u92 92),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z4976 u120 120),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨(R u106 Z2168 106),(R Z6023 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,(R (R Z6874 u68 68) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4254 u86 86) u87 87),(R (R Z7761 u98 98) u108 108),(R (R Z349 u72 72) u87 87)⟩,⟨Z1308,Z5189,Z1308,Z1308⟩,⟨(R u106 Z2386 106),(R Z6216 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3228,Z7007,Z3228,Z3228⟩⟩,⟨⟨Z573,(R Z4721 u120 120),Z573,Z573⟩,⟨(R Z1497 u95 95),(R Z5499 u87 87),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2597 49),(R Z6495 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,Z7172,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4828 u36 36) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R Z5765 u36 36) u120 120),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),Z6712,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7292,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7631,(R u1 Z104 1)⟩,⟨Z1084,Z5032,Z1084,Z1084⟩,⟨Z2210,(R Z6084 u108 108),Z2210,Z2210⟩,⟨(R (R Z3120 u92 92) u108 108),Z6904,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4318 u87 87),Z7851,(R u65 Z449 65)⟩,⟨(R Z1337 u92 92),(R Z5350 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u40 Z2465 40),Z6264,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3255 127),Z7051,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R (R Z4748 u72 72) u120 120),Z618,Z618⟩,⟨Z1532,(R Z5550 u36 36),Z1532,Z1532⟩,⟨Z2647,(R (R Z6551 u98 98) u108 108),Z2647,Z2647⟩,⟨Z3493,(R Z7192 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4862 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),Z5828,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2946 113),(R Z6744 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3703,(R Z7341 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3998 u72 72),(R Z7658 u92 92),(R u1 Z200 1)⟩,⟨Z1259,(R Z5055 u120 120),Z1259,Z1259⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6124 u92 92),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z6933,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4410 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,(R Z5403 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2526 113),(R Z6332 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7097 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4785 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5613 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6596,Z2700,Z2700⟩,⟨Z3542,Z7225,Z3542,Z3542⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4897 u72 72),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1993,(R Z5867 u120 120),Z1993,Z1993⟩,⟨(R Z2989 u42 42),(R Z6768 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3741,(R Z7413 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7452 u98 98),(R u65 Z24 65)⟩,⟨Z934,(R Z4948 u86 86),Z934,Z934⟩,⟨(R Z2105 u42 42),(R Z5988 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4116,(R Z7724 u108 108),(R u102 Z291 102)⟩,⟨Z1296,(R Z5153 u36 36),Z1296,Z1296⟩,⟨(R (R Z2370 u38 38) u42 42),Z6184,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3212,(R Z6981 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z543 79),Z4634,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1470,(R Z5450 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R (R Z6455 u92 92) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R (R Z7132 u98 98) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z708,(R (R Z4811 u72 72) u87 87),Z708,Z708⟩,⟨Z1808,(R Z5695 u120 120),Z1808,Z1808⟩,⟨(R Z2774 u38 38),(R Z6687 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3593,(R (R Z7252 u98 98) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7584,(R u1 Z45 1)⟩,⟨Z1032,(R Z4988 u120 120),Z1032,Z1032⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6031,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3086,(R Z6879 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4274 u36 36) u86 86),(R Z7766 u98 98),(R Z374 u24 24)⟩,⟨Z1319,(R (R (R Z5317 u36 36) u86 86) u87 87),Z1319,Z1319⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6224,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3237 63),(R Z7030 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z580,Z4731,Z580,Z580⟩,⟨Z1506,(R Z5505 u87 87),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6512,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,Z7177,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4835 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z5777 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2865 40),(R (R Z6719 u68 68) u92 92),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3649,(R Z7297 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7639 u92 92),(R u65 Z129 65)⟩,⟨Z1094,Z5043,Z1094,Z1094⟩,⟨Z2230,Z6091,Z2230,Z2230⟩,⟨Z3124,Z6908,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4346 u87 87),Z459,Z459⟩,⟨Z1341,(R (R Z5360 u86 86) u120 120),Z1341,Z1341⟩,⟨(R Z2503 u108 108),Z6284,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7058 u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4753 u72 72) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1545,Z5573,Z1545,Z1545⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6559 u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3500,Z7199,Z3500,Z3500⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4866 u36 36) u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5836 u120 120),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6749 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,Z7351,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4018 u72 72),(R (R Z7679 u92 92) u108 108),(R u65 Z221 65)⟩,⟨Z1265,(R Z5083 u86 86),Z1265,Z1265⟩,⟨Z2302,Z6136,Z2302,Z2302⟩,⟨Z3177,Z6937,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z501 106),Z4462,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5407 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2530 113),Z6343,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R Z4791 u72 72) u86 86),Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5640 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2727 113),Z6615,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7229 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z5871,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2995,(R Z6782 u68 68),Z2995,Z2995⟩,⟨Z3756,(R (R Z7424 u92 92) u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3814,Z7484,(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z4960 u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R Z5999 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R Z6836 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4134,Z7728,(R u15 Z308 15)⟩,⟨Z1300,Z5168,Z1300,Z1300⟩,⟨(R u102 Z2376 102),Z6192,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3220,Z6989,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R (R Z5469 u36 36) u87 87),Z1480,Z1480⟩,⟨(R u113 Z2571 113),(R Z6472 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3417,(R Z7136 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z716,(R (R Z4816 u36 36) u72 72),Z716,Z716⟩,⟨Z1814,(R Z5702 u120 120),Z1814,Z1814⟩,⟨(R u102 Z2796 102),Z6695,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z7263,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3861,(R (R Z7592 u98 98) u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5013 u36 36),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6040,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3092,(R Z6889 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z421 1),(R Z4298 u86 86),(R Z7843 u108 108),(R u1 Z421 1)⟩,⟨Z1323,(R (R Z5330 u36 36) u86 86),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6231,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z7038,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z588,(R Z4737 u72 72),Z588,Z588⟩,⟨Z1510,Z5515,Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6531,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,Z7182,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z739 15),(R Z4841 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1900 102),(R Z5782 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,(R Z6727 u68 68),Z2912,Z2912⟩,⟨Z3670,(R Z7322 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z152,Z3885,(R (R Z7643 u92 92) u98 98),Z152⟩,⟨(R Z1100 u24 24),Z5047,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2238 u108 108),Z6099,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3137 63),Z6916,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4358 u87 87) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1350,(R (R Z5378 u36 36) u86 86),Z1350,Z1350⟩,⟨(R u49 Z2511 49),Z6300,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7071,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4758 u36 36) u72 72),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5581 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R Z6567 u98 98),Z2681,Z2681⟩,⟨Z3527,Z7216,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z763 15),(R Z4881 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5857 u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2965,(R (R Z6754 u68 68) u98 98),Z2965,Z2965⟩,⟨Z3726,(R Z7365 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4038 u72 72) u120 120),(R Z7683 u92 92),(R u65 Z232 65)⟩,⟨Z1283,(R Z5098 u87 87),Z1283,Z1283⟩,⟨Z2338,(R Z6152 u108 108),Z2338,Z2338⟩,⟨Z3194,Z6945,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z505 106),Z4498,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1398,(R Z5411 u86 86),Z1398,Z1398⟩,⟨(R u113 Z2536 113),(R Z6404 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7110 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z688,(R (R (R Z4796 u72 72) u86 86) u120 120),Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),Z5648,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6623,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3564,(R Z7235 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4915,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z5930,Z2029,Z2029⟩,⟨Z3002,(R Z6791 u68 68),Z3002,Z3002⟩,⟨Z3762,(R Z7431 u92 92),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31995 ok31995)
