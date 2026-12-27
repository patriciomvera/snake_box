import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s23156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704905868115996) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 882780298319003656) (lf 1433647) (lf 1433647)) (node (lf 16577781959) (lf 1044943972181000240) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 9597722763) (lf 9298239971626505338924) (lf 9597722763) (lf 9597722763)) (node (lf 516143) (lf 76969035464716) (lf 516143) (lf 516143)) (node (lf 70926084186161) (lf 9003074072938827055186) (lf 70926084186161) (lf 70926084186161)) (lf 131948911812632)) (node (node (lf 12013707411) (lf 138546787582024) (lf 12013707411) (lf 12013707411)) (node (lf 1966286) (lf 909808493555744788) (lf 1966286) (lf 1966286)) (lf 16980599021) (lf 138551552344136)) (node (node (lf 86441664369572614215221262) (lf 1098969576328912934) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8389369885) (lf 1044943972181000228) (lf 8389369885) (lf 8389369885)) (lf 3309867) (lf 9298239956233342550032))) (node (node (node (lf 1335443) (lf 837755300651417628) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 8707628889501600137224) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1925227) (lf 8560172053591711318066) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 1946296333) (lf 927837188803641390) (lf 1946296333) (lf 1946296333)) (node (lf 12027736546106405347394) (lf 9002776796880513089548) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 16443662515) (lf 85768349704220)) (node (node (lf 1237127) (lf 74773166325768) (lf 1237127) (lf 1237127)) (node (lf 16309182611) (lf 9002893894868871446548) (lf 16309182611) (lf 16309182611)) (lf 8658067553) (lf 837748699420622864)) (node (node (lf 1466531) (lf 945863680263340100) (lf 1466531) (lf 1466531)) (node (lf 942181) (lf 7231925408891845099558) (lf 942181) (lf 942181)) (lf 3408183) (lf 927836086473162776))) (node (node (node (lf 13221568645) (lf 1134992876326813724) (lf 13221568645) (lf 13221568645)) (node (lf 7852040213) (lf 8560172030501967134728) (lf 7852040213) (lf 7852040213)) (node (lf 8389533805) (lf 8560199085085080240196) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 774704907479523460) (lf 138546787188790) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7181295691) (lf 8560181039900245147660) (lf 7181295691) (lf 7181295691)) (lf 8121147447) (lf 1080958479508570156)) (node (node (lf 12550643867) (lf 891789698409218060) (lf 12550643867) (lf 12550643867)) (node (lf 1728711) (lf 1044926379994693668) (lf 1728711) (lf 1728711)) (lf 3326217) (lf 6862963493724590800912)) (node (node (lf 1400875) (lf 990907373118521426) (lf 1400875) (lf 1400875)) (node (lf 1990851) (lf 7231925411090868355114) (lf 1990851) (lf 1990851)) (lf 3162439) (lf 6442893336))) (node (node (node (lf 13356032135) (lf 8855274919476792344620) (lf 13356032135) (lf 13356032135)) (node (lf 12550824091) (lf 8707908112678497615880) (lf 12550824091) (lf 12550824091)) (node (lf 1957999) (lf 9002956972751445442630) (lf 1957999) (lf 1957999)) (lf 79172890812432)) (node (node (lf 26939175854093) (lf 927843784262795322) (lf 26939175854093) (lf 26939175854093)) (node (lf 6241689613) (lf 891794094777729044) (lf 6241689613) (lf 6241689613)) (lf 16980599019) (lf 119859854393398)) (node (node (lf 10478164982626875768844) (lf 1044916484390510612) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 138003407790235) (lf 129749620228132) (lf 138003407790235) (lf 138003407790235)) (lf 3440927) (lf 1134986279256506384)) (node (node (lf 26941055131661) (lf 8707493781512778776584) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443580645) (lf 8560280135584721895466) (lf 16443580645) (lf 16443580645)) (lf 3490127) (lf 113257751363608)))) (node (node (node (node (lf 1106053) (lf 8855220867485170778140) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 990866690986508296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1908841) (lf 1062960569982206000) (lf 1908841) (lf 1908841)) (lf 3195235)) (node (node (lf 11476787339) (lf 1080959575597170734) (lf 11476787339) (lf 11476787339)) (node (lf 680003) (lf 909804095509135372) (lf 680003) (lf 680003)) (lf 132507192107241) (lf 138546786885656)) (node (node (lf 12013756563) (lf 1135020364117508174) (lf 12013756563) (lf 12013756563)) (node (lf 16107815056) (lf 1098959680723877908) (lf 16107815056) (lf 16107815056)) (lf 1056891) (lf 131954482479200)) (node (node (lf 10335993998) (lf 1098971775352168490) (lf 10335993998) (lf 10335993998)) (node (lf 16980353181) (lf 990902974870536228) (lf 16980353181) (lf 16980353181)) (lf 3506477) (lf 85765531074584))) (node (node (node (lf 872488965) (lf 1134992876326420508) (lf 872488965) (lf 872488965)) (node (lf 1369155862660481040) (lf 891787497708060680) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 7181262891) (lf 9002902918560800620594) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 3020136461) (lf 1080959575597514798) (lf 3020136461) (lf 3020136461)) (node (lf 12027736546106338197510) (lf 990868890009862156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315699) (lf 107212853674012)) (node (node (lf 1261025489527685140) (lf 891787499385962504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1728661) (lf 8117477200926966628372) (lf 1728661) (lf 1728661)) (lf 3162371) (lf 79171279847440)) (node (node (lf 30239724199943) (lf 1098986069003329604) (lf 30239724199943) (lf 30239724199943)) (node (lf 1892581) (lf 8117450189224807006246) (lf 1892581) (lf 1892581)) (lf 3359035) (lf 94566053412888))) (node (node (node (lf 2617319431) (lf 783720899605282860) (lf 2617319431) (lf 2617319431)) (node (lf 169332575600660) (lf 8707754990291166740488) (lf 169332575600660) (lf 169332575600660)) (node (lf 110016824881924623630630956) (lf 9002956971651933814852) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408255)) (node (node (lf 5301985295) (lf 119853210615862) (lf 5301985295) (lf 5301985295)) (node (lf 129207314800843) (lf 8560199054298754662412) (lf 129207314800843) (lf 129207314800843)) (lf 13872528070710259515496) (lf 95668450803758)) (node (node (lf 12550627467) (lf 1044912086343999500) (lf 12550627467) (lf 12550627467)) (node (lf 1630359) (lf 801734195516096548) (lf 1630359) (lf 1630359)) (lf 3408153) (lf 774698308798349328)) (node (node (lf 96218878664843) (lf 1044956066809110620) (lf 96218878664843) (lf 96218878664843)) (node (lf 1876069) (lf 9002812842170206535722) (lf 1876069) (lf 1876069)) (lf 3342663) (lf 102259413696536))) (node (node (node (lf 40133852274697) (lf 94566053642284) (lf 40133852274697) (lf 40133852274697)) (node (lf 16845856923) (lf 6272559594774731063308) (lf 16845856923) (lf 16845856923)) (node (lf 16175194347) (lf 9003074066341757288518) (lf 16175194347) (lf 16175194347)) (lf 94568939094040)) (node (node (lf 10035244966473436872716) (lf 102262635233338) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1495254456089526284) (lf 1062930883167944724) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16846315707) (lf 13087211574)) (node (node (lf 121506572230797) (lf 107758515421220) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126020867820175514) (lf 990889780730806308) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195173) (lf 981863889644355600)) (node (node (lf 59926403964941) (lf 6272559592575707807752) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443547845) (lf 990889780730806320) (lf 16443547845) (lf 16443547845)) (lf 3227987) (lf 119854821228568)))) (node (node (node (node (lf 1597573) (lf 981870486713974812) (lf 1597573) (lf 1597573)) (node (lf 96218677297294) (lf 7231871349203642138632) (lf 96218677297294) (lf 96218677297294)) (node (lf 66528037642313) (lf 1098999263142838320) (lf 66528037642313) (lf 66528037642313)) (lf 3178857)) (node (node (lf 13624500363) (lf 8855274920576303972398) (lf 13624500363) (lf 13624500363)) (node (lf 1728707) (lf 1098955282677268492) (lf 1728707) (lf 1728707)) (lf 132507124990184) (lf 774708756574732316)) (node (node (lf 1946329107) (lf 1080983765390327898) (lf 1946329107) (lf 1946329107)) (node (lf 1522266157645053970) (lf 8117369114535909539860) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 1007711) (lf 138551552344160)) (node (node (lf 2214797329) (lf 111057050353712) (lf 2214797329) (lf 2214797329)) (node (lf 778319) (lf 1062964968028782628) (lf 778319) (lf 778319)) (lf 3211569) (lf 85768349646872))) (node (node (node (lf 1409392645) (lf 8855419025868775440412) (lf 1409392645) (lf 1409392645)) (node (lf 7717969971) (lf 1098953083654111240) (lf 7717969971) (lf 7717969971)) (node (lf 15906726059) (lf 9003001997752602951730) (lf 15906726059) (lf 15906726059)) (lf 3449251)) (node (node (lf 86321394720901) (lf 9298239972726016966702) (lf 86321394720901) (lf 86321394720901)) (node (lf 57729259987013) (lf 8707664920497642422284) (lf 57729259987013) (lf 57729259987013)) (lf 8121131123) (lf 107213926875180)) (node (node (lf 1269787) (lf 1044909887320743944) (lf 1269787) (lf 1269787)) (node (lf 1810581) (lf 8560280123490093989908) (lf 1810581) (lf 1810581)) (lf 3227907) (lf 6420169578360718196752)) (node (node (lf 11745419399) (lf 1044943972181205062) (lf 11745419399) (lf 11745419399)) (node (lf 1876131) (lf 8707755006783841157158) (lf 1876131) (lf 1876131)) (lf 3522875) (lf 95662343831576))) (node (node (node (lf 9597689991) (lf 94562832269356) (lf 9597689991) (lf 9597689991)) (node (lf 11437512784544503480342) (lf 9002920909869565952008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132507057823917) (lf 8707908145663846449220) (lf 132507057823917) (lf 132507057823917)) (lf 734172510832263184)) (node (node (lf 13892722831) (lf 8053850166) (lf 13892722831) (lf 13892722831)) (node (lf 1053962173196812426) (lf 9003001976861882023948) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1693423836756607080) (lf 95668451344430)) (node (node (lf 1286173) (lf 747678908379611156) (lf 1286173) (lf 1286173)) (node (lf 51133398278219) (lf 1062942977795899428) (lf 51133398278219) (lf 51133398278219)) (lf 3244315) (lf 783705504831881232)) (node (node (lf 102816082649227) (lf 1099005860212703327) (lf 102816082649227) (lf 102816082649227)) (node (lf 7047258149) (lf 8560172049193664806954) (lf 7047258149) (lf 7047258149)) (lf 3195211) (lf 102262634922008))) (node (node (node (lf 9731907719) (lf 9298086849239174463532) (lf 9731907719) (lf 9731907719)) (node (lf 2072763) (lf 7305577262904345001996) (lf 2072763) (lf 2072763)) (node (lf 16040943823) (lf 8560280153176907939914) (lf 16040943823) (lf 16040943823)) (lf 10939187224)) (node (node (lf 79724123619464) (lf 1135009369001230394) (lf 79724123619464) (lf 79724123619464)) (node (lf 13893198023) (lf 9002758786880050085908) (lf 13893198023) (lf 13893198023)) (lf 9298289549712696230074) (lf 102265520914490)) (node (node (lf 990878240020267148) (lf 120952655151140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68725987057755) (lf 909834881834975268) (lf 68725987057755) (lf 68725987057755)) (lf 3326245) (lf 1134986279256653840)) (node (node (lf 59926403915789) (lf 8117233999950018412552) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047274535) (lf 891820483057057840) (lf 7047274535) (lf 7047274535)) (lf 3359067) (lf 138546787385368)))) (node (node (node (node (lf 1597575) (lf 1134992876326273052) (lf 1597575) (lf 1597575)) (node (lf 26941189365777) (lf 7231889363602151653384) (lf 26941189365777) (lf 26941189365777)) (node (lf 13282196226605860028488) (lf 7305793456577180106802) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178861)) (node (node (lf 1946263563) (lf 1080959575597318190) (lf 1946263563) (lf 1946263563)) (node (lf 125357547602052) (lf 7231889365801174908940) (lf 125357547602052) (lf 125357547602052)) (lf 7852679219) (lf 107212853133340)) (node (node (lf 85771907383428) (lf 138546787582048) (lf 85771907383428) (lf 85771907383428)) (node (lf 1990867) (lf 7453367392674450538516) (lf 1990867) (lf 1990867)) (lf 2023663) (lf 702640708586242064)) (node (node (lf 319523) (lf 129749620613168) (lf 319523) (lf 319523)) (node (lf 12987084341976450695200) (lf 1099005860212703268) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375413) (lf 783720896249823256))) (node (node (node (lf 4630683653) (lf 85769960816668) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376418857106) (lf 7305793433487435923464) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16846250155) (lf 8117459212916736180292) (lf 16846250155) (lf 16846250155)) (lf 3219847)) (node (node (lf 702640716170477700) (lf 102262634922038) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1477220814650114056) (lf 8560172032700990390284) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16980549875) (lf 94562832375852)) (node (node (lf 6107389979) (lf 76972189581324) (lf 6107389979) (lf 6107389979)) (node (lf 16443482309) (lf 9003056024455457079316) (lf 16443482309) (lf 16443482309)) (lf 3326211) (lf 8855139796094808195088)) (node (node (lf 1908903) (lf 990902975072010314) (lf 1908903) (lf 1908903)) (node (lf 1892515) (lf 990885382684278826) (lf 1892515) (lf 1892515)) (lf 3195205) (lf 1080959575597105176))) (node (node (node (lf 11208351879) (lf 94566053494828) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751532957909034) (lf 9002956938666584981512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1080994218402152620) (lf 8560199086184591867974) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 837759150552727568)) (node (node (lf 13892706439) (lf 138546787582006) (lf 13892706439) (lf 13892706439)) (node (lf 7315628107) (lf 747678904554389524) (lf 7315628107) (lf 7315628107)) (lf 8389615707) (lf 107214866432054)) (node (node (lf 85837127537679366701088780) (lf 891794096455729172) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138003542139091) (lf 108856349163556) (lf 138003542139091) (lf 138003542139091)) (lf 3490077) (lf 79169669480464)) (node (node (lf 8633913990596238000266) (lf 7231754255613330292744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852564549) (lf 8560181056392919564330) (lf 7852564549) (lf 7852564549)) (lf 3359055) (lf 8053653528))) (node (node (node (lf 2885787659) (lf 1080958476085887020) (lf 2885787659) (lf 2885787659)) (node (lf 2072733) (lf 8707529812508821061644) (lf 2072733) (lf 2072733)) (node (lf 16040714415) (lf 9003056054142271029322) (lf 16040714415) (lf 16040714415)) (lf 113262784528408)) (node (node (lf 5570207763) (lf 8053850184) (lf 5570207763) (lf 5570207763)) (node (lf 13893165199) (lf 9002776801278559600660) (lf 13893165199) (lf 13893165199)) (lf 14020102025499227619420) (lf 13087014984)) (node (node (lf 778273) (lf 882796792805621798) (lf 778273) (lf 778273)) (node (lf 68725718605853) (lf 1062957271447273508) (lf 68725718605853) (lf 68725718605853)) (lf 3309863) (lf 1080943082923098128)) (node (node (lf 15906218155) (lf 747672307484622856) (lf 15906218155) (lf 15906218155)) (node (lf 16577798375) (lf 1044942872669356080) (lf 16577798375) (lf 16577798375)) (lf 3375457) (lf 6420241642551826022428))))) (node (node (node (node (node (lf 155653) (lf 783712100693688348) (lf 155653) (lf 155653)) (node (lf 26941189349415) (lf 891787497707962376) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577781927) (lf 1062958370958917680) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 10403029131) (lf 1135001672419835948) (lf 10403029131) (lf 10403029131)) (node (lf 565315) (lf 801717702841630732) (lf 565315) (lf 565315)) (node (lf 70926084153393) (lf 9003056064037875679324) (lf 70926084153393) (lf 70926084153393)) (lf 131948912074776)) (node (node (lf 14161191059) (lf 981897974907617358) (lf 14161191059) (lf 14161191059)) (node (lf 1687696) (lf 990873288056373268) (lf 1687696) (lf 1687696)) (lf 16980549869) (lf 113262784675918)) (node (node (lf 1269911) (lf 882798991828877354) (lf 1269911) (lf 1269911)) (node (lf 12839492374438441861148) (lf 1062958370958917668) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326251) (lf 1134986279257047056))) (node (node (node (lf 1597587) (lf 9297996768450533867548) (lf 1597587) (lf 1597587)) (node (lf 1369155862660497452) (lf 9002776794681489833992) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7315742795) (lf 8707746006181656166450) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 3020038157) (lf 981880382721572910) (lf 3020038157) (lf 3020038157)) (node (lf 12027628456416746422278) (lf 801717702841729036) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16577880275) (lf 89620667432988)) (node (node (lf 13745439023113) (lf 747672311309844488) (lf 13745439023113) (lf 13745439023113)) (node (lf 1810643) (lf 7453376399873705295892) (lf 1810643) (lf 1810643)) (lf 8658034801) (lf 79169669234704)) (node (node (lf 3020201989) (lf 990899676537126980) (lf 3020201989) (lf 3020201989)) (node (lf 876647) (lf 7305793449980110340134) (lf 876647) (lf 876647)) (lf 3424567) (lf 981879282806915096))) (node (node (node (lf 10000375941) (lf 783720896786710572) (lf 10000375941) (lf 10000375941)) (node (lf 169328146415636) (lf 8707745983091911983112) (lf 169328146415636) (lf 169328146415636)) (node (lf 68727060930605) (lf 8707773037675025088580) (lf 68727060930605) (lf 68727060930605)) (lf 3539325)) (node (node (lf 1171471) (lf 113256140750902) (lf 1171471) (lf 1171471)) (node (lf 5302214667) (lf 8707754992490189996044) (lf 5302214667) (lf 5302214667)) (lf 2023667) (lf 94568939716652)) (node (node (lf 14698127515) (lf 909804096918732812) (lf 14698127515) (lf 14698127515)) (node (lf 2023635) (lf 1062940778772611108) (lf 2023635) (lf 2023635)) (lf 3178765) (lf 774698305577123856)) (node (node (lf 32438747504683) (lf 1044950569250971730) (lf 32438747504683) (lf 32438747504683)) (node (lf 1990819) (lf 7453286339975785627690) (lf 1990819) (lf 1990819)) (lf 3211591) (lf 131948911968280))) (node (node (node (lf 7305658333200028598407) (lf 837764096744439852) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16845856947) (lf 9003056017858387312648) (lf 16845856947) (lf 16845856947)) (node (lf 7584211023) (lf 8560280150977884684358) (lf 7584211023) (lf 7584211023)) (lf 1134996725959720976)) (node (node (lf 26939175854089) (lf 981886979791339578) (lf 26939175854089) (lf 26939175854089)) (node (lf 7315431437) (lf 909808493555646484) (lf 7315431437) (lf 7315431437)) (lf 16980599003) (lf 10939531318)) (node (node (lf 86322065875085) (lf 1062930883168428052) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126020867820241098) (lf 134148203610148) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3490079) (lf 837748701971038224)) (node (node (lf 59926672416811) (lf 9002641686692668473352) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638241477) (lf 8707908131370195288106) (lf 15638241477) (lf 15638241477)) (lf 3539279) (lf 1135020364117164056)))) (node (node (node (node (lf 1138821) (lf 783712105122873372) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1044909887320260616) (lf 96218744414351) (lf 96218744414351)) (node (lf 62129454243913) (lf 1098989367538040880) (lf 62129454243913) (lf 62129454243913)) (lf 3228003)) (node (node (lf 13624270987) (lf 95665565122606) (lf 13624270987) (lf 13624270987)) (node (lf 1614019) (lf 990868890009763852) (lf 1614019) (lf 1614019)) (lf 16175194349) (lf 138549404860440)) (node (node (lf 14161240211) (lf 1080983764853325914) (lf 14161240211) (lf 14161240211)) (node (lf 1966224) (lf 7231925398996240449556) (lf 1966224) (lf 1966224)) (lf 1056887) (lf 10939727968)) (node (node (lf 2214830105) (lf 97862910623792) (lf 2214830105) (lf 2214830105)) (node (lf 138553297944732) (lf 1044946171204288548) (lf 138553297944732) (lf 138553297944732)) (lf 3359023) (lf 837755296490422296))) (node (node (node (lf 1409359877) (lf 927827291588378652) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 990866690986606600) (lf 1466419) (lf 1466419)) (node (lf 16040960235) (lf 8117477217419641045042) (lf 16040960235) (lf 16040960235)) (lf 3375481)) (node (node (lf 80999653353768227677749252) (lf 95665565466670) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503843527) (lf 1044912086343614476) (lf 15503843527) (lf 15503843527)) (lf 16309182643) (lf 1135014318951071772)) (node (node (lf 1261021641035644936) (lf 909801897895477256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14832787653) (lf 8560199058696801173524) (lf 14832787653) (lf 14832787653)) (lf 3187075) (lf 1080943082922508304)) (node (node (lf 56628540203047) (lf 909835982755938374) (lf 56628540203047) (lf 56628540203047)) (node (lf 1925349) (lf 8707745999584586399782) (lf 1925349) (lf 1925349)) (lf 3391803) (lf 1135001672419213336))) (node (node (node (lf 4764803079) (lf 783720901215895596) (lf 4764803079) (lf 4764803079)) (node (lf 11437260579116744491030) (lf 8117477194329896861704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 139104396091627) (lf 8560280149878373056580) (lf 139104396091627) (lf 139104396091627)) (lf 3539327)) (node (node (lf 9731956875) (lf 119854821228598) (lf 9731956875) (lf 9731956875)) (node (lf 1053962173398212802) (lf 8707773006888699510796) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1693423836756623476) (lf 107214061092910)) (node (node (lf 14698111115) (lf 1062926485121916940) (lf 14698111115) (lf 14698111115)) (node (lf 2023575) (lf 882798990016725028) (lf 2023575) (lf 2023575)) (lf 3424537) (lf 9297933711458680799248)) (node (node (lf 129204361732267) (lf 1062970465587028060) (lf 129204361732267) (lf 129204361732267)) (node (lf 7315726437) (lf 7305793452179133595690) (lf 7315726437) (lf 7315726437)) (lf 3457353) (lf 981886979388424216))) (node (node (node (lf 9739988966106397196292) (lf 1135001672419442732) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1126002723126591642) (lf 666609713886167052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175194343) (lf 8117513259410799607882) (lf 16175194343) (lf 16175194343)) (lf 107213926793240)) (node (node (lf 9731956877) (lf 1135009369001033786) (lf 9731956877) (lf 9731956877)) (node (lf 1695823) (lf 1098959680723779604) (lf 1695823) (lf 1695823)) (lf 16846250203) (lf 138549404860470)) (node (node (lf 14832345243) (lf 108858027065380) (lf 14832345243) (lf 14832345243)) (node (lf 1126020317460381850) (lf 1044932977064558628) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227941) (lf 79171280240656)) (node (node (lf 26941055082509) (lf 6567707497755597504520) (lf 26941055082509) (lf 26941055082509)) (node (lf 1099008067021611204) (lf 1044932977064558640) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277139) (lf 1135026961187029016)))) (node (node (node (node (lf 1138823) (lf 85768349859868) (lf 1138823) (lf 1138823)) (node (lf 130853629149350) (lf 7453232278088559411208) (lf 130853629149350) (lf 130853629149350)) (node (lf 13282160193960349040712) (lf 1062977062656868400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211625)) (node (node (lf 7453250302387237781643) (lf 837765196256067630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1613893) (lf 8707610877302113878028) (lf 1613893) (lf 1613893)) (lf 1990771) (lf 878296495806578716)) (node (node (lf 1946361877) (lf 1135026961187274842) (lf 1946361877) (lf 1946361877)) (node (lf 1522279351784587282) (lf 8560090972305744085012) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 115457138689183988937637950) (lf 131954482544752)) (node (node (lf 6509830169) (lf 115455096930352) (lf 6509830169) (lf 6509830169)) (node (lf 1585337444088922204) (lf 1044956066809085988) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3244337) (lf 1080949679992307736))) (node (node (node (lf 2483134469) (lf 981870488727535644) (lf 2483134469) (lf 2483134469)) (node (lf 102266595197074) (lf 7231925392399170682888) (lf 102266595197074) (lf 102266595197074)) (node (lf 16040943819) (lf 9003056040948131495986) (lf 16040943819) (lf 16040943819)) (lf 3473785)) (node (node (lf 95117487743109) (lf 1135002771931463726) (lf 95117487743109) (lf 95117487743109)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (lf 8389599349) (lf 837764099630121004)) (node (node (lf 1946378259) (lf 1062924286098661384) (lf 1946378259) (lf 1946378259)) (node (lf 2007237) (lf 8707854076080038838292) (lf 2007237) (lf 2007237)) (lf 3260675) (lf 702640710331105296)) (node (node (lf 15503581351) (lf 1062958370959122502) (lf 15503581351) (lf 15503581351)) (node (lf 1925351) (lf 801734195516145706) (lf 1925351) (lf 1925351)) (lf 3350935) (lf 927837185984806936))) (node (node (node (lf 10134560903) (lf 981879282806997036) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730988573316399126) (lf 8117513223126915891208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139104396091565) (lf 9003056050843736145988) (lf 139104396091565) (lf 139104396091565)) (lf 774708755769425936)) (node (node (lf 11745222795) (lf 138546787385398) (lf 11745222795) (lf 11745222795)) (node (lf 6241738821) (lf 8707908114877520871436) (lf 6241738821) (lf 6241738821)) (lf 2056315) (lf 107214061633582)) (node (node (lf 51129237069837) (lf 81370236190740) (lf 51129237069837) (lf 51129237069837)) (node (lf 104576584825608357357895706) (lf 1098971775351734308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375389) (lf 783705506442493968)) (node (node (lf 6862972516324592599178) (lf 1099008059235991647) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7852630117) (lf 8707746001783609655338) (lf 7852630117) (lf 7852630117)) (lf 3244363) (lf 1135009369000722456))) (node (node (node (lf 9731907717) (lf 981879283209945132) (lf 9731907717) (lf 9731907717)) (node (lf 16980074653) (lf 7453151215494289850380) (lf 16980074653) (lf 16980074653)) (node (lf 16040943791) (lf 8707854105766852788298) (lf 16040943791) (lf 16040943791)) (lf 13086670872)) (node (node (lf 1204243) (lf 113256140750920) (lf 1204243) (lf 1204243)) (node (lf 16040714443) (lf 6567806583544469602324) (lf 16040714443) (lf 16040714443)) (lf 2072701) (lf 107214866743354)) (node (node (lf 270363) (lf 127550328922148) (lf 270363) (lf 270363)) (node (lf 53332555816989) (lf 945863679390810148) (lf 53332555816989) (lf 53332555816989)) (lf 3162407) (lf 927820694518611984)) (node (node (lf 11068532859376786292748) (lf 8559955857719852957704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7986798631) (lf 909834881834975280) (lf 7986798631) (lf 7986798631)) (lf 3391835) (lf 131949449314328)))) (node (node (node (node (lf 1204363) (lf 837755297430192156) (lf 1204363) (lf 1204363)) (node (lf 62125695688749) (lf 7305676339897124077576) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175145191) (lf 7453367409167124955186) (lf 16175145191) (lf 16175145191)) (lf 3244397)) (node (node (lf 3020005387) (lf 95665565270062) (lf 3020005387) (lf 3020005387)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (lf 7718199347) (lf 878304192388087836)) (node (node (lf 1237015) (lf 1135039055815180400) (lf 1237015) (lf 1237015)) (node (lf 1728659) (lf 8117450179329202356244) (lf 1728659) (lf 1728659)) (lf 16779231470) (lf 774698303697911824)) (node (node (lf 352291) (lf 134148203995184) (lf 352291) (lf 352291)) (node (lf 1585337444088922144) (lf 1099008059235991588) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3391797) (lf 94561624227864))) (node (node (node (lf 4630814725) (lf 1134992876326617116) (lf 4630814725) (lf 4630814725)) (node (lf 3422855189) (lf 7453367386077380771848) (lf 3422855189) (lf 3422855189)) (node (lf 15772246187) (lf 8707755023276515573828) (lf 15772246187) (lf 15772246187)) (lf 3375485)) (node (node (lf 774698310208405636) (lf 6443040822) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1477237857281671176) (lf 8707745985290935238668) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16980549861) (lf 107213927022636)) (node (node (lf 85232590957988797898440714) (lf 747674510333100044) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14832672917) (lf 9003074038853966594068) (lf 14832672917) (lf 14832672917)) (lf 3178761) (lf 702640714760290320)) (node (node (lf 15637733513) (lf 1044946171204460618) (lf 15637733513) (lf 15637733513)) (node (lf 1990891) (lf 1044928579018031146) (lf 1990891) (lf 1990891)) (lf 3260741) (lf 95665565057048))) (node (node (node (lf 13355835527) (lf 1135001672419295276) (lf 13355835527) (lf 13355835527)) (node (lf 11585104751532957909018) (lf 8560280116893024223240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135039063399415980) (lf 8707773038774536716358) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 107212048171024)) (node (node (lf 13892968591) (lf 102261024423994) (lf 13892968591) (lf 13892968591)) (node (lf 6241738765) (lf 765693303332306964) (lf 6241738765) (lf 6241738765)) (lf 8389615675) (lf 10939334710)) (node (node (lf 10478164982626875818004) (lf 909808494965243924) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138003542139083) (lf 111055640854564) (lf 138003542139083) (lf 138003542139083)) (lf 3522845) (lf 79171280093200)) (node (node (lf 8633913991695749628042) (lf 7305541231908302716936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852564517) (lf 8707755008982864412714) (lf 7852564517) (lf 7852564517)) (lf 3408207) (lf 138546787188760))) (node (node (node (lf 5033271307) (lf 94566053838892) (lf 5033271307) (lf 5033271307)) (node (lf 138550948757660) (lf 9002677717688710758412) (lf 138550948757660) (lf 138550948757660)) (node (lf 8855513644349823500462) (lf 9003074068540780544074) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119859854393368)) (node (node (lf 5570453523) (lf 138546787385416) (lf 5570453523) (lf 5570453523)) (node (lf 16040714383) (lf 801722100888240148) (lf 16040714383) (lf 16040714383)) (lf 14020102025499227553884) (lf 10939727944)) (node (node (lf 221207) (lf 990883183862710310) (lf 221207) (lf 221207)) (node (lf 8389402717) (lf 1098986069003108388) (lf 8389402717) (lf 8389402717)) (lf 3162411) (lf 79172891050000)) (node (node (lf 130303739125901) (lf 765686706262540296) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638257863) (lf 1062957271447273520) (lf 15638257863) (lf 15638257863)) (lf 3408225) (lf 774704901438930972))))) (node (node (node (node (node (lf 155659) (lf 783712101901647900) (lf 155659) (lf 155659)) (node (lf 61026184060971) (lf 909801896485879816) (lf 61026184060971) (lf 61026184060971)) (node (lf 15503777959) (lf 1098987168514752560) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 11476770955) (lf 95662343897134) (lf 11476770955) (lf 11476770955)) (node (lf 581699) (lf 882782497342259212) (lf 581699) (lf 581699)) (node (lf 13577380161132323242088) (lf 9003074078436385194076) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939727896)) (node (node (lf 12013723795) (lf 113257751511118) (lf 12013723795) (lf 12013723795)) (node (lf 16107815056) (lf 1044916484390125588) (lf 16107815056) (lf 16107815056)) (lf 16980484317) (lf 119859854442586)) (node (node (lf 1269903) (lf 945849386612178986) (lf 1269903) (lf 1269903)) (node (lf 16980353243) (lf 1098987168514752548) (lf 16980353243) (lf 16980353243)) (lf 3391789) (lf 774704900767711256))) (node (node (node (lf 7158066364012550996100) (lf 85768350007324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914795126800) (lf 801715503818473480) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7315742763) (lf 9002893911361545863218) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 1946263557) (lf 981880384332185646) (lf 1946263557) (lf 1946263557)) (node (lf 98531217785703672605851654) (lf 882782497342357516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880243) (lf 85768349966364)) (node (node (lf 18143619751945) (lf 74773166424072) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728709) (lf 8707754996888236507156) (lf 1728709) (lf 1728709)) (lf 8658034785) (lf 927820693310210064)) (node (node (lf 10773348923200854310916) (lf 1044942872669577284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 942187) (lf 7453367402570055188518) (lf 942187) (lf 942187)) (lf 3506487) (lf 94564442800152))) (node (node (node (lf 13221601413) (lf 6862972516317008347180) (lf 13221601413) (lf 13221601413)) (node (lf 169332575715364) (lf 9002893888271801679880) (lf 169332575715364) (lf 169332575715364)) (node (lf 7584194605) (lf 9002920942854914785348) (lf 7584194605) (lf 7584194605)) (lf 3359103)) (node (node (lf 3154255887) (lf 113257751363638) (lf 3154255887) (lf 3154255887)) (node (lf 58829979639883) (lf 9002902897670079692812) (lf 58829979639883) (lf 58829979639883)) (lf 2023655) (lf 107213927415852)) (node (node (lf 12550627475) (lf 945832893937762316) (lf 12550627475) (lf 12550627475)) (node (lf 1728663) (lf 1098969576328445988) (lf 1728663) (lf 1728663)) (lf 3457297) (lf 774698307187736592)) (node (node (lf 90068884478223274941366282) (lf 1062964968028889170) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1597603) (lf 8117369126630537445418) (lf 1597603) (lf 1597603)) (lf 3260743) (lf 8053506072))) (node (node (node (lf 1122313) (lf 94564443029548) (lf 1122313) (lf 1122313)) (node (lf 12550758555) (lf 9003074032256896827400) (lf 12550758555) (lf 12550758555)) (node (lf 7584210991) (lf 8707854103567829532742) (lf 7584210991) (lf 7584210991)) (lf 89620666875928)) (node (node (lf 26939175837705) (lf 981886981401952314) (lf 26939175837705) (lf 26939175837705)) (node (lf 7315628045) (lf 990873288056274964) (lf 7315628045) (lf 7315628045)) (lf 16980598971) (lf 13087014966)) (node (node (lf 10537361557) (lf 93464864047140) (lf 10537361557) (lf 10537361557)) (node (lf 990912328639266970) (lf 882803388063301668) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522847) (lf 8855274904083629555728)) (node (node (lf 24741897609229) (lf 666607514057605128) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443613413) (lf 9003074050948594499626) (lf 16443613413) (lf 16443613413)) (lf 3162451) (lf 119853210615832)))) (node (node (node (node (lf 1204357) (lf 85766739247132) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 1062924286098178056) (lf 131403384971431) (lf 131403384971431)) (node (lf 66527500755017) (lf 1044956066809086000) (lf 66527500755017) (lf 66527500755017)) (lf 3309923)) (node (node (lf 11476885643) (lf 1135002771930923054) (lf 11476885643) (lf 11476885643)) (node (lf 1630403) (lf 1044912086343516172) (lf 1630403) (lf 1630403)) (lf 16175194345) (lf 138546787147800)) (node (node (lf 14161436819) (lf 119854821277786) (lf 14161436819) (lf 14161436819)) (node (lf 1728595) (lf 7305712375291212873748) (lf 1728595) (lf 1728595)) (lf 1007735) (lf 13087211616)) (node (node (lf 2214830097) (lf 107758515421232) (lf 2214830097) (lf 2214830097)) (node (lf 794719) (lf 1062960569982205988) (lf 794719) (lf 794719)) (lf 3506479) (lf 85766739034136))) (node (node (node (lf 2483101701) (lf 927827293198991388) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 1044909887320358920) (lf 3959873587) (lf 3959873587)) (node (lf 16846266603) (lf 8560280139982768406578) (lf 16846266603) (lf 16846266603)) (lf 3408249)) (node (node (lf 86321394720907) (lf 1135002771931267118) (lf 86321394720907) (lf 86321394720907)) (node (lf 13893165191) (lf 1062926485121531916) (lf 13893165191) (lf 13893165191)) (lf 9224480056519836713138) (lf 783720904101576748)) (node (node (lf 1261025489527685128) (lf 945830694914506760) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1810629) (lf 8707773011286746021908) (lf 1810629) (lf 1810629)) (lf 3195139) (lf 79172890460176)) (node (node (lf 10847144907794593103878) (lf 945864779774967878) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1990885) (lf 9002893904764476096550) (lf 1990885) (lf 1990885)) (lf 3440955) (lf 95661135872024))) (node (node (node (lf 2617368583) (lf 9297942734051098345516) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578662) (lf 8560199052099731406856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132507057873069) (lf 8707854102468317904964) (lf 132507057873069) (lf 132507057873069)) (lf 89619861536784)) (node (node (lf 9731956871) (lf 1135026961187029046) (lf 9731956871) (lf 9731956871)) (node (lf 981897982089117834) (lf 9002920912068589207564) (lf 981897982089117834) (lf 981897982089117834)) (lf 1693419988264583272) (lf 837765199141748782)) (node (node (lf 14698373275) (lf 1098955282677751820) (lf 14698373275) (lf 14698373275)) (node (lf 135254024700054) (lf 891806189405683748) (lf 135254024700054) (lf 135254024700054)) (lf 3473689) (lf 783705503623921680)) (node (node (lf 102815948431499) (lf 1098999263142862940) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852597349) (lf 7453367404769078444074) (lf 7852597349) (lf 7852597349)) (lf 3490121) (lf 102261024309272))) (node (node (node (lf 9740205138888510980100) (lf 927836087681400876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1532077) (lf 6567707499954620760076) (lf 1532077) (lf 1532077)) (node (lf 16175194319) (lf 8707809069770579001418) (lf 16175194319) (lf 16175194319)) (lf 95668450738200)) (node (node (lf 9731956873) (lf 1080966173204283450) (lf 9731956873) (lf 9731956873)) (node (lf 12322920488879339945998) (lf 6567788569145960087572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16846250171) (lf 138551552344118)) (node (node (lf 10537312397) (lf 111057050353700) (lf 10537312397) (lf 10537312397)) (node (lf 1810525) (lf 1062947375842476068) (lf 1810525) (lf 1810525)) (lf 3260709) (lf 1080943082922901520)) (node (node (lf 59926672416805) (lf 7231790284410349322248) (lf 59926672416805) (lf 59926672416805)) (node (lf 1892455) (lf 1062947375842476080) (lf 1892455) (lf 1892455)) (lf 3293523) (lf 131948912312344)))) (node (node (node (node (lf 1204359) (lf 1080949679992520732) (lf 1204359) (lf 1204359)) (node (lf 130853629149326) (lf 8707610875103090622472) (lf 130853629149326) (lf 130853629149326)) (node (lf 13282196222757368004680) (lf 1099005860212703280) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309929)) (node (node (lf 1155085) (lf 981880382318772270) (lf 1155085) (lf 1155085)) (node (lf 11953940559313576148996) (lf 9002758782482003574796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8255348851) (lf 783715955829489692)) (node (node (lf 1677893637) (lf 131949449314400) (lf 1677893637) (lf 1677893637)) (node (lf 12470512453668770955282) (lf 8707664924895688933396) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056439) (lf 138549404860536)) (node (node (lf 6509830161) (lf 120952655151152) (lf 6509830161) (lf 6509830161)) (node (lf 1585320401457348640) (lf 1062970465587003428) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3309873) (lf 85769960259608))) (node (node (node (lf 4630618117) (lf 9298140883638609985564) (lf 4630618117) (lf 4630618117)) (node (lf 133053390676130) (lf 7748434226463977652232) (lf 133053390676130) (lf 133053390676130)) (node (lf 16040943787) (lf 9003074055346641010738) (lf 16040943787) (lf 16040943787)) (lf 3506553)) (node (node (lf 95118293082253) (lf 102261024309302) (lf 95118293082253) (lf 95118293082253)) (node (lf 57729259986953) (lf 7453367388276404027404) (lf 57729259986953) (lf 57729259986953)) (lf 8121131109) (lf 878304193461829676)) (node (node (lf 3959660571) (lf 1098953083654496264) (lf 3959660571) (lf 3959660571)) (node (lf 1613973) (lf 9003001981259928535060) (lf 1613973) (lf 1613973)) (lf 3285391) (lf 702640711539064848)) (node (node (lf 1035923583015338118) (lf 1098987168514957382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1990887) (lf 882798990016774186) (lf 1990887) (lf 1990887)) (lf 3547567) (lf 981880382318559256))) (node (node (node (lf 11208302727) (lf 94564442882092) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 8560235080896750436360) (lf 1531963) (lf 1531963)) (node (lf 1135039063399416036) (lf 9003074065242245660740) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 89619861782544)) (node (node (lf 13892706443) (lf 131949449314358) (lf 13892706443) (lf 13892706443)) (node (lf 7315480645) (lf 9003056020057410568204) (lf 7315480645) (lf 7315480645)) (lf 8389615731) (lf 1135002774548742190)) (node (node (lf 51129237020685) (lf 801722103908155412) (lf 51129237020685) (lf 51129237020685)) (node (lf 104576584825607806998102042) (lf 97859890708516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3391773) (lf 783705508053106704)) (node (node (lf 8633913991695816810658) (lf 5460866824533992112136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315693637) (lf 9002893906963499352106) (lf 7315693637) (lf 7315693637)) (lf 3342667) (lf 6443040792))) (node (node (node (lf 79174032212100) (lf 981879284820557868) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417373) (lf 8117234002149041668108) (lf 1417373) (lf 1417373)) (node (lf 16040911055) (lf 9003002010946742485066) (lf 16040911055) (lf 16040911055)) (lf 107214866432024)) (node (node (lf 1812111379) (lf 119853210615880) (lf 1812111379) (lf 1812111379)) (node (lf 13893197967) (lf 7231889370199221420052) (lf 13893197967) (lf 13893197967)) (lf 68727329366109) (lf 107214866939962)) (node (node (lf 270359) (lf 129749620613156) (lf 270359) (lf 270359)) (node (lf 8389369947) (lf 990899676335603748) (lf 8389369947) (lf 8389369947)) (lf 3211559) (lf 981863890047156240)) (node (node (lf 11068532857727317475340) (lf 8707529810309797806088) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6912794663) (lf 945863679390810160) (lf 6912794663) (lf 6912794663)) (lf 3244381) (lf 1135039055815114776)))) (node (node (node (node (lf 1335435) (lf 837755299040804892) (lf 1335435) (lf 1335435)) (node (lf 62125695688721) (lf 7453250292487068925960) (lf 62125695688721) (lf 62125695688721)) (node (lf 16175145189) (lf 7748515314347014651954) (lf 16175145189) (lf 16175145189)) (lf 3375473)) (node (node (lf 1140957189) (lf 1135002771931070510) (lf 1140957189) (lf 1140957189)) (node (lf 56630151028807) (lf 8560054939110678544396) (lf 56630151028807) (lf 56630151028807)) (lf 16577896691) (lf 89620667236380)) (node (node (lf 3691192343) (lf 630578720997998600) (lf 3691192343) (lf 3691192343)) (node (lf 16309248211) (lf 8560172037099036901396) (lf 16309248211) (lf 16309248211)) (lf 8658067577) (lf 783705503086870544)) (node (node (lf 1368227) (lf 891820484734795844) (lf 1368227) (lf 1368227)) (node (lf 843877) (lf 7231889380094826070054) (lf 843877) (lf 843877)) (lf 3424565) (lf 837764092583575576))) (node (node (node (lf 9463472261) (lf 1080949680529866780) (lf 9463472261) (lf 9463472261)) (node (lf 7852154917) (lf 7748515291257270468616) (lf 7852154917) (lf 7852154917)) (node (lf 9224444023324234301610) (lf 9002902928456405270596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 774704907479523466) (lf 131948912115766) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1663051) (lf 9002893890470824935436) (lf 1663051) (lf 1663051)) (lf 138554908754148) (lf 94568939520044)) (node (node (lf 10537361555) (lf 76972189679628) (lf 10537361555) (lf 10537361555)) (node (lf 16443482261) (lf 91262686642212) (lf 16443482261) (lf 16443482261)) (lf 3211529) (lf 9297861653864642740240)) (node (node (lf 1908873) (lf 1062960569982378058) (lf 1908873) (lf 1908873)) (node (lf 1925315) (lf 1062942977795948586) (lf 1925315) (lf 1925315)) (lf 3293509) (lf 1135002771930857496))) (node (node (node (lf 11208417415) (lf 837764093523214380) (lf 11208417415) (lf 11208417415)) (node (lf 11585104751532957843482) (lf 8707854069482969071624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135037413930598572) (lf 9002920943954426413126) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 79172890550288)) (node (node (lf 7600842263877932630150) (lf 102262635036730) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315480589) (lf 81367081975828) (lf 7315480589) (lf 7315480589)) (lf 8255135803) (lf 13086818358)) (node (node (lf 10478164982626875817996) (lf 945837291984273428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138003542139035) (lf 120952453464100) (lf 138003542139035) (lf 138003542139035)) (lf 3359007) (lf 1080943082922754064)) (node (node (lf 1417261) (lf 8117197971152999383048) (lf 1417261) (lf 1417261)) (node (lf 6778560549) (lf 8560199070791429079082) (lf 6778560549) (lf 6778560549)) (lf 3440975) (lf 113256140750872))) (node (node (node (lf 5033385995) (lf 1135001672419639340) (lf 5033385995) (lf 5033385995)) (node (lf 516155) (lf 747674506507878412) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 8560280157574954451026) (lf 1974385) (lf 1974385)) (lf 10939531288)) (node (node (lf 10134659219) (lf 131949449314376) (lf 10134659219) (lf 10134659219)) (node (lf 1071970524325265550) (lf 882786895388868628) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 14020102025498824900700) (lf 13087211592)) (node (node (lf 221199) (lf 1044926379995160614) (lf 221199) (lf 221199)) (node (lf 6510321693) (lf 909835981346619428) (lf 6510321693) (lf 6510321693)) (lf 3195179) (lf 1134986279256850448)) (node (node (lf 15906218125) (lf 74770012209160) (lf 15906218125) (lf 15906218125)) (node (lf 16040911047) (lf 1098986069003108400) (lf 16040911047) (lf 16040911047)) (lf 3440993) (lf 774704902646890524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783712103512260636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 945830694041714696) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076870068535266164902) (lf 990902974870536240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467)) (node (node (lf 13624254603) (lf 95663954509870) (lf 13624254603) (lf 13624254603)) (node (lf 614467) (lf 891789696731217932) (lf 614467) (lf 614467)) (node (lf 13577380161132323242032) (lf 9003074085033454960744) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 13087211544)) (node (node (lf 14161207443) (lf 1135020364117311566) (lf 14161207443) (lf 14161207443)) (node (lf 16107815056) (lf 1062930883168043028) (lf 16107815056) (lf 16107815056)) (lf 1139548161054703836) (lf 119859854639194)) (node (node (lf 1237135) (lf 1062942977796333610) (lf 1237135) (lf 1237135)) (node (lf 14832853149) (lf 945866977925742628) (lf 14832853149) (lf 14832853149)) (lf 3440941) (lf 783712100156669976))) (node (node (node (lf 1089541) (lf 85769960620060) (lf 1089541) (lf 1089541)) (node (lf 1369155862660497424) (lf 882780298319101960) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8255266891) (lf 8707755013380910923826) (lf 8255266891) (lf 8255266891)) (lf 3506545)) (node (node (lf 3020005381) (lf 9298140893534214635566) (lf 3020005381) (lf 3020005381)) (node (lf 12027736542807803314182) (lf 909804095509233676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16846315731) (lf 107212853477404)) (node (node (lf 10330320810210796666888) (lf 882780300131205128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2007251) (lf 9002902902068126203924) (lf 2007251) (lf 2007251)) (lf 8657969249) (lf 981863889643962384)) (node (node (lf 1368103) (lf 1062957271447494724) (lf 1368103) (lf 1368103)) (node (lf 106994141370981130044981282) (lf 7748515307749944885286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871) (lf 1080958476085461016))) (node (node (node (lf 13221666949) (lf 783720897994670124) (lf 13221666949) (lf 13221666949)) (node (lf 169332575715348) (lf 7748524298456525225992) (lf 169332575715348) (lf 169332575715348)) (node (lf 8389500973) (lf 8117513256112264724548) (lf 8389500973) (lf 8389500973)) (lf 3383707)) (node (node (lf 5301739535) (lf 1135020364117164086) (lf 5301739535) (lf 5301739535)) (node (lf 99740291233317385788735498) (lf 8117477196528920117260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13872528070710259515496) (lf 1135001675037114412)) (node (node (lf 14698111123) (lf 990868890211549196) (lf 14698111123) (lf 14698111123)) (node (lf 2023623) (lf 93461709930532) (lf 2023623) (lf 2023623)) (lf 3375385) (lf 8855211853688846254096)) (node (node (lf 90068884532266470469812234) (lf 1098993765584724050) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929278100447367282850) (lf 8707664936990316838954) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511) (lf 138546787041304))) (node (node (node (lf 13745036271623) (lf 1080958476085690412) (lf 13745036271623) (lf 13745036271623)) (node (lf 16845856939) (lf 666609713080860684) (lf 16845856939) (lf 16845856939)) (node (lf 7449731119) (lf 8707908146763358076998) (lf 7449731119) (lf 7449731119)) (lf 107212852920344)) (node (node (lf 10035172900632860393480) (lf 1080966172667281466) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1495245658788495372) (lf 1044916484390027284) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 16846315739) (lf 131954482479158)) (node (node (lf 10537361549) (lf 6375735332) (lf 10537361549) (lf 10537361549)) (node (lf 1126020867820241050) (lf 891810587452260388) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178789) (lf 837748703581650960)) (node (node (lf 59926403964965) (lf 6124985639985762959368) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906676933) (lf 882803388063301680) (lf 15906676933) (lf 15906676933)) (lf 3195219) (lf 1080983764853276696)))) (node (node (node (node (lf 1335429) (lf 927827290380222492) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 1098953083654012936) (lf 131403384971407) (lf 131403384971407)) (node (lf 66527500738633) (lf 1062970465587003440) (lf 66527500738633) (lf 66527500738633)) (lf 3342691)) (node (node (lf 13624369291) (lf 837765194645454894) (lf 13624369291) (lf 13624369291)) (node (lf 1663171) (lf 1062926485121433612) (lf 1663171) (lf 1663171)) (lf 16175177961) (lf 138551552344088)) (node (node (lf 1220629) (lf 1135026961187078234) (lf 1220629) (lf 1220629)) (node (lf 1522279352254488642) (lf 7453286327881157722132) (lf 1522279352254488642) (lf 1522279352254488642)) (lf 1007727) (lf 138549404860512)) (node (node (lf 6509830173) (lf 108858027065392) (lf 6509830173) (lf 6509830173)) (node (lf 778331) (lf 1098989367538040868) (lf 778331) (lf 778331)) (lf 3178801) (lf 981870486713761816))) (node (node (node (lf 4630585349) (lf 981870487116922908) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 1062924286098276360) (lf 3691405331) (lf 3691405331)) (node (lf 15906726091) (lf 8707854092572713254962) (lf 15906726091) (lf 15906726091)) (lf 3424633)) (node (node (lf 95117487743115) (lf 1080959576134516782) (lf 95117487743115) (lf 95117487743115)) (node (lf 1035941177349128326) (lf 1098955282677366796) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007157) (lf 94568939175980)) (node (node (lf 1261025489527668744) (lf 990866691188293640) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 2007261) (lf 9002920916466635718676) (lf 2007261) (lf 2007261)) (lf 3219847) (lf 1134986279256260624)) (node (node (lf 10847144912192639614982) (lf 990900776048754758) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1876163) (lf 7453376409769309945894) (lf 1876163) (lf 1876163)) (lf 3506491) (lf 837765192095219736))) (node (node (node (lf 4765048839) (lf 837764092583657516) (lf 4765048839) (lf 4765048839)) (node (lf 11437512784544503578646) (lf 8707773004689676255240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139104396091621) (lf 9003002007648207601732) (lf 139104396091621) (lf 139104396091621)) (lf 107212047581200)) (node (node (lf 11745239183) (lf 131948912312374) (lf 11745239183) (lf 11745239183)) (node (lf 1053955576127045770) (lf 8707854071681992327180) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1693423836756623464) (lf 107214061436974)) (node (node (lf 8043618171440365453450) (lf 81370236092436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1794139) (lf 1044928579017981988) (lf 1794139) (lf 1794139)) (lf 3490073) (lf 6862972500923845558288)) (node (node (lf 129204227498123) (lf 1062977062656868447) (lf 129204227498123) (lf 129204227498123)) (node (lf 7047258181) (lf 8117450191423830261802) (lf 7047258181) (lf 7047258181)) (lf 3162443) (lf 1080966172666970136))) (node (node (node (lf 9740205143286557491204) (lf 927836089292013612) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1532061) (lf 7231790286609372577804) (lf 1532061) (lf 1532061)) (node (lf 16175194287) (lf 9002956974950468698186) (lf 16175194287) (lf 16175194287)) (lf 107214061027352)) (node (node (lf 9731940489) (lf 9298239979323086733370) (lf 9731940489) (lf 9731940489)) (node (lf 12322920488879339913230) (lf 7231871355800711905300) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846119099) (lf 102265520717882)) (node (node (lf 14832345229) (lf 115455096930340) (lf 14832345229) (lf 14832345229)) (node (lf 6510321755) (lf 891820483057057828) (lf 6510321755) (lf 6510321755)) (lf 3309861) (lf 79172890853392)) (node (node (lf 59926672416781) (lf 7453151213295266594824) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047274567) (lf 1098976173398310960) (lf 7047274567) (lf 7047274567)) (lf 3342675) (lf 8053850136)))) (node (node (node (node (lf 1335431) (lf 85769960472604) (lf 1335431) (lf 1335431)) (node (lf 130853629116558) (lf 765686706665242632) (lf 130853629116558) (lf 130853629116558)) (node (lf 13282196226605860044872) (lf 1099008059235991600) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342697)) (node (node (lf 1140957195) (lf 95663954657326) (lf 1140957195) (lf 1140957195)) (node (lf 15369543813) (lf 765688905688498188) (lf 15369543813) (lf 15369543813)) (lf 7852679251) (lf 89620667088924)) (node (node (lf 10537312389) (lf 1135039055815114848) (lf 10537312389) (lf 10537312389)) (node (lf 1794259) (lf 7305793440084505690132) (lf 1794259) (lf 1794259)) (lf 2056431) (lf 138551552344184)) (node (node (lf 303139) (lf 127550328922160) (lf 303139) (lf 303139)) (node (lf 12987084341976450695200) (lf 1062977062656868388) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326257) (lf 1134992876326060056))) (node (node (node (lf 2483200005) (lf 1080949679992864796) (lf 2483200005) (lf 2483200005)) (node (lf 133052920774802) (lf 9002812823478508863496) (lf 133052920774802) (lf 133052920774802)) (node (lf 16846250187) (lf 7453376426261984362564) (lf 16846250187) (lf 16846250187)) (lf 3187075)) (node (node (lf 6346382602072256233604) (lf 1080966172666970166) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57729259970569) (lf 8117450174931155845132) (lf 57729259970569) (lf 57729259970569)) (lf 8389566565) (lf 94568939323436)) (node (node (lf 6107144219) (lf 666609717040283660) (lf 6107144219) (lf 6107144219)) (node (lf 2007189) (lf 8707908119275567382548) (lf 2007189) (lf 2007189)) (lf 3293443) (lf 702640713149677584)) (node (node (lf 1368201) (lf 945866978798223434) (lf 1368201) (lf 1368201)) (node (lf 1892547) (lf 891806189405732906) (lf 1892547) (lf 1892547)) (lf 3178821) (lf 95663954444312))) (node (node (node (lf 13355786375) (lf 1080958476085542956) (lf 13355786375) (lf 13355786375)) (node (lf 11584834533905444192282) (lf 8707809033486695284744) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9298240007368016167084) (lf 8117477228414757322822) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 107212047826960)) (node (node (lf 11745222791) (lf 1135039055815114806) (lf 11745222791) (lf 11745222791)) (node (lf 5033730061) (lf 9003074034455920082956) (lf 5033730061) (lf 5033730061)) (lf 8389615723) (lf 1135014320159031342)) (node (node (lf 10477894764999764770828) (lf 882786897200971796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 121510733439179) (lf 107756703318052) (lf 121510733439179) (lf 121510733439179)) (lf 3440925) (lf 9297942718657935556624)) (node (node (lf 8633859947400709554314) (lf 630578717038575624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315693605) (lf 7453376411968333201450) (lf 7315693605) (lf 7315693605)) (lf 3391821) (lf 131948912115736))) (node (node (node (lf 1138699) (lf 9298140892434703007788) (lf 1138699) (lf 1138699)) (node (lf 2072749) (lf 8559955859918876213260) (lf 2072749) (lf 2072749)) (node (lf 16040911023) (lf 8707908148962381332554) (lf 16040911023) (lf 16040911023)) (lf 13086818328)) (node (node (lf 3422724115) (lf 131948912312392) (lf 3422724115) (lf 3422724115)) (node (lf 16040714439) (lf 8707628896098669903892) (lf 16040714439) (lf 16040714439)) (lf 14020102025499227619436) (lf 1135014320964337722)) (node (node (lf 270351) (lf 134148203995172) (lf 270351) (lf 270351)) (node (lf 6241869853) (lf 1044942872669356068) (lf 6241869853) (lf 6241869853)) (lf 3227943) (lf 9298140877041540218896)) (node (node (lf 11611234445) (lf 9002677715489687502856) (lf 11611234445) (lf 11611234445)) (node (lf 16040927463) (lf 990899676335603760) (lf 16040927463) (lf 16040927463)) (lf 3318163) (lf 138546787581976)))) (node (node (node (node (lf 1597579) (lf 8855274910680699322396) (lf 1597579) (lf 1597579)) (node (lf 62125695672337) (lf 8560054936911655288840) (lf 62125695672337) (lf 62125695672337)) (node (lf 131957033582820) (lf 8117450195821876772914) (lf 131957033582820) (lf 131957033582820)) (lf 3408241)) (node (node (lf 24740957921293) (lf 927837187193028654) (lf 24740957921293) (lf 24740957921293)) (node (lf 43435608825863) (lf 8707628891700623392780) (lf 43435608825863) (lf 43435608825863)) (lf 16846332147) (lf 107212853280796)) (node (node (lf 1237139) (lf 666607518017028104) (lf 1237139) (lf 1237139)) (node (lf 16309248211) (lf 8707745989688981749780) (lf 16309248211) (lf 16309248211)) (lf 8658067569) (lf 79168461275152)) (node (node (lf 1400995) (lf 909834883244310596) (lf 1400995) (lf 1400995)) (node (lf 876645) (lf 1062940778772693030) (lf 876645) (lf 876645)) (lf 3359031) (lf 94562832187416))) (node (node (node (lf 10000343173) (lf 9298239962830412316700) (lf 10000343173) (lf 10000343173)) (node (lf 7852154901) (lf 8117450172732132589576) (lf 7852154901) (lf 7852154901)) (node (lf 1941613) (lf 8117477227315245695044) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 774704907278172292) (lf 8053653558) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6107553867) (lf 8117459182130410602508) (lf 6107553867) (lf 6107553867)) (lf 2023543) (lf 107213927219244)) (node (node (lf 10537361547) (lf 882782499154460684) (lf 10537361547) (lf 10537361547)) (node (lf 1098999269451923604) (lf 882796790993436708) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293449) (lf 774698304369164304)) (node (node (lf 15570616456) (lf 1098989367538212938) (lf 15570616456) (lf 15570616456)) (node (lf 1925283) (lf 1098971775351783466) (lf 1925283) (lf 1925283)) (lf 3342661) (lf 4832280600))) (node (node (node (lf 13355901063) (lf 837764095133827116) (lf 13355901063) (lf 13355901063)) (node (lf 12550824107) (lf 9003001974662858768392) (lf 12550824107) (lf 12550824107)) (node (lf 1135039063399366828) (lf 8707809067571555745862) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 89619862323216)) (node (node (lf 1187857) (lf 1135009369000837178) (lf 1187857) (lf 1187857)) (node (lf 7315628101) (lf 882786895388770324) (lf 7315628101) (lf 7315628101)) (lf 16980599027) (lf 113262784528438)) (node (node (lf 10478164980977407000588) (lf 990873288258060308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138003407855819) (lf 127550328537124) (lf 138003407855819) (lf 138003407855819)) (lf 3408159) (lf 79172890705936)) (node (node (lf 26941055131685) (lf 8559919828922833928200) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906709733) (lf 8707773023381373927466) (lf 15906709733) (lf 15906709733)) (lf 3457359) (lf 1080977167783411736))) (node (node (node (lf 5033517067) (lf 1080958476622889004) (lf 5033517067) (lf 5033517067)) (node (lf 516151) (lf 765688905285795852) (lf 516151) (lf 516151)) (node (lf 62129722695729) (lf 8707908153360427843666) (lf 62129722695729) (lf 62129722695729)) (lf 13087014936)) (node (node (lf 10403094675) (lf 1135039055815114824) (lf 10403094675) (lf 10403094675)) (node (lf 16174932113) (lf 891794094777827348) (lf 16174932113) (lf 16174932113)) (lf 16980599029) (lf 138549404860488)) (node (node (lf 188431) (lf 1062940778773078054) (lf 188431) (lf 188431)) (node (lf 68725987057693) (lf 945864778902454308) (lf 68725987057693) (lf 68725987057693)) (lf 3244331) (lf 1080943083460100112)) (node (node (lf 129753983303820) (lf 801715503818375176) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040911015) (lf 990900775847247920) (lf 16040911015) (lf 16040911015)) (lf 3473761) (lf 774704904257503260))))))
set_option maxRecDepth 524288 in
private def p23156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c10a4d4199ee33a40ae4d3f819e34c269ec509072d341e09a815c9a0b057467ccce9072d33c6270854899cb33041cd4ce382fa0972660c6010c4d32e623c82148c9714d42dd4649872e191e27d86458c1617ea31fc05100a6062231ec5370ab918e6290837f072d18de30684868c6311bc10945b18b621812086c10d095608e2314c18f197105660c781588c4b147c67c462385ba3412307c02f1a0d180e2148cf08bef0e3c67145e1851e33922dac3d1198108261408208838b066c0e242c7850e0b1a150c28505410a9e14282a684a309fc12841af833206ba0d6c1990359094e13f8252849b09fc126424b84fe092a12cc27d04b10c4e144831285470a1415142a5850a0a92154c28505510c3e144830e86230a241884353871e0d4a176c39105d915562da85548b6316d42d845a78b6a169a0c0c6030301156630185588b9b180c2f045b38c0617322a7c6030a9d001e2d980068b2f16cc2cb45718b6615c22a0c5b30a8114de2fb85368bdb17dc2f6460d8c4a188a2efc6250bbd172e31285ca8b3b18c42ce460b8c7e18f22f9c63f0be5175e31f85d68b5718fc2d5459b8c7e166a2c2c63f0b09181e32386068a73191c29c45f18c8e17c22ecc6470bb116a632385a88b3f191c2cf413b8c5204ea2fac6290be9174e31485d28b2718a42c945918c7216422b1c6370ac514a631b85288bcb18dc2f245138c96144a304c6490a25181e3228512874f182c1d345658c120e9a2b1c607074d158630783a68abb18341d341818ac606022aac565030115462b081808a7315740c0413b8aa204ea003c539000d14de29b80068a6714cc00345318a62001a296c52d000d14a629480068733063c1c683990bf618fc2aa813502b618f426d84f90bf2191c2d4823f04b5095e13e825684b709f412d425d84fa09721aac38f06a90bbe1c882ee862b0a2418a4397871a0e5a1c9c38d07250e561c683949a27067c6894cf387c633ca67bc19519ed340e2148d0299db0a3c6764ce1851e338265fc057197d32ee0d08cba99b309f466c4ce7851e339a667c285199d0a6614582989a77011464d41d3833e074a0ebc19f03ad07560cf81d4859b0a3c16642cb851e0b2a64ac1a1192906d60ce81b483b3067c0ec4233834208ca11bc1a1046d08d60d082348473068411c41db833e076a157c28d055d0b3e14782ce85a30a3c1684c8f851e323a685c19f1a15334e0d08cd29a73011464f4d3787c212f265cc38d072e17ec31f855504fa04d465c815d018602540784d35825234ce2fe854b8c62152a698c46f0429157e2af81809a5f00e414a4d2d876a12f22d1c6310b4534ae02c81889a5311bc2484d278896113c1e34d25829632b2691c0d701a6009214ac283052934860678cb29a3f04d40ad4d1d819606222adc5b50ab50e6e1c6839a9a3711ac23483c69a3317f4317c6310c5d345e16a82e31599345628a85069a270a3c21d83c68b0716cc2c14d1188060ffc28d4d0f8c2a14fe2fb853e9a1b0a341fd82ae9a1710ec04881d89a13147425984f8959f084c23bc47708e60f1a0e3c19b00f2071a565c7950e5a027c3d44ab5956a2b2c55b82d5159d2b2e55a8acb05a62aea683c2b7079e0a52565c2d9156b2b2c56382df1569341616d82d71899340e0cd807f038d16f62fb85bc9a030f9428184bc99ff0b7c17089e099fb0ecc1da84f099f70eac1d684f099f31194221848699ef0e34293839899eb15ec2b34cf387be2de2678c07f038933be222844110f90f4e1e983db07ae31521e9cb7907a62dea127c27f049d14f629e85b899db021c1664ceb88be009409e81888b17191c2c54159871a0e640ac8ce98bf6138631f85548183138426f83c6817b02f400580c099cf021c1674ce5886e0b3c165801d09ce0f1a671c13706a5338604382d099bf139c66ec31d06cd336e1ef842f08b1180630186009947010c651802499b3137409c825a99af13b4234851a99ab13bc28d4299808e0a62669c4ab021a08da668c0cf01e1333e1fa804f054d333604683b9076e0ecc0ed81450049332e0368cc98ad214f631c853c998f03bc05c44e589ca146a662c52b0b6d330e282845a9983077c0d24cbf875e0ea41574cbd84ca062230cc5730c31186e314861a8913122428d4cbb895213bc11c4cb9831e06041cb855d0c8e17e265bc4cf196b153c3018634996711bc10b4cb184fe04742608251099e32be2cf86470c5532b62718366995732ac0f681eb13c132ae4eb81ef141932a604280b6994b0a3c6524ca799460462652c43b01220b3a651c0ff01fa0622650c479042d2f3623c82fc8b9f15e42e3c5f70b8d170631b85ce8a5714ac2e046138b8218dc308457b8c6e15ea2e8c5c30ba117ae2128423179914d629a85ea8a5f14bc30945c38a5e170a2bac6390ae9327e14583e3053132762ba86390af915ce31b857299370a2c14c457f8c5215fa64cc5ff0a8b18942a2445f823e0484012445b88be0eac22d42e9888e028c1744c978b52191c31d4c95820208da5dec07100e600920e4c1c904292a5e54f8a9703e22ef254fc1ed03d6077c54f4b4795022d840f48b4699272e6c5b181ef152132460f881ed155d323e09f814305a132360ce8019076e06d20d2c1970349322e02c805d031132266448c8b005200b45334c8b9912279401989d4991300ac018803713ad) (ReplayFast.packedGroup 6 0x9541194e5d891e11541d98e1c9cb308e412a825f1cb1396e0ee81f103ca299451184311ca9396671e8a229c07380c1874e57886207e47298ddd03b1395612f81d89ca714147274e5189c60d8a727c43103f21172726c5670349392e1e881a49c9310bc1674e4788760b42722c23d1629390e12f82389c830fbc15a804b054938fe11f8b6c9c7b10940f481c69c770eac1d482f1055e004c1674e39806600b44ec4e378b2615da71ac01b017d38ce00d80ba9c5f140c0fe8e2e9c6303ec24d83149c5f0f94217845c9c5b08740d64e2b8c5e1342714c013017537ee01e8dfa9c4f003400d80b89c3b0f7c70e4e258406088a70bc0571c2d388e0f881a49c4301b468784129c3f0fbc209405580aa385229ec02f052a14f40364e1d891e107a70dc3b308b938661d984549c2f03bc70ac03f00e9384e65a81289c2310bc6734543877612f2055c5430155383e00a81b49c1b03bc1854e0b887602440ed4e0987660b3a703c0f91c0b125c1894e038a6a1712664ccc9034938061c880c9030114b62e1852c9bff17b42b74dfd880a01840da4dfb80ea37e600980b89bef0bc465242a187de0a826fac42f08a937ce1f18de69be3186c2244def894208d26f6c08503a537ae15a83ef00960a9a6f4c49b01f60c4a6f3c0411935379613e84db0c0d354e6a981a486430ed415783209bc7067c0ce821286430c841a64d6b895235aa6f0c4c1045a0932691c4db09f507260128d230391377e1f48d3a8397085410b81cb03660f1a6b6c0c91ad9366628c84908c7314840c78d990c7136860ca80c71b420e6a6eec14d09de0d9a6cdc5211b35376e0c980691a65376609a84db04b5375e2908371072d37560ca839a9ba709bc2394dd186fe05726e7c5a30b5937362d58608980330041598bf89b970f7414a4dc98c8a13f2324c4db0c9118161cd8dc30b4e18126e3c3270699328e042819f194536f66de8cef10f137160c7813706e634126e1c11d098209426e0cdc103e207bc5af4dc1955607b45464dbf972e304c0f58ad29b7b33bc22389169b7721943d2887910aa10446584db9888613f26dbc3710f2d36d626c86489b67064c0964c73823a356a085cab50c4630fc1718c72820f042c08381889b63136c6724daf888a1104441483586f60df41b788349b4707bc5ca4d8d86f60df43cb4d77868a0cfa6aec2fd0601356e29286618326357232ec009002602fa31ec0691aed18de293844309b20dc427d44b7810a097621881d681c716a412e40e1807a02da052c13504fa0634052815701c203942a8854b024d02962ab85530a9614e407181268133026425b80a48c4b0f9425e458b83f2116a287c30509ab11e46c644b784de12dc26a836d06f60dd413a844109e6116c43d88e9060e2434051858b02862ab445581331a1602141b484d78872076226ac44109e618dc13a845b181e05bc55680a310f512de220821f096e0dec13a887a896f087c13a886310f6136c6ad40a5813209bc052411182660c12052c8ed09b624540ca8ce504ea21fa04ccda30c4a1dec39d838108821974330851f031e22e432485fd0bf617fc286850f09aa135c2a585a309c2182c306848509fa12dc3af872d0222044c08e8161024e094405280990c79362e0ad817b024d3616089818b02b522e60c786388c4b368c31288b899ef136427d46259a8a36146a284f308820284312826d017a116c5564625831a147c10f8d8b19ee356c31285fd0bf614340bd85a309c2182c136816109fa216411f824e9b0b20e46c2826d100122e645c8da29b5b153c2d24dab8b5615226a3cd4702c136a60898d89845a136c09a825b1b12056a6d3c23d146122e645c8d4586f60e0441c48b98a3e35140ca8cf71b4e17f42fd88b91042168c270860b088202846ad84fd02c20574286823f02f6093a6a2c51f107223a40c68441014235126d3c4db1b4b11043244da3922a1dfc41e83810142063431c85fb09c2058408987f2997714841cc44ab847232ec25583669b430bb42efc5df0bfd367e1168cd89b3b08b412d4d9b872e366632284f89b2f093c6cac5a70a25364e06380c51141192629086489b23348c10b4d8f85220a3c1b24d8d81b6085a678c0150231178e67881568aab15542f14d8b843e09b443d4d898ab216ba6a2c13509b635140ae4d878a9615426c2c443043e18de2908cf71ab617fc28786368c7b01241f8863c9b07010c05b439986fe0e6265cc2350466042466f413381b632e2088c1110265360604881d69aff00fc31f8024827f19141cb413d827a04fc5de4d7d816233aa6bdc065025935e609e813f004935de08e812c9aeb17cc2ed4d33873634cc0974d7395522a941698aa69ae3130c28d4d6f857e35b623382ec9ad7129428d420988ce08226b4c52f0ad1359e02b80749acb359417082db17e535965fb82d7180d358e09a84db04b9358621881d49abf06540348d5d873634cc0964d5b8a4e191c67b44738422085c23981d89ab304d46abc15d1aab13842fd83949aa715c42df435389ba0afc1a94d5181920bba6a7c4ef06d504ce099815a9a9b11441e34d4b862e0daa6a4c0430171351e2ab854b0251157e270855e9a8b13ec2adc55b0c85350608d818899cb14841bd84470c91338e0a183688c4b063c6a0461d99ca121a2c5c4db0c4a11940e1861d0b1616a467182089a87)) (q (ReplayFast.packedGroup 6 0x3bc410e863d0f313bc638d87451ddb064c72f4ee188e632f41084b4180123ba2241c3ab07523b840db8541090611fc5c08b41009e0fd477980df01de2a3477682011de13bce77081b70906150423f8b8116820fd402783ab07523a8c183847b03ae0bcc5a78b8b0406180c64e81ac89073b840328b9709063bcc20887a910b20474330887a9de71e7c428886918e62192776ceed03593b861d583a9037e069c7758ef308fe12045058b811dc20acc5bb8ef51d6628245c5832d05b22e4a77ac47f090202641828479108632c47734ee19dc21e7a779c3a9037e3bac0d383ad1db61e7c42888691b8616842cd8ec11d6603ac76a8b6d045a2174138826f10d61ff4259811304913b061838ec09de311ec17982dd17153bbe220886a9ddb15dc2c982209dd70bdc03082ae9dd3020c0b380be9db72e5c76d8a0c9dcf1c6c10e87989087210c10e873e9d47002c7514ec19d821d0a772ca0f05662e12771c04b0a793b864348cb110a13b7e132808d08e53b7613281d89db70ad45c14ed9898221e40c98ed78a4a397a76ac237046a098408281889d7f216408e85170882220c283827904e20db475f4ed3831e397a768c08504213b3e22087aa9d9b044c765cd3507353b26094817b02ad3b1e0b68ca681333adc23c80989d673acc762c18701e13b0e15a82b71875343e687806c9d8308744234eb78e920874425430788f20c1a04cc7490f5221644378099023a0e4413c827110023adc4314099910602643a44ebf90f6200431488629d7b05b408c801b016d3aee0898d478316351a75cc16f01793ade08980a49d6b03440784e5f9cbe0e6a759c3ab0752339c0788e85019e11ea758c4c1099d3abe7578b7505b22dc2757c2d505be2e22756cd1907353aae1598b828c43148c2608485099e18bc3104ea9819e0842753c5ff0c1a1212752cea516e20b745424ea585c60b545444ea3802601d2673c18501e132fe62a8c7b05ae2b5a504c2f319cd16fe02b82ae8a830bdc65f4477809216dc2df85b90ae615042978a088393378c0e441cb88ee072a699c1931a6536d61b88db49b7f37046df4db98a3e36e26e8c18f1ba118f60c8863c9cfb0dcc73e4e238066388a73cc3cf1cf138061408e009adf03246b7435382720d4a74fc1e91d3d3a860168e4a9c7300ec71c460f8506183a301c19b0c0512de0fd84b69d3f01e421281c49d3b0fdc1fc851a9d2b0e1c74a4e9b8982093a74cc0850102085274bc3970bbe0bba74ac3171d213a4e29384411b93372445c4e9182860d9a747c5190a2e12b468d4e8d876e0ebc20f4321830605c208fc015023e0c82745c3fd055d3a2602d8188986703340c44c2987e206b2586cb0d047a08ec5934b0d961a09046144b139d1230cc1208b129d1308f411d8b38987330ec61e84f518713a1e6b582389d0b03440c44e838322064c3bd4247845a091a238c471078d121e221851f090d3a0604281d89cff145c2834e7d826e057273dc18f02b505760c7815c9cf30ac46974e7783f602ea6c1c16d010a07dc6c14e758c5e132a739c4a109790a9e2928dc480030a9c00082949a07171c2b74cf599ea340a738c16d1b0539be021816d023139b61dd83ad08b939560428e549cd702140eb4e6986de244a733c1010231399601983d103d60692731c43103b115562aa82ec9c630f3c15b841499833304243435186a238c2152c04f07ea0a92299c5350a6539860c98525072e397e68c84ce9c370ea470d4e5d87ce34ea72dc4a10471396630584f69caf1fc425987ee874b0e9472b87e506fe1faa72bc37306f21fc2104c0c90411393613a838a9c5b13746e68d9e9b6f02146b9c43108b609c40ec4d65840606b2504c4131c5a01b24f5c42f059527a629084fc93cf35946b9458386f6132c252cd19072d122668c84ca874b1e3c6db8790852f0104023800d00160e942c1829714460cb41198a09061a377416882db14090a5e1d28241052d0e8e02781ac852f0e9402080471446002c02380410b06396414b83a507b6125c01381a50ace179418a834f05a227bc1a88e56852f0e941ed85830082011c013800b01f603e44f58e591c9a011c02080f9052e27d40208047065a0b944f8429781f2011c02083a50b06002c07d89eb1cb20014006830d052e14144f882db13de0b446ee82391ad60bcc1674297808e01042bd89eb07b6065c24b8297001a002c0048289061a1154727823713d20ed425284a9091227cc1d18563085227bc168832d1bba32e21d1c3a307e207144f38201036939660ee81e51caa27a26cbc4c11b2d395e19689f08b07160c1d24e3d8b56096a2c1c00d008e01042c18a23944608f411f89e4944727ac12089fe8b070eec11b43a58082009c50783a514ca07c41eb8e4d0082011c4fb80f9141e0e945328e5d14a20034005857b0bca08ec51b858305a20d3c18a84931cb1160e1dd843b0472288c12a8e3c874b010472e8a51141e011c4fb80f9052e0034005830d085e0b441a785830af6179418a8e31074a124c51b8e571cb6288c0e382550471160e00580411cba294421782d1069e283c02389f701f20a5c013800d061a159c11d8a371cb6395c0d28a23073e0e8418a85ef0b06397a72ec04105ba2994507804713ee0a5c013800d001608ec51b8e5b05b6297c2828e53144610a472e8a631c96159c2bd8e5f838e) (q (ReplayFast.packedGroup 6 0xb40d2856b0b260acc11089f304060b545eb49f385aa2eba2bfcbb10afe28845278a490c07080c1d18c9d0c0515fe0168049034a159c2bd852b0afe1ae61fa82a88aff2f6c62d840b8406180a1d3cba505b22ea219dc3ab075206fc1d382011cd63bac5048415081611fc19d86b90afe2f845ec457f850e0f2401681a50ace065c03f82d505b215fc423804b0a520cb419a8325166203e463e4847865a318a2bfc3eb065e312a205cf13032e0f240168f11034a0a1c2b3840b17c6319c03f804b056614a46288335064a2cdc07c8c7e88170a1c1e4840b056a0adc5ed8c3b08520fa42b18c69064a125c62f441590ca1e7c4348ebf10a10e9e0df80df07560ea47758a09074e39ac4238e3708fe105419dca4d05aa0b645208a5b07d2298c19d824113e510561e4802d14c10e9e1d58a0907523bac0d383c9041a0e9c23f857f005a1054530c1a50ace15ec5308bd917ba2f861598bd1065a0b645f04a618c061ae662c82b318820fa419a8c7904822caa2bfca1f149a180c2bd8567034a00ec01b8a41066a27ca20ac02d034a159c2b7857b0a7e01b40258bd90c0631621d3c3ab1412065c1e48f150d723c3c50a8a4914c2293c21483ef0c0615f42bd857f0a5e159c1d381a50076290c1f484150962299278ac3ab141238de1e48e371e27292453082b114860fa419a8a65048227d271bc02d034a159c2bd8f110c0638da788cc77056a316a787c02d034a159c2b7857b0a7e01b40258bdb0c06316a665c02d1d420ad40258cca9e1b149465ac12d196a132a111c22303493c2e2a5812e844715ac2c98222992b0acc5614c298a4632c214fcad7047a09045588c95185106b654981ad15850a7600a8074835b0a7c14e81ac9e131504782cad315760ac45614a159442083450a4ef9845a1d02033c4c1023a019a749ca6118a20acc6334df19c3e2f6a64ccdf10ad5039e0ca839b1932039a1d1c3f5074539562cf825095db2bb411e8af097632eac5d88a149c6f2f6c15a8be297630acc5d84a23944627dc11d8a369b733bdc1b4415f82be05cc0b04d8b806e0692679c5251a6504be0978175025530d60508564985329dc23f8a7896db06341bf88b90aca17f42fd80e50a9613846c54b5182f6056a58ac37f1d2523f61168bc68eff18ec27b475186fe22e43228db88e631cc4120823b17ca395461a473196762bdc11e8e8104be2c522e2c5a31d3515961bf88b919d2058206bc2af01ae08420a2c14517790d4645782190efd0b1639881130e3904ee09d8b5081331d440de875101320eb41d583a9036e0c2c06f80731e0a36fc47e83f10a8203b46798ed5009e0b142b2820108f60bac17988bd0c520fa4649832d066a0c9415485c50a6a0d440f78a8394ce08fc541435196da2e345ca8351172115966148e37044d0b1604c88fd009e36fc1f8819907560ea410d8ef908fe30a45b685790aea171c2f682c508f60bac15442c580fa062414283af0792117c1a282a901222e445c680fb09360c5416285649e0f013c6144f059c1a1d42781c23f15b53c065c28ae1047e2d9a3c0c8b104321e02241c08309053bfe04380ba995309bc6544edf9dbe2de277dcb79151e0b5c5c6462999e636fc15886291dbf07bc5424cf3950e2d0e0f78b8291fb2d0c0f78a7c8ea302641d583a90ea23bec1f18eed08f60bdc45e8cf303c63acc7358edf16960acc5a648bd9dfa086c47e87d711ee3afc45e4efd912e226c3d88ebf11093bee3a88ebd837e0eac1d48ebc9d573aac7594ee1829a09aa47fc44711fd3abe7578b8d16f20b4c5ca4edb808a02fa3a8c0990ea23b6c3bf872b0eba3afc3bc4edb8ea20c1c7704cb7898232dc31e4dc19dbe3b6c0f18b4f056a2d323a8c21f04360eac1d48dc1060e11ec3a882f7088a33ca6e0c21b043e0eac1d481bf1dd60c1c23d8751036a1d5417d8edb0012004c02e84111b82120c0c44ef99b7e11fc5a8cb5103c22a3a768c0d31da13b7e506853183c627ea09dc1ef03c629fa08aca23141d03d62598489073501f60c28edf0421019e259851d018e0e440c884cb0c6a18ac2a785cd030237943038129025a0bb407a807d09b2044c08a8067027614c277bc14d028609ea44cc72b04321ee23b6c76d0432226277ac193072a17f42a58129022620f475f88149dc3086445788890f723b844544ef38eba3afe0c98ebe9de304746af4ee1832a3afe260811d0a4a0e6c2fe8db38a96168c3178e9b025208fc265488188f20d24745801301ae3b8204cc0991d7e0194430c7a710ae21fc08e88611b6621e2430c4c10a8e153c2cf8635049e08b4430827111023b6628e84b309953afe04c8ebf08121e9c42b8ed910fd3afe0df87a71d7e21fa767c5251d83064c1cd4ebf90ae069c6e185a50a9e0eac1d488670c7a1d1c75eceb31dda11ec755c1b5001201747748e848c532e5c5c182b116f1120e0b380b68903010c75e4099890606f424183e108120eac1d480991d823bb423d82f719e6120475586291d7e3b3a314c5170a3209e4138850706da0c8c1a6811b1de221543fd8629109d3bc626084cf0c6a18ac300859f07263a6c116885e9d7f33bc0c9839b1cbe17f4260862f10b612cc2684eab9d7e1ea2679ccf31d562832776c47906013b06204879f10a221a426085231dda219204cc4090132148c76083071086130426786350a9e) (ReplayFast.packedGroup 6 0x4fe09f89e88eff14942598b12813313043bf407d80fa2ec43d380990fe61fb4292845b04f209c43c98b9d0f9d2f5e1b68db897a71de42f182b502292ec65d8821b00fa2f4c77687ba97a72ec410d807d013210fc2308eed0f6218843d64bb180fa02643d4879f087e1184310879a96270dfc6e4475189661d42549c4c104fe1184137827911ce245c11684db0a3a365474d4a638a4a064c75f839b116e235c53185fa8eff136c6f2877e94c7182c25984db09ed28e60c9839b0bf613840898ecb1a6605ec0728156944709fc716488186a221fa404cb5303c22a423bccb1311022a4c5cc4115944604523b6c4b30a3a15242a7860b0c6a1d1e27b850d099501f604c8ae700fa28e43a388090eda1de41a887390a4a044c6ed8ef2901328e418347798ef2086445447398e720864404474790ce1d1c0348860947301f404c8bb107be116c13c8271060211e451c81bf00ca298c5e988d5107a04741be8ef497a714946398d3302262052531c8cf106e298c4734bb190f22ebe43f8ba79d7e215a5d2c1e11509298e0548a62974714945cec0a9026a15e2310c4110c412c360898128952708fc1208b6a853f12cc43e407d80fa0a7c1838a139d6e1d6610d821f0ea90a7e04c843f053e01f43ac484390861d3610d821f0e991d660328a130eb2087c4328c7310a11d663ac8c730ed5284e230841114260c1c10eca93043e08744244a938ea6086c3a24603857e2ca203eca93053e06dc0328603043601f408e840b1dda22aa569cf0b0b5901f644588d1019e01f46a0840a8aff15fc42c4a93853e01940db8a9304362b4c5868c731dda225a59bc54f0c6a3ac2586c8851176033c03e81890236356a569ca93013210fc23084110c422b4a573c27908b52b4e23084111426086c77688869527026421f841508c21044509862110a9181625984f6853f2a4c04c83df037e069c21f829f0c0a1dbc10f88688c0b02641ef8a93087e06fc0d3829f0c0a086c10f83070ea918163a4887b10b201a42bf429f88c20a7c302821f0ed63afc3ac46058a4636ec3028850853f0a7c569821f0eb6064c0954ad38e7e21540c8812a952702641ef8ebc94c704d450e4a619b9a0962509c193142505660bd815894b7047474d4a4f831e341a526c5250c09287608e85c78226171a302c1930c092856293839a917b0474094488196262b9a398c5270731178e5868f008b8f062c2f181288af3063c296c37d1a090a7e2088c28844f0adc15a8b6e835b044c0af412b8822284a04cc3b1075a0264185812b03da07ac2bc85c700e614b40678ed5035a1efc0778ab1045a08ec3e48a7904de329a0d6c3b1061614b42e381b7075211e42df82010af2026409581eb03da037c14f87df044e163c2b988bd03590a7e0de83a908f216fc1d680ef1e0a0fa414f45c78762026409581df03da0c2c1d685c7019e33445268ed50e6206fc1068a148e630eac52683e10e61185e03e81888af30ec404c812b03d6077c0f6830b01be0ea42bc852d040211e4113858f0b2e15cc30b8881036e16fc45e8a9307462b0a45ec1b700e6033c7688dd3017d22061d680cf1daa0eac1e483a919a22204526873107c206fc1068eeb1be22f8a440c881037e083445e488184020f841f181b911022ec41d18c69047a309a2a0c04b1a1e387a296c3b1013204ac0f581df03da065c18583ad07560ea423d82eb01a2171c03981bd036e3b5450e8a9315a62a7c55883f103aa075c2a0826f00ee006c5618119050a013c53c803701ee14b41544a1d80e60eac1d4847b01a239ac7638a15978e08ec57b45c78616171c51c81be917b0ea45108be3056a3bac5ed45c787560ea423d83b1013204ac0f581df03da0f8c45e83ab0b8e39ac4f08abb05ee32522e3ca2117a60acc17b8bda8af32874095821b076202640f581df03da0c2c06f83ad0752293c52d8479142a06dc2df80ef15262b0c1d185790b8e0a7c1f48f09199d28561d481bf034e08347758a1517c62f6c016853b856a012c036853b0a5637aa52dc12b04360ec404c81eb03da0c2c51c81bf01de2b4c44b84111155293e1d583e1037a3acc0758731149b010c7634a418476092a50eceed07620264185812b143a086c0f68461147206fc03281930a4e1984520811d1115290650984111df928e61d583a908f606dc7554a1d83260ec404c812b03da11842048a138a4e3a9c1cd4a09822604d419dcd87025104ae19d8065025621824f9c109031104ae20a833b0762019404c846102561e943d4879b0a4e104426084cf0c6a18cc30085b30c1a0e4c15d82df090904ae095860390b221ec2bfc11d0817149c330412b8a46104420588550982047426786350c56153c2cf812b0476093a205c193073634cc2fe82411c550e9e1718ab486770cec430833b07620c2c06f8099079200b40d2856b0b2608a219dc4151dda0c2c75983ab075211ec17982f707620c2c17583a701be02641e4833b1cd60f8c0dc857f0816284451c8a3b0c062862205c03b034a15ac2c9822105aa284c1018a1c874f3bb41d8809907920c2c06f83ab075211ec17582f705e6102c0df83e3074e39ac75943a7874e15fa205c3b1061602640dc833b1d650e9e0cb802d034a159c2bd852b13e6102c142804b0d722e941d38b9d00fe14a41918331174e03e4577440b97962e8c2058c3693e7)))) (q (q (ReplayFast.packedGroup 6 0x1332264c5210bbd091611684c1048a13242cc817b0be5132612285990b3616a4316825b0a121322320c4db0c8213da3e5c22d14c11e3e2608c7e8bef1304758822d1cbe18ac0ba85f38b3e3a6a2efc37b07250d4e1bd81598a4a12cc0ac41a38a4a3b4a0acc3930bfa17ec317860b09961434684407d834617dc28b84bb0a0e0e141b6807d02b211b4237846104e2177c3ee87b70fca1f3406482bf06a635d417645df834617dc28b84bb04e2141c1c4838506da17cc0ac84610bbe1fa43c78ba30f95177e1c685df0f2a1e24465878a8bbf063c2ef48cb8a4a32520d1c07d02b2068c236846f0a2e1ef43f187f70fe2149446583930bf217646b68d6f057a317c3f548cb9b1a0dbc74a87ea8bef122c03e45f382b2068c03e846d08de145c3d587990f42113c25d87a50a0e0db41c283890f461e146b782bf031e176c2ec85f30bf234f42fb45df872a17ec05484e11cf9155e04481d689fb177c6b743c99b5a093a0acc8fd02b20eb403e846f08da0f2413c82710916145c25d8507070a13f41d582cb06da075411a85571056204c40e88cb105d155e0c58113035a155c2a9854b0be204a408e88c3116a0d4c46448fd82b201f423683c904f209c424585170976141c1c2819306da0e5427e85fb09c217e42ec81ad11fa3afc4198d6f105923f64088d6f101d13f61b684fd10da217c43988cd86a635d46b744fd86da13f4089880110e33afc3fd43c982b201f423681a310e211bc1d683ab0a2e058448388d3079220ec1378e9503aa23ac11a82cb121e232e0e1822d057e2f0a1e4c11d031602a40898a1d025204c409b85470792243a0b0c5170326058474a88a306de0e542fc85d91ade242475f88c69147244c75f88cc82c3064c0b0888d908221de75f881890e3145c2308519110621f4438852503260e6c2fc85d91ade35446b6887705360af418b884d86d6060c1a644fd83262f841ca817b023a17ec27e87fa8ff33afc460415980fa11bc0d1848b0ff211b41d683ab0a2e211413c8271097608d4283836d070a0cc416581591156222c405860583260474302415982b2227c40388a318fa044c15f8b0e82b3064c75f81591005211645688b31d7e22320acc0a902b11fe6424884d032609e413887f9108a0df408989e88c0b044c5f044fd89c239ea244c26f0fa10f2618b85d906d60af46b642c389b609620d5c4b3199d068e03e848909e611b42378517034606ac3ee87b70fde1f0472b851d088e130426584f30c6a18b42e6860b1ada35bc27e82bd17ae1f920d5c07d08de12240d18d0506f6111c29084f308da145c1c985fd0bf217ec31785d90c161d1c67b87e11b2a1fa20d1c07d08de12244658605088e0eac1d6846d091613cc28b81a3120a06ac2ed84e1058609bc6a28839035b02a40d642c391a2075411a88fd11d106ae6b68d6f057a317c48641a3888e01f4236846f07560f2428b851d09660da46a0811d0982132c31a862b0c5a17342cf85850c16370c12784fd040608bc1ba81a312063a5441541a38b3e370c0d481991ada0a1c16182db035607d40d180069a83145c461881304de3a540ea88b50596232464ec1c317bf0afc5ef460589e622ac302851d096609bc1b4880698bf3bdc6a548cb80fa11bc23684890a2e3554462c19319ca14342908447193a36d41cd85fb0c1617e42ec85fd0b4613cc62f8d41118a232c6cacd6d1dee0c5c6c3c2bd06d51d1e25987469aab064c290844719ca327428681930a420e6c2fe85a30966222c6a0c11d049e08fc7654d058f760dec29083930bf6182c62f4c638152318a613c4b31a091226244807d09e611bc42587a910f621642908193023a309c765826f0226200269ac1d7011203c2699c11d1a1f14843304bdd9dd616fc0df4603864a0d32244cbdd0966122403e848b083a180c197832d07d5122628e87a50f360dec26084890725180e03e841d08da11bc1d583a90a2e146430183e9064a0cd468381bf00ca03bc2df834d0236060c1908d5b06ce1ffc43682cb10e60e0415f8c749a0f146477581b500ba0d32301c07d09161074236846f07560ea428b85191a0e0fac19b8327037e019407785bf069a046c0c183211ab60d9c3ff886d059621cc08983810c05341e1d485191dd606d41f5805d1b8d341628e837b0326160e6cd850d0b05333e28e8c9d86f6064c09f4a9f83be288209dca9f0275319e0e1822d179123f60e188fc8e4f062c08985619c26132a1b4c0a90226319a160c525031e02a41be83970bf217ec2ec84e10c1635b46b7815d18be0af439381310e5e0e141b4423184be07520d5c11d0b3e17646e18e9b1ada06ac11882c10ac132562608a2298ff0e0422384fd0c8339d4320464384de09e43d78db10f791816443888f18fa047474d85a7115a111c26d86430a3a181263ec887045a223a633c4470702057c2ad84fc98c7044c2b24c5f8a4a111c259837b09f9316e292839a8ffb02843fe4c298b3e30a262cc01b002a037261dc51d10da217c42a8c378722136c1168c35823a365a613cc2710c6220c42c84db045a14841bd811d072e17f42fc85a3185316a4125820304b1309e75f885b109e12cc1bd84db1b352f8669a839496db044c5b64bdd80fa11b41814159822614940ac8eca976306440898c3482c30df408980a91aaa05825cec32306d527a609a8d551cf5) (q (ReplayFast.packedGroup 6 0x296c6e7825682a714940c9838d04e209e4230822b098221d42d685fd072e0db40a9881f038608b45118257106204c418b8cac82a7064c29288750bfa0e5c1b68587023a13041c682810226092409484af0a8e39fc2cf843f1b86296c1018207047a15440a981f48457149462f881482f30da4465827d09fa087403e822b04de145c0bc88d311d608b452d85a10b56367c74a890e82f3232c47e846d08d20a0410e807d0a2e118428e84b3114608e44018d1b02f2117450482cb0cd61304265862b1bca181c26c88e28473008c1e086e50de608e442248a383420f0c37186f1108b12f463348038966147423684690a2e346c22e8a09059619ac260887509961774315859f14b608b44708d6f11c519ae45a88c3119215860e18802845711b423482810a2e09ec2b0883b0e1e1c4448388d30316044c68d83910192047409485470b3e14e452d8131026e08ac487826b063e36041b54561850214742368461096630ec40986a30d4e20ac2608d1b0722132c315859f0c0e296c26c822b105e0c7c6ee832f1d1d0de626c8379026e19aa124c1130316132c2b086350c5a05ec2ac859b02ae07ac1244803888e2f7a1b4c4fd043a09f40d688cb00fa333c467836904de2a4c47e88e7038636f44c34369835a245c259851d043a0da441b44fd90a609f40d68803108a09ec613846b08da11a403e8517114613f475f86ea91473afc37644fd8a4a064c1e38a091d7e0e6c45184fd118d21160d6880308d211ac03e851704de22340c985831d7e1a5c34c8845078d160e25985250b0521161b683711022053466e4803984e3afc46b427d84fa09e4465821d1006201c0c58113110e0474138888f18fa04d474d85a50b4215642cd815703d6090a401c27d04f2232c42988028daf1b5c56d4727859e0d8a36bc1e315d109f646581ad0dae1c9c2368461108a22b4403889f0a3a09bc1c8888f04fa136c4438c7d18692116465821d1aaa2112393c8a9184e22c236bc1ad11961c9c0a888cb043a01f413d86d7187622b236bc5250c761b5c36a8d1b02262d441b68373192a229a393c8a90b8a22c20d6c1ad1196087410d827904e21c9c4058893026a33e44454727835a232c13c821d04361c9c40388039d7e200a393c271043a086c63f888f110e31f409a8cde835b232c10e821b0a2e1c9c0d688aa992f0e0408980a91a8d06b644588b30a3e325c0d6880a992f09bc4498e95114a18dc64b8d9e91fb10d40ea47279196148c10e821b11fa22b444384c1023a12cc265862b0b3e093c63e826f0e4e201a47ec21d043621140c9852311fa28526bac3811201342609a8cf9845a337e089811d031604a450e854903d6166c1214a93823a2a4a66cc1ed03d629e261dc51d187530de57581ed167523ce46d88fb117623cc13e8c36995f047c18c86c4992b0c746ee4c3b89660da258ac31906992bde0f681df15ed06b60c9837d19f206b20aec18f072e17f42fd85a309c209440bd815c961f36340ac879694130e1c58748fd8bf6182c2fe862f08861d1a43ac11d098236ca437c3fd1dd5213e6578eb08f470c7c2564599823a091c1168c290b311e861da83bb08f519ae0ad855b8ab634221aac11d09821582186c2bf0272137466c8355061a08ac747429f870a337a10ec21d119601f428b829f0f4e1e64334866b0f521e942368d1b0a4a1e8442782790f0a063c1be83970bf217646b78d6d0f460af41c288fc909f0a7c3d587a506a61ea214fc21d11960a7c425887f10f60a04236838d032621bc0648859023a213c441827904e220045048862909f0a7c43d8859023a064c465884b0a2e1714400826f10ea218a2e2c5210226325214fc21d1196213c43c884908da0a0443683910192215408e829f04f209c43ff885f031604d411685c50aa10a7e424828108da21f428e885509820474230829f187609bc39387fe909f145c58a827904de213a6a0c065024d34f608d834c962b21c4429c52518bd18ee28e863a843b087428b846110a609bc3d2879b0f521e741c685270982288c74a87a290a7232c10e87a50f361e643c287a90a4e063c42987ab04e21e7409a839b045a17f42fc85a30b523784101825690a712cc58a463b831e2e8a10ec8cb043a212c42c811d10a609e4137888310c636bc28f84db045a30a431d84fb06f621ea429c21d10b2200469e887a843b232c23e821d04de09e42918853109221f414f885f1b7a215426d822d023a13dc614863a966f2cdc094487589b608b461485f91d2a375c43a485384de09e428b884f83263afc74a885b109e214c25984db06e2366a69ec527122532561bf8b50843b08744658c9510921ffc42a818b023a044c69e827110be04d41168e9b0b4a15642a78e0102ae049c436809500ca3ad269ecc950ffe044c42a84c1023a062c291829f0ac134160218118999f10ac22b4c9590e231fe2918c5f82260df45a84bd7886a39aa5e1cd1909992d460c583970bfa17ec2a584e116a204a25d1c37f0966160a509cde509b618ec27c43f787ee107a421c42b08b108764658ee71426087475f884288e311d42384b818022007c05f4b0f863a3a424f4c31f06d5244e08e81931d9923f618e8362919711bc77646c5846612b235fc6690cd60f1a2f9c6c30d8a0f1a2efc6bd0d7e0f1a285cb8105662dda268c19f033a3aa2266c4d10a16) (ReplayFast.packedGroup 6 0x9f43bc86350c660ccc2d9860d05760e9c24246d3881620e447489190316044c6b18dab024d052623886c51a3905160a481448d8b0234238464381de0a7a1a9c3530c8519ae0c98f0c8c87351448c43539a8a39a214fc353085601f40fe8ce71d8a122c742829e8c830e04509462985ae2c7a30bc5270326185c410884109b635146d246179226171446c45f1973616be71f8ae884fb09f43bc4585894208da2bcc9150fe620f42e2891a8acb0334031456184060e8a2a8c05d047113f61be836f106111c621a81da88d73a14180446984ee01f21cbc7c70fa6367c3f54353872e11ac234847500fa02bc05980b506a609b4238834506360c5c0a78e8488e314641a68d07037e0fdc74683b108bd11ae17b846986a60c021b4c51906d10e5e1a9807d03fe10d475a829e86d30d3458a829108e10d4e235846d091a06fc5ee819d0472323402e8519162a371c1a6832507d6346a173c19f03fd0a7e23d829f07fe06fa153c3df07ed0a7e28b8e9d07ee0eac23d4261826e04d447242398a2e0262107c433059d07d61c5833e8107020c0408188835b08341078616830323f42ab8cbc81bb002400580dc82130424130823282f3016c1574161953e28320aec43503ad054e6e081df03da2f8c5ed82b51441027e0468188813334440da407d843a054c465809f02ba01f4230809904f209c447e81610f721edc3c387af0f5a148c1c684c1045a288c3da83851972210c222837d185d058613c846104361f0c3f687930f9e1304116838d0a4a070c51181610fcd05763f9821b0f75026610e81531196027c230815d04de05e43dc87bd0f6e1ebc3d685230966110c1c6809882f30a0410d87c30fda1fd43e784c1045a0e3429281c309b629820aec09f043a054c465815d0f721ef43db87510f0d057610d87c30fda1fd40ae879282c30df41c28cb91789027e245809f02f209c446588fd04f212340b0417980fa232c234846d02a6087428b81790d0a1a1c3e287bb0fc21fdc68d87ef08ba111c0ae879504de28243e888fd0fd20b2c64e415d86f6111c290818f117202a4589856519ca17ec120850d0b0a07d4101815c82f301f42368153043a145c230817904de06043f1868b0d1e1fc43e387d30722346c29284c11412288c3f5418186a6147472b87c10f9a1304223864082f301f4465846d02a6087428b846102f21f8c345868f0f7a1fc43cb87c70fb6032468d85251b1a063c05484c11cbe0e6c74b82a70af217ec15887eb02620c642eb8d8705cd05e60bc8d8d02b105e628e8e570f221e3c3e0415382a609e40bc4161843a145c1b48d1109f9054e0bc8161035a08740a98271107a235468488ec82f3058414f8281035a087428b823904de05e448a891b11aa23b41c6819309b6047411681c304b216b42d78e950b4624441258139040e060211cc161035a087411c891b107a235408e8c9686d304ec07781be82c30da413c821d053e11b411c836904de232c47e807d08d2117428b8e9505960e5c4628160872f246448288e90ac224321b4c46b043a027c465836904e2122c24688fd09f90da611c846908da027c465821d00fa09ec245848d072e067c73581d704be002c009801f0112329c64d8e8b01e2019426c811306d2336457286291ae913f609d80ef037e19740da4397813e1234245846b1196087409d80ef170206fc1cb83451a0d136642088171a6620e21cbc48d08d611b403e851917ba06fc0ce8b151a350da619783231d1d0c7e0c98582861b044c1bc429f835a232c14f8239115d0a7e465821d00fa145c236846904721b4c36888a11a360c7c13c82711016224c0c58113026a02a40ab85530b5217c425c830d114a0e1414f431f8472232c10e88b31aaa22aa160c52116a10a7e18e8d250e4d09f625784cc813f087413e809f0432086c396872b05821ca413c829f0e310b0604f827d043a086410d872b0e5a0c7c38c82c10e510c7e397851d08da1c941c8828108c209bc39084db03861c7c26087ca858309f410e809f04321cb410d872b053f11b439285170581027e465827d0f761edc38e821d00fa087c3dc829f04f21e1c04f852504e215e409a87ae853f06543de829f0c861e1a14fc46d0f66031c336866f1a36145c230809f117217e42fd85d909c20bb473e8dd1057a1ed409889e884fb09f411c821d053e08643c1877b0a423a0c1bd8447072e17ec305831f0e7609bc6918766863f1dec7418c62853f232c0d6827d047222043aa88cb1156232c459852108da228403e86d10da6346c0c88d930a2e11841bd83970bf2176417682bf114a2ec4504880a84fb06b44658239110209f43aa846d11420e4413c880b0226222c08e80a504e2224a13ec239043a086413c873b02261dec741875f023a0df45f042498226062c28e84b306a908e611c817904e2054c236827904fa087403e85170a32092440986a30d4e20741168d1b14b616842d58d9f105e047c25c831f0d8909260898249026a33e4089818b08da118428c86e30dca230c68d80a902ae171c2a9811b0bb2354418c829b069909260c5846d050222d437886f311c2047468d8391019204a42a38539026204dc14f88e2847305e4138815304f201f44298ebf08da145c28c86970d32346c25c8cae84573afc399415382f209e410e827d035a09c40a9883711ce070c09a88cf045a))) (q (ReplayFast.packedGroup 6 0x1a26025847f07960fbc15a8e2081ef03e407b8c1c8d0730345ff82b117ed1a0655581e51775182609d86088baf0f742eb44b5887e12d208fc4c3023d19061eb8e228aab0e442aa42f785ee3a2a304cb470c122a5c0f28aac8c67015c745462387be1162306c3e71bcd081e293820688d7339c762846a8c132d1c0f38a968c0f064c5f045dd93b60ac44ef45db87b22e622ebc3d5079e2e5a2d9c3d107ae0f746284499892e126451a45b1801a38d22c1ca2f13fa079c50b456386fa063c6ab454d8a9a28b451482b1144d153660082b5056e2fc2296c20d02b9136654282b3150d12d61ea83d289632fec60182b3145d109e5af8bbb03ce304a1ccc13b04390bbe5da81e716ad0b065ac81e7176d0afe0c78d588577003c00e80be854f063c62d425b85662b02103ccc1072906a62eb85fa82f722e42d88d6281eb149407a41499d3605ec12d412b870a141a052c1950149019e03e827500cd042e55a810b0c460b941708c4280cf11a403340a5814214b2033c2bb08da01f410380670fde1f743db8391050209b43f8879108c21f343e084db0a3a130411686090b563762033c2bb040e04ac15380a50292201c140881308da20ac35086a508c2019a0a4c2bb040e04ac153846d0b66029415f8113049206a418b81490bba176c2a584e1061a039409742bf8492230a052c83908da24141c8811300fa234408e80a504da23a2153c07d08da20ec48383910226234c08e80a504da23aa095c20700fa04ac3bd875b04da0a9a103c207057e0b0424a863b0a4237542fe862f1db213043c442c1857e0aec236847d0f2e1fdc3de87e305020314344868d08c21f1c2928dd50bf2176417785fd0c5e36841c684c11d62181c26583ef084e12c425a85630c22387c15a80a101cd0afe03e812b0e321cb43978525073209b43904207840e0afc26c82bb08da18ec75f880f018e064c62d85f90bb2160c1b882c11021136644682bf0a4a28e410342bf840e0aec2368d9309b22db4405828108da2db441685210a2e11846d082bd057e20cc2a6811d102d15360c98521073617e41c6860d0a71136603e884104da23c40c980a10a990b0618b8148840f04ac103822b89b218ec115420782561cec3c1820702260b020a4c46105de0bb414d82bd0291185e02781ae8c1b04c46a54511822604741168135014a296c2888e3d0b41172e2208d22854f1df43b18737054e1d4a2d9c0c7018a227a206c11d19623ac40d38635081a06fa2ccc62b1db1163e0c58da88af3065462d454d86fa356226ccebf0ec1125603e848584ea1e54290839904da1f4223dc5511a5606d2238ce271a09103e25984cc881b153c6bd43a7809e1ae21cbc03d00e90ab60ca8ed680c70ab4031430d8316044c76442bb82560c2a153c4b30e4901be664806e853f00246fc427d86c6053a103c77b0f060dfc39d412b80fa09d409541498a2e1464426412d8562387a095c07d053e04ac096814908da118413b826d040e1e443e087dd1cae1fc43e684c107221474320420788da14946c68b0f072617e42d4820701de122c0ff4207831e149428b8ca50d8a2e8c6a5839682931fbc3ca827704da1fdc65d87d0825b04ac245829f00e204ac2368e8b08fa01cc03280df00fa077428b846104ee09b411481bd0b1e164429585730ad203bc07681ff194e329423886c50292006c08d82331a960a9c6ad81a9040e04b41d3840f04fa12bc15cc2b10bc5081e47d851d11e506a640988d3061a2322096cd5b025a20ec259840e825b09fc6ad818b025a151c2a6859f0b96370c15d82b91e0e06a4206820705520e4429c8137026a238a207c4c1074e132c76c8509115a20ec47581130b310e9e31a862b0a9e167c0978a5b022608b440e42a7871613641a981130c1a2ccc53a8ae50796388a095c07d04ea04ac1d3842b01be01f40ee8461090a11ec1f682a70f261fcc3eb86830f721a043e187ed0fbe0a04260838d0a4a063c0648e5f0736103c2fe85f90c5e176430384cb05da125421385630b1e08a2153c29f025612143d083a7054e01cc03e827704da340430b85b301da18cc6538778890b04ac03e84850f261fb43f98525031e09dc5d187f4890b0344095829f074e0a9c215807300fa09dc1368ca708aa185c1f285b30c661de2095c07d04ea04ac1d3843f00fa15e413b826d14c6121230bc23504661e8406886428af304ac03e82770af104ae03e8275074e10fc14f806500fa118430b827704da04ac37847258226136c2cc46f18a461bc420888fb104a092445d46f18de204bc08988071026207441d811d045a3ac426d8c290c551bc62a7876d0c6a3ac4469412b832604ac63988c10c76203230bc26d04ee185c41c88d111d22464089822d15a63762369c3e508a9190e08289f2874f0a7c039807d0c8609d413681bd03fe05243628e0b08e2061c00d8ca704660e9c03e826d04ee09d436987930fe61fd43e787ed0a3a0e62369c07d04da09dc13a85170b6618cc6a5838b074a1832319c41108fe1f543ed877f0f1918365988b93047630b22d9c7ef0f2a1fdc39887d0874f01f413681ff0292046c13b827500ca0e9c2bc8d5b090b20dc48b8249119d0e9e03e826d03fe11c400d82330292046c70586c5038209dc13a80650da6356c28b84611a960e9c47d882511ea0c360c5830c874f0e2c29180650822) (q (ReplayFast.packedGroup 6 0x18e629185250e1117de1d783bd05160a3c13a816d0bed18de36c86750dea092437b463384ee1162313c28f0522394230fc479060518763768ebf0e2117de22b810a8baf2b4452f80e5182116ce0b6833e88f311e4146828f01b60bf22c8c28d051e11b417e45818286363a2bec0db179915d625987d68aa73a9477d4543801a002c0b5814e8a6f0d740a7450b85e2392206ec2f901b914261a0833e89f7140470d41db84da076a27cc87b10fa13b642f814910a9125621c826703b50d7e1af833e891311b431942cb8efe0b2a215c42b085a146a243c3a91c3111a61ee8468890b0eac2a143cb8b66175c5bc83cb16ed11a601d8d530529118626a8ca4888f07e412e444388de019a1bfc0cf042d0d5e21881fb1d010bb610e849085d32fbc11d8b088597231c5bd426b882217da126c4ed04d507a67018dea82b7142c3a140f786920622071c15b05c62f9c0f48ba101ee038c7328b6481c703dc1f882e302b60b7460d85670af614ac0718bc1194a37dc1758c19009e0aa20f4c0f705ba0b8c0ad8c1b02f230645f381e9036e28ca0f4c0290c7103de0ad82e301ee2e840dc8c20833310dc1ad82d082f30bc43d940f782b60b8c1268b0b00620b9460f82dd183606640f4808b05ea0ba41678ca506ae0ecc5e080f7183a05e403c82891832013c29b8581059507a6171815b034e07a41768bc105ba306c21d80911942382c13681d685db0b8c0ad82ed18322f9c07182030afa15d41d142ed82b60b8c16e8c1b05e207a2174c08b05ea0b32165c0e317cd07a6171815b05ba306c652830106062f0423e80df03d22f9c10180e3044b15f42c8822484a70ed41d6841e84a30d6c165424d85c6056c1728331183d056e0ad82e5066a0cb458842079c760bc464d80090016382415741a985e20aba0adc32d06660b945b48241186105362958e4081c7080c74f40a5814a1fcc0a6815b040e033c10a8217029a09dc07181b719a23a640afc4d70a35056e396821f02b5038e10380cf042a070410b814d04f209c43ca87d1026a038a0adc2770f5102960ad814d014a09c469f8d21019e06dc0dc80f11a52112c74040e3834e12fc3e2822d04ae373c12640a582b6053413c8acb0f2a09c43e881350e5a1fbc181837d014a04cc52785090382038c2a9415b84ee05360a687f709921fba0a6c7ef0fee17ec305814d0f2a056c0af82750f51057e3fb8521088e0dec27d415b89b612220a6c5fb0c1617e42d485fd0b46081c0ad872d019e08540e087f70fde14841bf8d630fa209b43d4844719ee13ec3f4814d02be081c0678217034e14340c4811b04a61f120afc7f7040e056c39680cf042a07042fc85a91ac61f4413687a90fde0dfc2fd82170a42057c2868189023617f42d181a704a21f120afc60b09c213ec27c81ef047e057a0adc7f70fde14840ca81a904da1f4426d82e90bf217ec2d484e10c1609d43ca837f026a37640ad823f09f10ba60d487ef05d222e43fb42e984ea1e520d4c7ef032a1fdc3d481a90f2a09bc6d887d083531fdc0a888b919d21fdc3d4879506fe037c5658e7d149e1fa43e8837f062e22a415e88b903520ba2103c7ef040e1fdc234846f0fe611e43f085270a2e118424287a9090e110c313861f0c02173430588b90c6e1e543f4826f0fa2348c1b68ce3057a0bb40bb861c840f238c1be82770f52063c234846f0fe61184222820688d3125423487f691c709e43ca48e1826a095a2fbc5270bed03a610c80c501d1236611f8b628b97147c2e54245845a2ecc5e381ed0e5609122c6c5010b19027e11f8adc8113074c044809e919f10bc16843bf877e0ec422e48cb8a2a0d321dcc3b90762107a463c77f184a08ec59045db879e176a462c3bf07621152461c3b30756107a460c01b0016046245ac3f1082522c6077839682eb05d472a48af833601e4294463981ca1a2209fc521027d166607c84970629052611684c109b616642cf85a90291052e1bf8638828f052c0a3480f807a203a0a3c147004922a60a68d4e89cf139c27583c68c970f6432548a7811e0b42452c24112dd0fe61fc84c3078d228e0228087017121164228968914324dc44fc241127122364af888b848225c2440c963085309044ba407f87220e3c03f8429058d214e1d98458909b0d044db48459cca2632421c24112a5192e14a864b10630e3c24b830e902309044b4480f810e0092150c391054120263258803871e03e418847fd87ba06923f6c4bf0a3209440d382168fd711346a647e78122391a3efc2ff019e32cc3d9c0610f651f5e40481eb03be2a823e5c00d1c651ee664581b48f6b0ef41d7845c8eff1dfc120823d16151e465e58bd1056a2862285c0a30ff9089e3c882270a151ece20282ae8f23282c50082b114051e3e43584b310d1135e13384d68eff2b7c11f8b6481a711bc65980d304251d866b582348ebf2ccc58f82d316591d560fb80bc8ea7090458144a7981e301c16e8aa88947129c251851a8ea3130c28d84a706991cce0fe8eb8893f0f9c64d40d381a6076224ec49f093a146a398c3df083d1cae7818b488803100428d47279d3a107a392c2b317f908260e182088d771adc35d80248e330ed40bc46f187520ecc22b46b997ee0adc51542cb886e0b2a352c42d08ad1a8628b84908b1b145c3468490841308246b685cd0b191a3620d841d0181) (ReplayFast.packedGroup 6 0x2dc329401d84ee09e405b801c86e72c0c1b98b5c8bff27f46d38a248be7068408985df96122bec11e8adc8bb70464174401d8d22008400b801d001e1b0c33485250226376c35d43558d8e0d5435745b380be3a22268c4d102e1169e2a281708b23024421d81d68833021473b422583c2089474f441781f20c52200c3470a350e7620c839d082d0ff61fe840087470fd402782030552173c1d14011802236422c6c0110b191606008880e89cf004427343f980220fe20a3c011028d15e60088d7c8a8b00446bc453980221a32289c0110fd505160088144827b004409e41c9802207220e5c011039513760088ca289a300446bf44cf8022349a252c011159d12660088cea81830044060445f8022117a23dc011177900960088024878f00441e34157826a044c0c584c1023a08b412785a50b4215642cd85ab02ae090c0f2825686a31d641a843f787ee324a23cca6904822a82231ca8315210ffe0f581ed15750fde0f581ed15ad0f1646c8b54878306840ce8aed15b10ef601e86168257138c09541ad87c20fda0c0c1ad03010ede01d87fc875f0f742ed40e7810a039a1cdc51d0e8d060621a818087270ffc23d438987860ec425e437384762fa21b8c37711990da616c8a3e86ab1b0c0a486b2857314841cd40b783ba00740cf800f016d0a3e147829189a2067426a819f0c620c12147c6c90cda1b44148828f0d9a08b40a48a5b0daa168413c859b0d2a044c123429185720a4436a42b9857209e434a42b98cda0a4436a8151095e0684010819f001e044c08c8387057209dc3568add03c20aec53342b9833e06842578387047a09dc35681df15f50a4625986d0851f09bc138826d0d5a067c15d83bf0c110a362928eb08517021c6a4427387ba0f3c5af414b893228dc24d8a5882730f7c22a413787b20a52074c2cb05721de2073c1f709ad031e15b8bd8818b32fc68b8c4505ba2af2011c19106a9007e29180c6803306542bc80a30bfe1514074401180221c341b880110d0e160438384a50d520dcc30286e8802303141b88581003e004476785f90bb2006407382ff1d7e008a073cebf0dba01a432b401986e2031400f80110a4a31cc00c86570606164406180e7014609dc35840198b0231cc3708ecf0bf2176417f801880471b8400cc6df1ade052c365401186e21604062801f0046193c2d9801108120ab2008c3710b02031400f80230032004403a83b7060611e40da81be80470bfc292867b0cf20dbc1c985f90bb235bc337401f85220314292837100460a2c008801f027209cc2fe862f026e12bc19f8279023109ce76785790c9d04e600f8e8d06e20f04011801905160edc008828f0522052c0da8279023206fc19f80ef1a02042a09bc4cb099a130434c401f851a03142928371078a0ebc1c48301061619d41b4811b003e3b1413b8b80803f0c0423c83af077a0194706863307820ebc00f83bd076e09dc0ae86090cc21afa062c3710c3e1b9433f80c5026e18e4384846302721a9c139854f0c6a133c20886f884e719fc0c586e5023a2c3209cc6e50b021c141c786370c3e09cc37984dd045a144c2d38a5a826f04dc0c585de826f0bfc381811d0b021c141c786370c3a167c6e181a71a421b3c0648539026e04e42f986a68c3b151c09481130bbf09e435340c58cfe1b9408e85810e0a196c0c880c50a8e18f437c40c58cb603141c786370a72177c09c85f384e61bca2efc6a70c6e196c09b80c50a7116061c28626894b09e41b8c3710e2e1874347438795b62bcc11e8af886e31294343867f0b663b6431a86010a3a18ec33383870cf60dc41c944a58b020f041d784bd0bbe1b642f9819304ea1474011828b00220a4408c8677067e3b641b684a48be7177c35382750b01177e1e083af097a00440118151023216041458291067e0db42e281130316177c12486e48bbf1ba46c4826d0de916ce26086728b030f041d783bd076e16042d985f30d2618ec2ef45b38b02007c1de814b03ae0ebc008845d017e18222c0c3af003e0ef40a581d7078212f41db826f0b021ed430485f30d6a0524358458185160a440b785b2870f0e1c2c0461f89821b92063c411196d031606380c50c3d1a6637384110db919de26086988cdf052c3374675851a0a3c180830b01a20bf231bc28102961b3a0edc1db03fd118e23184650c3f1c0c23c86ce8c2f05bc66345f7871e0c522a4ccf5034911ce1fa86168297187c2fb84730022008c08c83c10cee09b41d7828b052212f40a586a90e2e1bd4343818b0dd236a41b6833e829719dc13685490cce1a3c33a84db0966052c33f454987820ebc25e8011004604641458291067e0db433b826d0d3e3344032869b022618dc09781350a9213846c2469b8d361aac0a486988d3f0044011811905160a4419f836d0cee02540fb8d430a321a7c35581590d4d1a7e14682911a7a3aea33bcb810dda3344067801104f6329c12f83af07820a2c14681bd097a0b2c2f187790cee0ac434f467785160a3416585e30ef20ac436e86fd0e02092433b46ed9702033c10881b719a111ce2fb861f04e2007c13b80cf08e606dc5c08cd08bef187c1e083af003e0ef4145829104f21bb413a826f03b212f469f85f7067d1bb6067801f04ea374c0db816f19a102de05b86088db309d4354455f823a09fc2af8d848c7318e438685270e25))))) (q (q (q (ReplayFast.packedGroup 6 0x386a366c4d709f60aba363c0c703ba1b1c36446cb898a133a363c0c70d8e339c0ee8091037e06743dc8e1b0b1a1ada363c1dd018e1b1c364c07d09211b1e0ee865d012206fc361850101311b0e0df8e1b0369087e0a4821b84361d9410c88908437087c10d874e818f031c185425783be095a32fc74d0cbd1afe3c0821f04361d5a063c0c708d5198644c821f04361c72162c2c51132044c39c465f8eba086444442c5843e086c16243cb910a3afc44d40c7818e011404881dd1a763ba41d483b38f7206fa147c7f50fe61f3c0a487c282231eec3d687bd02921eba063c09103ba04440df8dfd0cbe12041d981b51a220a3c28084ff018d0a3e0888091037e37f432f81dd09020ecc0da86f107520ed425e80c7841a0f2c06381dd017a1f2c1378233051e0b2a1d9c0090906322a088c09103ba06fc6fe807d022209e432e81b5076634442718ce101d6357218dc31b0d79044604881bf1bfa031c0ee819d01d6116c088827b015a02c40b3862788be0622088c62703ba01f40488dfd01be09bc33086bf0b621acc1d483b502c2083431c84bd0056068408846bf81ce099435b46bd8d6a020c0a746bb83d62d0a265c5011dd21ada063c091044e132c0ef84b7018d1ade68887b88a630b3408542379c1e08da0b0c16103da14c235ac0eb03111ab62ab83b30f71177625983f684b71ab42ee82b704b51ace2d88d048d5b2acc55c82b513b119e65d28b4a8cdb2a1c0f08b4c8123024433c866c851f0a3c0ef823b04822f22147c6ad047e283c5cc828f17091ab64ff8b67051e2daa336cd3f02660c0a0f1c1ed03c619b2274c4e9078d1a6e47d86ad120119e6048869b0cf11ac66b884c5078d1a6e0db869a8d5b1fe43ed46ab984608ec58f4195832a04fa34fc343067d1a6e0ee809108de124434681bf0416062434d826f1a160d5c668869f06051aa60a488f88d370774048846f09221a340df820b03121a6c353c34b0a351a9639a87710c761dba33dc7230cf6064c3b5469f86922f3234ec3e71c9d1a6e280869984ce09ea34ac4a3067d1a1e5628abd0566278a339c4e70f4518a63148b2c8be729bc53c82d514e5135e1fe82ae886f1354181409181220c2a1ffc34306960624132827b029e342c1c28362851f012c307853d0b72087c2f9420d95ee1b5a0f7c4370a35054e0d0824103de118a048c687012102961ff8ede812302440ee81bf036202940a9820d19a202141478edb01ce146c1a384ca82a704cc3d981528997089c0f6867287d735c468940a5837e06c40ee8cd100fa3a641478edb01490a3e0678201051e15e2052c1bf19a2033c0ee807d1a863a640af80950366069c04883eb095e12fc1a581890262099426580a5104e287445f44cb8d2a132c31584d70b3e1efc6f087c88d2b148c29288f689af18d431586010b3e3b3c6e188ba87d7077403e8e9909ae0fac1a38d711a262f34180453b99b2299c0f78ae88223321c532853b18d10246048869503ba04447518d728d2b0244343c1dd00fa06dc1bf4479807a1062182c431078d08565a781e1151907460ef81eb08f102460ee868700fa024406d830481230854346818919860d2c1a2815f0a36074404885010d4a0d9467d4693820e0cfa348c7830ef6171439d468f84020a3c0ec845f19791a36132808d1cc51a1e66881dd00fa1a1c08881dd1b6d1a1e6db8d428cff140428d467b8ee21dac6da87688cf3135469083028cef060c0a280888ceb16fc1a48ccd031119ce7498ec314860ac45244671805e0f3c2a040c78f2219c40638a1a8ce30ac41598a1e89bf117426f83c6815302a40518734857f0df415f466f8716139c5ce416982d20622336cadb16a608fc5a44669820218e2333c27106ad198e24e83c68cc306d43dc81410cb9197e0ee8e6b076602140e981bf036a002465440e19d46038232dc853083d0f160ee845a85d30ba41e246598182141a32bcb631922305a32aca8b1b462d72329c14706cd194627383628c9f053c0c442e984820ba2160c2c11805079e5ae8bb903ce303a326cddd1c1518e66b58236821b097c08642f78a3616cc17b463787b234ba319c03f194d18c63138eef10cd189e22288fe859b0b3c166843706cd187e0c48545194d18762d982ae8c2f128472145ff8ad217ce2978e1e8bb72e9c3d34477856e11dc30745af801233c2288c03f02310f061dd83ad08b10e1e0048e2886bf0d6c1af41a18b5e0904722415787c239ca00ec2e517f5005e30e8017033a003c03a81bf0812176c26085ff003a1934156867c803b0074010800f02ae01a41c3811903421a721c3c26f04f21bbc0a486fe83430a3c2f9851104321bbc13686b682af007414781a10042067c00781570c2e04643288113070e080c1e0461784de09e430b45ff803a0a3c0d08021033e003c08a85ff023209e41aa816d04321f5c25986628bb7003c00b8075003a0a3c0d080210d0a197c2ed86fa8c3b007414781a10042005c00786550ce201d436d85db80d204542ff811904320d520abc6550c9a176c331827704e209e4329865902ae19422edc01d034200840078149096619645b1826f0bb5185e33181490cb10d5613c827504de0d52302ca81154608f455745ff834217fa05bc6690d863afc357401d87860ec468084bd003a09dc13c80b70d7900761e18d01076212f400e827704f2) (q (ReplayFast.packedGroup 6 0x78c10682c504f209bc10f86be83c70774064848106a239ac6f683ab077609bc13884bd058a1afc2598c36814b029400080c9037210da092c49d0d29029600081bd03c602940ee813b04ce01f4137851b06960222052c1dd03c604ec2c88267000201f420e841b0192005c10c81250a360d2c1a38343014a0cb419a83330ca2345429d83f701120e9412f8655047e07b4617421983ba078c09d859104ce32ac03e80c9057e146c1a58343011209c4454869b0d4a148410c80e5112a371440241258002078c0ee813b04ce32ac03e80c9081201a428d84bf06960d1c04480a504e20cd4199853b07ee04943488ed709661df215fc0c90639078e0f181dd0192029a0f1c00103ba01f469c80c9057e05bc0b6827904de05846f68761067e0d0418b83c506fe078c33d82190796225a1bfc0c90e4608643d8431d8ed6086444b42bf83ba032405e42a7863a0e2a0ebc08517ae057a0a9c16d0d65032600081dd00fa0afc0a981bd1d8a0a9c064827904de116c044860881930a9c15f80010192077403e815303ad0a9e15f8001037a03c40658ce70192077403e8153083a123c14c82a70c1210ec13381d304e209bc6a5838b0215075e00081dd11860e6409d81d70aae002c65342bf819205b40ee86b28247149428e89168193048c00080c9037a11aa153c00103ba01f40a981bd1a6a18220a9ccd103760dfa091c0c903ba000420e81bd19a23b14078848f019604ec29d81d70112097c1dd8271097a054c1fb40c98246077400080c90731048e06481dd00fa0004091827902de09bc0b08d3911861a7c19f851b062e128c278424587b20f7425a8b9a82470774091827b000201f406488c301d605cc09585b10602338435e81d186920bf20b9c3e109fe1c9a091c00103ba01f4138812302c30f8424e84bc824703ac0008d3903ba01f40dc837f0192048c46182710b620c0431c812719c20e2c28482fc82470774134800081930004064816f1a7202c40b380ad04f21ad422f83891aed03260ee807d03a209ec0648e5d0a0614142808172819300040ee807d03a21d8413d81b906fe37b40de82ff083a02540b0820d0b620aec29c851b06960fe435a86bd087a04c409582bd095e032409187950fa20afc3f741238002102426686350c02173409182a70f6e35b43ee4123800210243c58787048a1e22064c0010812049409185c707fe202c416828108ce03242aa43ff899a18d43008ecf100e38044154245838609120e8c00105fe077403e848f01c3107420d80eb0b620aec31c81d1042a049c28a80e0814b029465543df8bc60b2c08a8ee3078b178c16582b302290e661ef865a84d3230c7354243964a0acc4fa42158a36335c27441d181ce02141ff851a81c333b406ec43d07f1029605282b30d76029415984d903da2b0a063ccbd0111024612e868d1a39000606381dd00020244053c03d078902460708001018e02440ee80a7092203741cc40a7814e0004063809103ba140c2ba807d04f209c43b081d103bf16bc70a40a780020384063809103ba029c09d849101bb3a8c0ae40a78486077404880c7000215d405380dd03bd029e0ee8091018e00042ba80e1042a183433c83cf08fa387c30886150ae616f40db82950076029c53f856114f9090e00080c7012207742ba824301bb031c07080010c1a024402b807501ba38540ee848b06920d041a3842b0a3611741f2833f031209a41ae85428aeb3a8c12e4001818e03bc0004511892201cc24f80ed0a36120c34f80ff0a2100060ee80010d920382000c1dd00fa0244000826704ba1a3406584838d4e06220f0c07301da0bfc1df81e1028a024c0c489eb06963352000c21503ba031c039807101c211f417f849f0cf21b341e781df04860fbc70f86110c2a14ac2de8000848704ec063860d0485086e056857881c307740488483018e3a8c1a8821b01c201f409d826703ae074c6b883ab04e212f42ee86be8907038406381dd0436024409d8267033e01f433b851b0696111e076818882f722ac40588b302f6224a133c43904cd086e10d80c7007a07741e2c4830c7e0e5a12bc1050c7107860a28626824f13bc77040e183c2038413c8271024d038604881e1018e3a8c223809103c21afc07081dd06a201f427d857481c307740f080c7078a09e40704243842a19e415881de83d710ac27841e184360f1428181dd012209c46b0807d0ec209e406380ed0c6607463eb81d108c6078439541df8cda077c0f58a9a843703bc06341738d3e146a093c0c700ca02443308351058a197c08e821b045a296c2d285a10a9e166c2d58127048605cc12b445787ca121422b44fb893a1892063c0c709f61aa2365c347085513ee0ee84fb0d9e031c280801700fa146c36581dd00fa35c2368cd111ae2133a367c1dd018e122c04886c70a361b3c27d830308ba10bc1a382fd01b21b0a367c1dd09f6031c24580910d8e0eac0df86c31bfa1adc00980591dee0b4417e830284fb344435b84cf036a128c00980151c9209f2363ce1b085a11740df87b904d23bdc67d46798cf2077c0f58a9884cf099c0ea4215842a077c0f58a9c89f713ec06386a983ba1b22324c8db0d5222ea0d5c1ab0f921efc0a487d8835706ac0c9864911b913ee04886c719ce3b1461981dd037e06d427d86b68d8f1b1c0b380b1012207740df87b90996) (ReplayFast.packedGroup 6 0x11f406f816104ea09b410c866f0c3a1d8428d8d4b097e20d408584a7066a08a464485950a7e178c08a804b00d6064c730839502f617ec27081cd04c236120e6c821105a2334419408d811a073466882570921073604682ff1d8a024c083c48b037e06743d98451089a1d4405b85130a2a0d3418b826d19f9023604981b700e201cc690826505ce0bfc3508d9903fe03b46528675020e006c0468189068a07341b5827509220e2c41a8233194e019c1b9410780e611ec22f8107069909960db807300e20194049844d08a2183413a826d01da122c65380f704b2098c639811d1a1e1c52131c6eb0b8a1a5a12cc6850cca18ec34540f7816e03dc1c5812509e103de28a814709ce03dc203425799ce0e4c0df417d86f605f211fc81b10520524406421d9202209c65d88dc8433024c0ff80f1019612520d1cb9d071505fe24a81fe82fb148432384c882ef09d404940a58a72146a04fc44f099e03046b84093812606e40db82ff033a024420a809f0b1a09c40528d3f19a20d5c69440a584e209e43d9819d014a122c282827c813f024404981b9036e105417f87b3013e34fc23780cf03623344694869d09ba032427d80e8813f024404981b9036e105417f87b3014a386c36387b9013e339a05bc6b10a3502966cc849105da1544301854c8127348404981bd014a0bfc13c84090122123405b80c302ee05f40bf80f1012a0aec29c851b097e068c3d285c70ffd068e76b81a30b8e200205bc271043a086425f851b016e163210ec7a5109221543ff885f10da0a0408e818b022604d41c8833a84330e340d181931dae2164400886306fa04d42af41a38f52068c3c240a5812610246908091091a058405287a510aa21f443d81490492217c13787fe814b029410e88830b8a20041378761043108760c98ecf1dae17f4260862f081e216a10cc8591096220c431811d06f6132411684db0c0e17e46148145821e0ba2052c7ab0f52096431d826f0f09024e0df80651a42024407780ed01260874245814504f209c40ac8219047e2154052885e847f08fc42c87fb022633ca11fcc73014a218a10cc79b0f3a029611680a482b3190c119414580e601c40328091047e09ec0ac814504c621ec42a87ff049221f20a2c11b023a0624357814482b31eac3d287a90432056211fc26f06aa09642a281890236098c27c40938126124411f85050a061404288423f84f2024e24880ed05fe0194048860d077e386c73685bf0c4a024c319827b028a062408d825701d208fa049ce6d0c4a0efc306843f01da03bc039807100ca024413785451ac2062408d8483012610b4278835f021e0964097826310f61db443e42639ab6343c44142598f361eac3d481490f3908fe3cf88691ab62192118c2630469087e28d81eb84c63a1a0a0c1430a3605040f540dd8a2a037210ccd8d0f4908360a38364841300e453341f3898608520f6c4c5080d07865578b6303ca2efa0e9c001154a2d5c0f28bb483870f44016854081c7000407141ab887207520aec3e91935038e0e18bfa81c300042c140b193fa2d641598b56815b243448288e9119a22aa04fc09916821ada048c0e301c206fc04f80911a7e0774056848b0222386c0ae865d0d8502b607180e1037e027c0488d3f03ba02b432e8239092102b60ce80ad02ce02c422f86b481c3106c20e80e3013e02440ee848f05fe123469c81d302c203840b7816d03550386070827a83a7025400081dd04f2197415d82af018235c41e3843d010e33b418b8385059a079c09881d303c21f5445d8a1d104907861be880d104e3afc3c641d3800212c416f81c380020bba0d5c167067e0d1435a415d82ce1ee2071c0ef013f027c071848f0916339c0488d3f03ba06fc0888e1b0f7104460ce85010da1038e0de809f03ba122c08883c3077e3404282850101c50446048809f05fe122c30680ed03ba01c436681bd00ca10fc69f815d03c213ec13d813d0126120c0c482bd13d6134c08d835f06b6043c0e18111025e356c2a385d90eda241c6b688ac822304440e981ab0f9a075e0a487c0835700041bd86830355074e00087e304121f4a0e1c1d3025e151c2d485d903ae343c47488ab11a208b40e1825883af24246b688b283a7000408887d104121f820aec58d0a061414071c2790a21027e0488608812701cc038813d01261262048c00103ba070404f843f0d1a024404a84b701ce07cc69085870b12168c30080e303723974000846f019e1ad43ef851b023615343f687bf11763b3c45f40e3896e033c042843103ba01cc3474091813e07740718cd11d8a0242071c09f036e3484071413b80722b72071c43103ba155c133868d0916120a04fc09f1a4211bc0dc8490813f077404f81d71bda09941a586b4813f07742c882670002038c248843502ba23f409d85570462002c1378271194e352c1c589e7014a0ccc04f865681c707742c88267000206f47628ce701e202242ab825f04de09c46a584850716195c4f380a5066a027e11e809e814b2a8c0718bec8003077400081d3073202920f1c2711ac1074e000848f014904ee0468edc8193097c11a83bb1d010296064813b000206e426a80a5061104ee0ee80c9014a078c09d81ed04f209c404481d3030e002c65382c50a7507b6064835103ba01f400086bf02c217720f1c0c9014a0d440ee84810cbe))) (q (ReplayFast.packedGroup 6 0x31021b1c07303fd05360a6860e83b3377468581d909d60d8a256c02108d50dde1bb890a894b2e54599823b185d06360c5818c82b708540ad449582da11c2243c73f0e92130438d87451cc21d221b4ca4306d228ea23dc2df05aa2ca2139c27316ae0f445fc44778d022d7a23ac4ed10f511ce39f87490e3629343a243fd88560ff2223c3e51cda12f206cc0d905f910f639b837b0e790dd62b885b485f70f3c17d41c9839220d441d8375105d0dbe1b7877506ea1df2153c3ed082507361c582a703990dbe1bd836f0eed109e291851f10810ebe27e8836823f000408f42fb805e0bea182c29f092907261be81c883db11d40f6420b830a082a0cfc19f06090d7e00b80210d810c1e0fe84ca81bb146406e42fb87e211da0f5c51703d508c611887aa8243048455b42319106216c75f887c8117109c04588ce829b05342db41c9870211ca0a3c9d713aa09044f141398462042435b40d183620722039c139037a09dc1af82750272051c18580ed04da11ec03980d1194e0bec074421382ca18fa0a3c139036e07e40a38212853b003414e41f5887a0ebc5bd83cd16ed051e754830681a309dc1af827706160d241a0813900ae121c46282af01a201cc223861f027a051c0fa44998982047465a4495802e389c2c04483980a1c9451841398272120c18540d79bfa04cc06b42118d72303206bc2110f660ea406b413984ee230c09c447386ee243a115c22b08e61dea230c4611c15121652280e51579120e0fe8ce719a209dc24383b288f709d41368277043b1a6c03882570c760872239c73b0f0632ec3b3446790ee1e5a115c467045611ca232c465160511ce3be875b02921d8a233c71f0e5a1c840a4872e88cb27c40728a7482f704cc3f3857c81b303640da40ff82f61ad207ecd0508e203f407f86b482ef04cc0bb423f81ca2a42108c1330f6608fc38c82108247048c2908527123507b615581ec887b0ebc1ed83d118a50bee1198761046a190c17d87a0887308d43d08760886f2d141528b84886b173c23944338a2a146405b4427885e229a1fec3fd078d103e16b82e318ed101e67f8a4305ca27621b5c4e706d50ffe3a280a10ffd0fe62928ead0a4a131a1fbc2f90c3903561598a70804b16cc0c4861d01aa00920adc1011d0d02a6054815a87d314e4283412181ca28fa031c12101b2018a045c08b031107ce01080171c1607cc689418d831a1ca20bec4db02f902e625c84bb078d020e04180b8839f02e404381cf08790f2e64c81a4877f0084181416b82d606221ddc16703110e961d48d2c817702e413a80ba8443164c110437984ea0de21c9c5f30c520b741718b1887130004234435d95fe0d7460243858c8616121bfc1ef05a10de6136864e803b0de4552801d17ed0de61bc82df05c22ab21bccc0f05c62aa21b9c25f0c110dc613b807d0cfd07be21981ee85df0a9459e42cd83ba0b32107c20f05dd0d9e19682d1064a0d9a097c113025d0d9633f848686bf1214369435d84822d621a9c5030da50d465af8b05048230520a2c1450bbd0c7617282d9154d0ba601d82e886370df4414430988ca188217fc2f11c1216fa177c5e10a350bb60998d0b0af90b1601d82c4841300d410442e9806600dc53742e78982047433542cd8b221822162c03515010b065ab82bf84822ff215ec3a910a50aee5828b5f04762faa148c3d103450a06140829116ea0b6c542429185a60b5c545428195122dc41708b8884fb0ac4338426587ee195a0f3c00103cd098e00082c084c300042134259800238920e1c2b5038503260fb80c88417082c35640119bc600420e5c291039508fe14884a4844300041104229800208a2118c4a90461048e2918122844700ec6e5421980020eda0ebc1f90d19068e000822282ef0084180411f96ae2fec0f88aa481ef000456e8b0703e229aa056cafd16ae08ec5f3409397fa2d5c1208afc812314a42db8294811b158c03840678fde1f340eb87f08043024c13b809300ce02cc05780b50042023469c81bd04da0bfc20d825701d6123408f8ca702c202441e2408d80ce02b4077809304da0232056c09303fa019a038c23f104d019e010809300ce339c17f807104ea09b4668825903fe08646528d4b015a03dc0bb81a3120e23ac1b8890e8347044c0c5824906f223220bbc83b020f204c0a4881c80e3019c17f8ec50126123c0834067812606f40db8d2100e20bfc35081ff01da329413a826d092218cc0ac86c500ce068c4f3833305d22c1c58082dd14d503de3ee87b70f9a1f941d288cc80e306dc0398071037a0084049844d08a218340bb826d01da122c65380f70cfa1b8c38782610e15047e119811f0469053e337814f0a35098612486a2815b0d4c0564259915a221c4558149111d095e32488fa839b139c2564021812609dc010414f86ba0e2a035cdfd037d0086049806b016a02bc05981fd01de09b417f808d0812106c0dc8d3901d6123465381610ec202440e686b50aca05ec0108259029e0c5c1a6833f097e0db473083c5043907361a2845f067e09641b6819304c60e542fe862f051a0f1437d417b828e00941c58692812334341a0861d068e005419f85370a35023604980b3015e02d417f8d99037e06743d9845f069a0c5c18d406b811a06f417f8093091e07fc65281c105ce123467381b91a42107420d84090122) (q (ReplayFast.packedGroup 6 0x90456a40bf88060f0c16a8419017e00340218b1d048208ec6298585184102fe1e182d50832103c20183d7086a314c225833d163a00dc11d8c21017e12845e8845101d63b52228c16f1c4e396c12a8548889700045fc443587860b5420c8403086a090458e44358662103a05fc08502de07dc05f4419865a103e20183c305aa0b64625833506662cc41208c8288070f0c16c8b9307860b541968b7687870f0c56482e518e210fc196840e8787100c62082df18e20cc45958b8b065e0f0a201c403066a2caa201cb8b1bbe0f0e1208c78830706140c1412d879e04b21b3c3c306cd0fc628c863887ab01046b343bb81de11e20c3c519030d08261498208831b063c0c643b9835e1062073c45101cd06be01081ae839f073c05e4367876a100a18dc43505490af66a0806283c7213c52d41af857a06dc0f181ae857b06bc66882518cce162a0f1c4d5033906be2c5827703c5016e0378b21035e2cec1ea805b05c60b5453d8b2f1c1a27dc0368b2700960acc18580df0a7906be02d806f00e62c240378b2115d60f7401d800100b606942b3852b0ae6094403181bd036e2ce457880ef14f60b5c15e8b2f05222c9c158804f035d0a4617885be84a3016c185406f80de06f469c805b095a0c2a037c05b04a227dc037825113ee18341f88b3a84a32c241288a7b1672397459d847f00020194575802d06ee0a44593425184a2112c5974251967203940008207164e332c575405b84a227dc584805b14f6039418d8b3b08fa0ee4575405b80b62baa036c2f10339016e02d8b2100da2cbc69c8b09000209444fb847d06cd01b602d8b21063601b21b3cb3906ee081c593405b84a227dc18d8b3b00420b545978367056e0acc59c8b2703520d2402d83bb053d06be1fa82a51aca06ba1b3c38916110c6e2478aeb04a20c6c4fb425186ce094459043678c1a2cec1b38a7b07e30b941f843679bce0eac3068b3b037a0084458801300a2014c14f8169166a0b645978c8f0d420d9a128c0210526117c5938057091209441cb8a7a84a3008400b82e304a22cea22fcaeb164206f459c847d16120f4601d83d10002392c6b4812c88af0f3c72086130259094617082d7166a2cbc71d842f05e2094405b431b96122ce4000847d06ee3a84593856f0b7a0c6c1038e5d165e29ec225c2db07e30cb459a431b9672183c59041af85d6329457c406f9c1a29ea036cb3b065a0b6459a402387e201240168e4b0ace15cc0d785690a5e15bc29f83d1056e38c403688b500de148c011430385e238420cfc19f07020dec412419f863623ea06cce1b1cda11740cf842f01ae04cc06c4139827202da088c3971bf601440298168813f123c088848b00420c0c0108017013d04462458110885b09e40544403898619ca200cd6b05950fde22f834c87bf313452e82b318c905fe0bf88688797000432a8aa903e2303a0c1c183018d02ae45780aa8183112c2278021002e122c21980c0877f10b426f429180d6080414843b9875a19021d9cae701790eb62b5859304510dde1e88ea1056a17fa1b2c3f7077505366068a2b029a2ffa183cbc31d9d0c06154804b009e2842037c04900dd0ba61eb83ca83a31d7c23d8b1b05b22c620c3c18703a109a61108ca684730e041be887c81a7123c31140c18a36139406081b301a508de40087ff10e21e1211ac5250a42220a110c221007e010c6738ec51d0a0cc4023804300160ca42984221807e011c010807300c6086e281845684130ba410441a987f606a20f6c3a50e6106c601981a480df00b4037419d877e0c020bdc45300e505de31e8dad14b5054e2be82fd030a061c46586b6813f07b404f413983da139a098ca53052e2772095c1fd02a502ce29280b281ff04740c58523166d018e010846b00c603f60b680fc8167149c43f40af8ffe1e9443d824910a902366b28203044215da031c4ad015e02340dc806304f209c40108253046a16c469c8399048a037c09586bd06920f7a031c0210732094c1dc8d39004203ac1808ed504d2091406f8063043609ec093838b067e0d041ef40af826202d405780b3011a06e401083b904ee008407f8300826334e404640ff81d603fa08ac3a9075a08da073c3e700e5032600083ae811b023401080e7057a032467381bf022a1ee2064c115011a0084073845b037e03240048306822b3344046802101ce0c04010845b0cce04ca073c08d03f206fc0bb802100e60324065c009093d032611c81b508060d92046c08d037e01ac66880e710de1002046c1bf01be02340648c8919a203c4105860902720ddc0a240c9811a06fc06f80c9096e04e408a40c9819604c406481768263037c08ac14500020452065c0e7037e06c40ce8021008a0c94196865302f60c02046c1bf011a339c66880f11916032c04c408d81d6077406f826d02b2023408ac115028a0b2c0178376811b09b40fb80b3016a09dc0758159012a008464d8301075204cc1d9813117a6023225bcd3b008a0ea477487b881cf145c0738d42875f21444348865149a1e7a1bbc1150ef2178c66586890be10d861d784fd06ed03fe22f806301fd05fe435885102922172065c0cb02fd023e17e808f06c2146a25acc5514ca0acc63443d388221332122c24507a50d861b082d0896321e4208887a869b10cc1a6408d811a095a134c1bf09aa09a2207c40f05ba) (ReplayFast.packedGroup 6 0xb8419889b880630274048809b0092001405b889f0062034c4cf8143135604dc0fcc2e1137104de0ce82f9071a330c0108991069200040b583fe81a70014024809b0122027405b889f05ae034c086c56d1089034e44f80b705ae043c1c785350b32268406985d500fe260c086877e81a715c416b8844816f034c05b894881a7034c05b89ba81a70b5c4d280b7891e0e6204ec09100920cd404e895b126e0b6c196895e813b00140248091065a227c120896d05b625c2048c42f0136012400280d3013a02441f38e3b127a265c4b3898d131e00cc0a14091885e116422e893d016e249409b898d066a024209bc021085e034c4cb82b7085902de0108017091610bc75180b7119d027604d813708b610bc04e8e3b07ce01f400080d307220e34436830b10ca0bd413c82710ec2018c31980e8826f026c217809d000200141c6844f10fa12cc43d409d80fa000422c845d08fa0d7c04e80b789c602da04ec38f071a21ca04dc049013a0f9c6f38137093e002c467832d064a026c0108ce7195a37d204dc0050092026c04e813703f20f9c6f3842f040e127c19281fb01ca002c467832d1bba003c19a830b08a60d34190822a83f70a5c49641f9866a228209bc09d000a012419a88a1013a001419a81370363256c120896c826f027400282db066a04dc192832d138104de03d81dd07220e3c41885ef0bd215c42e9807f058e0e7c09b81b1129d04de12081f912c9027604d81dd00920014073807308fa008422681fb0916123c04e893f128e25241698943026e247449c83d105fe250209bc39108ae0bec4a0817912750276010847d07220e3409b89a513460f3416d899f013a088c49380e5056a2674178877284470f344b480331c96159c2f28831134206dc1a08979060a267204ec9a508fa088c072809d124e25a472585670ad214ac29782a1082626741f68290844700841c6876a826f005c1ec82e105ae00d44e489b903fa192c09b89c10b72128c29782a7078d07f615882b7135e0bfc49741fb80e611340bd80e71c9a123c2458021002e067409cc0b702720d6c2738359080a054a0f2c3db0361050e158813702573314150409b8092001449e896702562654170809a82570cb41208953047a262c0398101091618e204dc98d07ce0a64421404983fa0124077806280930ecc0fe8048812f0ac415040498092001401080bd02da02464a9824112cd0126247802100920e3c1c680011cba067409981fd10e602f41c387cb10ca050c13783970e6604ac255806b0789012600280230772259c021884280470d5c0fd81af017a00041c7838d10e613bc74a4005871a00144e98223126a008c4a68e5d1352266c0008091091e274415b804903f62192048c00513a6008c4a68251009326244bb800513a6008c4a6899b000239744d48223126a0f741bb83b7136a159c18185c100fe26fa011c977000a274c15489bf044624d40cb8023131237dc4da804913520a1404b809b1996274424781f919b5012615489bf004626246fb89b5044624d41ee8488804701e40f28197055226fc1118935050a26a417083dd139a0c8c4e380490942088c49a800513a605e428582f11302004c686802313a1012614182a9137e088c49a802901f20cac0488049077a26d2142c2a9137e088c49a8029066a081c02d89b5050a012c19c832b900603e429942a9800a274c16b89a9066a0f9c02d82db139a0cac4e388030bd2174c72983ee84470aa400289d3037a274411189bf0c1a26a44bb803b0776262403f899b06ea1752154c94d000a274c11189bf0c1a0b5c4d4422380da25dc4da800513a618344d48391044627440dd8981009e0fd415485c90ae208644cd4223936a00144e9860d13520ac4150852b0b6e088a250c9b509130ddc4cd43ef80fe26221dec179130100164bb8005133500f61c8804b05660a8a002c00513520b544df803d07ae0ddc03689b4800b00f401683d7077a2534002856709120692002cd3913a20e441c7852b0b82179472089b5040e26fc21182c705b200144e683110656271a1dec33500b619042b385e510060ce619289c6807b24d401e894d06720b8c4d442ff9d460bfa19cc03d129a0b9419689cc860b0fbc1c8804f034a340c154403d877a26a401e89bf060a0b644e64305877a0cb44d4403d81de00f477f833906090ef616a89bf010e0b7c1de89cc891300044cd4377800200ec1c8804b0566069468182a2867334e44e88207136a077421f816f12ee266c23f8377126a34ec1d5833888f73b945bd4479837a018a207c40f18c9100e4fa840313c105f6220817c88d71ea420887a681a3062c45e401b84de08da008c00b00360344008445f887e39620f1c22d03c5114620883068897114c6cc80a588a6029424842178c8a13da0c0c2770179031e0c08217018d10e640a814910790dae0c282f506d510d62cb82288107011404144198bae0b641728acc881f2c940aa8ac2880f110c248440382aa29721e1c48d02c10246141804b0566024219ec04b07ea35920d5c031005600e44ec4109880e0f7c51f82e313b902262c88089035623f40c3851a820b0084119810908720414742433999c20c9407788a31d221a8418540bf86720b9405f8207108d0ce6546841906660cf205fc3c305aa0b7405f8ab9081e100c19c8419866a29da19cc339067b)))) (q (q (ReplayFast.packedGroup 6 0xccc6f3832519120154000807f17120b94544407f8042005c328843f0cb20f5c0d285670bca01fc04b836f09ea106204bcc7518d6381c594407f8042005c328843f0cb211f41748421078e35ac03f8c75047a30aa03fc36f05ca10641208a7280ab2c04605824116b500c60028d3916e200c421f80051a722fcc00083fb0692008423e803d05d201542f5405f87c2198a02ac7550093059c1b2403d805a00dc1b48e1703a100c60028d39187e13cc27a83c31889008e42d886b10fa1d2c44187ab046a32da002c1a905e2004c1a3812a8007001401183e100060fec01e8333083e38740188021091a269c4d18017093a0f1c16c899f068e07ba01ec0310046000c00283e107f6107c0108017091e012401e848d093a0f1c02a865109ce06a47488009039d01560118003000a0f841fd841f091e0084024838f071a017c47a87e50eea01a411140038006001402a832f135d0156001802301a626cc0248d3905be2672011c0030092001402a80231bbe2672011c00300aa25ac4d8809d056e01fc4ac8329004501fe00180551362027400280970219015604e800500aa026c4d28969066e255c01e89a1100617bc2b8807e80ab00c402a89c900920b7c16989cf060626ea02ac005066e027401e80b7012e015205bc09d056e25bc1c48992813b027405b80f301f6000c002810d864e26b207dc003000a03cc4b5833712b2263c4018dff043103ce0488048816f000c4948031125e012411182d3060624aa04ec0030092001404e83330122267204ec049000a377c49340979012183a048c0ef00bd01fe05b8ea080bf015c1cb4055800a0e3c30785b70bca0c4407d80f30b0a2552012c013002e352402f80150086058c0124023879e00bc14a85b70bca01241c7838913260c440798e6e8007026c0018049007a26844c98055136e0b544e2802301a626144e1807f0ba2025a02ac049007a000c4b7809b1342264c1ee8377125a001408889c105be38bc4e2403d864e0012001c049000601140ae80048007000c002803d066e255a01ec0031006179c2e1809d12f206e404e89790722269472081b7124d000e00185b70a561794401803c800700141c7805510060c44187800307420a5415882b301220cdc48f4091809204344b080d302220a4202ac5e70b86024401ec097013a001401e805503760cdc4a84055809225844be80ef00a900f601e891f021b0cdc00240918bce170c04e803d0122043449881b91245043604885e70b86027408681b712f9043604e80490376034c4bf82df02220432069c0d30009043601e809d125e06ec4bd40d3891e140c0f64049871e0e3402488f5021a034c1708137071e0e341c8804912060bc40868005065e26bc15882b3139206f44974137806204da024c03102860434069838d02a200840f281b1009220920f2c0d3004204341c6876b00930b8409b804903fa123c4e441b18142034a0a8c19d000a04dc02482c906a5050e0188049006200141f2850304ea11742178137821a034c16b81f8825707bc1674049821a034c1718048821b00141998005021a26941f080311346034c09b82e5134e123c095413781a600c409b89a2821b034c0868535000a0cdc19389571006268209bc2db133d04ae2818df481f7126c07d85f681a700140698337126d034e00280d30a6a200c193894481a715b449c893d013624fc1ee80011b15026e199800481230ac40958e7880630cbc002c091000a04dc0694005813634e4002832d064a054401888a5000a050c4458005092e026c1c7824105b225cc4b681e9040e25aa018c15101360c9419681371a7200c4002838f12c625844ae895f092e0b640f4895b040e25620a8c09b064a0cb409b8031000a0e3c1c681b1123e258c4ae895f01de20c427a82d90bd205444ad41b183ca03bc0d8809b064a0cb40188005071e0e344b7897512e220c427a82d90bd225b40a8c5f5114605441c141e583f6001209bc3350137079404d8031026e094414282a105be0a2c15442a1813604dc12881e5050a00c415089ca850b026c09b8285054d0aa616989bc850b026c09b8005048200c41428970854f00c4148c29112bd04de01889a70136268c16c899f012224fc0f2828b026d0a8616a89b9051705b4145429185be258a142c2df12e907960f2806500c5079604d803103ca0944077822284a30244018894b05be251a111c92f05be24ca0f2c091127e03bc49341b18482001204dc09b066204de4ab88110009026e1988137013604440d8806d03ca247c159895883cb00140f282b303f7090449041e580da0014120896a836300140f282d5036107960188963028700c421480048137044401880050286192c0fd81e500da026c1a082d5138907ee00281430c9607ec191895c83f718dc2db83230a5600f449641e5864626b20a1c02f0072247a088c0ef022104de048833101a724dc048889f0009024604882e301a6024400282e5065a0cd444640d3800a25a404882e5134609041988956816f00044c6409d87220e9a048c0310122269c00283351101024600280310122271441885ef0ae2266400081e512e9024601882e10646272a024c2e1139500c604e80b70122012449f803112ae0cc416d89a2816f024416b80910062012449b82d30662251a04dc64b109902460488049128602744cf803112b6) (q (ReplayFast.packedGroup 6 0x7cc0d281ff0ace008c2958c3906020fd45d48bab09ea2eb2015c06f037a123c010847d06620cbc122802b0072012c57e89ed028e00b40d2856b0b2600f453780e5045100f6025806f066200e4015832f091e06f44f6802d048a00840a381a50ace15cc57e819d083600f475c81f702de2c5c57a8133053e0cf40da8aee8097123c03780390042012c0ee8eb9023d012e015803708fa123c0378323065e00e40ce848d083a106c0108017014a315402580c5188a00f421182fd05d20dac279816f0715012e01c806f06460cbc0528c4901f20a242478c55005611f40de8331006e09140d282bf0ace1794098856b0b2606740cb848d083a106c010801700da0bd461e804b0a5201dc0cc851b016203741a782c902760c52058c47d090a08a201cc02b0042123c1988039028e11a40de80b100da090c0a182e301aa27520a1c48f037a0cc401c802b0042051c23480b100da090c0ce82f50076123420e801708fa021c0cc851b02860372058c02b0042123c03783310072051c0de80b1007a0e4a0a3c1dd1d7203da058c46901620b5412140b193de0acc591403980560cbc03781bd091e008401c800108d2029405880c5007a12d416a8c5d05662942058c48f037a0c8c197802b007600840378039000211a40ce83b7014a02c42b385e5091a107420d801708fa01b417a84b505c61a1c04381990a3603741a782c9082e04ee24983c681bb021c168842105d213cc1c5834b02d102c652c8c8105660b5463082f118dd0296120802a807b067417c841b0692123420e8021002e05a401e80bc807300ec12280390ade16f414a819d014a0bc41208482814b090460b82d5181500e61db824103ba3ae4132402b891e01bc1978245066206f4015809b16ae2d8401c82d516b500e65ab806d033a02c45ac82eb052a16dc29581b905dd00ae246848f00de0cbc1228331037a107420d802b00da067417580a500722b844f2804b005e051a01cc41b091e10740de806f091a00ac052819d05d601b41978245064600e409d80dd16fe281c025814785660a542db852b0545037600080dd1c0d04ee01c847b052a16dc29581b9086d037601c819d00da0914010801708fa17a429a85ed0c3616ec14a847b0276125c17180dd150e3ae40fb816f010e2d340cc84250a361124279838b02870b2421940dd8506008415989d7010e3ae40fb816f033227ec099829f033610942ae83f5013227e2052c32f06460cc40108a0115be2dcc5bd80f9014a2a140728e050bde11f421a40a580da067417a80870332146c5b782eb07d60d2c5a5813302d20e8c14f8099167d00ae000848d091e01bc197824506460cc420e841b0042005c23e855300562b7c5b98b7b16f22dc424b80f908460c4c2f4861b089213cc75c81f702de03740a7402b891e01bc2a9848d065e09141918331037a107420d814305aa28145c38b8f15c600ac0ce8021002e381c29a85bb052a0acc5be8eb905f200f61a3851b014a00f20a1c19d091e01bc2a9848d065e091419881bd00422e6c5748039028614d42dd829502760d2417c81691c4e0d1c10f81a08287123c1988ae906462e441978e07173504c64f68241148903ce5478a7904822b5a037c335037a1074247841b0042005c64f8d39064a0cb41998c8907d204c40a38167028601e40b180f3004201e40b1806f05b60b94055cb8d04822cb203cc1ff0c121d2c1bd874480df0a24037826501f2055417282db18f6081c634804b02c62f9403c80aa82c7008400b87e709ce058a0a1c48f037a0cd464f8d39064a0ccc098814702ce12340068c89083a106c0a18ad7091e327c0068d39083a106c23e814300de09945578a9107ae06c61d68d8a828706c412080f70285051e0a3829705ca295a0b3c131091a34e419a81bd19120ccc20e848f0836059c03780f7038a2b740728a66838b050c07282e5160d050e010801708fa29e427a82e9047a10840a18a6c82cf04c4246848f06660cb464f800d1a720cd40de83250526059c13281c5039e2b5c557803107ae2b146c584190ace06e42b98a95067a2a843f38ddd08c1073e07282e5182d071611f8b6282cf09040b381b18c72118a0b3c0e505ca2d82098c325065a0ccc64f8d39037a04c419a81b102cd06ee1208b328363175c2328241151603945ae41679a72123c19683cb0042005c19983e908120084243827504da08aa0b1c36f1d2210f41be83810ef905461098118828735ac1e3413b97062de41598a0c826f0214738412b83fe0446247841b07c200740858443093a344a086cb1b163e0b9453740fb84e237ba079c2db05ca31b2069cd191d8102de5f68b6104762c1a001c003067502760018de48137026c09d8b56813700ec01b8afc812f00040f0407f8e36064c08e807f0bfa025c3a58279046e044c09485470b3e09c477c8a5a812f22e411b826f02921d0203fc525032621d201ec4e7069205a41c54031813610fc002803100fe025c5fb800108462dd4085803d07ae00840d285670bca11f417484f307f60d241a08c47013a313c0248d4904822c6a04ec1571bd2307a04dc43f000a00c403f809717ee00042118b75021600f41eb81a50ace15ec03b8085179e071410181b91751025e16c803080ff0f8c69d833506660b6416e805594ea2a2c1208ad0806310fc00283fb091a00c408583e3066a) (ReplayFast.packedGroup 6 0x7740034045807e01d400a803f02a1010605080a3046d00ce1378862800f06740db84d500660084003806510c2010411b827906aa04f4742823102361104022840b10aa21ec1848848808b1e643cd83090f5101060108861008212c442a87a510f6044c07f404180420df40c783950bfa152c317812f0f361ea4235828c806706dc020819d01de135430482cd0306099c019808904de352c0e4838b0795001e20a81b7008200840ce80ef01da135430482cd018e061c003803384e20222003c19d09aa18240c18267059a0bac000863116c22e7c5568c0901120bdc0cb8033050e01ec1b98c0317da013c18d82a50b9208bc00340418042116c13c80ed0c6603bc30685030a0a0cfc34f8317068a0dc404589e6807b00f4077803d008a3a8c05d403d808a0574031803d010202140098d39037e34ec1d481b51a620c2a01ec045017500ee01d8d3b07520d241998091009100ee196803b07ce326c0048333001e0674006800b00820d1c215845d069200f4155846d0a2635ac1b382f906f1010628084d7068e19fc1fe846d04ee0f0201ec6cb08a900ee19a803b066603cc199803b007a0cd410382db015631ea01ec03b06662e546428335037500ee199829b0076379c19a832d0082015c6f9832507aa0ec401080910b4e081c106804b017e11fc1b0805505ba00f463a404b8076081c21f832d01220c74253403b807634ec1d48333069201260248063010500ee1998335065a012c02a82dd0076081c594824118e9012e16c82e50096016c12082071511016e1038acc8097081c539403d807609041038b288077081c5c4403989660c1a01ac185011d00be01a802f0076275a01bc16b067d00c615c8521042d00b600281be805700840d68478804b01fc39f40238a36139c1bf400580de00b4015848f000a000400e4005804600b40128005005601bc0de848f0836008400b801d0222042c22181ff00be07bc1a383c30412008413c82370062103c20182b308d202a4547403185be0b8c0528a8a805b00f40114025866e008e015848f0042008c00080250796079c5ae8c111b061d4a012c41b091e10740118025091a00b400081dd0042005c01881450f960fc410a8e8680630084240402d80020994120823d01ee19a45f681f10c0900960118001091e00c40024023891e01bc0028023005a00c4221802b083a106c010801705be0b847578025151d00c616f8b60805b0014037802300562d74221848f172a107420d8021002e0b8c7578a8b004b00e409283c70d3e07ba011c025005601bc19f8005004611a416f82d5005606f420e841b0042005c24684a3078e0d041a181ef00610096011800505be001401182d505c611a40de806f005600142478025007200b2018ca4b0566315a016cabf05660422012c02b083a106c01c802d158d008e247806f000a00ac0de841d0836008c0128b3308d20f7c01c810b005b06a41788013005900960118005004a0b842348037006204041f8841d0836008400b848d02b500de002802b00de06f420e848f083629e40e88243010e0bc40164031891e008411e849515610096011848f00de00140de841b0042016c23482e1096a0b4c56b8025035231ea011c005005601bc0de848f08d2008c01b82d3048200c201bc10f094900c625a806d18f500b61a3820e8047043c015806f19a60cfa002c02b00de123c016801d00620014037802d006e008c1728a8504822af2011c48f00de00dc122802b005a008c00281bd08fa2dd409081b0806f01bc016848f0056042c2218031000a06f40d580230836008400b847d081212bc088805f03fe10840f784bf006e2dd455b8121179e0ba43208749044a159c28e84c7040a15ec315809d038d00de20d84430042005c037802d00be10840188005037a06ac011847d05ca2a1417484f3078500c60168023000a00ac03781bd083a123c20d8021002e2fec6268a431576110c08580e502aa00c413c83e9025608da018c02100f2344c2518162805b0014037848f005a2de4018824118a900c6002848f00de00b45bc810f00ee1aaa016c41b0046012c0188005006e00b422180a5021e00ac037841d024a12f2052c021002e11f427980b908420ba203bc0fb02ad00c602581b9005a110c015806f037a123c20d8021002e11f45008eaf167e00c402f8b6f08762d2c19e85770b260962025c1b9005a110c0118005021e00ac03781bd083a123c20d824500962dd45008eaf16f62cfc27a803116de1004010801708fa0f1c68984211696112430c833c8097123c0378245037200b401180051b16159c2b98443021e00ac03781bd083a106c1658241189e29145d682d9188a00c46b58c3d1a260cf45ea403d80420f0c13c8180805b001403782c1005a01bc002810f0136123c5fd8b570046008423e84f304f20ba43aa8425176900b608781570159008e002806f091e00840ee8001023e038c3e5810f0126185c056400580de123c0108023000a0774000811f01c604dc57e4023805601bc2478b7515be2de4172803915090016037848f004600e458f806f037a008c01c89ed005a00ac24781d107ae06940ce80050ace0bac58b852b03722bbc1fa83008073008424a4023805601bc247801d037a01bc71c802b083a123c20d8021002e1024221810b021a067400281b9066e0bac26a83e9048a))) (q (ReplayFast.packedGroup 6 0x122c27d844d01ce008400b80050866146c0178049067e0c5c13684f0809304e41c5402f8a3612a40178124808f06cc26a4033808e010c010843f091613ec01981df053a18e40a28001046e08c411c818d015e009409f403380860124245802109f602f4002819d009604cc019804d0152087412f8604809b15341a386990a35012e021802d0916067406c8e1b000a01ac0da81150026016412e82fd119e049c13d40498086122c1f3860d005a03640ce4047813e010e001830a80571d84119802b02b100fe0a28447016d00c632687e68037006c3a440258f1e12cc01287a880570084015402f876a0732013c00108ed007e31c8bd2803b093409382d0801f007c0238043003a09d4023807302f6039c1988329003e00fc0238043001e002c0ce848f05d6009c4f3819f0a1605345fb4027842215340e4850b0556194200ec3310039007e00f8031088600bc007844b08fa00fc0df80470086009c005840704ea001c073844d0cd20674020804904da0872024c04703ea000401f8043004e002c113825b065206940a985670ad615a446785e50b2614bc1a7822901ca052c1878a55148e04b451e404183ea06fc03584050a160be40e58319086607340df8153050201ac10081a280630884185402f800a08840dc850f0086007c023800506c601cc017843b0662042a017c01f008e001403980430016076a00fc001007e011c0218221003e00b400281a708e60ebc0198dfd04b6045c020401b80361c6a011c2f3004500a60178e39140200a4542402b88de11b462c4025800200c402584b3032600ac28e802500d2375402480f50bf60014203850d08bd012e0158031096614740008745032201a424c8854805700c4000802b046e18ec057402b8042000401580310966147400084f300aa18b4305845104de217c26d8cef09ed00c60258001000600c200dc0010e7e0524124801b0e81012e00080210e9213cc43d82351de2216201cc039000209bc0bf4039800208dc434886b0c762192019c00100661ea443d80030e92007c002840710b2047400084151abe027c11a4033803e00140018001080e10fc01980250a4a37542fe85fb0c5e182c1cd80c1046100ce00180010e8a1054000885509821e9431e81770a9e08b431a885f1db209c4118401f8006000420a802b0062148c20880330e8a215400f87a4806700040128001055a13043cd80391bb6216c089804a80631d2443d88590f5202cc778402b90f2176c43f4007800a112c27d84908007001c018804f00ae000c019804d04ea016c4688839023a062c089826d11d2136c01585ad0a96167415e84af048d016e13a80550c6a15642a7805b04da041a02dc277061a04bc04a806501e2334403181bf019a0e940da404d800e00c413b826d04ad000e003800304da016a001c00704da015c027827504ee000c21388411032208c414841103c5000e003803104ee234c027818b000e09b4019805704ee000c47888df0a4610442064003809e044c0038275045a04d408e827f0316037c06880030a8e030c2cf85a904d2092c12788e115f60fcc026808c80b70414067815880af013c02b800704ee008413a883f04da23bc48d88d702260474260822d0792034202bc00704ea001c136804f0042015c1c0805b11aa163c476405b8226062c02d8249116d016e26d855b1a3d015e21c881e809f00c4003827704da019a018c00704ee0084091803118be001c13b804f0062015c12a8021051e32ec3fb826b0f8d015e13b826d00ae1f4431d87d280af09dc010812318bd00c6027800704ee0084091803104da09d4411881f0f162084069805589660f4a018c00704ee00840918031016a015476085fb0c16015c233884080af0dec18f85cb10790156010879702fa1e4a018c00704ee09d401887950f2e05243c44031800e09d40278277004200c4420883f04d62062018c00704ea0084613883d006212bc031881700ca34ca018c193142a17e42d484db006210fc0ff81c1058608b440b404f800e09dc027805504aa09d4038405584da09d440d404f800e09dc027826d11be18ec46e404f800e09dc65d869a805704d46ce40078066001c015404b84f208da024c0490afe21fa024c2e708a2215a019c02104a611e40b98d36805700ac010804b00c606fc25781a70092013c02b805500660c1c43c405580aa015e3d287a90f361334260862b02ea0fe202ac0210066148c1838dba806721ec42c80b31d82047448985fd046e168c125822d0065013e0d380c9004212c42358193009e2ebc50a84110bfa21642a585a3023a2904094404f834e03241978333044e05e4757404980c6012c0248b61065e0ccc5ae82df16ad012602580630092018c015832f066e0c9c199809b1c96159c2b785e50b7a013c3078a2b05be28ba027c0df144e2fd46658de917e22f9c03580cf07090126609832f0666303416f8bf880570774027802b009210240df820b00c603c4042852d065e067419381d90fce0bf41a3815e8057013c0d7802b037a03bc6df402b809e06bc0318055005636fa02ac0fd00c603ac1c28001057600ae010802a809f0084024804f0c12018c07e805504c200ae015817302c1015630480eb070a10240df80d704c6000430480e100aa111405b405581be070c13e8ddf16ad013e02481dd0097018c010821a8093) (q (ReplayFast.packedGroup 4 0x74c0138097058a0a542dc852f073a12cc44e8771003223ea009c00704f2002c7368e1b0c4a0044000800d008609e4007878f17fa11a45b1400f800a004c1a880930562003c1ae4013804238540da802c8023002c0218021070e0022007c349055e0be41a080368003002c00382791c3600340218021087e09bc008800f06da00041188475003600940ca4011804201140b287b90059003e021800704de00ac13c800b001a00e47368e1b0c4a01f40028021001e05040b887b9014e00b2007c34701d100360ce813301b6002c003826f03ae06241a482ec801306740058043001200b4030805d00b2001c13c846d01b20bf41d58c8f0311002e13a80068013001c13a800704f239b40218021008a032c02980510026005c00a844702d60674268869f08da0502003c0330012003c021802103be399c08c81030016067400b88c108e2039c14c844d07ee010c010801708da001c002844d08a6039c23e80290081002e021800500660674010800903be003c073829908a6329c17c826d0a9a0872004c03300860674245844d01ce008400b8009005e10cc008804701b600ec01182fc8013010c0198453091613ec2268005033a00bc306849f005a0024005800d013207ac28a832d064a00ec01a81530062007400f821c805f00cc021819d08a6) (ReplayFast.packedGroup 2 0x1830b033a11b40028491000e002c000800d086209bc0ea4001801e001c13c800b1c36010c00083e70042005c1df800d0c1a00b40048098801f00f4000c001000e09e40058043004210fc245800f02da00fc3e58638801f010c003800d001609e470d8e6d000200443128013001e0014139802108fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23156 : (runProg 6 (evenMask 217) (s23156,get4 s23156 0) p23156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s23156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5086 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R Z6754 u82 82),Z1129,Z1129⟩,⟨(R u113 Z2634 113),(R Z7536 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3762⟩,⟨⟨(R u65 Z221 65),Z5416,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6903 u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2874,Z7842,Z2874,Z2874⟩,(R Z4109 u76 76)⟩,⟨⟨(R u65 Z440 65),(R (R Z5788 u100 100) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z7087 u88 88),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,(R u94 Z3212 94),(R Z4588 u100 100)⟩,⟨⟨(R u15 Z741 15),Z6291,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z2368 38),(R Z7262 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3524,Z4902⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5136 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6791,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2700,Z7594,Z2700,Z2700⟩,Z3828⟩,⟨⟨(R u38 Z262 38),(R Z5486 u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1786 u43 43),Z6945,(R Z1786 u43 43),(R Z1786 u43 43)⟩,(R u113 Z2947 113),(R Z4173 u112 112)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5963 u82 82),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u107 Z2125 107),Z7136,(R u107 Z2125 107),(R u107 Z2125 107)⟩,(R u63 Z3267 63),(R Z4739 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6547,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 Z2511 49),Z7322,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3574,(R Z4944 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5192 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1308 26),Z6845,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2767 38),Z7745,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3876⟩,⟨⟨(R Z299 u102 102),(R (R Z5616 u91 91) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u38 Z1874 38),Z7006,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u63 Z3025 63),Z4302⟩,⟨⟨(R u79 Z647 79),Z6067,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7185 u82 82),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3359,Z4787⟩,⟨⟨Z1023,Z6659,Z1023,Z1023⟩,⟨(R u113 Z2537 113),Z7413,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642,(R (R (R Z4987 u76 76) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1479 94),Z6881,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2806,Z7786,Z2806,Z2806⟩,(R Z4043 u124 124)⟩,⟨⟨Z356,(R Z5683 u112 112),Z356,Z356⟩,⟨(R u38 Z1942 38),(R Z7044 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3152 127),(R Z4452 u91 91)⟩,⟨⟨(R Z697 u30 30),Z6159,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2341,(R (R Z7213 u82 82) u88 88),Z2341,Z2341⟩,Z3463,(R Z4837 u91 91)⟩,⟨⟨Z1079,Z6729,Z1079,Z1079⟩,⟨(R u113 Z2569 113),Z7483,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3686,(R (R Z5034 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5099,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1153,(R Z6760 u82 82),Z1153,Z1153⟩,⟨Z2647,(R Z7544 u88 88),Z2647,Z2647⟩,Z3767⟩,⟨⟨(R u65 Z232 65),(R Z5440 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6909 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2886,(R Z4117 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z5837 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z7094 u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u63 Z3232 63),(R Z4712 u112 112)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z6347,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u106 Z2393 106),(R Z7268 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3533,(R (R Z4908 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5156 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z6797 u88 88),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u49 Z2719 49),Z7604,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3854⟩,⟨⟨(R u38 Z267 38),(R Z5503 u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1791 u43 43),(R Z6955 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u113 Z2956 113),(R Z4184 u124 124)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5995,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7148,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3317,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨Z934,Z6567,Z934,Z934⟩,⟨(R u113 Z2525 113),Z7358,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589,(R (R Z4950 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5323 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z6854,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2775,Z7758,Z2775,Z2775⟩,Z3882⟩,⟨⟨(R u15 Z320 15),(R (R Z5643 u91 91) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1911,Z7013,Z1911,Z1911⟩,(R Z3093 u28 28),(R Z4318 u91 91)⟩,⟨⟨(R u79 Z658 79),Z6091,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7189 u82 82),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3433,(R Z4797 u124 124)⟩,⟨⟨Z1052,Z6691,Z1052,Z1052⟩,⟨Z2541,Z7422,Z2541,Z2541⟩,Z3651,(R (R Z4992 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R (R Z5380 u100 100) u124 124),Z159,Z159⟩,⟨(R u94 Z1483 94),Z6886,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 Z2834 127),Z7796,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4058 u76 76)⟩,⟨⟨(R Z377 u40 40),(R (R Z5703 u112 112) u124 124),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z7051 u82 82),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u127 Z3163 127),(R (R Z4464 u91 91) u124 124)⟩,⟨⟨Z706,(R Z6195 u82 82),Z706,Z706⟩,⟨(R Z2345 u111 111),(R Z7223 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3489,(R Z4863 u100 100)⟩,⟨⟨Z1086,Z6733,Z1086,Z1086⟩,⟨(R u113 Z2575 113),(R Z7497 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3701,(R (R Z5049 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5122 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6769,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2664,(R Z7563 u88 88),Z2664,Z2664⟩,Z3793⟩,⟨⟨(R u65 Z239 65),Z5451,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6916 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2907 u88 88) u128 128),Z4126⟩,⟨⟨(R u26 Z465 26),(R Z5866 u124 124),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z2105 u42 42) u43 43),Z7103,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R u63 Z3239 63),(R Z4720 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6371 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7281 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3546,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1239 26),(R Z6805 u88 88),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u113 Z2733 113),Z7629,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3861⟩,⟨⟨Z284,Z5507,Z284,Z284⟩,⟨Z1821,Z6969,Z1821,Z1821⟩,(R u26 Z2969 26),(R Z4264 u91 91)⟩,⟨⟨Z618,Z6019,Z618,Z618⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7167,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3321,Z4753⟩,⟨⟨(R u84 Z949 84),Z6591,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u113 Z2529 113),Z7368,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3596,(R (R Z4956 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5342 u91 91) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1366 u28 28),Z6862,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2792,Z7766,Z2792,Z2792⟩,Z3978⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5648 u91 91) u112 112) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1922 u102 102),Z7033,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z3097 u28 28) u44 44),(R Z4362 u124 124)⟩,⟨⟨Z671,Z6107,Z671,Z671⟩,⟨Z2300,(R Z7200 u82 82),Z2300,Z2300⟩,Z3445,(R Z4803 u100 100)⟩,⟨⟨Z1063,Z6707,Z1063,Z1063⟩,⟨(R u49 Z2545 49),Z7450,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3663,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5396,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6892,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u127 Z2846 127),Z7812,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4070 u76 76) u91 91)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5707 u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u104 Z2004 104),Z7067,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3175,(R Z4498 u112 112)⟩,⟨⟨(R Z719 u80 80),(R Z6219 u82 82),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2351,(R Z7249 u82 82),Z2351,Z2351⟩,Z3496,(R Z4867 u100 100)⟩,⟨⟨Z1095,Z6744,Z1095,Z1095⟩,⟨(R u49 Z2598 49),(R Z7522 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3733,(R (R Z5053 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5126 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1185,Z6783,Z1185,Z1185⟩,⟨(R Z2673 u20 20),Z7588,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3810⟩,⟨⟨(R u38 Z256 38),(R Z5470 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6936,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u49 Z2921 49),(R Z4140 u91 91)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5871 u112 112) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u107 (R u106 Z2112 106) 107),Z7129,(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩,(R u127 Z3257 127),(R Z4733 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6395 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2478 u40 40),(R Z7291 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3563,(R Z4937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5188 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1286 u90 90),Z6839,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2744 113),Z7737,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3868⟩,⟨⟨(R Z295 u102 102),(R (R Z5596 u91 91) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6998,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u106 Z2997 106),(R Z4275 u100 100)⟩,⟨⟨(R u15 Z634 15),(R Z6035 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z2179 106),Z7171,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3327,Z4765⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z6615,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u113 Z2533 113),(R Z7407 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3633,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5350 u91 91) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1469 u30 30),Z6873,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2802 u102 102),Z7773,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4002⟩,⟨⟨(R u79 Z344 79),(R (R Z5652 u91 91) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u38 Z1932 38),(R Z7037 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3127 63),(R Z4424 u91 91)⟩,⟨⟨Z693,Z6135,Z693,Z693⟩,⟨Z2327,(R (R Z7206 u82 82) u88 88),Z2327,Z2327⟩,Z3456,(R (R Z4828 u91 91) u100 100)⟩,⟨⟨Z1074,Z6721,Z1074,Z1074⟩,⟨(R u49 Z2549 49),Z7458,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3680,(R (R (R Z5019 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5412 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6899,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u127 Z2852 127),Z7816,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 Z2010 104),Z7081,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3200 u30 30),(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R u15 Z730 15),Z6255,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2358,(R Z7255 u82 82),Z2358,Z2358⟩,Z3505,(R Z4898 u112 112)⟩,⟨⟨(R u94 Z1111 94),(R Z6748 u82 82),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u113 Z2622 113),(R Z7528 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3758,Z5073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5089 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1130,(R Z6755 u82 82),Z1130,Z1130⟩,⟨(R u113 Z2635 113),(R Z7537 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩,⟨⟨(R u65 Z225 65),(R Z5417 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6904 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2877,Z7850,Z2877,Z2877⟩,(R Z4111 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z5828 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R Z7091 u88 88),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,(R u94 Z3221 94),(R Z4636 u112 112)⟩,⟨⟨(R u79 Z747 79),Z6311,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2371 u42 42),(R Z7263 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3525,(R Z4903 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5137,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z6792,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u49 Z2706 49),Z7595,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3829⟩,⟨⟨(R u38 Z263 38),(R Z5499 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1787 u43 43),(R Z6946 u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u113 Z2952 113),(R Z4174 u112 112)⟩,⟨⟨Z567,Z5967,Z567,Z567⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7137,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3269 63),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u26 Z881 26),Z6555,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u49 Z2514 49),Z7353,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575,(R Z4947 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5314 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z6846,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2768,Z7746,Z2768,Z2768⟩,Z3879⟩,⟨⟨Z300,(R (R Z5628 u91 91) u112 112),Z300,Z300⟩,⟨(R u38 Z1875 38),Z7007,(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u127 (R u107 Z3056 107) 127),(R Z4306 u124 124)⟩,⟨⟨(R u79 Z648 79),Z6071,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u107 Z2218 107) 108),(R Z7186 u82 82),(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,Z3372,(R Z4789 u100 100)⟩,⟨⟨Z1025,Z6663,Z1025,Z1025⟩,⟨(R u113 Z2538 113),Z7415,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3644,(R (R Z4988 u76 76) u91 91)⟩⟩,⟨⟨⟨Z139,(R Z5361 u124 124),Z139,Z139⟩,⟨(R u94 Z1480 94),Z6882,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 Z2814 63),Z7791,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4046⟩,⟨⟨Z359,(R Z5698 u112 112),Z359,Z359⟩,⟨(R u38 Z1943 38),(R Z7045 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3153 127),(R (R Z4454 u91 91) u112 112)⟩,⟨⟨Z702,Z6163,Z702,Z702⟩,⟨(R Z2342 u111 111),(R (R Z7214 u82 82) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3465,(R Z4845 u112 112)⟩,⟨⟨Z1080,Z6730,Z1080,Z1080⟩,⟨(R u113 Z2570 113),Z7486,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3688,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5100 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R Z6761 u82 82),Z1167,Z1167⟩,⟨Z2653,(R Z7545 u88 88),Z2653,Z2653⟩,Z3769⟩,⟨⟨(R u65 Z233 65),(R (R Z5441 u91 91) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6913 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u104 Z2888 104),(R Z4118 u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z5863 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z7097,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,(R u63 Z3233 63),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨(R u15 Z759 15),(R Z6351 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7269 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3536,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5168 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R Z6802 u88 88),Z1235,Z1235⟩,⟨(R u113 Z2727 113),Z7608,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3858⟩,⟨⟨Z268,(R (R Z5504 u112 112) u124 124),Z268,Z268⟩,⟨(R u107 Z1808 107),(R Z6956 u88 88),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u113 Z2958 113),Z4188⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5999,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u106 Z2167 106),Z7149,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3318,(R Z4748 u76 76)⟩,⟨⟨Z935,Z6571,Z935,Z935⟩,⟨(R u113 Z2526 113),Z7360,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3591,(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5325 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1362 u28 28),Z6859,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2781,Z7763,Z2781,Z2781⟩,Z3886⟩,⟨⟨(R u79 Z328 79),(R (R Z5645 u91 91) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1918 u102 102),Z7014,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3094 u28 28) u44 44),(R Z4320 u91 91)⟩,⟨⟨(R u79 Z659 79),Z6095,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7192 u82 82),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3434,Z4798⟩,⟨⟨Z1053,Z6695,Z1053,Z1053⟩,⟨(R u49 Z2542 49),Z7444,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3656,(R Z4997 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5381 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1499 u95 95),(R Z6887 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 Z2837 127),Z7804,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4060 u76 76)⟩,⟨⟨(R u104 Z383 104),(R Z5704 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1977,(R Z7052 u82 82),Z1977,Z1977⟩,(R u127 Z3164 127),(R Z4466 u91 91)⟩,⟨⟨(R u94 Z707 94),(R Z6199 u82 82),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2347 u111 111),(R Z7224 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3491,(R (R Z4864 u100 100) u112 112)⟩,⟨⟨Z1088,Z6735,Z1088,Z1088⟩,⟨(R Z2593 u82 82),(R Z7498 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3703,(R Z5050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5123 u91 91) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6771,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2670 u20 20),(R Z7564 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3794⟩,⟨⟨Z244,(R Z5452 u124 124),Z244,Z244⟩,⟨Z1712,Z6930,Z1712,Z1712⟩,Z2912,Z4128⟩,⟨⟨(R u26 Z471 26),(R Z5868 u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z2107 u42 42) u43 43),Z7104,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R u63 Z3247 63),(R Z4724 u124 124)⟩,⟨⟨(R u15 Z765 15),(R Z6379 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7287 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3547,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5185 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6808,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u113 Z2738 113),Z7631,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3862⟩,⟨⟨Z285,(R Z5508 u124 124),Z285,Z285⟩,⟨Z1822,Z6992,Z1822,Z1822⟩,(R u26 Z2978 26),Z4266⟩,⟨⟨(R u15 Z619 15),Z6023,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7168,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3323,(R Z4755 u91 91)⟩,⟨⟨(R u84 Z950 84),Z6595,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u113 Z2530 113),(R Z7398 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5347 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1367,Z6870,Z1367,Z1367⟩,⟨Z2794,Z7767,Z2794,Z2794⟩,Z3986⟩,⟨⟨(R u79 Z340 79),(R (R Z5649 u91 91) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u38 Z1929 38),Z7034,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3124,(R Z4364 u124 124)⟩,⟨⟨Z680,(R Z6115 u88 88),Z680,Z680⟩,⟨Z2319,(R Z7201 u82 82),Z2319,Z2319⟩,Z3451,(R Z4809 u112 112)⟩,⟨⟨Z1070,Z6711,Z1070,Z1070⟩,⟨(R u49 Z2546 49),Z7451,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3665,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5408 u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u94 Z1536 94),Z6893,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 Z2847 127),Z7813,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨Z406,(R (R Z5764 u100 100) u112 112),Z406,Z406⟩,⟨(R u104 Z2006 104),Z7069,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3177,(R Z4500 u112 112)⟩,⟨⟨(R u15 Z726 15),(R Z6223 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2352,(R Z7251 u82 82),Z2352,Z2352⟩,Z3498,(R Z4879 u112 112)⟩,⟨⟨(R Z1100 u30 30),Z6745,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u49 Z2609 49),(R Z7523 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3735,(R (R Z5054 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5128 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z6784,Z1186,Z1186⟩,⟨(R u84 Z2680 84),Z7589,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3813⟩,⟨⟨(R u38 Z257 38),(R (R Z5471 u100 100) u124 124),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1765,Z6937,Z1765,Z1765⟩,(R u49 Z2932 49),Z4144⟩,⟨⟨Z512,(R Z5872 u124 124),Z512,Z512⟩,⟨(R u107 (R u106 Z2113 106) 107),Z7133,(R u107 (R u106 Z2113 106) 107),(R u107 (R u106 Z2113 106) 107)⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z4735 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6399 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7292 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3564,(R (R Z4939 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5189 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1296 26),Z6840,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2745 113),Z7739,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3873⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5613 u91 91) u100 100) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6999,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u106 Z3008 106),(R Z4276 u100 100)⟩,⟨⟨Z643,Z6039,Z643,Z643⟩,⟨(R u106 Z2180 106),Z7172,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3351,(R Z4766 u124 124)⟩,⟨⟨(R u84 Z1006 84),Z6619,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u113 Z2534 113),(R Z7408 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637,(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5351 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1470 u30 30),Z6878,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2803 u102 102),Z7774,(R Z2803 u102 102),(R Z2803 u102 102)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u79 Z346 79),(R (R Z5668 u100 100) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u38 Z1933 38),(R Z7038 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3128 63),(R (R Z4430 u91 91) u100 100)⟩,⟨⟨(R Z694 u30 30),Z6139,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2329,(R (R Z7207 u82 82) u88 88),Z2329,Z2329⟩,Z3458,(R (R Z4834 u91 91) u112 112)⟩,⟨⟨Z1075,Z6722,Z1075,Z1075⟩,⟨(R u49 Z2550 49),Z7459,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3682,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5413 u112 112) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z6900,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2855,Z7817,Z2855,Z2855⟩,(R Z4104 u76 76)⟩,⟨⟨(R u1 Z426 1),(R (R Z5785 u100 100) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 Z2013 104),(R Z7082 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R Z3201 u30 30),(R (R Z4582 u100 100) u124 124)⟩,⟨⟨(R u15 Z731 15),Z6279,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2362 38),(R Z7256 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3517,(R (R Z4899 u112 112) u124 124)⟩,⟨⟨Z1112,(R Z6749 u82 82),Z1112,Z1112⟩,⟨(R u113 Z2623 113),(R Z7529 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3759,(R Z5075 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5092 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,(R Z6756 u82 82),Z1133,Z1133⟩,⟨(R u113 Z2636 113),(R Z7538 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3764⟩,⟨⟨(R u65 Z226 65),(R (R Z5433 u91 91) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6907 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2880 u40 40),Z7851,(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5833 u112 112) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7092 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u94 Z3223 94),(R Z4696 u112 112)⟩,⟨⟨(R u79 Z748 79),Z6327,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2380 106),(R Z7264 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3528,(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5153 u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1205 u20 20),(R Z6793 u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u49 Z2707 49),Z7596,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3830⟩,⟨⟨(R u38 Z265 38),(R Z5501 u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1788,(R Z6949 u88 88),Z1788,Z1788⟩,(R u113 Z2953 113),(R Z4175 u112 112)⟩,⟨⟨Z576,(R Z5975 u88 88),Z576,Z576⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7143,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3270 63),(R Z4743 u76 76)⟩,⟨⟨(R Z887 u20 20),Z6559,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u49 Z2518 49),Z7354,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578,(R (R Z4948 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5315,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z6847,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u38 Z2769 38),Z7747,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3880⟩,⟨⟨(R u15 Z308 15),(R (R Z5630 u91 91) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1885,Z7008,Z1885,Z1885⟩,(R u127 (R u107 Z3061 107) 127),(R Z4308 u124 124)⟩,⟨⟨(R u79 Z656 79),Z6079,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7187 u82 82),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3395,(R Z4795 u112 112)⟩,⟨⟨Z1046,Z6667,Z1046,Z1046⟩,⟨(R u113 Z2539 113),Z7419,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3647,(R (R (R Z4989 u76 76) u91 91) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5378 u100 100) u112 112),Z141,Z141⟩,⟨(R u94 Z1481 94),Z6883,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 Z2815 63),Z7792,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4050 u76 76)⟩,⟨⟨Z365,(R Z5700 u124 124),Z365,Z365⟩,⟨(R u38 Z1944 38),(R Z7049 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3154 127),(R (R Z4456 u91 91) u112 112)⟩,⟨⟨(R u94 Z703 94),(R Z6175 u82 82),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2343 u111 111),(R Z7217 u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3467,Z4846⟩,⟨⟨Z1082,(R Z6731 u82 82),Z1082,Z1082⟩,⟨(R u113 Z2572 113),Z7488,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3697,(R (R Z5047 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5117 u91 91) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,(R Z6762 u82 82),Z1168,Z1168⟩,⟨Z2655,(R Z7561 u88 88),Z2655,Z2655⟩,Z3773⟩,⟨⟨(R u65 Z237 65),(R Z5442 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6914 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u104 Z2891 104),(R Z4119 u76 76)⟩,⟨⟨(R u65 Z452 65),(R (R Z5864 u112 112) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2083,Z7098,Z2083,Z2083⟩,(R u63 Z3237 63),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z6363 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7270 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3542,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5170 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1236 26),(R Z6803 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2731 113),Z7627,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3859⟩,⟨⟨Z275,(R Z5505 u112 112),Z275,Z275⟩,⟨(R u107 Z1809 107),(R Z6957 u88 88),(R u107 Z1809 107),(R u107 Z1809 107)⟩,Z2961,Z4254⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z6007,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7150,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3319,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R Z940 u20 20),Z6579,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u113 Z2527 113),Z7361,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3593,(R (R Z4953 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1363 u28 28),Z6860,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2783,Z7764,Z2783,Z2783⟩,(R Z3974 u76 76)⟩,⟨⟨(R u79 Z331 79),(R Z5646 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1919 u102 102),Z7015,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3095 u28 28) u44 44),Z4322⟩,⟨⟨(R u79 Z660 79),Z6099,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7193 u82 82),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3436,(R Z4800 u91 91)⟩,⟨⟨Z1057,Z6699,Z1057,Z1057⟩,⟨(R u49 Z2543 49),Z7445,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3658,(R (R Z4998 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5393 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6888,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u127 Z2840 127),Z7806,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u104 Z386 104),(R Z5705 u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z2001 u40 40),Z7055,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3165 127),(R Z4468 u91 91)⟩,⟨⟨(R u94 Z714 94),(R Z6203 u82 82),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2348,(R Z7225 u82 82),Z2348,Z2348⟩,Z3493,(R Z4865 u100 100)⟩,⟨⟨Z1089,Z6738,Z1089,Z1089⟩,⟨Z2594,(R Z7499 u88 88),Z2594,Z2594⟩,Z3704,(R (R Z5051 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5124 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6777,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2671 u20 20),(R Z7565 u88 88),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3799⟩,⟨⟨Z247,(R Z5468 u100 100),Z247,Z247⟩,⟨(R Z1736 u42 42),Z6931,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2917 49),Z4130⟩,⟨⟨(R u26 Z473 26),(R (R Z5869 u112 112) u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z2108 u42 42),Z7105,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3253 127),(R Z4730 u124 124)⟩,⟨⟨(R u15 Z767 15),(R Z6387 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7288 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3550,(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5186,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1283 u90 90) u91 91),Z6812,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u113 Z2739 113),Z7632,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩,⟨⟨Z287,(R (R Z5594 u91 91) u112 112),Z287,Z287⟩,⟨Z1828,Z6993,Z1828,Z1828⟩,(R u26 Z2980 26),Z4268⟩,⟨⟨(R u15 Z621 15),Z6027,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7169,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3324,(R Z4758 u100 100)⟩,⟨⟨(R Z969 u91 91),Z6599,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u113 Z2531 113),(R Z7401 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5348 u91 91) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1447,Z6871,Z1447,Z1447⟩,⟨(R Z2800 u102 102),Z7768,(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z3998 u91 91)⟩,⟨⟨(R u79 Z341 79),(R (R Z5650 u91 91) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u38 Z1930 38),Z7035,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3125 63),Z4366⟩,⟨⟨Z689,Z6119,Z689,Z689⟩,⟨Z2321,(R (R Z7202 u82 82) u88 88),Z2321,Z2321⟩,Z3452,(R Z4811 u124 124)⟩,⟨⟨Z1071,Z6713,Z1071,Z1071⟩,⟨(R u49 Z2547 49),Z7452,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3670,(R (R (R Z5017 u76 76) u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5410 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z6897,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u127 Z2849 127),Z7814,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u1 Z411 1),(R (R Z5779 u100 100) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u104 Z2007 104),Z7072,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3194,(R Z4508 u124 124)⟩,⟨⟨(R u15 Z727 15),(R Z6227 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z2356 38),(R Z7253 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3500,(R Z4894 u112 112)⟩,⟨⟨(R Z1101 u30 30),Z6746,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u49 Z2610 49),(R Z7525 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3745,(R Z5055 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5134 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,Z6785,Z1192,Z1192⟩,⟨(R u84 Z2686 84),Z7591,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3826⟩,⟨⟨(R u38 Z260 38),(R Z5472 u100 100),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1771,Z6943,Z1771,Z1771⟩,(R u113 Z2940 113),(R Z4150 u100 100)⟩,⟨⟨(R u15 Z518 15),Z5955,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z2115 106),Z7134,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3265 63),(R Z4736 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6535,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 Z2509 49),Z7297,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3566,(R Z4940 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5190 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1297 26),Z6842,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2750,Z7740,Z2750,Z2750⟩,Z3874⟩,⟨⟨(R Z297 u102 102),(R (R Z5614 u91 91) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1871,Z7000,Z1871,Z1871⟩,(R (R Z3013 u90 90) u124 124),(R Z4298 u112 112)⟩,⟨⟨(R u79 Z645 79),(R Z6047 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z2181 106),(R (R Z7174 u82 82) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3352,Z4767⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z6623,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u113 Z2535 113),(R Z7409 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5353 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1471 u30 30),Z6879,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2804 u102 102),Z7775,(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z4041 u124 124)⟩,⟨⟨Z349,(R (R Z5670 u100 100) u124 124),Z349,Z349⟩,⟨(R u38 Z1934 38),(R (R Z7039 u82 82) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 Z3140 63),(R (R Z4432 u91 91) u100 100)⟩,⟨⟨(R Z695 u30 30),Z6147,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2331,(R (R Z7211 u82 82) u88 88),Z2331,Z2331⟩,Z3460,(R Z4835 u91 91)⟩,⟨⟨Z1076,Z6727,Z1076,Z1076⟩,⟨(R u49 Z2551 49),Z7465,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3683,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5414 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6901 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,Z7837,Z2859,Z2859⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u65 Z434 65),(R (R Z5786 u100 100) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z2029 u111 111),(R Z7085 u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3203 u30 30),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u15 Z732 15),Z6283,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z2363 38),(R Z7257 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3519,(R Z4900 u112 112)⟩,⟨⟨(R u94 Z1122 94),(R (R Z6750 u82 82) u88 88),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u113 Z2632 113),(R Z7530 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3760,(R Z5078 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5098 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z6758 u82 82),Z1135,Z1135⟩,⟨Z2645,(R Z7542 u88 88),Z2645,Z2645⟩,Z3765⟩,⟨⟨(R u65 Z227 65),(R (R Z5439 u91 91) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6908 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2883 u40 40),Z7852,(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z5834 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z7093 u88 88),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R Z3224 u128 128),(R Z4704 u124 124)⟩,⟨⟨(R u79 Z751 79),Z6343,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2381 106),(R Z7266 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3530,(R Z4906 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5155 u100 100) u124 124),Z35,Z35⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6796 u88 88),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u49 Z2717 49),Z7603,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3831⟩,⟨⟨(R u38 Z266 38),Z5502,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1789 u43 43),(R Z6951 u88 88),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u113 Z2955 113),(R Z4176 u112 112)⟩,⟨⟨(R Z586 u28 28),Z5991,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7144,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3272 63),(R Z4746 u76 76)⟩,⟨⟨Z917,Z6563,Z917,Z917⟩,⟨(R u49 Z2524 49),Z7356,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579,(R Z4949 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5317 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z6850,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u38 Z2773 38),Z7755,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3881⟩,⟨⟨(R u15 Z309 15),(R Z5631 u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1897,Z7012,Z1897,Z1897⟩,(R Z3092 u44 44),Z4310⟩,⟨⟨(R u79 Z657 79),Z6087,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z7188 u82 82) u88 88),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3432,Z4796⟩,⟨⟨Z1048,Z6671,Z1048,Z1048⟩,⟨(R u113 Z2540 113),Z7421,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3649,(R (R Z4990 u76 76) u91 91)⟩⟩,⟨⟨⟨Z146,(R Z5379 u100 100),Z146,Z146⟩,⟨(R u94 Z1482 94),(R Z6884 u82 82),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 Z2826 63),Z7794,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4052 u76 76)⟩,⟨⟨(R Z375 u40 40),(R Z5702 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z7050 u82 82),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,(R u127 Z3162 127),(R Z4460 u91 91)⟩,⟨⟨(R u94 Z705 94),(R (R Z6179 u82 82) u88 88),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2344 u111 111),(R Z7218 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3488,(R Z4847 u124 124)⟩,⟨⟨Z1083,Z6732,Z1083,Z1083⟩,⟨(R u113 Z2573 113),(R Z7491 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3699,(R Z5048 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5119 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1171,(R Z6763 u82 82),Z1171,Z1171⟩,⟨Z2661,(R Z7562 u88 88),Z2661,Z2661⟩,Z3774⟩,⟨⟨(R u65 Z238 65),(R Z5450 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6915 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u104 Z2897 104),(R Z4120 u76 76)⟩,⟨⟨Z459,(R Z5865 u112 112),Z459,Z459⟩,⟨(R (R Z2104 u42 42) u43 43),Z7099,(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,(R u63 Z3238 63),(R Z4718 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z6367 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7271 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3545,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5183 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1238 26),(R Z6804 u88 88),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u113 Z2732 113),Z7628,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3860⟩,⟨⟨Z276,(R Z5506 u124 124),Z276,Z276⟩,⟨(R Z1814 u100 100),(R Z6958 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2965,(R Z4262 u91 91)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z6015,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7151,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3320,(R Z4750 u76 76)⟩,⟨⟨(R Z941 u20 20),Z6587,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u113 Z2528 113),Z7362,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5340 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1364 u28 28),Z6861,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2790,Z7765,Z2790,Z2790⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z334 79),(R (R Z5647 u91 91) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1920 u102 102),Z7032,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3096 u28 28) u44 44),(R Z4356 u112 112)⟩,⟨⟨Z669,(R Z6103 u82 82),Z669,Z669⟩,⟨Z2295,(R Z7199 u82 82),Z2295,Z2295⟩,Z3437,Z4801⟩,⟨⟨Z1059,Z6703,Z1059,Z1059⟩,⟨(R u49 Z2544 49),Z7449,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3661,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5395 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6891,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u127 Z2841 127),Z7807,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u104 Z392 104),Z5706,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z2002 u40 40),Z7058,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3166 127),(R Z4474 u100 100)⟩,⟨⟨(R u94 Z717 94),(R Z6211 u82 82),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z2350 38),(R Z7248 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3495,(R (R Z4866 u100 100) u124 124)⟩,⟨⟨Z1092,Z6740,Z1092,Z1092⟩,⟨(R u49 Z2597 49),(R Z7500 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3706,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5125 u91 91) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6779 u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2672 u20 20),(R Z7566 u88 88),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3800⟩,⟨⟨(R u38 Z251 38),(R (R Z5469 u100 100) u112 112),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u106 Z1758 106),(R Z6932 u88 88),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u49 Z2920 49),(R Z4138 u91 91)⟩,⟨⟨(R u106 Z503 106),(R Z5870 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u107 (R u106 Z2110 106) 107),Z7128,(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩,(R u127 Z3254 127),(R Z4732 u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6391 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2477 u44 44),(R Z7290 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3551,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5187 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1285 u90 90) u91 91),Z6817,(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u113 Z2743 113),Z7733,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3866⟩,⟨⟨Z294,(R Z5595 u91 91),Z294,Z294⟩,⟨Z1834,Z6997,Z1834,Z1834⟩,(R u26 Z2983 26),(R Z4274 u100 100)⟩,⟨⟨(R u15 Z622 15),Z6031,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7170,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3325,(R Z4764 u112 112)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z6607,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u113 Z2532 113),(R Z7402 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3632,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5349 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1468 u30 30),Z6872,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2801,Z7772,Z2801,Z2801⟩,(R Z4000 u91 91)⟩,⟨⟨(R u79 Z343 79),(R Z5651 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u38 Z1931 38),Z7036,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3126 63),Z4368⟩,⟨⟨(R Z692 u30 30),Z6131,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2326,(R (R Z7205 u82 82) u88 88),Z2326,Z2326⟩,Z3454,Z4812⟩,⟨⟨Z1072,(R Z6714 u82 82),Z1072,Z1072⟩,⟨(R u49 Z2548 49),Z7453,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3672,(R (R Z5018 u76 76) u100 100)⟩⟩,⟨⟨⟨Z194,Z5411,Z194,Z194⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6898,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u127 Z2850 127),Z7815,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u1 Z414 1),(R (R Z5783 u100 100) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 Z2009 104),Z7080,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3199 u30 30),Z4512⟩,⟨⟨(R u15 Z728 15),(R Z6231 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z2357 38),(R Z7254 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3501,Z4897⟩,⟨⟨(R u94 Z1110 94),Z6747,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u113 Z2621 113),(R Z7527 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756,(R (R Z5056 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5135,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,Z6790,Z1198,Z1198⟩,⟨(R (R Z2694 u100 100) u124 124),Z7593,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3827⟩,⟨⟨Z261,(R Z5484 u112 112),Z261,Z261⟩,⟨Z1772,Z6944,Z1772,Z1772⟩,(R u113 Z2943 113),(R Z4152 u100 100)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5959,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u107 Z2121 107),Z7135,(R u107 Z2121 107),(R u107 Z2121 107)⟩,(R u63 Z3266 63),(R (R Z4738 u76 76) u91 91)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6539,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 Z2510 49),(R Z7318 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572,(R (R Z4942 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5191,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1298 26),Z6844,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2753,Z7744,Z2753,Z2753⟩,Z3875⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5615 u91 91) u100 100) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u38 Z1873 38),Z7005,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3018,(R Z4300 u112 112)⟩,⟨⟨(R u79 Z646 79),Z6063,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z2187 106),(R Z7178 u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3357,(R Z4786 u91 91)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z6627,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R u113 Z2536 113),(R Z7410 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641,(R (R (R Z4981 u76 76) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5359 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1478 94),Z6880,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2805 u102 102),Z7785,(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R Z4042 u124 124)⟩,⟨⟨Z353,(R Z5671 u100 100),Z353,Z353⟩,⟨(R u38 Z1941 38),(R Z7043 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3151 127),(R Z4440 u91 91)⟩,⟨⟨(R Z696 u30 30),Z6155,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2338,(R (R Z7212 u82 82) u88 88),Z2338,Z2338⟩,Z3462,(R (R Z4836 u91 91) u124 124)⟩,⟨⟨Z1077,Z6728,Z1077,Z1077⟩,⟨(R u113 Z2568 113),Z7466,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3684,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5415 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6902 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2872,Z7840,Z2872,Z2872⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u65 Z437 65),(R Z5787 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u104 Z2066 104),(R Z7086 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u94 Z3210 94),(R Z4586 u100 100)⟩,⟨⟨(R u15 Z735 15),Z6287,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2364,(R Z7259 u82 82),Z2364,Z2364⟩,Z3521,(R Z4901 u124 124)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z6751 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u113 Z2633 113),(R Z7535 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3761,(R Z5084 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23156 ok23156)
