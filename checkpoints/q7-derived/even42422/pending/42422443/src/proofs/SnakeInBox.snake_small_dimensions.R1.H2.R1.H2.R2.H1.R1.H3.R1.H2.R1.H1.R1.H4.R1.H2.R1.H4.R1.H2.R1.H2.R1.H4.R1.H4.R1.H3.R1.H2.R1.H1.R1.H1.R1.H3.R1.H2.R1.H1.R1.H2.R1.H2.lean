import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 103359999082532) (lf 57349)) (node (lf 57728185999399) (lf 9150341751067296202780) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858267791) (lf 6376062984) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 1098959680723648520) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 878301993364799516) (lf 107764085456946) (lf 13624270987)) (node (lf 855780147877691534) (lf 105564391079976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1564708) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 801717702841630732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295474325) (lf 1116988376039227438) (lf 8560136024794692288562) (lf 14295474325)) (node (lf 66524816023593) (lf 116559910174766) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 13557555274) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 8707773006888699510796) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 1080977173353726030) (lf 9002920942854914785348) (lf 221199)) (node (lf 11806492703664705601568) (lf 8855446067257749012544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465768) (lf 1044943972181000255) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506487) (lf 882786896731209748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3408249) (lf 945866977925742628) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 8264979100320919928860) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7584096337) (lf 765688908842614796) (lf 7584096337) (lf 7584096337)) (node (lf 66528305913909) (lf 936839987327189000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 94567463469188) (lf 1080953531236483100) (lf 107764756545596) (lf 94567463469188)) (node (lf 31339638579237) (lf 8855392010868080934952) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 114355585286180) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056437) (lf 7305676342096147333132) (lf 2056437) (lf 2056437))) (node (node (lf 12416458901) (lf 12215148598) (lf 8560136028093227171896) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 963875879145439284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 15839518828) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 846758097832935444) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 1080987066810892384) (lf 8707809069770579001418) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 123159932829786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 945870283775557712) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1044916484390453268) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 107213926793232) (lf 97867675353126) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8855392004271011168284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1044912086343737356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 1098976173398310920) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728588) (lf 1116985077504344104) (lf 114362497499206) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 963864884029063212) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101288605) (lf 1004410480183771174) (lf 15101288605) (lf 15101288605)) (node (lf 1056891) (lf 8560090967907697573900) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 9002956965054864048184) (lf 12550627475)) (node (lf 35738222026781) (lf 1008922871206674484) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611204) (lf 1098983324385181746) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 101165002326036) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 1116985074618007568) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 122607492390962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 129749620613208) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 846770192460890148) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740061023700435124228) (lf 117660831105040) (lf 9003074048749571244070) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 783718697629237288) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610181) (lf 882786897200971796) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077785) (lf 115454627168264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 14093582418) (lf 14161207443)) (node (lf 135801968320663) (lf 119858310889516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 1062954526829281322) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7305793435686459179020) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 13826023502) (lf 945859281747066940) (lf 10537361549)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642281) (lf 1098983325056270396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 7748434233061047418900) (lf 3162411) (lf 3162411))) (node (node (lf 100617059377319) (lf 954868679756480528) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432397) (lf 105015708942344) (lf 5436432397) (lf 5436432397)) (node (lf 132507192107241) (lf 1044912086343319560) (lf 132507192107241) (lf 132507192107241)) (node (lf 3318163) (lf 891810587452260388) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 891820483057057828) (lf 155659)) (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 127550328922120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 97859890610184) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 10940022812) (lf 129754318340146) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 9150449844055423057960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 122607492284452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 891789696731217932) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 1597492) (lf 9002920932959310135346) (lf 3691175955)) (node (lf 12416639145) (lf 864791188308672564) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 13959422032) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8707800028486463782924) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1008922877850550356) (lf 8707809066472044118084) (lf 1319055)) (node (lf 9445602264933595545760) (lf 123159127523406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 1062972120894373958) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 8560181044298291658772) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1044949469739221028) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 7896071240443822080028) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353743) (lf 846753702135431180) (lf 132506252353743) (lf 132506252353743)) (node (lf 112434528969722038816768052) (lf 1044928579017981960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 783718705078321192) (lf 115461338054716) (lf 1171471)) (node (lf 64325524299827) (lf 9150548923247225389096) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 12818513956) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 101164465455116) (lf 2056381) (lf 2056381))) (node (node (lf 12349259924) (lf 1008906383028650038) (lf 7453367412465659838520) (lf 12349259924)) (node (lf 138001394393259) (lf 13825065012) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 936830091722522644) (lf 3522833) (lf 3522833))) (node (node (lf 6509830173) (lf 756690501989793808) (lf 9003074068540780544074) (lf 6509830173)) (node (lf 125357547602052) (lf 136354475212896) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177963) (lf 122609505861712) (lf 16175177963) (lf 16175177963)) (node (lf 3260743) (lf 9003056024455457079316) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 13086654480) (lf 108862791794726) (lf 1105927)) (node (lf 59926403964965) (lf 774711498374479912) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 1098983321835044876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 1044938474622779400) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 107213926858796) (lf 129755660517446) (lf 1543675923)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 15101239453) (lf 122606687289382) (lf 15101239453) (lf 15101239453)) (node (lf 115457138689183988937637950) (lf 7453313345080875483148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 9003074058645175894072) (lf 1286173)) (node (lf 35738221977645) (lf 1080987063388209204) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986798663) (lf 1004417078461595704) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 111060607123476) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 11543085072) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 81370235961352) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 1062977068226936936) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 12616957988) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1188972292932182022) (lf 123158389325840) (lf 114360618450986) (lf 1188972292932182022)) (node (lf 1062952877763674252) (lf 11274715176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308436063486509076) (lf 945837291984273428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 113643749955258445950943288) (lf 1099005860212703240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 95668450787374) (lf 15838576728) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7896161321232462676012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 12819251250) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 882782498684698636) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813397) (lf 14362632278) (lf 1062952873400926268) (lf 10805813397)) (node (lf 532543) (lf 123157785346106) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 945863680263340100) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375405) (lf 9002812830075578630164) (lf 3375405) (lf 3375405))) (node (node (lf 100617059360903) (lf 14630469648) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529797) (lf 107758515421192) (lf 7315529797) (lf 7315529797)) (node (lf 132507057856721) (lf 747678904554258440) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473761) (lf 97862440861732) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1062957271447273508) (lf 1204357)) (node (lf 12349415590) (lf 10469408796) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092016033906830) (lf 134153237331976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 114354578292744) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 954848888546943004) (lf 108863999754296) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 119858042454056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 107764957872164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056411) (lf 1044912086343516172) (lf 2056411) (lf 2056411))) (node (node (lf 1499287) (lf 116561319460916) (lf 1098976173398622258) (lf 1499287)) (node (lf 16711688377) (lf 1008906378532012084) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 1564760) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 9002956940865608237068) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 9003074065242245660740) (lf 1269903)) (node (lf 581699) (lf 119860995244116) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1004418179181199434) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 909808494495481876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 1062964968028782628) (lf 2483101701)) (node (lf 129204227498123) (lf 116558702215196) (lf 129204227498123) (lf 129204227498123)) (node (lf 131956429430990) (lf 909832137485139980) (lf 131956429430990) (lf 131956429430990)) (node (lf 136905641320661) (lf 12616957960) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 134153036005436) (lf 11745222795)) (node (lf 33538930286629) (lf 783720896652492844) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569931) (lf 127550328922148) (lf 14698569931) (lf 14698569931)) (node (lf 2105581) (lf 111060070252556) (lf 2105581) (lf 2105581))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 8707746009480191049784) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 15033172020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 1062930883167944724) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 954848888546885648) (lf 1099008059235991640) (lf 1319069)) (node (lf 12027664488512300269574) (lf 8043744299713359953998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057823917) (lf 1044950575089516626) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244363) (lf 828753594659684388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 107214866432016) (lf 127554489745446) (lf 4764803079)) (node (lf 33538124849165) (lf 94569274638376) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 860280997248581652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 107758045659144) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570224147) (lf 927836092177694764) (lf 127556905664586) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 102266124582956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 14966669354) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 9002839847275296391180) (lf 2105567) (lf 2105567))) (node (node (lf 10478020867438799962132) (lf 954868679756480547) (lf 882808886963765308) (lf 10478020867438799962132)) (node (lf 11658630518499585720364) (lf 9150449851752004452406) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15638257863) (lf 1062972119954849848) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 127553281785876) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 1080958476085461008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 14965571592) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 13959299108) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033271307) (lf 756694358065217564) (lf 6789203553321033809962) (lf 5033271307)) (node (lf 25841409253391) (lf 1080956277062271016) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 1044916484390510612) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 7305577262904345001996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981046450943836164) (lf 864786796906020910) (lf 134156257230956) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 8043744281021662281772) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101206689) (lf 12617244732) (lf 15101206689) (lf 15101206689)) (node (lf 8657969217) (lf 7453376395475658784780) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 15033983072) (lf 7453376426261984362564) (lf 103914386137229)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 1062957277017636932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 7231970434992514236436) (lf 3506479) (lf 3506479))) (node (node (lf 8486285992611741450374) (lf 954876376337989648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 111063492804616) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 828743699054886920) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3162467) (lf 846777889042399268) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 108857557303332) (lf 1204359)) (node (lf 127555698237606) (lf 7822239228152575868956) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436465169) (lf 76972189581324) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 134148203511816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 981874339434151964) (lf 12348751928) (lf 95118293049483)) (node (lf 1089971177395601554) (lf 8265069178910537269288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 122608834625572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 6936723446222775697420) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 131952334995508) (lf 7305757431078695960632) (lf 12282159239)) (node (lf 33539064487979) (lf 1008908577555300404) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 15570108511) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 9003056020057410568204) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 1008926176385433690) (lf 9003056051943247773766) (lf 1564823)) (node (lf 1630403) (lf 119861129461846) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 1062960575552520266) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 8707800032884510294036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 89620666875920) (lf 134148203937828) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 131951865233436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 945832893937762316) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 720904) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892968591) (lf 963877533915988008) (lf 13154058308) (lf 13892968591)) (node (lf 64325255864357) (lf 864785690750517292) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698504347) (lf 134153237332004) (lf 14698504347) (lf 14698504347)) (node (lf 16443613373) (lf 129751768203276) (lf 16443613373) (lf 16443613373))) (node (node (lf 10537361555) (lf 954865386523361338) (lf 7748542339243313807416) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1008919572671742004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 122607492595762) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 8707610881700160389140) (lf 3473693) (lf 3473693))) (node (node (lf 1843361) (lf 927833887449874448) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 8855446078252865290324) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1062972121699680338) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 1044926379994693668) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 113260637044752) (lf 8560136018197622521894) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 8043555127638289121320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972369429) (lf 14966489108) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 1044946171204288520) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 963864889196724268) (lf 13959364688) (lf 10403094675)) (node (lf 135802102669491) (lf 9150449846254446313516) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 105014769680426) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 7748479264659274694668) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 1008911880586788928) (lf 7748524327043827548220) (lf 86322065875085)) (node (lf 103916399599773) (lf 131953610063926) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781959) (lf 936852082962071612) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 6936777493816350752788) (lf 3227943) (lf 3227943))) (node (node (lf 30239724216359) (lf 131948911951888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 778248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312605488510992464) (lf 882782497342062600) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359067) (lf 15838576676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10403029131) (lf 783715955829489692) (lf 8560235099588448108586) (lf 10403029131)) (node (lf 96218744414351) (lf 8264961092519480180776) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 1099000914557960212) (lf 14295802005) (lf 14295802005)) (node (lf 136905641238713) (lf 9002677717688710758412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645553156100) (lf 981880387217866798) (lf 8707691962986127622194) (lf 10182981059645553156100)) (node (lf 66524279136297) (lf 9150593961442522431532) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 14966882372) (lf 876647) (lf 876647)) (node (lf 2105569) (lf 9002902897670079692812) (lf 2105569) (lf 2105569))) (node (node (lf 6936696433977169445004) (lf 954876383787122766) (lf 7674755369545411149892) (lf 6936696433977169445004)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 945864779774967878) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375413) (lf 8707709960891962720276) (lf 3375413) (lf 3375413))) (node (node (lf 31338833174565) (lf 6346436651858344083484) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 115461539381256) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586640) (lf 945837291111350280) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3309923) (lf 1044936275599491108) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 1044938474622779428) (lf 155653)) (node (lf 57727112241161) (lf 774704901304713244) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 14965997576) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 91262015537160) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 114361155321906) (lf 11476885643)) (node (lf 1071961176664260774) (lf 7822284270745919422504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 778276) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 828739301008506892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295408773) (lf 1116999921649516590) (lf 9002857882564526833714) (lf 14295408773)) (node (lf 106115288719529) (lf 123156980039726) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 13556768842) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 9002920912068589207564) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 1117005970372755534) (lf 936856480538820676) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 9150593972437638709312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621449384) (lf 1044943978019749958) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3424633) (lf 111056580591652) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 12818939916) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087124272316500) (lf 1044926379994693640) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 94568470126730) (lf 1080971123422527516) (lf 108864268189756) (lf 94568470126730)) (node (lf 64325255864371) (lf 9150539916047970631720) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900407449987498068) (lf 115461539381284) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846332093) (lf 7748398199865981878284) (lf 16846332093) (lf 16846332093))) (node (node (lf 101165808402580) (lf 13087719478) (lf 8707709980683172020280) (lf 101165808402580)) (node (lf 103916399648939) (lf 981890277923356724) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 16376127604) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 882786895388770324) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 9002956974950468698186) (lf 1318945)) (node (lf 125908377182341) (lf 131956025983066) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584194667) (lf 945870277333106768) (lf 7584194667) (lf 7584194667)) (node (lf 3342661) (lf 1062930883168370708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 95668450738192) (lf 101166210285606) (lf 13221601413)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 1044912086343999500) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 846777889042399240) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728584) (lf 1116999921246863400) (lf 115462009143366) (lf 10035389081661512728584)) (node (lf 64324987297813) (lf 981879282806980652) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794261) (lf 1004411579695415334) (lf 1794261) (lf 1794261)) (node (lf 1056879) (lf 9002812825677532119052) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 1044936275599753272) (lf 12550627467)) (node (lf 33539064504365) (lf 1080980466318344244) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 103364025614356) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 94561490010128) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 105012755791880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 129757338239064) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 936842186350477348) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188959098322862084) (lf 119857706909712) (lf 101166478721066) (lf 1188959098322862084)) (node (lf 103365704237196) (lf 95668786282536) (lf 103365704237196) (lf 103365704237196)) (node (lf 48933972254741) (lf 891794096455729172) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077753) (lf 1044950569250865160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1008913530458210348) (lf 129756465823826) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1062942977796333610) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 7453367388276404027404) (lf 1958111) (lf 1958111))) (node (node (lf 12684861595) (lf 14227767331) (lf 8560235109484052758588) (lf 12684861595)) (node (lf 12953559197) (lf 7822284280641524072506) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040680) (lf 891820484734795844) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 801722103438393364) (lf 3244331) (lf 3244331))) (node (node (lf 96218610196615) (lf 13825064976) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315480645) (lf 105015977410568) (lf 7315480645) (lf 7315480645)) (node (lf 132507192107217) (lf 1062926485121237000) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375457) (lf 909824986230177828) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 909834881834975268) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 7895981168451274506268) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 129755190755336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 101158828146696) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 13087506460) (lf 134152364916786) (lf 1155085)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 909804095509135372) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 113262784528436) (lf 9002947954557074407474) (lf 5838921751)) (node (lf 136901614297257) (lf 12214255668) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 14094426194) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 945832893468000268) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 1080980471888609364) (lf 9002956971651933814852) (lf 1564833)) (node (lf 1153027620231151776) (lf 131955220676686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 1098987173548294214) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1098992666072973348) (lf 1089541)) (node (lf 129204361732267) (lf 8265006121918684200988) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429430990) (lf 1004406080392364044) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724904574675183108148) (lf 1098971775351734280) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3154255887) (lf 92369915904040) (lf 12617187388) (lf 3154255887)) (node (lf 29140480991253) (lf 8855446054063609479208) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287405265141786) (lf 6376063012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248985325) (lf 103363488743436) (lf 17248985325) (lf 17248985325))) (node (node (lf 12349341846) (lf 1080963977066709046) (lf 7674728341350577111096) (lf 12349341846)) (node (lf 102816351084699) (lf 14227767348) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 882803389875388466) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 945837291111481364) (lf 3178773) (lf 3178773))) (node (node (lf 4362346513) (lf 85765396856848) (lf 8707809073069113884752) (lf 4362346513)) (node (lf 1026937276495052932) (lf 136355548954736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873069) (lf 1062963868517261392) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 9003074038853966594068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 100066497314832) (lf 114360350015526) (lf 1006706695)) (node (lf 33538124898317) (lf 6715389554328785485864) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 105013292859412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 1098981670956531720) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 819749701120606252) (lf 134153707094086) (lf 1812111379)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843357) (lf 1062972118746890278) (lf 1843357) (lf 1843357)) (node (lf 2105595) (lf 7674674273965792755724) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 12886237248) (lf 7305793462074738245692) (lf 33537050976269)) (node (lf 35738221977629) (lf 105565330604086) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1004418177973239864) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 114359142055956) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 954857684640038928) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181393995) (lf 122605478772744) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 1062977062656868447) (lf 16040943791) (lf 16040943791)) (node (lf 3391829) (lf 13153894436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188972292932182020) (lf 131952334995472) (lf 11409227818) (lf 1188972292932182020)) (node (lf 1062952877763674252) (lf 954855485616848936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916741) (lf 1004418175557320724) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445950812216) (lf 1099008059235991560) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 107214061076526) (lf 16375513176) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450596896) (lf 14966734898) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 8560172032700990390284) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638221) (lf 14362894422) (lf 1098981670956761148) (lf 103914654638221)) (node (lf 516155) (lf 131953878499386) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 107758515585092) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325))) (node (node (lf 127005875364007) (lf 15033171984) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383245) (lf 122608700391432) (lf 5436383245) (lf 5436383245)) (node (lf 141303419347153) (lf 765693303332175880) (lf 141303419347153) (lf 141303419347153)) (node (lf 3490145) (lf 1044932977064558628) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1098986069003108388) (lf 1335429)) (node (lf 127555698237606) (lf 954848888547082268) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712209) (lf 134155384815624) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 5905874952) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 954848888547205148) (lf 111063023042616) (lf 1946296333)) (node (lf 133603213631667) (lf 123156577386536) (lf 133603213631667) (lf 133603213631667)) (node (lf 999917328870719638) (lf 107758515421220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056379) (lf 1062926485121433612) (lf 2056379) (lf 2056379))) (node (node (lf 1761431) (lf 117660831105076) (lf 9003056040948131495986) (lf 1761431)) (node (lf 16711622825) (lf 864793387331960884) (lf 16711622825) (lf 16711622825)) (node (lf 1925315) (lf 778328) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 1044912086343942156) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 8707773038774536716358) (lf 1564827)) (node (lf 614467) (lf 123159530176596) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 111057050468426) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 8707773011286746021908) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1098993765584617508) (lf 4630585349)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430990) (lf 909804096918732812) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662549) (lf 13153894408) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892706443) (lf 11275624488) (lf 111063828348996) (lf 13892706443)) (node (lf 33538930286613) (lf 95669054717996) (lf 33538930286613) (lf 33538930286613)) (node (lf 16846119123) (lf 129755190755364) (lf 16846119123) (lf 16846119123)) (node (lf 17248919741) (lf 114358605185036) (lf 17248919741) (lf 17248919741))) (node (node (lf 6107144219) (lf 12483584058) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 16107044916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 1004418177570586674) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 1098959680723779604) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 774711497837576208) (lf 9003074085033454960744) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9150666037728258162766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177901) (lf 1044950569250971730) (lf 16175177901) (lf 16175177901)) (node (lf 3342667) (lf 846767993437601828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 105564055535632) (lf 129753513033766) (lf 4765048839)) (node (lf 59927477723173) (lf 7600833269868454576168) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 765693306889125908) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 1062957271447273480) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 927848737165393964) (lf 129755928952906) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 7822257251347178405932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 860290894329774122) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 7231970430594467725324) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962124) (lf 954868685058244672) (lf 8707746011679214305340) (lf 10478020867438799962124)) (node (lf 106115557187757) (lf 116560447045686) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638257831) (lf 1098983324787834936) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 129752305074196) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414891845003001860) (lf 426000) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053962173398212802) (lf 122606686879752) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 666609712007053320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 14093533220) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885902347) (lf 878294296783290396) (lf 8560136020396645777450) (lf 2885902347)) (node (lf 61026049810471) (lf 7084369471799921393704) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 1062954525352886292) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 7748299120674179547148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645553156114) (lf 13087653934) (lf 6936804531906789441586) (lf 10182981059645553156114)) (node (lf 66524279136309) (lf 8265105209906579554348) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564843680) (lf 14966816828) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657838145) (lf 7748524300655548481548) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312397) (lf 16107724912) (lf 7748524331441874059332) (lf 10537312397)) (node (lf 1564859) (lf 117660629778496) (lf 1564859) (lf 1564859)) (node (lf 132506789388457) (lf 1062957271447494724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162419) (lf 7674692292762348781588) (lf 3162419) (lf 3162419))) (node (node (lf 8486322021408760414342) (lf 1008922871206674448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 111057050353672) (lf 61028197556295) (lf 61028197556295)) (node (lf 1085498367919587536) (lf 846758097832804360) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3195235) (lf 909828284765110308) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1044943972181000228) (lf 1335431)) (node (lf 15570763945) (lf 7084387479601361141788) (lf 15570763945) (lf 15570763945)) (node (lf 62128917192783) (lf 122604942032908) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 11140382728) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 981891931620196380) (lf 127555697705016) (lf 95118293049477)) (node (lf 1089973376418857106) (lf 8855364989270316662824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 111063492804644) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250171) (lf 9002758782482003574796) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 837769597188259894) (lf 7674692312553558081592) (lf 14429642887)) (node (lf 32439015923739) (lf 1080966172666970164) (lf 32439015923739) (lf 32439015923739)) (node (lf 1597603) (lf 15571083368) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 9003074034455920082956) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 1080983768276009050) (lf 7748569370736682729546) (lf 1826967)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1062960569982378058) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 9002947938064399990804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 107212852920336) (lf 1099005860212703268) (lf 2483200005)) (node (lf 8633913991695816810658) (lf 136349911810076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 1004418175020449804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547861) (lf 15570108424) (lf 16443547861) (lf 16443547861))) (node (node (lf 927837190347636870) (lf 1008898686447255592) (lf 127556503011396) (lf 927837190347636870)) (node (lf 64325255864341) (lf 11543150636) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007229) (lf 134149814779916) (lf 2007229) (lf 2007229))) (node (node (lf 10537361547) (lf 954870335869190202) (lf 8707773031077955321912) (lf 10537361547)) (node (lf 1548349) (lf 1080977167783411764) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 1044940128856637490) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 93468420816916) (lf 3490077) (lf 3490077))) (node (node (lf 15101075617) (lf 954855485616750608) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575865442498) (lf 8265123247394833252438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 1098993770618060882) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 1062940778772611108) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 113262784528400) (lf 8560172046994641551398) (lf 13355901063)) (node (lf 103915460059277) (lf 8264916056523206393896) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 1004400583371014164) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 1062960569982205960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 963877534184423468) (lf 127557308317776) (lf 12013707411)) (node (lf 101717107859607) (lf 113261241024556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 122606955724842) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 846753701665669132) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186389) (lf 1080969474624847936) (lf 7748542341442337062972) (lf 103914386186389)) (node (lf 12685107373) (lf 136351656640566) (lf 12685107373) (lf 12685107373)) (node (lf 16577781927) (lf 122608163684412) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 12214255632) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 1826824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 891789696731021320) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3391835) (lf 16375513124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476770955) (lf 878297595318222876) (lf 9003074050948594499626) (lf 11476770955)) (node (lf 131403384971431) (lf 9150404808059149271080) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 122606686879780) (lf 16443416725) (lf 16443416725)) (node (lf 141303956185273) (lf 747674506507878412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 1008901984982138926) (lf 9002839868166017318962) (lf 10537312403)) (node (lf 35737953542185) (lf 11677368366) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 13289119814) (lf 942183) (lf 942183)) (node (lf 2105537) (lf 7674755338759085572108) (lf 2105537) (lf 2105537))) (node (node (lf 270363) (lf 963883583041880142) (lf 7748542345840383574084) (lf 270363)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9150666052579048063144) (lf 108864469663814) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 9002857866071852417044) (lf 3391797) (lf 3391797))) (node (node (lf 22542605918217) (lf 756690502795198492) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 115455096930312) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 81369766199304) (lf 1990771) (lf 1990771)) (node (lf 3342691) (lf 1062950674377408548) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 1062952873400696868) (lf 90119)) (node (lf 31338833158153) (lf 6862963500321660567580) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 127550328659976) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 93461307228168) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 878304192388087836) (lf 11946098738) (lf 13624369291)) (node (lf 1071961176664260750) (lf 7896071247040891846696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 1826852) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 846753699786424332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 102265520603188) (lf 9002893911361545863218) (lf 954848892909928580)) (node (lf 12953526455) (lf 131953073193006) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 14966931530) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 7748569336651822268428) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 963886881576763476) (lf 8707800059272789360708) (lf 1319067)) (node (lf 869299194305118368) (lf 116562057658446) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 1044943972181205062) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 7453376399873705295892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1062960569982205988) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 105563585773596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965201) (lf 9396019212) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316468) (lf 1098969576328445960) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 774704907278172292) (lf 1116999920441557020) (lf 111063291478076) (lf 774704907278172292)) (node (lf 33538661834789) (lf 8265105207707556298792) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549291054346977364) (lf 115455096930340) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056429) (lf 9002776796880513089548) (lf 2056429) (lf 2056429))) (node (node (lf 10738647188) (lf 963877534855512118) (lf 9002857885863061717048) (lf 10738647188)) (node (lf 138001394393267) (lf 1008911876090232884) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 16375513183) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 891794094777729044) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 1117015865977405536) (lf 1062960569982320714) (lf 2214830097)) (node (lf 125358554259650) (lf 136354072559706) (lf 125358554259650) (lf 125358554259650)) (node (lf 7584194605) (lf 1004418179583852624) (lf 7584194605) (lf 7584194605)) (node (lf 3162439) (lf 1098959680724205588) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 107214061027344) (lf 103365233573926) (lf 13221666949)) (node (lf 33538124898341) (lf 8855401011470265925660) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 1062954524816015372) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896951) (lf 1044936275599491080) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512712200) (lf 783720904101576748) (lf 13288276038) (lf 10035389081661512712200)) (node (lf 93091568025198314593337380) (lf 1008900880973856812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794205) (lf 1004413778718703654) (lf 1794205) (lf 1794205)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1080966176089964602) (lf 1062950674377670712) (lf 14698373275)) (node (lf 33539064504349) (lf 1008923970718318644) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 882806688410271800) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 837764092583575568) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 76972189384712) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 134153237332056) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 11945787428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061023700435124228) (lf 119859854393360) (lf 103365502009386) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 837761893560385576) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610133) (lf 909808494965243924) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 129749620555784) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 1080958479508570156) (lf 134154512400466) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662480) (lf 1062972119015325738) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1958079) (lf 7674728317161321299980) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 14228414548) (lf 9002956967253887303740) (lf 88521223348365)) (node (lf 12684992669) (lf 8265006138411358617658) (lf 12684992669) (lf 12684992669)) (node (lf 13282196222757368004648) (lf 909834883244310596) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 8560090972305744085012) (lf 3309867) (lf 3309867))) (node (node (lf 127005338443943) (lf 14227767312) (lf 127005338443943) (lf 127005338443943)) (node (lf 5033730061) (lf 122608163454984) (lf 5033730061) (lf 5033730061)) (node (lf 132507192074449) (lf 1098955282677071880) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408225) (lf 936846584397053988) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 945863679390810148) (lf 1106053)) (node (lf 10920940896786378440740) (lf 837755296490618908) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8781650092566125297806) (lf 129749620613128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 103358119837704) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 927831143905607708) (lf 103366441533496) (lf 15944059559947)) (node (lf 32439284441139) (lf 116559507521576) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 105015977410596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 945832893064970252) (lf 2056435) (lf 2056435))) (node (node (lf 1237139) (lf 116553870114851) (lf 8560235103986494619698) (lf 1237139)) (node (lf 16711622839) (lf 954863182198259764) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 14093639762) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 8560235083095773691916) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 1117009268907638868) (lf 1062957271447437380) (lf 1826977)) (node (lf 1153027620231119008) (lf 136353267253326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 936859779543466058) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 9002902902068126203924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 115454627168292) (lf 872488965)) (node (lf 102815948431499) (lf 8855301932278463594524) (lf 102815948431499) (lf 102815948431499)) (node (lf 15034097870) (lf 882810539720867852) (lf 15034097870) (lf 15034097870)) (node (lf 13724918087123332661300) (lf 11945787400) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5301739535) (lf 819747502097350696) (lf 127555966140476) (lf 5301739535)) (node (lf 64324987412517) (lf 9150593959243499175976) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844703002650) (lf 14965997604) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105589) (lf 107761535320076) (lf 2105589) (lf 2105589))) (node (node (lf 12349341844) (lf 1116992774085738550) (lf 7748515317645549535288) (lf 12349341844)) (node (lf 138001260109995) (lf 14362001460) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 81369766330388) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 837755296490422288) (lf 1062977062656868440) (lf 6509830161)) (node (lf 1630279) (lf 8265096221399022469198) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 1098992671106433104) (lf 15906726061) (lf 15906726061)) (node (lf 3342663) (lf 765703198936973348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 107214597963792) (lf 115459861659686) (lf 1543577607)) (node (lf 59927477723179) (lf 6862963506918730334248) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 81370236092436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 909834881834975240) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 837764099630121004) (lf 114362765934666) (lf 3422724115)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745053) (lf 12819185706) (lf 1745053) (lf 1745053)) (node (lf 2105591) (lf 7748461250260765179916) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 13087801408) (lf 7453367414664683094076) (lf 85835946946058649289785356)) (node (lf 35738221912093) (lf 7822284278442500816950) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 105015709204536) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 115458653700116) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 981879282806915088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 12818087944) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 1099005865245966440) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 13288128548) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 131954482479120) (lf 127554758180906) (lf 1138699)) (node (lf 129754989961356) (lf 963862685005807656) (lf 129754989961356) (lf 129754989961356)) (node (lf 16443416787) (lf 81370236518420) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445145505848) (lf 666609713080860684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 819750800632234030) (lf 129757942218856) (lf 46732801187861)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 106390194929471083827036192) (lf 12819300408) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034753) (lf 8707745985290935238668) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813389) (lf 14631329882) (lf 9003056046445689634876) (lf 10805813389)) (node (lf 516151) (lf 8265123232001670463546) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 122608700555332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 7748461254658811691028) (lf 3359023) (lf 3359023))) (node (node (lf 6715398561535624495238) (lf 16107044880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529741) (lf 108864469516296) (lf 7315529741) (lf 7315529741)) (node (lf 141303419314385) (lf 9932275720) (lf 141303419314385) (lf 141303419314385)) (node (lf 3514795) (lf 1062947375842476068) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 909835981346619428) (lf 1597573)) (node (lf 15570641062) (lf 1008892084880834588) (lf 15570641062) (lf 15570641062)) (node (lf 6510223439) (lf 666609717040283660) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 127550328438792) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020038157) (lf 954870333855924252) (lf 114361557975096) (lf 3020038157)) (node (lf 837769598262853778) (lf 131952670539816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 122608700391460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 1098955282677268492) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 123156241842228) (lf 9003074055346641010738) (lf 12282159251)) (node (lf 1116998273120780456) (lf 12482723892) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925283) (lf 1826904) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1062926485121859596) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 1117010368419266646) (lf 9002920943954426413126) (lf 1826971)) (node (lf 680003) (lf 131955623329876) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 122609103208522) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9002920916466635718676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 127550328864804) (lf 1409392645)) (node (lf 129205167055019) (lf 119857237147676) (lf 129205167055019) (lf 129205167055019)) (node (lf 16107962577) (lf 936825694683004940) (lf 16107962577) (lf 16107962577)) (node (lf 16712114405) (lf 13959299080) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 11274838056) (lf 114362363281476) (lf 11745222791)) (node (lf 64325524332597) (lf 819749693805723692) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698569883) (lf 129749620613156) (lf 14698569883) (lf 14698569883)) (node (lf 2105533) (lf 9395961868) (lf 2105533) (lf 2105533))) (node (node (lf 3959644179) (lf 13087752250) (lf 7453376419664914595896) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 16643981364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 105015306551346) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 91269397528596) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 92362466721808) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 8265105231896812109908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 1062964973599031378) (lf 15906676909) (lf 15906676909)) (node (lf 3359055) (lf 909818389160312868) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 1335312) (lf 134151559610406) (lf 11208351879)) (node (lf 59926403915789) (lf 7822194198753371848744) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369477) (lf 12819005460) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 1062958370958917640) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 954857689941966892) (lf 134153975529546) (lf 5570453523)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 7305757406889440149516) (lf 2056439) (lf 2056439))) (node (node (lf 10478020865789331144716) (lf 954868679756505152) (lf 9002893916859104002108) (lf 10478020865789331144716)) (node (lf 106115557187741) (lf 117659958689846) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 134150351650836) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044026257412) (lf 116553870114832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 981897982089117834) (lf 105014769303560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 76968229961736) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 720932) (lf 3293529) (lf 3293529)))) (node (node (node (lf 5033517067) (lf 774708756574732316) (lf 8707709972986590625834) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 100066832859176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319253) (lf 1062930883168428052) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283625) (lf 666609716570521612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645083369476) (lf 954858789453594670) (lf 7231952437086679138354) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 9150548925446248644652) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 13154902084) (lf 843877) (lf 843877)) (node (lf 2105593) (lf 8560181039900245147660) (lf 2105593) (lf 2105593))) (node (node (lf 12684861589) (lf 16644333688) (lf 8707755023276515573828) (lf 12684861589)) (node (lf 1564855) (lf 119859653066816) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 1098986074036666436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227955) (lf 7748479269057321205780) (lf 3227955) (lf 3227955))) (node (node (lf 8486322024707295297670) (lf 1080980466318344208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 114362027737096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731837136) (lf 882786895388639240) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3228003) (lf 936849882931986468) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1062958370958917668) (lf 1597575)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306159701) (lf 828753594659684360) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 774704907278172292) (lf 1008895937198424092) (lf 129754720993336) (lf 774704907278172292)) (node (lf 8929061901273685835922) (lf 7896161319033439420456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 111057050353700) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 878304194132918326) (lf 7748479288848530505784) (lf 14429905047)) (node (lf 67623924949035) (lf 12885426228) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 15839256684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 9932406804) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1080983770423492698) (lf 936859779073704010) (lf 1564815)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1098989372571549770) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 945837291514511380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 92369915805712) (lf 1099008059235991588) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 7822347314543632957468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 76972190007308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 15838576648) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44531361882121) (lf 1008913530189774888) (lf 129755526299716) (lf 44531361882121)) (node (lf 33538661720085) (lf 927836086473228332) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101288661) (lf 12819152934) (lf 15101288661) (lf 15101288661)) (node (lf 1941693) (lf 6789203536828359393292) (lf 1941693) (lf 1941693))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 8707800052675719594040) (lf 12550643867)) (node (lf 35738222026805) (lf 963886874261880884) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 1062947375842844722) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8707628896098669903892) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 963862685005709328) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 8855419057754612645974) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 1099000918718709842) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 11408850980) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 116559171977232) (lf 8560226090190170095654) (lf 13356032135)) (node (lf 130304812884139) (lf 8855211866882985787432) (lf 130304812884139) (lf 130304812884139)) (node (lf 46734814781461) (lf 1004406080929234964) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1098989367538040840) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 981879287706239020) (lf 129756331606096) (lf 14161191059)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1044940128319766570) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8707709956493916209164) (lf 2023663) (lf 2023663))) (node (node (lf 10537361557) (lf 1116998271643877440) (lf 8707773033276978577468) (lf 10537361557)) (node (lf 12685107357) (lf 9150539923744552026166) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 1062954528037240892) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 7453286327881157722132) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 954865381221548048) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 105015306240008) (lf 5436432453) (lf 5436432453)) (node (lf 13577380161132323209296) (lf 909804095508938760) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3473755) (lf 828760191729549348) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13624254603) (lf 89620667072540) (lf 101167015591986) (lf 13624254603)) (node (lf 131403384971407) (lf 102265856147496) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 105014769303588) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284712) (lf 765688905285795852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408787) (lf 1008913530592428078) (lf 7674692309255023198258) (lf 14295408787)) (node (lf 66524816023605) (lf 105564793733166) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 13288333382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 7748542315054057996300) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1008919577168183374) (lf 909834882774548548) (lf 270351)) (node (lf 11806492703664705601592) (lf 7822347334334842257472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1080992019110461608) (lf 108858027212870) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241189) (lf 7084306414808068325404) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 122609640030216) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986913395) (lf 1044916484389896200) (lf 7986913395) (lf 7986913395)) (node (lf 3178857) (lf 1098979471933243428) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 1098981670956531748) (lf 155655)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 127556167467016) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 294920) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 864780749122306076) (lf 127555295051826) (lf 13624500363)) (node (lf 1071961176664227982) (lf 8265006128515753967656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 105015306240036) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180968632) (lf 882782497342259212) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 105564055535668) (lf 9002902918560800620594) (lf 1237015)) (node (lf 136902151184567) (lf 837769590141796404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 13960208464) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 936825694213242892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319063) (lf 981901280086278228) (lf 945863679793578052) (lf 1319063)) (node (lf 1153027620231151800) (lf 117661569302606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 1062958370959122502) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 891794095985967124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1098989367538040868) (lf 1597587)) (node (lf 102816082665643) (lf 7822284264148849655836) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192721) (lf 1004400582834143244) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272185396) (lf 11408850952) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 94568470126724) (lf 774711505823563816) (lf 114361826410556) (lf 94568470126724)) (node (lf 33538661834773) (lf 8855401018067335692328) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248486510676) (lf 122609640030244) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846266557) (lf 97865930522636) (lf 16846266557) (lf 16846266557))) (node (node (lf 101165808402580) (lf 981891933365026870) (lf 7305793459875714990136) (lf 101165808402580)) (node (lf 103916399583387) (lf 1080969471201902644) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258149) (lf 16376389748) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 909808493555646484) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 1117024659922944112) (lf 1098989367538155594) (lf 4362346525)) (node (lf 116561454579844) (lf 131956428636256) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429734148749317144620) (lf 114355585351760) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211591) (lf 8707908119275567382548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107762072780933) (lf 10939170832) (lf 107763280150566) (lf 107762072780933)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1098979471933243400) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 94568939159596) (lf 127556637229126) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1080958476085526572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843413) (lf 1004418176765280294) (lf 1843413) (lf 1843413)) (node (lf 1007679) (lf 7305739392490930634764) (lf 1007679) (lf 1007679))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 8707908139066776682552) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1008926169741606964) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 936853738202202168) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 108861583835156) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 864785690750451728) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 122604941836296) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 134155384815704) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 12348489764) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1188972292462395396) (lf 123156241842192) (lf 107763548586026) (lf 1188972292462395396)) (node (lf 129753983303820) (lf 864783491727261736) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 936830092729516052) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 1062977062656868360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 1116987276527599660) (lf 15570108504) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 136350985551916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738332016672) (lf 1098983323848310826) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638229) (lf 14228676692) (lf 1044938474623008828) (lf 103914654638229)) (node (lf 864795044787617948) (lf 8855301948771138011194) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282196226605860044840) (lf 936856481008582724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326251) (lf 8707664924895688933396) (lf 3326251) (lf 3326251))) (node (node (lf 100616656707719) (lf 14362001424) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480589) (lf 107764957872136) (lf 7315480589) (lf 7315480589)) (node (lf 141303419347177) (lf 81366276538376) (lf 141303419347177) (lf 141303419347177)) (node (lf 3440993) (lf 945853783786012708) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 107758045659172) (lf 1138821)) (node (lf 128105521160359) (lf 864776894657495068) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125265038) (lf 129757338238984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 111055640756232) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946263563) (lf 927848736091652124) (lf 107764488110136) (lf 1946263563)) (node (lf 92487031301390908245950482) (lf 117659019165736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 103360468844580) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 76971719819276) (lf 2056427) (lf 2056427))) (node (node (lf 1237127) (lf 116553870237748) (lf 9002956961756329164850) (lf 1237127)) (node (lf 12953526441) (lf 963870381587218484) (lf 12953526441) (lf 12953526441)) (node (lf 1892515) (lf 14966997074) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8707809035685718540300) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1098986069003272260) (lf 1269911)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 945866978798223434) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 7748542319452104507412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1044950569250865188) (lf 1409359877)) (node (lf 129205167038635) (lf 113260167282716) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107839694) (lf 882782499154460684) (lf 16107839694) (lf 16107839694)) (node (lf 16712114419) (lf 12348489736) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 837761900606865448) (lf 129754989428796) (lf 5301985295)) (node (lf 64324987412501) (lf 9150666016837537234984) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844702937114) (lf 127556167467044) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17248985277) (lf 108861046964236) (lf 17248985277) (lf 17248985277))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 882806687940509752) (lf 1269787)) (node (lf 138001260109979) (lf 14630469684) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 1044916484390027284) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 10469212176) (lf 1099005860212703320) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 8855392031758801862734) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 115455096979538) (lf 16175177957) (lf 16175177957)) (node (lf 3162443) (lf 11140382756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 102265520603152) (lf 11140792358) (lf 2617319431)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 122605478903828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 945863679390810120) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 864785697394393132) (lf 13556711498) (lf 5570207763)) (node (lf 65424633258023) (lf 7084387488397454164012) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159933780124) (lf 11409285162) (lf 123159933780124) (lf 123159933780124)) (node (lf 2105583) (lf 8707691942095406694412) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 927847087293972544) (lf 7748515319844572790844) (lf 10477894764999764770828)) (node (lf 33538661785629) (lf 8265006136212335362102) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 1044940129259290680) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 9932832788) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044227608610) (lf 1008900880973791248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233317385788735498) (lf 6375637000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1099008064269221996) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 13556596772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2885787659) (lf 136352529055760) (lf 129753781469226) (lf 2885787659)) (node (lf 1433647) (lf 1008898681950601256) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 122605479329812) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554793) (lf 81373255860236) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182836931262867980292) (lf 837765199141748782) (lf 134155988795496) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 9150539918246993887276) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821457) (lf 12819333180) (lf 17248821457) (lf 17248821457)) (node (lf 8657969249) (lf 9002893890470824935436) (lf 8657969249) (lf 8657969249))) (node (node (lf 12684894365) (lf 15033720928) (lf 9003074060844199149628) (lf 12684894365)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 1044942878508122180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707362447522) (lf 16643981328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315431437) (lf 122608834625544) (lf 7315431437) (lf 7315431437)) (node (lf 9445818464107210014928) (lf 801722100888010760) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3539297) (lf 1098976173398310948) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 945864778902454308) (lf 1138823)) (node (lf 127555698237606) (lf 1080949679992504348) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965263) (lf 105012755988492) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 129749620129800) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020136461) (lf 963877533110681628) (lf 115461069619256) (lf 3020136461)) (node (lf 1089973376620322978) (lf 136350717116456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 108864469516324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 6567788564747913576460) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 123158389325876) (lf 7231970454783723536440) (lf 14429642899)) (node (lf 1531963) (lf 954865381221548084) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 15570821224) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1098955282677694476) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1008926174237950042) (lf 8707908146763358076998) (lf 1237135)) (node (lf 1614019) (lf 136353669906516) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1044946171204460618) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 936830092259754004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 129749620555812) (lf 2483134469)) (node (lf 129205167022219) (lf 123155772080156) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 1004417075508805644) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 14093533192) (lf 16712114389) (lf 16712114389))) (node (node (lf 13892706439) (lf 13087604776) (lf 115461874925636) (lf 13892706439)) (node (lf 31339638464533) (lf 837764092583641132) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846119115) (lf 129757338239012) (lf 16846119115) (lf 16846119115)) (node (lf 2007277) (lf 127552744914956) (lf 2007277) (lf 2007277))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 7674755362948341383224) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 954876376337989684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 97862910935090) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8560036929110215540756) (lf 3391773) (lf 3391773))) (node (node (lf 1581217) (lf 11274616848) (lf 1581217) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 8265123246295321624660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994218402152620) (lf 1062964968028889170) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408207) (lf 936839987327189028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 1597456) (lf 8560118003799113007142) (lf 13355835527)) (node (lf 59927477723149) (lf 7895981175048344272936) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 9932890132) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 111056580591624) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 115462680232016) (lf 10134659219)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 7453331359479384997900) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799912972) (lf 981890282822516800) (lf 7453376421863937851452) (lf 10478020867438799912972)) (node (lf 12953559227) (lf 123157516910646) (lf 12953559227) (lf 12953559227)) (node (lf 16040911015) (lf 909830485197799484) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 6789203541226405904404) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 123151745187856) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 1564680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 9395339272) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342681) (lf 15570108452) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9597722763) (lf 878296495806578716) (lf 8560181056392919564330) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7822239234749645635624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 1062972117538930708) (lf 16443416773) (lf 16443416773)) (node (lf 141303956283577) (lf 8559955859918876213260) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371454885892) (lf 963877534318641198) (lf 7453313365971596410930) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 8855446056262632734764) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 13154115652) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 8707754992490189996044) (lf 2105585) (lf 2105585))) (node (node (lf 12684861581) (lf 16644595832) (lf 9002902928456405270596) (lf 12684861581)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 136905372803241) (lf 945864786217418822) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 846758099712180244) (lf 3309875) (lf 3309875))) (node (node (lf 1384489) (lf 981902372551442448) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 114355585286152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804368) (lf 936830091722391560) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3260771) (lf 101160975794212) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1098987168514752548) (lf 1204363)) (node (lf 32438747504683) (lf 7822257242551085383708) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 860280996711710732) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159669) (lf 846767993437601800) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85771370446980) (lf 1008913529384468508) (lf 134152767569976) (lf 85771370446980)) (node (lf 33538930286643) (lf 8265096200508301541416) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 114362027737124) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846332141) (lf 6936741460621285212172) (lf 16846332141) (lf 16846332141))) (node (node (lf 12416376981) (lf 864791194952532022) (lf 846777890921480248) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 954868679756480564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 15838576735) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 801722100888141844) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 1117012567442522202) (lf 8707800062571324244042) (lf 1826959)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1099000918181838922) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 9002956945263654748180) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 94568939094032) (lf 93469628776486) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 122604942458892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 16375513096) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 1080956280485314600) (lf 134153572876356) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 954857684640104492) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843419) (lf 14966636582) (lf 1843419) (lf 1843419)) (node (lf 1153058959936815292) (lf 6936777489418304241676) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 9002947957855609290808) (lf 14698127515)) (node (lf 35738222026797) (lf 981901273039798324) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 1062972119552196658) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 97866467393556) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 1008898681950502928) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 14965792804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 127556167467096) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 828755793682972708) (lf 3162451) (lf 3162451)))) (node (node (node (lf 891803995751956615) (lf 116561319460880) (lf 8560235097389424853030) (lf 891803995751956615)) (node (lf 130303739125901) (lf 9150359772062875484200) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 882810540257738772) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122649) (lf 1044949469739221000) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013723795) (lf 981891932693938220) (lf 134154378182736) (lf 12013723795)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1044928579018416170) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 9002857861673805905932) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 13825761358) (lf 9002947960054632546364) (lf 103914386186381)) (node (lf 106115557073053) (lf 9150593966940080570422) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908841) (lf 1062952873400983612) (lf 1908841) (lf 1908841)) (node (lf 3506473) (lf 7674647256766074994708) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120682653817520134) (lf 12885426192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529803) (lf 122607492284424) (lf 7315529803) (lf 7315529803)) (node (lf 13577380161132188991568) (lf 76971719622664) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3490139) (lf 846774590507466788) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476787339) (lf 107212853116956) (lf 103366038880306) (lf 11476787339)) (node (lf 131403384938639) (lf 7822257249148155150376) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 516132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 9395535884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 846774592386596914) (lf 10537312389)) (node (lf 66524279119913) (lf 113261375242286) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 14966898758) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 909804096448970764) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 1080977171206242382) (lf 8707773037675025088580) (lf 221207)) (node (lf 96718788228421268288241696) (lf 8043735284817523802176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425576) (lf 122608834773062) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424567) (lf 7748515297854340235284) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174537) (lf 92369446043676) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 12818513928) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 1062930883167813640) (lf 8255348851) (lf 8255348851)) (node (lf 3211625) (lf 936852081955274788) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p32077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e0e7c1918f08b2462a96ac38f007a03d43ac83a0889b185c22652d3873a0e5c23f52d18dee16cc35f52cfa17e3d5422e90e4a59b06e4093444d81ce1132965c6f724964afc28e52c989a61bcc274925907014b1e1cd859d0a394b16286801d03e50cd61b983348ecf1e2c3b352c381ba113a960c4dd09be112295fc55b0aae1b9a147c1c3051d394622c845d1ca14af612b8e7ea5770e7406e844ca5731a4c19a524b8dee492a95bc39d08994ad62a280510aca4ace033880390061c763f0871ca563044417447af838a154c0f7476d8f5e1db2957c0ab04ed4ab627e81df0e2e1fea19bc373066d4aae1b98693066d4aa62ce8087047d4a9e2658434850f0ddc14352a59d3a3aac1268eb8a54714942b252a185064a7e2e785cb0a39129e24184a6a53b07040378224871b1c1c1c6529b8a4a0e8294cc6d50d961a1294bc11309294a560c2818f02494a4e0e0807504491e863f087a096a306140c7812a903f033c01d82c308be484490e47f58fc21cc23b1c1c9021e037c0f9850b05311d663d187338f161cca392c55d16a11916076815082130dc438381bb071100b621381ad0dde134c2de836f01560c5c3f187e91062203c39f876d105e1c94406928f04ee030406185db0bba08742a3804f00de00b42c48521044a1d943b187e1103e1c543fa8759001613f40ef81090c8a060c364812f0d120cda948c70703760e2a947c5bd06de02ac13a528d86c61bec1c5528b89a61bbc21384eaa38302648e08055005148ee294803124754a263b08748a50f180c23280cd01ea0a3c3b9872aa50b45e437a86e689e71c1c27952838ce619ec373528188ca03d293fc075044549f6114822b07b11dce414877289e7136c0dd84f2a027404c298852d2321404e8088529202504b67e581fb208d04a60948187025949ee073845085a30db416852798e361e7292ac36924a949de1cc805701720f0a93ac2d516a149ce03e83d4a4e31e34937c8310ed949b678e81fb1e69467e26984eb029e1f9439bc82d0e6d4616089812aa2f31a3c346851c814f3f4482581fb1c69028e051800f014d07c60e281f09e1301f41eb4b51838a2d4277dd0dd07c64332772cefb230a3b948bc4efb9df60f941f18f089df7467c1f78efaa4d70dc41c652698a6e19e42bd526783020302932c133095d3b961f383e31dc9498e2de85dca4c316f40ec8276881b138405c840ca4bf01f41ec525d8a6a16442db525b89a606bc92a84eb24b31e543f5c7ed0fd5495e1b682f524ab06bc1c152538082035c0145251822206dc182812aa49f1a2c09b831ea49b0dcc34d924b8b821b9a924c4dd06e61a7437343a9808a0ea2923c61701ce0a62922c2af08ce033407b52438a4e074a920c54b00a60ed291fc74b0e3720ac38d523d8b8e17d291dc1bd24730afc12981d4a46f06f43a4879b0ffa074c1d086210ac91a1e34986e68d071a1c3668682a46b08248e452338e161e6a918c1bd006e09540ea472f837a0afc12281d48e271e7c389872f01e148be04e815902ca0682916c3270341201e40f8806a4570afc31552298e26206431552278cb204741735225819e03d20e8c0390382091c29981d0a447179c2f086e6a443185434e829aa43f117c06780f6a43b14c416181d4a437196408e8494a4330e5430080cf0881485e07b92158e9e484e404872ea4231d3c389872f01e9483e33786750dcd483602183a8a41717142fa52098312061c14386dd05d1481e2e38286a40b01ec04e520389b613ca8ffc39b23fd0b6e2a9820f05b601640f95201824217e608f81a08be717cc36785f8a3ff167404383d681b31a6c19940d781b2035c0d051fd8ee620a440a440d8ba210328fdc377050947e627085d1082147060ac81650132068406b81c5013e00a40ac8165238147560e491d48ebb138420647178e2e1d723adc75b0f571f843d5480b8d92177441787af9062202a3d2c8290f5d1c2e38587a4a3df0e5c8f7476190521d828fbc6cf0dae1afa8fac11303411f1638987c48fff15141d9470f8e1e1ffa8f9c56509f6188a3e1c53923e11e9e38787a68f631ec440f87c2a3db00cc018802d005647b48f88e868eaf20ac3ab51f1872e0ea28f7c53f08fa0eaa140c377050147b674385391d211d564148754a3d7207c3b151e98a8e1592062c0c523cf1fa48f2c80f0e49478e08b811b0051045608c811500514786087810d00510e2e1b8838aa3bf17d429a85f696a301740f9435586aa06cc1c5438186d20e0253dc0db053129ce53982fd05de0bec53d4a7394e62d441788a8894e70bcc17f8a72a3bb3a7412a906ea3b739fc7ec824f1f79476612a8ebaa3af0d0c5b151d581b6183414c51d38362044409551d1a3a244ec1f79128a3a30f9c1f29130a39f0fbc8a651c9837a07427fec1c50a160a4c0fa429f853e47248e790070542440a14fcffd056a0a7c1588feea397472c15a82b11fb5473e15182b91fbd47367e482ad20fd47268e48ffd9ffa0aa415f8fdc9ffb3ff415290faa3973f1c15f909ea3933fc487982ad2249448e89085d7224547168e291c7974e108c4f651c58842105c5c451c380aa470602c81a0a37f0c240888128a37b010c1d551bb80820412736d1bb237a00b40188e6ca37b46ec6f380371ba546ee0178035007637528dcc257049a3a728dbc24d04a63ef28dac1af06fd) (ReplayFast.packedGroup 6 0x3029a5c137095d4d260c481970249499e9338152a68f154c0f853458a7a0e920dac1b52405177e2ae83c08bb3177c36185d8a68706a42755341834e4cfe3788380a67b1c9c3ca533b8de60e0299cc0eb02494cde379933307014cd60888314a667496427553318222049a997c0ad07ed4cb640685dca65704c40a9532987d23ab2409c79710254c9e84c8461211d4c9621c84aca64713ac990c7eb10214c7e3da8720a63b171c8fd531b8ba247ea98cc5bf04ed4b3e7c092cea62f38e471984611c7d4c5629c83a48e73479439c53018f8a1e7a97bc10102494bce1018fd6871b0dc41c652ed8f421d12970c7670e8d4b2e38a87e2818b06b42118095018a13aa95ec1b724d54ac60c187f88e5303042ed872910254abe2979300a54317142f7529b9f9614bc7ed4e279bae38f41278e26a50f3adc876824f20d94a062e38282a4ff039c30b829aa4fb07cc0929265801a0064082402d86e600b292dc1c52595470602091c0a46f14bc91b525786ee4bb2917c041245d47ce29191f2850b0714142524b86ea4ac2922c3772541490e0e19286a33f06a48cf522b838a4bda7c1cf811f0548760179280a41314c491551b586d2496a41bc4d525c120d6019929a90671a3c925483184a64af2417c36f255d1d8e0888762903f06f440f482d8b1649fa415c39b24f920a626a92649033062c90447ff87221ffa407c03b24391cbe298872e8fdb06f492147e18de6495a3efc03d248907360de81cc87070da41c1427586de09d2110c1c1044108960e082248447070411143cf87260f3a275c4d309d50ebe1c883ae876b0e441da42d386da0b4a0efc1bf03bd09de1b7827683a706f40e941cf837a073a0eac1bd03a90a460e182908f330da48da437f86d20dfa1bec36906f90dee1b4837a887f0e5421f43b187220ec21d9c39107650ede1c883b688770e5421d4443872a110a21ec395087912ae26a84aa895f135425743f789b20fda39fc7990e7d1e5e3cc87968e531e6439441838fda060a39dc7ed0e751eee3f687ba8f171fb43ef47278fda1c9a3a9c78b0ea51c7e3c5871e80171f8400547d58fc21f523e3c7e10f8d2036407880c8f73203c3dc476b901e1daa3edc82d0fb51f2e41687ca8f0b20b43c2477b905a1dea3fbc8310fed1c5641887148fb320c43ec47b590621ed23c1c8310f051df6418877c9013202440c47d390121f4a3c4c8090f111f4641587d08fe320a43f8470990521c223dfc8290f7d1b2641b86c88ff720cc36447f9906a1b223fbc82f0d9113f63fb84fc8fe71fcc27e47f18fe213f23a3c7fb09f91d163fc84fc83071d140c147438e86060a39fc74703051c5639f818280171c5400547118e22002a386c70d00151c26384800aa47306f42949238863f0dac18f432186d60c82256c4d50959122626b848887eb13641fa4441872a1102274c4d309d1139626984e489cf134c27352eb872e4bca8c3c1af230d4b7e1b992de871b06ec1c651bd872e46f294bc4df252d4b1e0e392c6a5730dcc95c52c3873a4b0a93ac55d24e94a2e0d6928aa4ab1bcc92a52938b164a4a939c39b24e549ee30b927aa4bf0e6c92f52318a5a48c2910c1c92441493e1b5924e9e130e6c7845241872249021d4c397075148361cb920ca40f0ddc90340d986e60362141c37705050a261bb8288882313842084239838e08e211ec1c7047908ee0e3823a874f0e5c1d343ab872e0eaa1d2c39707490f6e1cd83da87ab0e6c1ea43d387360f4a53dc1c914f5102e270840a88131384204440f89c2103a172c37505c90ba61ba82e885d70dd41754449873a112219cc37306710cce1b9833286630dcc19841f3838a07ca0f7c1c503dd07d60e281f4847f071c11f429583920a5214cc1c9053111461ce845088970e7422541ed838a07b21e0c3990781126626f8498892f137c24b449589be1252171c37505c50b9e1ba82e686ab0dcc1aa429d83920a7214bc1c9052d0a6e0e4829a8483071c12043c387320f0a1dfc399077d0eee1cc83ba877b0e641de43d787360f5a1ecc39b07b1113e1ce844e8923137c248449389be124a1c3c371070d0e261b88388870b0dc41c244bb89ba12ea964c39925d54b1618692c8a5830e7496052a9838e4aa228dc51b25894a360d9928ca437137c90d52478392491a913c375244d4c4e02187c285b7071416d51ef808a47ba988c5c70bed0a160f681f30aae0a12987c0dd02091d063a08182a61b00f41d0530b8eb20e82398c7e10e6203d2412c11302491dfe412877ea3fb47f414753098b8e17c2983c111062a04a2982c1b102494c0e09e8178a60318a41d092ff8f42206a97ec0cd25a94bee0db838aa5f31fd440d52f780aa4ba40f852f58ab6154c33f52f38a7a0eaa978c1b902554bbe2d485af0a394bb6373827f03414bae02e855d07854ba605a80b100510e861c783a0a5930dd4327811105cd461e26986f309d13e067c0845708ca11847bf4f9d86824b227c0cf9d08be116c7c04f9d9f3a119c8c3444d873a1132973c1a7068204c40a852e58a6a15fa971c6eb09424b5c39ec1a90fde05443cc873ca59306bc96452e1826e1a2c21c84aca5bf1a4c19944ed89a613b2552c4a1093a2a9296ec5530afd4b6e2e185c10a394b661ba811105c51f9e3f38823904a208a96bc4d3035213a28c7c5530af53c0e1f183ef1e05)) (q (ReplayFast.packedGroup 6 0x151433081bd0c064fbc2b24cdda97a1b840cc849708a60dcc1bb824103ee537ca708cdd0cc2348a66eccaf1b92337401894e784925396a6591c8a9c71c7403354e18da61b8433e819903162e7c24194e11b6211cc09254e1a9c211ac65154e180624ad2a6fcd83192e34bc6c580310c060ab4330862928e61fb2a6cc19903160dd41bb94d90f5d537600883aaa9b714241eb54d9841e04aaa6bc50b053953560cc818b0752049297cc0cd055e531c97c921ca9a70dcc1ba9492a98f148c15794c6a9a30ed427d843ea99f1f143d453a38a4e4e8c3f654cd8a620ab40e954cba47e019aa64c5230cc24ad2a43c0cd0556521aa63c603294953163a4870b0ffd530e3e38750a9831c6403354bf80161d424f1c9e3171210644f554bd86ea0ddca5dc55d00ba07d26a6cd4d297637143318dbea977199c3328dcc9a9b35346a786611aa552e601d82b7290d52de1ba837707a60f54a5ac509002e07d2a59c59124bd52c600b809ea95f4f5c0a854ad8a720ea2a55d3d303a952a62a283aea94f12c492f54a58cc2119431446258e9e202431254a386e60dd407386170539528629c91bca93f201c2d3549d86e60ddca44549b86e60ddc9c4549981ea525e97c8628a92b05c41b354938c1a0a5aa48c59d0481523e305948d8a6e18f2a45c1732375522603d8238a90f03d490a87eca90b151402883b4a90700eca3c54818da61b8434252a38a8a4a8aa3fc551078151f630280d5087d51ee36986e10d0151e690881d2a8ef0754a3ac62928e720243a75471a8ca0c52a37c6030c5151b653582f5163d51ae0cc818b025551a630592c2a8cf06640c58124a8cb1b4c370867ca8c716f42ed53cb88524f2aa30c6f126b706ac9ad5377a6ee4722a2fc1c7038a0a0aa2ec6fd0aee17c29d5c61527554fc601492e927e1516e01d81cca8b3024c0d28152a8af14fc9065455a3f60a1c11581e50a39514e90181890eb951460c784baa89f1b3436e85f0a89b06dc1c2544b8062081429882b92893019ca23d23f03a5511637a86370d01510e37f8680a67b4cf41c15441885e480aa1fc1ad083a4f52169c64702160b4aa1ec2051fad50ee29983a0a87338bc84d82091f8d494e03d81c724a550de75b82551fad50d675482551f8d50ce04b8eb8a8633f5487482551d6950be08e8498a3b33f6c8ec90f0a34b190433540e181ca03840d0518da34a3c541f2918ca85b003400b80a4a8570dcc09e81a0a85304f419b54278d961a5c34d91df0a3950960f08288a847174405c840ea5ff4bfc3115421848e3202a0fcfc91d56091c83253fb82164feaa0ec33f269f087c9a7541ba8060a7aa0cc3210702505e3c2878ea77f01ec9a5c593047949c69388274a6770d749df476b835e4cea3b4c68b2695096610f833f04b21da43b5926f0f2609d4361838093c7105421189e29767108420a8bb2a82b04f495c54138c1a18f2a08c1ab251e1bc4937878d07054fd609986448b071a2c9fa45818b0213fc2c15267834a1c9c39d9266a3cf479c060482b8ba24c6c05c82871056078c0f283c108214f4637781ad27a1503e085864703061e04168540d816a07a4143540b81fa040c01447438e860302a04c04f03bd4ff62e893fca80f0a040cb82eaa80b0a34927540381b60a52a00c11d092d4ffe146907ea7fb02e414353f5843e4a3c9fa8320a7f7191c16853f9881a4aa498d47bd825604a408191e08e7f1cfc3de53f7860649ac36686cf27d94fd63c2876ea7e7010404e53f1845247ea9f7c70f0fe54fae0f0828305021b749f553ed83c20a1c9f5c19705d14e361a9938ca7d3089c98dc0b926354f9e02192eaa75b0dcc9d64f77a2d63ddc2339150a7cb15641e053e38b6617d29f0c73702a53bee77d90b49cbf1404288863c9c43397c70881fd1c414f7e27591e727254f763ed87e4a7b70e049ecc15327af1cec3ca53d5815a03029e9d37707414f462dd80ad0e514f3e86e82531fa14f3637c81b4a7971c0c901538f8dee16cc91e538da71e089c1c5818503124e329e4c18907154f1e09c813b00514f160898496a7870a6c9b14743a3ca1d0a9e0c7db0f6d4efe09e92aaa77b090413553bb878e4ee63da83f6a76f089c13153b5843e41929d9c3e521794ec632886e6a75f0f1c2df83f6a75b1a5c19a93ab8c221b9a9d4c1b3274f1c141c553a58b7e09d29d1c56527431c3c3a5539f8b4209a29cec7090e9207529cdc0ab0b7a1ca29ccc19125554e5e098834102a54e5638292faa72702ac06053918df64bea9c7c2270d961b3c19b819126ad030e3f4880d23ca1f8c93780ab0b7a498c417820301854e369ab938b8dae0cda9c4c593047547d626f91f4a70f06ac04a935aa70b03fc07d8028a70705d40945381843e0c829bfc70726a54cde0d79336a6eb02449ba537d80860e9a9aac6f126a94dee0eb8214a6f303ac17681288b970a0414385cb047d4dde3a987a2a6eb02ac10f80c1251e4dce9378720a6e31a2c1e384aea6db13ac3f2873726d9045608a82e8a6df4d043ca873b034e4db60498152a6d71c149a953698d3a12ea9a9c1b726a54d9e2d8851ca6cb109c99b536382220b9a997c5bb265d4d862818298a6bf02ac9ad535d8082027a9adc381267a03029acc5bd26a94d5e11391faa6ab4d0440985daa6a70c3c93553518fb21cd29a7c1370d160c829a6c1530e72) (q (ReplayFast.packedGroup 6 0x301e67a8ca918463154603865d190e528c1618467007e07440df8c9b048632f44074c9b8146342c0a48601292e487a603d4a3180e117423394d31b75301e01f8d411936301c16181d30ea21fd4694814901f1353e00b80a09a530dcc1ba8d4d0529301e64d803f180e34a4a3c4d4d8022007c04f4d2986e60dd415b8d289937326c0e84d41990e0dcc1ba8d410bf60a5a6a0c37506e20c54161803f03ee33ea69dc3a11a5f4c0421f4c07818e301a694d4931aa52f0e29a8bc299b3007c14a4c8786e60dd46434cbd997a342a669c1d103f62f5a65ec45f019e484265cc45f196718043154ca986e60dd4a014c9b83f233b264bc1d103ae0842648c511052d321e14b860d1a4531f612a91c898e71514028856300ca107c1d94c5f9006158a625d23f28b530b630592b6983f0dcc1bb8bdc83a332f4a6c81d0982317a492e4c07819e0dcc1ba94a3053a18346dd4bff8572074a5eec26d04c6164c1204bd586ea0ddc3d7820f19d92f0e2f485788da70dcc1ba8377047652d411c41d197ba074436985270a4a3242369cd6f0a6632ba0e8cbdd03a232f230ec5911e1107460e8861d0da61adc6578cb928ca2cd43308ca88da7074430e94bd0da61b845ea8bc31b06362c33e94bd166a19846bd4bc386ea0ddc1b88bc317fe3734a328c1103ee07b418a8049180e512c6a74c11807e074c3a887a1074211846df4c0b88ce4bf25ffc6d30dc2302c33e803f06ea0dc459a831503ee074c3a8871d19c230443308bfe98171b4c370867f1a9a2cd25f3c03b040a51225eac6b703a12f0e6b78be7041200c43f9c0512891187630e8c808f57182c06e8475256d18765e1861d054a1adc35e8d608c3b31cc35b8d4083a3074430e8c730f561fcc65782ad1a751fce639861b297a0dd41b88bc3192e32cc64386030546322c5e687f303ee51c25e1cc73055a33a23d5cc91055a34a230eccf503a2312c62f8d170c3a32cc605803f0a8a180c0e1838f00a208246e78c1f0e161fc41d083b308b60fc41e48db51b3212c4a5b461d9a2e151430181c3071e0dcc1ba83770c3a2f3402887f303ee07b40f780170a12090463e858907c61d1464d87ab17860f5a3f9c54503860e3c1f18c9b1b8a31f42c48c2d0e891876301837306ea0ddc30e81f7041207b40f787f3002e14242c4824117a9312e0e88c4b195e34ec01f94a319a633646d84c4ba97a312c64b8d2f007e528c6698d7719b307dc66c4cfb83a6339e914874e989733a4a518cd303ee312c6598db5007e336622d8ca3a7a6074a625ccd303ee528c2a2838f06e60dd41bb861d1946180422d8cd903ea1424285829d003e036c1208c4b18fa00f40e0858925da0e8266cc38f06e60dd41bb8049002e006414e8bcd0a2220d4120879b18fa070466c4cd386e60dd41bb81ed03de0064a6b461d807e06f42a2838f03a648dc3a8874b0f421c3c1d092a30ac618742d187f083a307446694ce180a2019a669cce918e70dcc1ba837718a30a5c14a850b003207d2624c37306ea35d4a498d28982f090413241d183a2345a5fcc07b04812fc60bb826497870fc41d941d183a2305c5f38c0b07c62fc46e28bc30b122f525e1c3e317e21fcc2fd860506ea0ddc5e181f703da07bc00b850917f22fb625883d89787371401f837506ee2f545fc824923921d443d083a107de114c6288bc28fe70f8c01f838f18e6070c1b987f30e8e1e9c3a98bed03ee4724121824918924aa45ea4beda97a0dd41bb81ed03de012400b850917da2fc41eb83f10ffd31cea5e854517d9312636d83730dca0dd41bb8243189214242cf81f5002e08e2624c37306ee090c124823b1999305e5e681d1838652f41b9837506ee07440fb820903da07bc6488c97197232cc02480170a12142c2a1838f048231f42c483e319360f5c1f887ff0f4e305c3f941d1a97a31240e88c5fa97a33ea0e8c1d1192232cc1f18c9b0a8a0e440e18dc518fa162461687450bf6305e3028ca306ea0ddc1f78c1708da3146258807d089e0f6400c850903e930b6019805129c50746028803103a235c4a65837306e21fb48e482ab054a090c62f8d5506ce09540b88c2c983f00c402893ee83a300c4028839103a24fbc41a41d1806201441b9837108a6339c0e883ef18e61fb48e482ab054a090c1248c5119a6525460f4c7380a2532a0e8c03100a23384a65837306e21fb48e481d105560a941218c4518e652546ae4dcf80620144a604ce78a8a0e440e1837306ea0ddc6738dc51b320f94622949d00f6090c12091c90b0a1424288874903ea1c2c3f88019076a181424092b71b6937161b983771b3b1674043824099cf0fbc1f18ce700f6021c6184ce786e60ddc120859d1a0131261b983771aea362c65c8dcf007e371467383ef07c631246ce807d29214fbe3d18dc98e3e019a6e2c05129cd34d6a61843e99bb00c415687ec99b315141c893ee97bb32f4a5e94d50a3e14e429f853d06ee0dd427f81ef03ee07d41b98501002e09042818019053a2f74024800d074e33746df8d7b06e60ddc1208cd9195200c46e281c10a8a0e446e48d35055a1fb43a493ef8e161fc43ff858b0b120fc41eb8d989b93180c69a4bdd9822302c5f68c07179a2f545ee8589072215140de82490c060ab43f88749039d33761b98377048207dca5e8cdd1822302c5f68c07179a2f545ee85890722) (ReplayFast.packedGroup 6 0x147c27f8395011e3eac7988601037a08240df8f8b00a20f2438c874900ca02548e443c98a8a1c2c3f88cb907920fc41eb8f92837f082430083c10902168c7b381c307961d247c987bf037e0f622d1c2090c02035469a8cdc879708240de8601072a070c3a4874f0f7e202421d83cb0fe2151c79c85a305720a6416a8f6e8b4718a43308fa28387472412882471ef23cf4191829a811f140c280851f09fe0fb404781c31e663ca42d18f251aee0f9c79345a38c020f9c79383d907ae12a41f88cb90f521f1421d84831e59070e1f6820904aa47243a4870b03863e6c1f38f9507ae0fe41f88cb91f19070e104825523921d2c3878749037a0e5430081c307ce168c21b8f8507821d1e90d829883871804104825523921d243df870b07b20f5c25483f1088210ec003848107821ffc7a3408f8a02147c04787490386082463e41c387da3ca478f83e71e4e0f641eb83f909520fc47928cbd0a8a01443e087a70765023e28084ff072a1efc0478f331e3e18040e180d5197a10fc254848107b20f047938f2500e20144384408f8f7e14040478f69197a0f9c25483d91f29023e12a851f041247243a5870f037a0fb428083950c02023c1568f5f0e8e3d6c2d1c5450fe2168c2b147479aee0f9c7ae408f8c02095410491c90e9e20243148661011e3d8a0dfc4a90875023e3df8cbd07ce12a41ec8f9080df147c1ca8dff1bce38046e98601011e06f4281851f055a0afc15c8def1be637c414c829b05aa0c5c1918de91bd6151c2c492e11b7d002e28185010a3e13fc0158011001e0034067806f0c02002c0df8e171baa312470687470f921efc3b388150fda0abc704829b062e0c8c6df8e048fdb1804a528e128e8f110425483d909fb0f9c70741bf8c02033c1ca81bd058606fc6f18747087e110424084a907820f646ed8ddd0a8a161c91484fc8e8f0b0c38bc7bf102a18aa0dfc2c3037a06fc3e487330ea6487c386c097101d06fe0df8601019e10fc24083c11caa120c73241bf85861804047cce72461002e30085030a3e13fc0df870d00160b0c3f6400b8c02033c280851f09fe0e5438b896303860abc3a387f50f8e487490f8dbb00a2023c005496387da14047f289630f821e9c1f38fe307ae0fe41f88fe11973151402883b292c7110425483d907ce3f8a3a3c81b0c025294912872b0f7e33ea38bc601019e3fb415787171036357238bc0cf0fea487481b470d8a3e13fc386871703ee082c10187471ff61cb47dd47478c02033c28185010a3e13fc62493610536080c105874712c531261608cb90296206c3fa921e92c7258c3b287c7087e110424084a907820f646e749639b9a0b54a1c474780a20f9c3a383d907ae12a41f88441299e1ffa3a3cff305aa3ed238bc4ff0a3e1c3430080cf0a0614041ca8c4905820aec14c829b0e2e1eb43e48805087e110424084a907820f646e7854500a20ecc2b18963078e1d1c2d190249b9f40741f390148e2f0c5c16487670e2e1c6c6e682d51ff63fc46df83231f7d373618b8fbb1b7e3ecc1918fac9b7f1624127929c9b7710fc24083c1203131260678c490a3e1c3430080cf0a023576a528c8719f71804067844109520f6481b83e720451c3606782c3041251e20dfc1bf0e191fb61048cfa837f0e5430081bf16551cb616a81f28e37151ca0441bf85860b0415d829905363a4c7428e8305920b541918e7b1cfa06fc2a38203009e1624956470d8e1a0abc1618e808e1b1c341048e7e8e1b180406780f50e561cb490987bf0e361d3c21f87ed09020f046708e8880df140c28f802b002201bc74a8de504121c34a438ec28eaf15142b2470d819e3a5410494b91da23c6ca3c8209057a0a6414d8edf05920b541918e9b1d4a151c027824903be35748e4406f819e140c28f802b00220e546dd903d1cd606f410494b9229236fc88a8dcd057a0a6414d916f05920b54191906120f6151c027806f03be1d5c3864dcda8f240f26dfc2090056521a6ddc5030a02147c0158011001e36fc70c8dbb24621d243df8dcd1c8232f425483d907ce39726e6c0cf1c3248c43a887f501ee052c7258255157e0d6c14d4dbb84aa0aac15e8e411c96373414d8e25062e0c8c0fe8dbb1c55373615b829905aa391a6dfc0cf0a3e00ac0078dbf04aa08248e487510fea1c74035809301e136fe1f680cf0a0240e481583e7204e0f641eb8d7709520fc480f848300a21ffca67843c9b6b0b5414c4d998a0613fc0158011001a36d46cc91af0a3e18048d690351e2606f412a82c319ce203a643cc870f9136d67d38fa91e5e39dc6da848107823e242418fa09b6b36d45c74dbb8b124724944929c9b6b180421b921b1b7648c43a487bf087e03546da4dbb855a36d614c8f649b3310dc6cc83c10902486c6df8dbb1b6a46ca6dfcdb51e3136ee0678db5207636ec90892309b770aac14c91129b6b033c300843f0f921ccc07a82af05860a647f54d999b323bd480d91972332095440f4d99890610dc5c78d8b8226124a6c1c45908ae3ea26bdc659285d35de28084ff07f20efc6bac01707ad35c601f81d49adf01040828d61803e02926aec7570e95355625892c29aa71bb41bf88270cd5350600f80a09a53069c9ed4cbd81aa1814220429180120a42413c797104d326e3768382990f1ccc07a4c498e62206a603cc810516301c29985311891)))) (q (q (ReplayFast.packedGroup 6 0xab41558fa89b534eac14d4a15867a0d0450a4da58b3a021c26283d89aa317dc10a85c303e9352e2e4851c9a931b5c3ae4d3b8156109c8f3928a9a5f1bcc8da4d05810a12e41ec4ce580f608fa663c6f50cf931de3808dcc987716ec7024c2782663072273c49b106e4f742734c1d8352054a5d9c1a7272d1fbe3f7879724a91fb601d82c30fd90a3e301828e8bdf0b0c1578c88885739f426e84e10abe33e472a8c590d6e10ac61f8dc307c649cc6ca442b8856157c72a8e091a0a316467c8525197e17bc6138c3b183637cc30280d5090600fc69d45ef885639547048d050d6e33e465f83910bde32246538bb30906181406a84551a5d17be2af8e090a4a00fc60e879b0f461e743df871f0e1e17bc63b8f6f17fa2f7c662c48328f931de32e8e09093a05cc63b4c1d89b613741d084531f2d2ece5e88ca708aa20d22f7d2a319ca3212215ccbf19f2382435b8d05183a475416a86df0abe1b4434285ef1b8610ac1f48da88857157c21545ef8abe10ac37186d109b6137c270855f0bde33143338b9f17522ecc2418da4998b1b8c368855f0bde137c6a58d511a92120c2eb8b9c8d8f033415592d4895b12b43638714953b2a7424f8a9e998318346da4baf8076485c0e949f5975e2ee420e89f4983b30746644c7ba8da2c3260eccbf033606342af8c7b19824ce426f84dd09c231647048c1d1cf23b7c6638cc509062e1c1e38b9898f732fc661852518f638247dd8f89198d3eee241845507421e6c38583b500a22f4a63dc03f18f53ed600083a08db34f9c36c4fad819a180c8fe94c69f5706f44079289105933fe20b8a989933137c2708c98997f137c2708cff259232fa7d3c0db02093e4e29f91bc9da305c49f94cc38a8e15147688cc30a863e4a7d1c20903a53e86a3981d29f3300ec07a4f9782e6133a7c9c4df09c20eea7aec4df09c22fbc9648bd29da3137c27092c90a8a33fa73ac031299539ae12f8df180f602826f7c1710145328e01f8ca29bb701ec11e4dd182e246ea6dcc1fd197d367e38f87ac9b23013ca244d0588ea37c2672c20917b5334616a8296999714f4906442b8dc61b4426d84e10be210aa63bcc590dc61b4426d84df09ba13845cf8a33170e2e645cd86eb0266467c20985ef1da131666828ddb18b231dc6274cb788da37ba63bcd9f196e31666828d1b1b22334462c8c771996339473a8db89997137c27085470a8a332a672cf5d1cd6339429381bd09ba13846e8858507a53d767358ce5006e1d247c88c0e9ba30e543b087f1253a181430083171a7e3ce46e84c5998b2367e68284dd09c20f4c28083ef075233e2668cd051cd63342672c255048e33926c8cddb1a09348626d84dd1f2534167048c851b2234141f38d209b2300dc68d85271cf633e46c887a30ea61af46798f9704a20afc7ae4d919f121adc1f28d911b3e116c1d04f978d6e349a7cac47b1a4d3e4e0ba84ce9f23149c91a4d898a4e4722665cd892592332a7c5c593047d3e262378df0993331ec9648c989f0f06bc379838324b2461a39fc73f07ed3de63dd83f69aff137c2708cc9259235fa7b7c20919c13d9e02292ea9ebb149c79ec03703a93ce63068f3181b60a6a793d1d51a7d3bd616a91d49ae314cc6b84edf89ba13849394ed189b6137c5cd841b17393a9638587bf087e10f427d83c7075d3a6e029854b07651fb630087ec8fcf1f9c33646d98db21b4426d84dd099e3a0e0bb86be9d03140ca6e4e7d833606348f781249cf714f41d44e7988e637c273ac4df09ba13841ea83d3003e14442284e6b89ba1384043859d07b53976306829a9cab03ac7044e4b9012188a723c32306cd38ae05793a49c4b066c0c6812a9c2712943e8879c9c1f02bc2df92709c13066c0c681249bff1bc42dd81ab083e37fc1c14e058dde109c94593210bb937fe99687929be7114c22a8c3b1be3137c26e8dea9bdf182c9604deb81ba112a6f4c3a124521e7a6f3c39d24f5379616181d29bb713742708dd38b220f4a6e7c4f5074137360db831124d536fe0e282128bbf01742ef466b8fce19aa6ddc6fd0d091a1e37b86869b330c241744d8385aa3ff414c4d5d8a46529269ac57d0afe17149414cfb8aa61cb2673c255101d337666e82ad055e379a66ecdef0586382265ec551077d0f2612883c881ef03dc22087bf0e55258e19182d505291c36386896298930afc12881d492c701146f6470d9c7e1c3470347ff8582052c90f470d88be180401582c30a621c343f6c3cb243d1c3622f86010a620b0c0de862b103a1d4c38645a38b2616da1e5c7f5103618aa1e4c2bd0296485c0ea43a38b220f5a0e1c23d037f14240f8408f8b3a0f62032d3a12391002e02180450a7e14f41d1853900ca002a037c36504d90196006800f002200ac032845f08b243aa032c0651b063e82032c0651c02115c6fd40658a06140428f84ff00de070c032808f1e663e54104825507ae47241f887490e1632e47c683f907da3e6a047c5010a3e023c0df84571f2106fe1eb820904aa47243a4870b07e232e422b8f8707da0fe47cb40659f563cc47c98601041206fc1ec83d70e921d4425483f10e161efc38e8cb91f160f041fc84811f32110c05e800700c9070e1f38fab08ae3e8a0dfc209038633747b3408f88ae3cb2037ce7908ae39d2005c02b0022003c0068d99001601bc73785030a02) (ReplayFast.packedGroup 6 0xd341bd54fba132439c33190eaa9f306bc37984ed24b21daaa7bc73b029953d6409933ea88f4b7ca2392b8a9e7039c23f53f7a6664fdaa78c2990a2e4782044c18f032e02248f054ef8b2a0fec1e954d78dca1b8c2cb824129ae01fc0d0417f82fe0c7aa76c0eb02514db60d6936ca34f3c5c1f391a69c0338048cc51d1882a216a7bccf790f29469614a801f2349077e0e3826280a7014c0ef51a5852a00648e849ad86960cf44d64827904e46927cdc2bd1f3553ae0d784eca9d316d428e47798de61de23f3c6eb0c82127c3f351d181764742a73c11125e1538e073844ea9a70444a6952ad8c860bdc95654e1834e0d2c95654df8026008404f54b1801a52c2a6ecd4d053553664b8841512c14efe36b86dd277d2d861a28b60a3a31b9437180df23a1535e04194caa217442c152902aa1fb3ffc87e82ad22bd2d9e2aa83c2945b183414c4a17942e2c9c5b3834514592e0637586ed17014ab637692aca9a70164a5254cb8b2e0902a63c5550775528e30694a2a987071c133497792ee25c424f896aa8b70bf45ad53d98dda1bc45d54b7396e62dec24e8b7084d309a419a8240a7af14d48ae4b0f8c822c3a58dc1a70696516c9eb814c9447069c1a593d928b5285e5118a1706822c6a511c34b067a288aa52c6e50dae1b8c36794a4a98316541eb54bd929a222c1a58908a97301e403b81a09373108c20a89b8864f1b94371827b04fa0c9a916c6e50dc6521c9e8922ca96f015c1df54b58b2e08f2990c0830341407e990901ea94b4afc0fa466b894219aa784c5951e11528e9f8847ea93f064419c52c1838e07244ab92c11261525e2af8214a923041c17554878b2e08eaa3cc2ed0421501e0e381c50392501aa38c34b27e951b62a6857ca8d3006c1df546581b6522aa2dc1a706960dfaa2ac1c504214d8617e9360a897142c28885d2a85f2af41e38ac2940b28145018341156d496e37286d70dc61b7496d925b038e0724a174a0586960cf4502544985ce0b9408c81f0a88f050c11e543d882a2af2a17d42f05d511162228494a86f06141c5464582620d14322542f831e0ce2a13c1c503920b92a07c5971bb5464693f921a8ff71f6c3fd515d8a9a15e26a5c58d0b6d17362e68d4aa2a745748c89152a8132b7c573849d15b94fde9fb851ca8031254248811b077d4fde1ce839909214fc60e4839d0c2e147240cc30327ee078440c48e391c2238c28e53ef85fa29229edc2af1fd14cce22292969fc702ec0d0466b8dd618843354779835e0d2c99942c5851a190c16293db0ef205fc7f153db858a1de43bd878310420c7c36086689fc71df47f15371892e4dc424853d180fe08f29e0d1992782467a9dfc4bb031e126256dcae3082a2b6a335c66b09c94ebe0498a08a74b007c797c0190175047608e82ea9ccb0f9c73244898216122239ec73d09d5084e0f082129c331bac5574dc39b863cbc9cb903a9be737cc8158f29055e3f920abc1571c314e5e15782c31fd54dc608b844ea65706a41a3932aa6cb1bcc999d3330f31407e37784e49e5f370c7974dcd9b9a407a193c32703410186a238060a3a3038c0d04ec9a3a23b3c76283e31d91399e7338e5907ce37829b0c34b230d0ba608e82e8a6bf1d4c8e453598d9e4d4a99cd49f0e994cb60d880a29c031f6c3c74cdd81c2113a0abccdd1c020aac720415582aa05ec0ab52fd8076472297bc46f291549de964927705014bb61df80b505014b8695b805d0ba23d9259dcb3b13b210745a44a9b9536105455552a380b207ca812c5372545407e80f8f25055e3f82808c07d01413a4e8088e9307ca4092960c14506714ade02e81f0a4c302c49304e1999ba3862956c37f104e19b2193c191064e0a02938c6cf0dba1a12566d271159a0bbc56c52a38d02160294ec04102494a261f383f685a71e443bf82d2a4f710bc2e5c1b924050c9e19380830b9549c617982fd1591498603d8280a30f461c92c8798a4bb05dc05151a981c21142805c6cf0dba19f23f3c7e709d936660f08d989d173b5c1f18ed29d0f3a2c80583e71d0d3a2e1f783e31d1546461f28edc9adf05cc6b74f1ba32246a41f28f1aa487037c14c5237807a119c30192ae98170abc605428f819a0a3a91ac017047948a613d823a81d304e407451c1838a4702912d45f27e1487e94f9454a42f135ca0752138dae509a908c5290c450f2601b83c897cf0adc5f351fda86e43b28f3c41f27a146d63789358a36706ac9af51af855e490a8d6c46120393dbe2a68f6e9a7706b469d4fa38a4e3e8a63ec03718f93eb61578fac8d0f0dcc3434ce7837a339a3ffc0350ffd467e05793aea33304dc9b8519783564e4a8b7c1ad26c945261b79260a22b1c149354f9180623e4238dc2030e3536660888d98a0f706e48c24835871e20d2416c1c11059203e0de880e8f331bcc3cc506184be4efa813c47528d11fb622f87eca047118c1d0501d8a5e0e8280cc5cb04713ff60ba81049ff7035c0824ff38cb250027f6c54d0a9e1b9a7f1c64305a13efe03d807723f53eee00f801102da027a7d4c1b125ed3e3636e86d70c324b6a7b7c58d0a6a14727b2c555077d3d7e02b81a09dbf50e473ec20b287939e686c8e39017a3ad25d7c0cd175d37ce6f982ab0586442a6f9cf9b055a3d7a6e6cdcd055a0aac7c64dcd9eb60b0c8834dc39b86444c1618f649b87)) (q (ReplayFast.packedGroup 6 0x1404a538d0c988f349468c85350a3e568c019959f07d2311aad1c3e91819568623792c29aab11bc6aa559f88b6567a623c3eb07ba311aacfc3a126025672623c501188e14d46218d97294e36ca623cc471b36529c6db559d89aa135c300843aab37115c6b55599894a01443e7870b0761565e26b84d308b21294ac995958f7e1f3aa54c4d909ae52a2ac9c4d509ae033c21e41358c9a4a5a039c76100e6089409a8708ab231bbc27545a78a52169a59cc427083e2ce29b2c1af26c9563ea438d9d0eb9563631786350b99562e1ba864f0dcd4d9e2d59366811f021c047558980ba5622ab4c5710ad614726a0c0111a81470e00980210141280e8e181f49357280c4e180971355280e049809514054ebe04a93aea4fb1c1493e9569261156262ae83beab0b195424b527d86e21c1426d85c7071a4a44ac081bb2b0a131c94686a90dce3fb494195892ae2083c16d82dd24f955c62e392072ae20a0aac4c70526a6561e28485010afd56161ab9290ab074eac14b558186c24a42a3bc53128ed55fe00b80b103e6481aabec25b014555ee0999458aaf3184c30786e6893319443738613093155de29e91f0aaeb02c48fd557388d64d12ab8c0b1047d52de65e8551296e0174903556f8aa607caab6c2db024955ae30486070dcd55a635e9290aacf083c96e482783561bb44138382aacb1a4c19c55638dfa48f298cc0af2631558629a8578aabf192c324851ca9d316b4a74555d861a492aaadc64d0cf9498e21485c50e0617da8a4c637198d13b637784ec8edb158437480ab24c61db48a444ed835a109c276555980420f62aabc62f198d1236246805b078101ae326849680d301ac0008068aaab1424288844f00320efaaa9c5590dcd55467f68578a5e74bcc2c0554f8bbe0a1c2e894c6827703fc07d837725d2068409d9384aa9b0714144554b9666274c20f8b28aa9306ac82b554780ae0ef2aa2c1ab0701550e99e80c0a42b00ec0e980efa42a03baa90c60b08914bce10885530af1475e8eb92f3157e0cf456952f386920cfc58b51d795ae475c58f517fa2fe548497954698a1e51a2aa0c50b296d54fe20f9460a9e30724086811129e154f61e080570eb91dfe02283a685a316641e9417f8f221e343bf878302fe0b42a9dc361272154e636b86cb0be154de36b86cb297e17c28c8d191244d54c636586d50cf9546636a86a1198d545636b86cb0be954362b8856b22f1506608882ea82f70cfc10f86f10b7a05ec13a817d030250620bdc76f24de1e143c6832102f64cfaa5fc56d0ae645e2215c42b1a3550560dc80f98dfe480a079c0f9000603ca9ebd4bf03994cce53e89ff06822a02970c4671c45408e01790228fdb14c43f64e458bc6391295bc5a12a191116328844497031ba45c052298bc24f5a8eec597245146b601991ac9f4700c47d14c7d8a5a31f236cd4570db14676328933285d3196417451838aba4ada7b2c35d28291cfe26c873e8e63033c3984d3589c234d25cfd183233a2ea424d8b9e96b754c417ccb5b05f20c045a545578aae4b825adcb5b05ea2dea772c3ff1ec93b3e2f095189d97427484783ef1d513a7e7728e9f07d20fb41ef8ee29d8b3b3c76583e907da3b12765cecb07de44aa767d13d22620fac767512987be44a28edd4fb0cca199c8774edd9d0a3b728dcd1db27a647741238eb8a33b460c25095148a9b153429c857ca3072e4c5cb849f171d45fe979846108c63d52742d1b91d093f062ca83d29d3f3a7c1f083eb22fd3a7e77683dd1e013a167e08e8504923a7a7e0c2551f813e7e54a842115253c1e783919d07ca460a2e9c54d0ba53e0e7e88e2321693e067c18f8108c611547cf55358a6a16daa55d4730c5933fe01f94aa95372a6c2108cfeaa673f240fe9044a647155c0f745db8dde4c8c2ed553195022a5c17b8a749027204ca814fb19f6238baa97cad51a5e2b8aa96ca811a5e2a4a9e9d1db0492477296ad2d521d93f0612782571f814b5671e82091fb1415e409933e93fb06bc0d489fc9027204ca7f4e458a7a352a711cd710a6600fc9e94e1b840a386a70ec0cf08ba4b52705c03100c648fc0ea4e038a6243c2100d0571c3a385470182011c15387670e820703f2388a70ece1d1c89415e7d8820b03fe08147dc4fb1a0ae3ec41018ff8a0af08240fd9056aa57155c0f85529a1e2119c7a94e1d83fa3872a93c1fd27454a6e94d85310a6642faa92c6030c55548e835824921d1548687584671e9d4bce85f90b908ca3d127d9d2f31c763ecc70352f3aa424bcc7d75521841207ec82850599c76081c7034d61802235827d9c20903fa386a70fcfb31c9238340fe8e1e9f67416480182031f6541660fd820920b1547e71c904f2a3b07ec7ea551ba1ba092483455198a9a545e29a857caa2b12745cd50759c723f5410490e6a0bb0d0483a4fb7952e2a4c24f8a8e9c433edc7105029952e2a342508a929f6f40a410182091f6d40a681481fb20b9544e13d94b4aa2301440279048a9c7185ca71550f8a5a074aa86c52b2025541e7e882551d6541be8379506aa173f5c836824921d946de1ef83e9216541be8db906f048a3f62a84c24b237241baa83d065215e09247e45075826234a2802c417233d3b7676e9075048e4012a82c0e10895029600980210149540e3788382aa033ad485c83e5219d53fe37885daa9fb) (q (ReplayFast.packedGroup 6 0x4bd632782e525ea5122b25c30d266150ae39293fca7df293c9f78a5e9d2706c4a154e879d0e3a4ab24c1b70e0a591e182926aa27f44fc81582b122bd3fbe008800f02c6051a799cf33057e3da2799cfef1e660aa478f4fef854e0b047f756458d621a94373564387f20e8ab20d579089d58fe1ac9302ac7b0c1496c562d83521cf27f1c58d0b1e1b9a7d2d4b91fc53dee2998f7a9ec7171cb164f2d9f4a3cb41568f62ac7729bc2508a6aa88b193ca225639a7fa5304b1c513787c644dab1cd1ff050540b637f81b4a01f403c816845d1e5958de08b961eac6b1bd434256338c16113a9bbc62f0c6a14727bdc03f1ef527665a4842313b13dee9bb83a09eef3ddcb198f7108c23deab19c46308ca4552554c4a109362aa2899d12d08ae44ca78bcf1508aa3c3a785d5e71e16116c78b56318b360cd2b17c4b108fd588e2c99622ac2b1444b0a4a9988322a62b16c6f70bed58ae136807b04c958a636686dd0bed589e2d98264ac4b03247cc473188b21cc2148c31905220892b11cf8b047601fc1434ca38a66328ab10d0df21b2118485a400b874e002c1d2561f8c9a1252b0ec5532a11586e37b9308aa130444951530ba61603ca952c33b2a124a92418c8311fb2094475c411d8cb20472b0cd08b05563d52b0bc22f0d360ce2b0ac22b2489584e18494baa75f4ebc4e455fd88da57f2b08c48108a106fe1ec960d037d12de2cc84b707b1583e2b8955eac1b023c98d83d4ac1702041fe83d49b3f367c67056098a16140c2bc5607896e0b42b02c1f30f5e01548fd4e4b87e212a41e946238906151433084570c02188c00383b51c961ea2a6dc4790efd35de6bb83f923e2003400794db077d580e30094768c47180429484830cc210fc3df88150c4558061fc83beabff0fc465c55fd8c16440e258844e9eb30ab415f82c31eb13da67b482ab057a440a7b4cf7b054a3da2aaec64f2ab919b624e866cabf70c3ca2655cb834a024c9cd558f8e02572a11cc2390166563aa4ad46706e60dc41309494abf312c481355f78a16140c2bf549986c20e2a9eec28d21e54ec626f93b0a3330d849d347dd883e415a3dcc0971a5105f61e3868b026e46649ee87dd02fa1ee41fb435f83660d7a624c601019e52623e5c4770a7e0eaa274c53118910f26831907d0632423207bc0cf07920af427b80f688d313a423487cb0fc954fe056953ea7bb13ac9ee84aeabeb1c141c3536d88464db2af9c361289957c61578fda99bb02e4abc8cdca64308e403f9320abdf07e40fd8e2e9c37386c8215375834a4dd2af6c4b3089157ae2c883d8abd315bc2ba851cabcf11542308f10abcb1424280857aabc71434282857aabc3143c283857aabbf13fc1e055dd8a1214042bc554d838e5532aedcff323060ba2aecc3770e06171c37355d78aee1bf41858684abab14e42a8857eaba74b6c2f855d18a8e158aae3d4e90d7d570e17a81d92085570626f84e12b5d56f624194849f4314c47d08cb2ab7701ec768559188425642220c0cf08be180422055b98086027a3abc52704123e449d08756ab6f06e409252598e0a17c2276c4ed24b2540a9a8d3f526a220daad9c0ab0e851f363ed87cc8c7318e4318851c8b9f0ddc2e786e6ab5f15441dd4c21ab6a134c61084d917110d7e1af93a6ab4f02041eb53bf82264c126a4c70b075d30866a484d32b821bdc6104d498df2308661084132b8e569c9df860b0c0e56bcad98d49092956ce610860b09a256dcae155af98424efc30595a709a2104cae184052b714efe2098c21277e14ec29b92a12b8e134cae053bf8826569cad793bf2b8e1344269896f2b654efe1ce839b07324efaad9c5cd2b6656f434a851d07a21d740ce95bb0dcd56beae395aeab4f571cad355cfa8ae3182ae6c1450d3a0cd2ae5c311070d57266db845d1ae5571e20985caab8357044f555bb8daa122cadd55c58a7e0e92ae1d56b0c16181c0cc8494ab7f06e49e555b38a16143c1dc95bc984356d46105451a8a2118422b84b11ad151466b5845b096236ba610c4d909a630845c44447888e1944a004c21ab663084269841328a20e74ad3844712de1734ade848b077214741e8875d033a27acadf95c1884a2e9aadfc4d1106556f62e68409081e0f440cb95850a395146a2895a69a93063c0cb8d4909755146ad984132b7256f436e86d7080a514424a55bd8226104cadc83b9073256cc61084d3092a1b5432895bb0eba0f444b7851cab77064420384baab73124c24881970dba103aadbc4d509a6135c5dd86dd252d5566aac851cab6b104cad855b3882656bcad8c6f90b9556be26984d5174156b60c884baab571a4425d5369828a4da29dfd3bf08111a5634a86990a3956a602283aaab3f14bcacf55a789ae134c5cd55a5810a0f62aadc54f0ca21472655c04300fa027a2c5c7c919561d4c614407589b2135403a858b079d34de28485b6988f538c69b4c21984214e429e84131a2617cc6238d250cc23084ad285d70a72134c5d384d7173a2eac37f955aab4b14f468f55a388f23e9a623cc210a7234625ffc20717fd30866108cf698530b0c7d14c2187d63084692851f1852567c0198bce9853308460c8501194a529c1ee8c9c9843311c2af8d250a820fac1ee86bd0a3e00fcacf85031a06568c61c8c2909620afcad0808f182a308423382451c45568e28f803f2b3e) (ReplayFast.packedGroup 6 0x10541e381a902661bcc27587e30fb216fc3da83f48b7f1bcc0d48397073a265431b847f01d61cf41a58ee889570d544a6958f12050fd625784ab0d8a120c1fa40af878e0dbc8cf85bf015e1edc39f87db090a12aa00ed65500391df63278680803b30744b38f010efa05d400e8897093e131c44f401d921211ec3be878124a21e641878517004e0a6400e850d06f20d540fa877d1102127c77f90411172131c45e48b983f638b2440c01d0a1a0de41aa81f5124a23dc45c836103b2236c04b8e968f33145c0138299072e0e6c3cc866521ea3af41f290f68f33145c013829921f63d6417989248f0305d4075833b129a0bf437681a706fe1e5439d8781093e26623bec33b07360e7476182ed1e0203ac0ba88c3129a1df418688a50f321e5439d92e71d8e25249b4899e8f331e6426389a48efb05d4461894d01d60bb419d877d112e069c3c0878f8e6e1e3c1bd478187360e749738ec7127a4da44c7477d929a0cec1cd839d0efa4fec44081a706f61e5439d92e71d8e24749b489268efb253419d87810efa1cec3c6879913330cec26384c3113e2664763c1a702660542461c517003a14341bc830f060a0c441aa88c303e629ec497890303b24102761c9090a2e009c76182991d8e51144ca4ec78d760e5c1cd839d1d8e3b3424191a31e223d6e1f2918a9d9b0e5c1cc839b232a3be41f291769d8f0e5c1cc839b1d9a3d6c15c91351d8e0f948934f5b87323f32766c397073a120c76682b9201a3a341f786bd20613b361cb839b073a44e476683e522593d661cc839d221e120c8834ec392120e5c1cd8f0108f61af47648e870572442476183e522093c0635d92d29dff0e641ce8fe709063f82779c399073a3d842418f5a9ddb19947644ee9acaa244a771d17307320e747798ee3202d12b63ec84d70906121c2564ee38122388a6b8c2051945309e0488d28983b114c0138397002a0e7435d8ffd1f0126764ce8fd497cf548c7ea499da0d6091c75a4195832a1b9a4c5c25520010b9632782e4930f0ac46b8444389ae1354221490b837a00dc038939c91d7242cb2c88ea9303563c4a64701a31a1c048be83e71dd1030e1a59391129900b6016842701851c061f1870092f30d5411e470187de3bfa1c3c701070d1fce32795d68fcf3f5471c8397073225e40fb90b900664314028839d21c214cc4c0909904222f9c7a787f31af625ac3f390eb0572116c65147e7873a438428b802712120a84842829b062e1f9c21c847b12cd1fce00e850d124607d41aa82ef0fe5260671c89791212261c4c09085054a1aec85549818a2e009c4c049879212145c01390eb055a42144c0c309053125e600e85050a1a22dc7ea951d0412081482790e721324b743968679210a43ac1568908926b14cc8e448dfa1720f8c86748d7a4660e82469c6d50d961a02439c111061a4bc22a5d01f0bb9014e2a5805290db19fc432c6d50d7d214604588418b424f4a3fcc023002a132c04f44bb87320e6cb284355929a12ec3fc928d06a90e2e7ac8f6886ab0d54164801d0a1a0e2c0f9887318ee578c7d9438b861e145c16480270532008c28980152cba5134af986bd047e21dc04e91b886ab0b241aa928d26d621ca1aac705003a144c28681f703e60d54a9d838a8ff312ec3fc894c90770b740f947f98df64a3444081b72c8d1f9e1cd839d126a4da44b644bb929a1f9c25d81490716596437d92fb0292008c00a809d072e0e6c35e84311d3d1ce639c8c268a371bec95e438b8046144c1c591152bea06241ab823f26390e2e37d8517004e008c289838b10320a64b2e823f2cca4c7435e93c887171bec011851307360e7428d838b06ae1aa411f96612b5a4c7228dc5c706ee06240c69663240e1b9c16e851a8fcf54ec4a644bb829212ecb2c8023002a49f404f9581098e12fc2828513072e0e6c1ce85b70fce234c46f965b11ad1f9e26384bf072e0e6c1ce80910fce26744c0898b078e3b8a3f3c091098e12fc2d283971dda0e6c780839d1e2e261c1e38978897712ec43487e70ff2132c41d47f990824a440118513002a052404e83570d7a08fc8dc47e78976560443444bb803a14341cc839d251a20ec0d484bb10da1c143fc88510b664c242af95f306c20bb49d38189240e083c0f98d7b060e21843f3886e90a359648e847f9897621b4382928d0046144c00a8841013a1fe411f931d03120e2c426c6bd23711fe625d886d06ae4e5225dc4bb18ee21ba25dc6ef251a20ec0d4965910b6106c27587eb0b7613641cc839d183a21441b5932b108212ec3fc86430c8221346bd886089770e6c1ce86890d16219437d8361286e12ea995cc1d10a21bbc946883b0352596442d841b09d61f9439b809726553076946883b2cb2216c20d938d10820e741cd936910ca04cc37781a909d61f9439b8849069e025c60e435586be0d54ab8566782ee46e20d9c1b306c60e12b32d309041e55c2b31c0230a261b5c349823f23f55986013801d0046144c2869571047e051c0f9931d0312067c0cb926b05ba495ab2fc36104d9597637d8357286e4ae2b2dc3c701263b8e77e8eff08aa3b8ab2cc5d107320e6c05c8410acaf193c6dd565587320e746c544e7835a139a60bc0b9182d594e10f964eaca31714204564fa87e4dcc71551f9817247e27f4c2bf1fd1505ea0b924eac9b13fc285856b2ba5))))) (q (q (q (ReplayFast.packedGroup 6 0x1a760e481c70d3a0ce23c0c1a7034a214a39fd4df03bd03de0a580f68e7b3ac485983ef21a5191e0d685dd884e4e6a2edc6fd2611145e8f2879306f50fd637983f4882b191c20a45138122087c74e4505abde386a25dc62105fa209a1c4c1b7060a1bec1ab8388895b1a4c1ad92d0891304cc1a687b8890f3c6c781918107ce3bba242c6410ff620da21cc5bd1015105621c848887eb1fbca75439d836e46621cdc5c50be106ee0dd9498872f418c7e382492139005600a87e6860f16ec3ee4015872e00544b84217862615dc10b4015802a0e5cb2a897712d6126c4b38c77129a0c1c1cd841309765362183c909060e0bec3f988b6873725349b284cd2979005600a808b073625cc42b8d3b251623cc3f4965923ca50fc4b0439b872e25c21ccd08f21260f8c84e43978ff200521aad13308c211548a0430792120bbc49140c3894e120c06a86052b2a10fa013c561101500761898128802b00541838027003a030c1aa89890d6e1af442287b7082a2124154891686ab0c1c00e86bd004e030c1ce839706aa11fc18389170202227c00a8415054a0aa42ed8e9486ab0c1c35b801c81870c1c24d801d004e1af420a80c3095a13344b340c3860e007435e84150d6e127c24d80150186024c1aa82a505523a52061c3f50e7a2532057c6f10bb900761cb8399073a02bc00e839b07ce121477340af87320e7405780c307ca3c3c2418ef6804f009c42b448589063b821cdc39707320e6c1ce87da803b0fbc1f1801c815f0e5c1cc839d2312120c8ba4027890a131c1838093003a12fc1cb839d12da259c21c87b71dce1adc1f18f16803b0e641cd839d1de2120c77e4015803a59540578505002a225a011d16508aa455200ac39707360e7426684cb098a26144c8898f09422654ac7894d002a121c4bd83c722b611548a640158a2e132c4c884a1132a563c4a681b1004e008c00a8913067a24f47b2829929e20c340954505803a02bc2428415095a13344b3849b12e112b61cb839d113e126c24f8895114a563c4a681af0dea130c31b889b08fe03ac43f8349067a1e0443b8885078e1a4c44786bf25a259642d088a30a1a21ea242c4cb1115030e1cc839b073a46842419192815f0c1c00e8415018602bc183849d0cba007424283550126131c42f448582920d2c4a68109098e145c0138505002a041431e830505323cca061c0af060e127c24e801d082a176c0618354860f59544b540afacaa007405784ad132a0c1c2638984860f0524183851313010c1e2298027072e00541838485020a3dc2289c34b122512b60578149003a009c1cb8015073a12b4289873f129a0d2c1a6879890930e5c1cd839d1eb6468a422c3970732115422b848322ed1ede1cb839d2bce3b9c22b8eee8f33244408288c91f021adc136473f8292145c013801502121cfc0828799060a0a623cccef3057a3bfa39fd58f1669144e26380ae895b007420a4485804e00541ce84530e7d02beb2a801d015e25ac2898415882a1214256473f860e11540828f748a2705241cd839d0e7e2634ac7894d0682144c49d473f82920e6c1ce849b134a563c4a683411286144e9b484ce860f0e5c1ce845908c6453a057d655015e0c1c261898e860f02bc229801d07320e7418384ad06aa144c2418e89057e0af477c847b1ce1144e74682bf057a3c4423d8e7286ab008c2898397073a1cfc2418e8d1dce388c121834d048a0d5411e8ea28e7f008c289839707323b847448e23048a090c1a689791d410c1e229839707320e6c1ce873f02960c1c3c087990f6e1f6e8bd848322e11e661cc839b073a405424190208f030e6c1ce8781090640847c782bf08f6468a3c0c399073640547c282bf08f64652183c14b08a6145c013839707320e6c1ce878109061e6423d8ef31e4a3df4128853319fe0d2c1588299053625341838f6a8f33120c229839707320f948049177057e094401b96028f03114c3c0847b0f311ede1288e228f330e5c1ce83e5201a462c15f80370a6252ac27447818296145c013839707360e747798f7f1e560944711834b05620a6414d894d1eda0c1e9b48307133d1cfe20a848587ca0e5c1cc839d229e120c8a540afacaa007405789a51322563c4a68485095a176e0498868890b0d2c48b4385884a572a057c0af0266595400e81a9070a12144ca897b2cb223dc243834d0682236c49e86370dea1a4c96886bf13261684286c5bd0842176a243c86122de4cdc4c984130975121600e9655026602bc1c2850d090a121c256873f0126216a39fd65901262112243c34b11d5121624384850e7b0d2c424448587320e6c24280a9266e104c2058960895b0e641ce8ed509063b62242c6f306d206a4099838109aa0e641ce87950f1a060c256848522b1121e05586f306d206a409984d508a60e5c1ce863708fe03ac2df834b090e1d0439b814f8126053a243c39707320e7424284871dc516fea5795448a1b1bcc0d489832cb221bc481809308464f7a1c2c1a906aa2534286958f120606dc1b783f501560e141768305242e24ba286c94d2b1e2652255c0931a750fd6ac7886e815f595400e83f5134a264431b8981078e105409985170a0a144c28681a7069a0d0447189430d264b444d18417015e4edc47e441587320e6c1ce91570906456a1fac1a9026610541fa894d0956563c057899487eb) (ReplayFast.packedGroup 6 0x411418e827304e20a3446588a52722233a146c28d118d23160e481c725be0db2452c4d302a20dbc0e481c50de61dac3ca878d030622943fb487182a202ac1b781c9038a3a6475f82cd0e8502960e481c725be0db4052887a8a1b4e4447181c9038e4b7c4628151038e09942d085b310e2221c4ac895b03521432438c1c704ca16cc2d088eb11d205440e288ed11b606bc1a088a110e216f42108fbd207e07e440948ed91d2071c47648eb91d2071c475895911db22741a0906491d723a40e388eb03be099404585b311da221c4ad8131035256443f2873702a60d1448348ed8b4205440e281af11b60d0445085bd084251e440948eb91c607240e392df118b231446748e991c607240e392df119a220c4a081a90392071c96f815104ca16842d9850d1289238e12181c9038e4b7c1b688db838e4192464c34710f523164409064916f1e541bd4895923622dc4a3480d8f2620343ca872702a2071ca7f8895232d230e19e82ef27b922f620988b98e06172a45bc1c9038a0c2c17248af839241fa455cc211ab1229631f94909147005428c85070a2a143caac45dd8b42177244ac5a1011609aa442c1c9038a58f243cc09d10f520de04588788df70d24482436d86da1bec466834f11051bee1a1834510e90db64638905068e21f219cc1c9038a4b62198c2fb067a22ba0bec1c51f6505460be8151106e1bec44f843082fb05441b6817d110a228c20e889f10d505f61b6889502a20cc441b81c9038a071ca2f9281050220f436e85b90d9e1b5c4358191280e0ce49a986ef10a6212c0be884705de4d920bec84f10b2223c262817d10c50cc644a8151039207140e3945f05021b7436b8191280e0ce419888af115a22dc455433182a20cc4a2f86dd280e1b3c4529353123d22960a8945f038a071c19888a503921b5c1408191067224c448388b7851a420a452d35928bd0cc61b6889502a220dc19888a511160cc40e481c71153420c18c9068914b1bcc451889f117e22941a088a128be16e4262817d133522960e2947926c90cc60a8836d066207240e281c728be4a0414086d7293e2512451c837038a071c940897e86634cdc41b81c706760cc449b88a3119a077c132808b0b42479a451c1c71146479c12682531f85228e0e3824b04a23f0a1b6c6fb02a220dc4be88951176227c4d085bb09b207240e281c728be0a0443388850dba1b3c36b80a90322501c19c892912820db49a9895886db0db40e481c5038e1bc40d5908320d2412c18d82cf863a0b3416792b0913f07140e39280912b05440e281c72502225244dd56506cd225e31f82ea912b054441b8895112e2214435841d12fd225e0e280a6912b1bec0e289a1014e221637d8151106e22544428866912b1bec0a88837084e107c4be488f90a6213c1a08838911745bc99b888588362162440c88110ea0d044664881867e0d3444143318392071c198833303221b5caa6487f838e09ac19d887f10d625fc4ad88a1015a06ac04980c126b61c8436187b507ee12fc1e3899a90ff071c13584bf10fd0c1e0d5830690ff0cec1ad887f10b2218c41c8853109e1e04700933e90ff21fc04981a51102253c49b86f120b922062dd80ad2a7e03044ab93bb0e4121fe4468899110e16ec05683c703563de499f483781721744aa647cd8f9a20da37dc15128be07149fe81c725020a040c486cf288105460a891c310fe1af437d487f82a22314430c1c723710536155814c8df71bec0a888c510c221ee0e3941e90c3470c0a8c86129be054243cc5a1298505460a885b3298521be2d994df298521861b282c502a305444308878908710849b2415182a223c447f88e9069621bc07688f5098e23ec8b7884290df21dc43788ee90ef07240e3835b25bd21be0a888f111d20d2c0d388ff0de221bc1bfc37f0f2a1cec973486f82a223c40e282fd05de2404aae88ec90d3108499b486191fe1bec0a888f10de20d9442195450f26203443081c5038e09942d08425292e1762430c15111e223fc42186f12a8a1e4c40681c5038e22a413295330b4210942ec46fb82a223c40e481c706764b7c477833d11d10c3e1b082c5838e589a0a8c1c9038a0544b1e88ec82a331dc37d815110be23bc0e481c712020b14474828d05e643ec87990711fba1ae41b090f904922312162c1b710be23bc0e482ed061e23a4454828d058a23fc8cc88c503963f12162c85f11de240414688a90df605440e485d50ac25784162910103960d84462415182a21bee42f88ef11d20d1437d415182a21bee946887882a31bec0db926b11d206dc0a8885f11de0714182830f11da22a41468861039623141b091992bc2387a430c1c91f8905460e488e902a20b0c15782bb06223f720a8c8e90292217c47781c9004a07140098151020a0c44aae88ed051a3c7c15c8f5682a3131c47d81a911d2217c4778131038a054439a87832aba23b4a0284c311f1217e0e481c706ae4b7a34ec1450d39216e4e089bd093e26fa42bc59b1bb521260b9884580fa4d72413c5e30bd655aa40fcaa51539202e7ea84591fa507f62a3852703fa15923fdc5330a4a3f5a389c03d0e251fe65a0842713a91fce86b90df1e96207c7e847138e260e823f7cb311a5e2c723f3c77f02491f7634892c28fb74d7441247b9a53a027a3dbd1cd21611a6e00a86970d3655a23ccc2ad28ed)) (q (ReplayFast.packedGroup 6 0x4f1a482c015297d240e00a950c92030054aaf413b802a04ea08ac015022923fe00a958c91fb0054ab448fb802a4d9a044c0150111173600a85cc91f3005492d48f7802a3e3247ac0151edd23ce00a922491e3005490f48ef802a4e12476c015281523ae00a925291d3005494f48e7802a484a3dec0150f79238e00a922a91b7005497748d9802a4b6a464c0152489231600a91c0915f005494248a5802a45e2451c01523c1225e00a91e280530054014451d802a147244ad1ff2c1a3f04aba488fabe23f123ccc03b0c061e62440c97512de127c4b441958326065218ec503063921ee0d5838290f306a432240af8b7a02ba438c33b1e65111e285844689db06bc27643278a4e2ffa167c327059d217601f8934905f184caf6480d99a63202274c03709d11fde382923c8f0f06aca81473f89b65762394c6492aad1c566108c668df7308468446479842359a31fcc2117ed17766108ca08b07308461a4519984236aa286cc211b1914166108da286db30846d34339802a09bc0a892e8863b142ca51431b85da476a167c59724590b3617e94e084e7069ca384271a63649da0efc5051f5e3f1c0ff8e068377546c7e8417f82a2241410f88c6814b05440e3817f03be4ed40dd817f014a09c4175827311c220fc21193a9058b4cdc4674273858a06ea138c1bb038e589c052851500420f5c262817f11a223741e390a48377029494681ba826f04dc2c141bb838e0b3413285a1014a098c0bf8151038a41948228273037621ac429827120ae104c21093cd10cd09c605281af0996219a0ddc0a504e206b40d581ba84e307140bf9045038e41944578cf10116029413882cf0dde1bc40dd42cf814a256c37984cb134109c60a8827103be0c74139831b02fe02941b782cf0672256c49591b3114a104c9e689a08673109439442cd82fe22bc16681df02a20dbc0e481c5038e20fc47288cf015616f40d586f1267e41948228cf10f1a0c6c18e8715059e1fdc083889711950b360ef817f02a2071c9da41df8392071c96f81df119a05fc8e1887a83bf071c13281c9038e4b7c052884f02fe05442d085b3128a4a342de84252a9224c20bfc17f059a077c19f833d058a231a198c4231a5d077e0ef82cd02fe0b144678343120d0bae21493cc85cb06ac39091e524de1e4c41786c307050b3616681c9038e4b7c0bf8931058a1bec46642e39d3a091473f42cd82fe4ea4052417f814a4a340bf4259884a02542d2872883bf4a34052417f814a132c0ef815102fe09640ef81c9038e4b7c0a8884f128a24144a081ab0b7a0d2421388cd101a540c17e82ef112909660ef81c9038e4b7c0a88259109e25144828941035616f41a48331084e2334406950284b3077c0a8817f838e0cfc19e8915108e231c48c850d02fd077e05281c9038e4b7c0a8893110a6241c4ad8343119e077c132808b0b42132c4ac86ef0c8d06ee265895882ff06bc0ef826501161772052c1bb014a05fc45740a5837602940128f4282ff05fc43e81bb05563f220ddc1c9038e4b7c0bf8883014a1be41b6887d067a06ec443417f8e7e05fa012c0250026131c082418381da131c42e417f82fe07240e392df0042004c462883f111e21e20bfc0a5252222040e481c725be0084009873f013a0b940bf873f05d6232444080a504b204cc26a8151034a02ac0e481c725be0dbc171871503060b343c687710f0e232caa2837b249e1b0c165882e85c712a40e481c5020e0ce446582e305da0dec3ca84c70e762354a3888c68673041c28c80250216236426381b9089e4f2ca34849284b300840098243013a0962175c8c91102029401080130e7e02741758259097e237212cc1a502a202ac0e380911d0a0962175c1c9038e4b7c172c87b11990b360a880ab06de07240e2871503061e343b8954506f61b0c37682ed04ea0b944a3821f11cd05fe4648881014a05fc16688e9039205440d280ab038e4b7c1b786f1267e1e34678926f251e0bac38a813110e10bae0a885bd039207141b7810705d618fc3fb83390392071c96f8871897e24fa166c1c9038a05fc0a888c91102069405581c725be0dbc26a8133059a16f4378933f0f2a1e340c1810705d618fc3fb868b12650b360e481c5059a55141bd86ed05da0b944d342cd8392071c96f894502a21e343c1941d0e7e23920bfc151119222040d280ab0392071c96f836f038a21c445184d50266236c4a2892b134e1a2c37682f70c8655143ca817f03060b3482248db834a4cfc3ca873b2af5228e46480a511d205440d28881267e1e34937928f0de207240e392df114624fc10f88db11b9228e25f80a490e3232405288e30b4221c445188e9897e266a451c151070b1bc41c2487191c616840a888c91102029443885bd26aa104ca0a4871925604cc26a84a9110206940528013098e4bac45194df01263b4c43883dd1dad238e44081c711c6537c1358edd11c9238e46488e90262238a474c0a5097e07240e392df128a24fc09988e3834a220499f87950e762204a2c48c98e7e07240e392df12620084009809d1192233a440c8c511020d041a3873f119d236e0a881c7070a537c9cf48818392071c96f88c512621cfc44048c5a5220292286c6ef1231029639f80a486730c74457428d86120ce2052c50d0392071c96f8151038a0294466887511c204c40d488c5115e) (q (ReplayFast.packedGroup 6 0x4b6418482c5118105f60aa81c9038a06a496c83092bc205f445941a984b2144c0aa81a90e710966127815502a202ac41c897f110a24ac2de86e9107e24a40d68258907f22140e2937f2bc23ecc456483986c202920c1c14d0392060a41bc1c90fc7420c86f82ad1fa1093e2898151029a076412747859cfe3a9c1568eba8e730c545398780849f22cc0d4c73902ab0554189945483070b2c84582b91f8905562898c77029a072496281510352104ca0a815503b2060c49541a982a202ac052833b0fc6076448f892b03561e142de81a92822204ca30824f11951f8e0a880ab014a0cec45888bf03561e142de81a92822204ca30824f114d05360e481c502991e1617d82ef11591e060e48771a13e3f1c156907c8edf10d420747398a0e0714287857904291b0e0d680c08a271aec05243218dfe514a0c1c4271251055645f883d084e22ea0a6d0411f5e0ab482a402590aa009420c895e826f19e4a464025814a0cec0aa8025026e05ec445814c82f706b437787b50fc613aa0a6c13702aa05ec997802502a21bbc0a6881128c60f9c69d417b814a05444a7836106c60d5c468888d26ea24da0a6c1ad0dde1fac275413782aa009437780a502a2216409b885306c60d841ab8839107e213c10f8e2b0ee21fac9a14137804a0554052833b111500960a8814d02aa0094052833b02f60d8c1b08357113a21d44418137097e22620bdc151029a02ac0aa80250b7a029419d81c702f622344a783652a92518442888d082f705440a680ab02aa00942de80a50676060c0bd88868307054405581550b7a029419d88a102f71bc4aa494612a8a1e543dd83e7265d05360128155014a054441c886706c60d741b288a1109e20fc0bd868b0982218a012c155029a009442c8867109e0c8441f8131014a0cec1b0878110a6211c3788381030652ba190c13102a2029419d821f1c561dbc3c283210d1612fc431402582aa053401280210292004c04e81a502a202ac04980c10e421c8c9378737251e1754283851502fe16dc43088cd11c2191426388d4804b02941b081550292072401080130352256448380250a263cfc78e82ad2c321ae44c6451381da131c4a941a982a202ac2de80a5067606a2187cf551e7e0ab478e42c5abc205f20d4d549106e51820a6c87702a205540d480ab014a0cec0a68357119e024ca30414d82aa06a40d281510156029419d809127265184391873700420524009809d014a0cec0e481c706ae5594097814d120d06a60a480a50676054401081c700260d6c1ab809d107e214c42091b482ab21fc43581a902aa0b1443b8940858b23941878877126105560a88513015606a44a2887f014a0cec0aa86c3058a21d444386f3270d0b160d680a50676054416288dd01224e4c8f287930ed624c434992c0858b029419d873905891b0e052833b12fa23844a089590d3a1b0c4cb4155835221fc052815506ae25020aac9450a2606a4052815506ae220a0aac1ad02a2255c46e809127261c8c39b885f126e24fcb27817f014a0cec0aa80ed098624e246ec8cd0d3a23724abc0a50e720d5c4664739835a029419d815101221ce49c94513835221fc0528867109e0d5c052833b266e214a0d4c1a9128a21bc43541a98a26251443f80a50676054441c885910ce20fc0d48131043e38ac3b8876f0fd61e149c086c109d5144e4a2887f02a2144c4be88e1113a087c0d280911c564dcc9c9451380422514009809d10d6255c0a881c7111a144c4684957814a0c5c1b3815112ae21d44ad877126324dac45381d912ff2214465495b8e4e024ca1f495782a2087c04a964e928b02941b1887f014a054445088e512fa0d741b2894111c2087c715876f098a1e14a0e899691cb029419d93369143029419d8151129e0d741b28931119e087c715876f098a1e149a7895690d721fc43588a112fe2684052833b02a20d8c1ae836512b62514472876b043e383a435c86b10fe26844bf80a50676263c99b895a931f02940a8836106ae23944a280912ca521fe4c7886b099622840d2897f014a0cec0a88021002621fc04e88e501224e4c39091e524de1e4c715821f128a0d5c4ad802512320dec73f82b71cdd21fe4c784cb014a0d8435e94df10fd263e26580210026263c4c880130a0e47c4010809d0a2a00841eb81c723721cf446884bf078e23724c8c6bd0149263e2d9898d813e530a0a6ce7f029a3a9a49ec0cd1279262615c8b34930b228c0924983965a2cc424d8b2a9303016c7af497b8dde4d0a4bcc09324cd25de048935a92e7021c2ce823c8d8702b40d58095270e0f1c06086c327721c824b8c1b126611df637a877c92db401c1578fde92d702dc01449698136026444b4967a3061034ac444058b2214f42a891f1001a003c1df83c107b2101448b869524461b9c37a857888eb14dc23a860b0cf218f24b0c475291d253602180a08003000400380f49293143c283857e928f15c434d8695028d250e34886be927b06f49eb493b893653e249ac553038a14dc33a920f2ad6166c28e45698066367ca4245678ad213d42b347cd805e019a2aac5552aa510563e6841492670bec3bc4015802a4dda497c01529d1249e00a964c924b0054b074923802a585248ec0152bd118e600a863892370054ae34695802a1a5248bc0152ab5244e00a95d292230054a9b4909802a) (ReplayFast.packedGroup 6 0x50ec3cf8809026e3e246598bfc826f186c3158beb179611fc21b83db026d18ae5e8853108a6034423c846b17962ff401d8601019e18ac21f848317de3d74ae08d1b1986198441b93a28c57114c06887bf102a32ca2bdcc1308f611dc5e58beb17a214cc6098cb717fa034470e44df9a3620dc21544db81a2066c0c68b35024a136c7ca851489b7034426d84df0a93128424e8b44813b180404e451581a2136c26f84e19682127c59e44dd8a0615ea0cfc19b0da2063436f84dd0a92067c334887f0cf9137606884db09be114c4c1419f9c4a19a40cf84dd01a2136c59880d11a5e0c4458e44dd81a202f44e9419f89b613840cf89e309ba4c4c67c44dd8a2a30da0cfc033073e389433486790cba137c26e8d27033e180c300862a8cd3034426d84df0c7b2cb4598861f893e2cd22a4c0d11655145626d84e10859134601881fb1b210f6e2978c0a873b1c7c3e642eb8a1618f2163c0d117d64abc609419f81a233e49578d26826f137c26e8bdf1bce2ff2069c03f287503461ed851505d6066c0c6812510be114c23c886701a2034c65d8ca7192a2f44297803307421e6c3d1879f0e161efc38f87d30bde2152069c19b031a049423c8cf903360634092845301d60bac09b833b10c2214401f853307421e6c3cf870b0fa6034c6de82c71826120cade84a70ef6014425286eb10420ed42a4866881a7114c299803f0336063409283a10f3e1f4c3cd870b026e3894371819f01a62ff441f84a705aa1984a018a7b1a360c8c285820f23f607ba069c4530a6600fc1d0879f0fa61e8c38f813702ea03ac0288ce100c608240e580d3094e343a069c61f0cbe343c3cf87d30f361efc38581370676214426f8483076210fc252841d01a64d9461d962d141629141ce8a2881a3066c0c6812510be11e443383ad08a60f6c28a82eb10c213446a18c89178234cc4258d2d0e7218040188051235a1e6c3d1879f0e161efc38f87d301a1219e42f8c8510ce066c0c6812508f233e2433c45317b61d5465f485f826e066c0c68d2102490f6e09b84db09ba32b442f8c6f02ea133c601845308f235b41ed8d7f0eab00c43aa943a87b711e46b68453180600c44308d39026e389426e84e128761e6c3d187610e3e338443b81f70412072c6648d1b05aa21d4a018a7b0f5e005c191851104de336c1ed882d1b29217e1758dc7058632b23aad27910ed1c6e91f887685d71aec09bc86f1c4a21841758be517a22f7c15e860d179611ec06d948b178e04dc62c42eb90de21f4175888110c232b438d8c591c1234e4a328c3e8e370af46ad42eb90fa21bc1758e5510cd0bae43e88831a3621bc2158203198621842938e0901d6217c35b82eb0aca1ff440287550ea61c6c7c882c904a63c9a175c20305d6389443084db09be207c18491d502fa094c69f488390de220623d8e0890ff11ec092487d83360634092886f0a6e389433c886108f6504c675487b88aa3dea437cd2710de33ca43bc031009e07ec0334875841e33ea437c2bf190921565df860109a2326442a805101a3129c21f83b1094a018c32f80d101a602b420e81ad259613aa28ac437196e3e2428a485381b605d4429486b803e08fa430c861054a3212433c4db09ba382462c847b1f2e306a431d2790f9921866798c85055a1aec693485f98ba11ec26d84dd18b23e5c615485995522ab242acca709063262429c479020921461768e24909f120c2f794cf28f9212e60982ad17bd211e2a9857c908300f4985483f98062f4c5fe85ef8906490228ac4dd09be14546f385ef18d520f629882ad2a4918ae3158cea9073007c2284217842e2eb241bc1d71b72080c5e847818076549a39ccd33090634c234ec7e923ca1b0a013c6410dd2009a315cde71a1d17be6de82c3194d145628a8c79189e0ab462d45158bde350c1558cba8a27144428185b686c71c743e643218a7a16da175c04f00a232fa162c00d1a9d0a46028817e851b128496b42758ba213841bb8cdc84b3081c1028e66849f1bdc9f14217883a107c5dc41d9a3063fca0bfc483019e12943e7870b0f7e53420aac6030a52162431588150ec21dcc148414d816602dc476409d8a6600fc22d8de8804b1e7c3ce88090e1e47ca010c14d108e053401280a50042071c0098155118e0764483835706c605fc43e809d01223a720ecc0a5004214541bc81d90de21bb43798919166a24542e282eb08520d9c190869d07b107661bc88c7014a0cec0e481c72a8a1e3493781d910fa0d9cab2812f184d076646381510156029419d835d02fe4a3c48c82eb122a108c9c341a984ea1b149c04155829a055448c80a506c2241c1b2824f10f90556052836510dd05360e28155029a25240d4414d82aa144c0e492c5029a22cc0a881d9124106a67d988b282ab05540e2821712ea2154146892102aa06a401285130c864dac052833b038a08542af894b0dda06ac43d92ad0f22208cadf866912de2204310811312ca3ea4444825908261de212cc423106d06a60aa81c9038a0bb46df857726d64b6412c81a905fa247a12cc2c905e606a2127c6f1014a0cec0a88425012646ca0d4c92d05de25720c1c64d0d0105f673a8f9082ab05540be8183058a20f20c1c1c5042a05f4283850f0af105f60aa851302a20724962884b029a060c0ec8781062620f20aac1c9038a0554127817d125a)))) (q (q (ReplayFast.packedGroup 6 0x1bf42f885c1198534ce5478a8d09362a4a698c01703d934b66118d1d04aa3202693c3e7239d348608e95891fe5346e9528edc9a2b3f2485682091c61343e2a7865a9a1355fc11d4cff8dee1afa67dcf43058642c267ccccd048a3202679cfc7048a418a675cfd1048a41a2171d41f05c609441258fbc997f090ca4d8cbe99bb423475482511f8d336e2d485af114a2fba418c8311f923aac12a90ae99a715dc189821a9993513c6dd4cc38b8600548054cbf999a50846114cbb919a0fac1ee8eb08a8b149429090bc8a87150c2a38545077e412265bc03d1e3932661738c990d9a1b748ef4cad8a5a380a653c8511da132862b685e10bd214d4010851d13c616443ae4c9997720b9a64ac1b7222932265dc9362990b065c16d828698f315c42b586730cd131be1d4812898d7122c26f459f8b3e147262ccc590421319e041823e98bb20149344c5b8a5e14cc95b903c98b3154c41b4c4f907e212c23f4c3f8b261ae448086b30d0130de43f85b692eb14d44ba4c359bb606ea615c27b0421308636e86cf0d0130762a8958498370dcc26f86978bf21a5a24bc6e10332125a607c6d5181d304e480867c98171bdc60584de96ab2d548fe43298b360ca2607c59f1771302e2aa83c10ca2236a194c3290475300e37b85f0903f03441e0442b903e10aa5ffc8ad03d92ff636f8836978f1aa45e34bf78b521bdc2d786a717df2ee426f4beb8daa0c941734be580aa07ca5efc8ed02492f6e37a883297a7171c137815106ee1bf448084de97071b7c0f946978d2e147232ad3b10caa14724acc9591705238679688e127b640e25e8c511047d2f2e0cb818902552b362848acc883727c420d89f2978f1ad426f4bc18aaa0efa5dfc3670d6624a4ab24bb98cae194c28e4bad8b32137a5aac66728612d3e263843496974ec49634acd8a22196a33bc6710cee137a554d2471b152a96b1182829547164c28e49d78842275a54ec6a70d66137a539cb4b05e62dea467c05b119d02ee03f80ba934f269c539916d0cca459a539c6630cce45aa522c68d0a3919fe480867e9453025c04a89ae941702445124a03a4e251724d3d1252242198488f49a5a3fe3a7a41dc55b1075268e0eb81d10f1e0b7c43f851c934356ac267499f8dea1afa4cdd587047d1c4e0b6816103410e7623190230e261e8c003839c8f0301ec3c093f28ff31fe45a14999a63610c24cbc4e309451e0603d86e702ca01643c04995836247d24b2c0db1251209e2d786f7104e1a7c4b24567a35a19842b3879c93270ddc13d8553132524ae495915e932715e44c8c9010cd1263e355883e804b198423080252359263626580a29303010c6f8497f85aa52ea4aec5e112b925f637e92710bed25d669b857892df1b7c0fa496d90a202824b2c6df0a39257e6dd86830a7624024aec0a50ada14d42f3877b0a39242648481a0928b036c014488f928a223a15bc2b705763f6a4adc2b71fa125661798b4e92af2b3455a8ab905ee2cd24a9d50721b9253e9e288dc92973f447598251214d251e36686dd0be9051e0a381a0928b0b0cb0c49418a6200ec6f2493fa86a427244bc897092524e63e984a2926f1934a0049358c72067a498c2f716a924b67598fd1048e41a2495c2c31ee524a63c782989243492caae854f0afd006e00c801b002e15ac4a3491f8d22051a48cc3730d36137a48acfd51e9e0aac842490784a623ae1288f1491cb0af415f8f5491c33cb416182ab222123765738adf093e2b8a46ac6810c920a62468c5c528d9159e3878566919f123c9f248cd9d5a42d41f090b291973bec8db90d307ba42f2463c33f29f123161ba811103411a6618994e687170e2c4b68f2087a30f4434c95ad082123061198143271647ea45fc32324fd22ee24584b3096a137c0688ee491630ce414448af87f24b22456c05900aa068230bc0e70c2e36d2453c209194522862378dea913b11b4a9047df8a4647a2363c5330d8d0abe297930c851f0abc147475988ce1f7c3ac901c913320840ac81a0911b11eca45488b81060682444c2c325c1221e7ed90ef041238fa068c0d11301221606889348aab03442aa440581a21012413c0d1104d220e0689582910303447d2487f81a23f8a43ec0d12c8121be0688e9290cf0344b22486181a24c822e7c0d10b9d217e06895048933034424c485981a236a242ac0d12aa104ee068813a90a30344a5c484b81a255e241fc0d12ad520de0688a0290670344ac5482181a23fea402c0d11fd91a1e06886868f1f03449d5478181a223aa070c0d101c11dee06893ac8e73034492b46e781a248ba371c0d110651b7e06892be8db3034446246d181a24a0a334c0d1115d18ae068920e8c47034491145f981a249322bdc0d12401145606885f881af034406b44df81a21b9a0d0c0d10341136e73e905888572164551437f834e0d041bf4273834e0d2c3c78272858f0344abc91a8833f2404340419b81a226041df418d8a46188a09bc50b0a0615f2068c8511a2a38940cf818d182604dc26d8bd101a2197433c8d1b0856137c66181fd27461e04402803f17961d4c2bd8bea831b066c0c6812517a214c430d813701a23e245fe860108ae1454314881d0ea60b1c2bdcbd101a21b6473d8bc72462303a163cbd117d600fc16345159f122ff422b8514826f2f4406884530af614c43158beb007e) (ReplayFast.packedGroup 6 0x3e6a495c92b1ffd262e1158bb884af095c4c54aed95ae34bc5764ee98b5a3ba2438c46108ae453a1c5c87107153db67f5947d205d3dae355869f17dd1e060c787809ed305bc0b181a082ab429c86f908320d2055486e416b82d6057c0d04f67856e0c6c59a4c0f8dba303a59dcb3b1e393d867bd8fc687d343a485c83e921b1387e06f8e1e8d2b1a5426f4bad975a0f4a7afc51107a53d7653383f514dd2fb65f6851122053c467a38f1121953d6e516860d1adb038c06f8d6d052d0ade15b8fc71e820b0c84f4f59966a29a42b08b329eaf2eb41ec4ee3857a3b8a662cfcd1fa633147e24f33a3fe1cf2796d1b9064620c2771c2ab20fd1cf6771873c8b3316542cc86d12bc93c9e36e86cf204a51b2792d099211e118c7a04f219f8e3d04155907c975b16545d64f1f88964b3a550ca9f1542109c4dd4ed584863b5278dcb411f0e2c7a78bc4b1259d3c56258844a806b00d401e80391cdd0ade15b8f1d05723d52788c2c31f992cee1608fda96732cec59c89d69e1f0aa415f8fe480cb07f4293806492b7256c7a54ed79dae3f5a781d0b51fa2437c4448f4a9e0320cc5c14eff8e5223a46d44cfb99f63f2277ec0db29e53bee738829a9df33d2c16190de9def166c2cb86769de75794a9a4ed79ea20b0c877488f86ea193c43f430f911e0c3a758c6f5186e19f21f6ced712e50f8677983ed07c23ae21f6c3ed07be3ac2779ceb3219a0f9c86e43e187c2434a33fc6f50cfd125e24b865497df0dd45f74ed3a11e3f1c7698e229de339fc7e583e51f9d067e37a819e9ddf167412095cd011d3b8e77193b31d713ba62da8da89dc70f8c7714ee79c463c747e292371fb53b8e1f38eac9dc33ad41f790e8847308e48dc41eb845607aa76ed31b255247e276dc4b708213b0e01f8ec29db31424280857c9daf508c8ff4e93a8623a4c23291d89dab25cc8dc44dd8a16137273ece7d15193b4e993909e9b531bd46d4480b90163c72768c18b02f13b3629a857d0a1254d218dc31b29f6426c330909e9d8f173420740359d5a00d47a24ec3807239fa479d40d11e53afe0438028986f14ec3558c369d7b1d647e24d3789fe34da0f5c1eb0a39242e066890a84e3460c2ae82709d4f3f5475a8251215528167a88fd70556421a4bbcea50e55248e85f90d507ca3aea32bc6530cae23eca274919a1263aa41f2908e8f03061c0bc46d38da61e02488c6fd123123c61a6897682ab0aa40aa44bb893a12ea09dc1b102750cce502834906651d6601e875882f7109c0bd48c98a02248a44fc89f12210c76288831c9183008447845c9804223221e8c5c907a102c605888c0851b1bac1464ea3883e4cba750c4b108d614041ec801f0a06113a74ec5af0b52008428e46df83ae1b7a2dfc1a50b7d242e1c9890a9893117c6244073838201ca613c34d184d03de01d80f69d330d149a84cbb9e82423c7e38889213d233665d88cd219a0f947594e97a44e07ac9f84e959f9642f412a8eac9d273c747a982551cdd0f761ee83e9226d0f7689d83dd22793a3e82990c90bde438a746cf451f960aac840459f8042167a745d4b104cd3a2685f8fcb05863d12742d0e921720fbc75a4799a17e42047e587991e8939f65808b712b862d4a00dc6fd0bca006c26f4e7584ce39c41204e739ce63ae49948eb29ce739cc85a83ef21b939ce1f683eb217939c6133832304d935662f085e70aa6356272dd1a723610456a13811494e729cc177945a9cab212c24a4e499fee388c8974e4393220054a3d4e2586b6090270fc0e30341386e68e8e0f87de308a5b2c6fd0d01257e2d5895e8933044c24c93c49457425484783eb1d51126637084989443513c3424a1594422854592834516c9285650a834b163128865158a15144138367a483e71cdd38264a184ce9c0718ec46c4e018a22166c68784de9b5736ac94b459f91b2167a6f1c0a5120619e49684ddd9c0237741f18de29c030fbc1f28e5a8cdb19043364df181c221f26f5cad515ce0bf455d4de9920a137a46dc5af0dee236c45293b09bcb1a5446c84de8cab195426f49278dfa249a447c0eb111d371e48091489b7f158c9d0885c9b7b171c9914db991ba253c6d5c6d50ca936a64808c130d3e137a56cc2ff15e62b625f1c08507a92f8645681f0979b50f456241d983b2402a57cc5f911f92bd641f948c95bb2b7457184a115cd2bce17d830116692bbe394863722921b5432588db19fd2ba63498cfe840f2ba41039003040a3922103c20704163832574d1211fe20824721437d8dda0df2507ca0f15d22be424e8af295d32ba424d8af4941f2bbc5078aec83ff07445f181fb191907e60e88be103fe07e45e64c8b8c1a23625f0c1d117c207ec6454da7893e576c52b4da383ae07bc36fc1d10dbd187e562861f15812ba62508a0f893e2ba2506c5090a22196c2fc41d98c72571208ec1d902390d1e0808f66867f0d1c5074333867e0d345064141866e050449483329b3f58a46634d95a59e2caa6c8c6ed20b9136e26d943889331264ac2851c9b1b194460d4d7f9f9642fc15690809adb0dcc0d0412d825a38ca6b3c0a5002a1afa030c03100c10f0e02d81130785241e74789071db5356e2cd823a9ab30dd428e8bb90f1e51226a7c59b09bd23ae8b488eb206d350e54083f51525349e6938e8a9a7f402c2f84d3994d22a041778a749987)) (q (ReplayFast.packedGroup 6 0x1b4c1cb446984aa07e40948b51289a11a48378a5b14be27e4527831b255611ec5268a5509423e72234d44d10b609540fc812901d626944188a5b14be27f45c0831b0c3611ec52a84a11dc211a2536c31b155a27045448a01155e0d348b749a597961b4c094485b90b6171412a8c02919f233c208485b84aa513c6dd8c95134a07e442d9589278a3edca188a5090b7492c42d49a582522f2c12a946b03f22d44a278dbb192a028c2a5d1d3132a29b2166c1131fe656140f9425584aa3b3416642d38a6a164c48086f50d021a7c4028014859b09542af81f905a6152c98d82cd2372296c52e89b3148e16f470242cd859a31dc12a82d3025207e405191d302e241bc52d8a5d1366293c5258a49084e1dbe1778d2e8a970b4c12a855f03f2152c8dc8a5b14ba26cc61d8a528a970b4c12a81290abe51ac5e581f916a22a6c0518995020205c48378a5b14ae29745298a550dde16ec24d854a85a704a45e586d3059a09541698acb09fe140429c8949134a1dbc1e0954f2469269621989a4959704a45e586d3059a09540e381f915962bcc4b9859d27fa17442a98e4295e704a40fc82cd04aa2f2c3698acb129215f42a8841095972a6c219895314a126762188952911f071c7c242d384aa0b34089864d183a15f429b86f50d010956166812928d62f2c0fc8b510ae215ac010849f11f20b4c2f485e118ee095498e888f14a200842f0825518ee17a42b582e3125a278c20783c112ce00640d88bbe911f022c02090110eba29444db8a8b15262a04531841d0de633ac8d942d3825207e4169888e91f3008437e92c50c9e1a0479c860d15f1223e37391b914a11b9e0b980a2893f008437e812902264614326961f0306062c3058de5204d0b4e09481f9059a2f2c36982d30bca15c41d48a51004234b4579859d0e790b4eab1897307c10b3624f8ef3093e0b345e581f9263a17a437395db111e0b4c7db899c8dcf146c24f85e9025207e447c8a6d01461b9a536c10108562d6c84c48f98042127c2f08113230a30740c588da893f16041668bcb03f24c7424f91d311f246e452d8a5f136627e46d380931d6923e624f888fa3a6028a24fc51b059a07e424f9185111e06c48dc89f914be293c52589b305ee024c754449f91f2296c52f8a4f1496295c17b849f213123e65ad8396911f4cb48c242cd8b0204a45e581f90da60b3429a92e5293617a42f392dd0a9e15444029207278a0ca47db8ea705a50b360948bcb0da6146c2af81f9111e474c47c8fb72862297c5278a5713f219041668a4891f3474c28d81f9244e3fec528488f82522f2c369851b03f2216e7f38a508fc325cc39e46e796b642647178ea9212a02f442d46d3838e010403d949d11461b9a169ca5b14be295c4d9849f1cf10a8e54b8a7505e629a211aca6d166a127c53741f989b60a8c0fc81df038a154ca84812b031208d429a8ecf0afa1bf412a931d1f4a223c6ac42558b262bca11ac1df0aa60a8c11a89490afa14dc469825517b63e9212ac2a30252077c2a982350afa14dc4698539129231dca84812b0362062432e86d304aa2f6c0ef8553054631dc0eb8f8905a509567c78ffb127e476412a8ff6846b04a40ef85532a1204ac0c481c505461bf42b88235263a07bc962864f0d023ce430688f9122108d6151823515961f84151812903be154ca84812b031215c437e81f9038a17d474a888500ba1a0432492c7082210b2565c12903be154ca84812b036206247fe8571038a31dc7fd92c50f5e171c7f642358252077c2a99509025606c40c48ffd03f20a8c41882350fc317942e28adb1fc508d637e81c5110a234c3408833124a1ebc11a941b15750b4e56a8ae315962b7c17a82d30fc13a5637e956f1e024b14469869b1e712bce37e85710ad624947c2868092cf154440f4949984214dca3642a38546136a17ccaf316f60bfc58e42a383f204a42c08f8f03be154c96e950925ca14dc29c812b031206c40db8ffd05f217942f689490546237491386592436576c26f927f065a4c72151cf8f127e3fec8ec8ff70cca095612a8fc505463a524a4c5810252077c2a99509025606240d88ffd036e4b947c78fe711ba18b456e42f9825216040ef85532a1204ac0c481b11ffa06dc9728f8f1292561c4a382f91932036c7fd88dd15ba253caed810312ce017475f931c9ffb50b4369931d268d0be62c081df0aa64b944a39509025606dc0d88f8f0e4a55bc4a7942d05f224fa56ccaf315b22ae27fdc8311e5a0d9a12ac20504aa38f27fbcdd7040a39fa7f6c367046a390a7f3cb5b127d3dce8e589d71ee642c2270c4e116693e3e7c790989fcb103c05b93469fc73f4471a820521293f86402851c9fbf14e48c749a9812e02544d44fa98ba23ea27eec9b708462a4a7e1c64d07813ea605c82889f4b154cb024ec3a8921eba74ad1d91d2a118476192af0c063f141028e2c9f37149429591469f2f165c2cd862a987f071c61f49398f3e198449c462d88de124a313c62d09ee189a0e5c1cb07393e5615f911a9f1f38e41028fd49f1b22b49a34f898e4a4a8c0354f858cde19a27c0c53f1eff11dc1d24493a4361c9424884930ab64a8a7bed5db03da460c0f7811b2b093de62a8857c9eeb0a8c7e24f7385723f227b8ce1f0535275e8e5908c920f10944eb48eb955a109c4e0425791d6095c4834f6f857e) (q (ReplayFast.packedGroup 6 0x23642fa49178c963f0a47cc3fd034123ce50589de81fb15dc07e48b39c6a3f4486d88a721691a56847904321363f1c3fd85471b7d18ee0b9935c8c5b084407e4563a93a353c67243dd99fe250c16842df804236746c692c683bb37145a540fd992a077407e944f1b7612620eec0fd2a72513c0ee81d703a22d4416f870303721cfc23442df81fa513c6dd81dd2c363df426d8fb683bb03f4a278dbb192a492c5ad8bcb240e03f4a27924b1f6217545318a75211e38bc821909b03ba3e6c019804f2566158a14fc6330c7614720bfc851013d03f616f856b0ae200840fc829f01fa0e340bf82df0ae2248449a417f82fe0f7407e417f85be15ac2b8802103f205fc14fc1d7129207442f28f85127505fe31680fd053e10a416f84e30d2a56bc847909d1d960f8c849927310923c94258817e8d2b10a42f2856b0ae21c0c010864d126e510c30588fd11661934035937103321a52459c3bf1166003400b84b10982027c764462d83f2090c22988f287bb14e426383a482ff38bc84c9091212e3d04a88817e85bf0b7c07e838d16a22f2c0dc88c516b50b7e07e83dd09fe426416f862d179606e49039509025518b61c6907b16a22f2ca3581b9118a3e3431648f383be3d8484743dd81fa0a7cafb95870bca0e3438180210afe4b7416f83dd21322f2c49092070c5b077c54b8a8f093a39f21eec5510a9e4dc424884b3092d0b7e26380fc853f22e407e41eb983a147448b8e5481fb07e40948bcb28d60f742a980fd0ae223e44a481ef0bca4c74447893a81fb325417c83dd0aa604a4a84812b036203f493281f3268e171c0fc8bcb26ae51ac0f585031e6214e429b8243134d07ae98e822b0b8e00840f58c890dee1e3a07ecc9505f20f7414f80fd21310a7e29c92dc81fb04a407e810307ba154ca84812b036251ac0fc824311e614042818537053e127c7be81f10c7a005c31685e50bda269c4eb82df1e622fac26f462d83f2008464c809f1df50a7e47985370a0604a407e83dd0aa651ac0fc81ef0532171c12785ed0c5a18f4687829f0d52137a4d3d07d1f8e3b4c156909e91e74b741ee449f8b8e23ca0f5c02103d64c721eec3dd025223e464a849f126b077c69c4845a2d6454422d9160893f42640ef802107ba249c2b8849f0dfa325469989350b82269c2fa43dd87ba325424cc2f921310f7609481df004221141ee85392baa26e42f285ed2b0e12647db49b9928e4f1423c842a908b2f2c9038c9510890f760ef8c9507ba269e209952c87bb0f7409449a5a78a2e7a4a4c5710042249c37e9563128e17d43d7944919161a0249dc6fd0042234c3408833124a24ec0f748df91be43a249dc22b1f490f761ee81731d890be617c8a8114d20bf454b484596b6576c17c8fb687bb0f744228ec491d714e4ad448b38776555449b4549aa7a56ba270cb350a92138242dc9b9153226fa3eec41d16811dee99c91c887bb0f74898912922551dbe3418255a3de04a20fcc1f904aa136c52846d38a7231ba0fcc1f904aa2d445e581b902562314087956f03be29422a5c6651311133e963877b2551111e29e8f7e85a7375c3868e3684ab133c0fc84470dfe0b4c34186850a76095426d88b31202164c2a542d383f2111c2678021131a51ac169854b8d7a0b8a267c447099e1a0c09486e70d7620c2267c129295a2f2c5a881f903722314095810f2ade51ac83d89670252111ca0a86e72372133c4a482871daa104421744cfa82a10a47994097812e02544d8449b936e2a0454583071529111e24d86bd088d126e0fc838d16a22f2c0dc88c51fce111c6f7812888d31b7c5f0444783f204245a88bcb0372231412a8b5b19b9095e679908c84ab26340fcc25704aa07e435b868283f3111c0fc89b3093611a435e8256893707e42238a5f0a36293ca358bcb02522d444ca810114ae295425d8a4888d3111c0fc8a5f0a36293c52d8255025227e42348a5509424d84524446988a629241a582fd134e3fc423e8f7b222d111e12b86bd0a3651ac5e581f902522d442a5851b04aa07e424d8a6d004211a412b946b03f204a4051844708563a9a223c6f70b5e16a436985c511b2111c26746d38caa36ac34687dc89371adc12b446984ae1af409481010a3609540fc8469014a04a4080851b04ae1aac34f853b0c66126c5ad86d30a3a2ee436f924a8da7164c05182e2893704a45e58cdd211a1b4c67944699ee62cd44fd8a67069a269a12bd46b179607e40948b5110b611a48e9899502021dbc12b833b02e2126c52d8a5d149e295c52a89b3084e24ea24dc9fd28622704500849b154e26f48b78a8484af1dbc234812916a2474c12a81f904ae1a0c94c91d5066a23ac5278a4b1492230c52642578ede04a42348101179651ac5a8899523a6216c12a81f908562d6c12b9143228a296c52e8a4f0bae0fd23b7c1b308d1095e83789a504ad11a623482550d061aec3b74a0194f22a1c1778a6e938329dc54182ef14d51dbe2348c7710b6095494c927103f223ac52d8a5d149e26cc2138bdb14921dbc52548eba0de26944184237846e23b2234c51b08d20cec42d81f911d6296c52e8a4f22de26ca475c51b10b604a4234833b04aa2f2c0fc80eb16a227f45ad88c503462b2c5568a8914022abc4e088eb0de61dac47880910f2a0604a7b4acb959626945aa4acb97ce199ca8549fd927e) (ReplayFast.packedGroup 6 0xbb413189ad0612075c0e881b90df20cb424dc6f9098e132c35292651a9d051e05885a11056051c9fe877904be3ecc140828303221b5c19b842f279a126a3bcc14704c608a43bc414790560ddc0588243028e097c98d842f282a28bc781892f0629051e05280b104c609e4113822906ee06e450b81b9023e035c26584bf028d28be0dc811f008205cc0bf4a17808e2612415c21501621be42d685b5097e20ac98d927a905702940f288a50df20ddc13d8655105649ea50ad0c521ce1d5c71c4779a7fa10bc3bc49d99d5642841f290a4935b2b2c54449998dfe304a421d0011c46454207cd31b23f610bc0c480f88f6f4c6c04791f883bb45fc1c240b18162087417681dd133226944218fb285531edc5438fc505523f6a4d2ca81152a26dca088a629333077405882151087097c12e85a1086a233435b86a50d62021c0478eef1b4a1b7c26182d5070a07d49328f1683bb077405883770b26071c2da8efe83bb02c4114825f086a07743bcd639119907763bc845303ba10d42da80b10b2609740e3824304f6210c8e28f83062a3dac16a8af890871034261808e8ef3077405882ed0ef209ec421492f85aa0e2c56547799f6640a43bc484383ba0ddc18a82dd10cd07762da80b104520ddc12f81c7042a078c0f2827b125e0774476884283bb071c10a81e5114a09e413d84350b2626641d1840f2a9e1ac40ee499986ee08540f288a5086a10348e286b10caa2e7c78349339f9642ec1048e32865b0e2c36c832b065a2ff2421c6b1189d0cbe04c809b065d1de621a8aae8db30b5462842a7854e3b8c7e2432f836223bc4c240b1865e02c417686d9042a3ecc4db8a8106622a4a36cc261014a0b360eb81d1013602640d8898501f61b6214fcb33163a210c59841ff962a2c741a08a1081630bb46c6832f03fe02c413085a105da52c46a68435053e0c240fa850b1b6a4b7c6798fd115120a94841429f886a075c0e885ad0b6a029417691832a560b340f68ee91ed60b5496f8cf3126502c60eb81d1065e07fc2d685b504c2029404585a105da4c6c77f89990b9252c46a6877903ca0c2449780b123764a549a492ab23f626b436e89a481634c6c8e28d4d014a467414f8933052a0c74058935c92674b7c4ec863d13591de617691c50ef20c5416682d525be2d7c50a8a17135a479c31e8b6f126628ba6c6c2151f662d7a6bac5df243652ea0ffc1ff065d35667e490ad1c62428c7c88051298907fe130824303fe35626b6d6130429356613090ab04c2090c7e490ad1c6242847a1820908c63dea0ffcd4d23764d74090811f08a607fc4284b63963e2d8c1a28a269a9f0854184896e9a872ee45aa45c9a63656242e495410501343e73f8f7b1d5933ce50a8421142d26b667989df135a274a679ca15142e13b45128b6116391de64f589df13a61de44d74cdd83ea0c2c0f84aaf9f66085455747599bda38cc71687591c7d32660c8818902f132367e890db041238d254cc08107450cbe35e8262832b0b5c16c832f032a06820ffc1ff1531322e8c181ed264601542084c3b9a5e299a4b5c0b312d52abe7cf8aae983b51cc3134a1d867a28725f5c29325bd2efe42e8f3115f12e0620780b32bd52d7e7cf952c96ab506418a4b4b8dbe24ba47ccd0511f12a2657d8b3313a62a2458e4b2595b20492585cf0b08aa11841f291a28a5f407429792fe95f3276487e4af38a6a3de256cc16902ba0682565cb33084a274a557ce211a851db658089e5172e1db45a94aa78a9e219a1c2ca3116e22e54580838513c92a6667a8f7b19192a3e298862503a9116e6d6845b1b412a260d58a769483128459a432f83420cbc7b843079482289c4d8830714792a1e15282bf1c8208248894403852a220c14b8e1f0806512a542c0190e5929e609a921b06291fe658f8b410ff234ba539c6cd14e529de2de881294e71b5436e8654945329ec14c810d0249126e999849a8eb70dbcad940538eb6014a4eccf0f22150ab615689d905523fa24ecd111054a40e2156d16b21fe0ab4800496d8daa1b74370865492bf1644ad2493b9ada0a62495cb3316622c742108d2e923f21741c59247259e2e544f284271725217642e892a920f241c4ec485d9ede40ac1608f288d2b2b649f7462d83ae07440b68161115a18b232bc16512d918b60b68161110108060f786df0d26075c0e881ef03da2ffc36f80170032247a07ec0fd0cae0804010895f0c590e6e1cd85f28caf24ec07ec2010dfa00842b5865701fa17842d588fb124a1a04a35883e81fb03f41004657840215dc0fc420190ba28a410c8c950cae28a442e82430baa080434a439b873610b2536ca6d1661195e32b8b5a94db2ea417e8b768caf008432b924a9453217449d405f80be23b24d4c9a914a125664ac8b35164a0bdc5884a0b9a9a46ea500cb35163e0bdc586485d90ba17a431649fd83724cc24fcc8a50d7d00a606881a1033602cc01449d781a2068403f802892b3256417782fd16bd217664a8211137a275c5ad885c93af008492586530a9e23ec4a3485d937a090c42e49bf9772492a42ec1df1f8e423c71790430e371c6c42e49bd842207e24dcc0190781269e53989a6911701fc44549a7966a2c2c17b8b1c929321449f9485981b621621ddc3bb077a14246ba493b843207e249bca29275d24d6ad783c1002e02dcaf5875c9243)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e41ec49299e863b8c7e446258c4a24a2558cabd15622b0c9e08ab6962342e46518fd48caf028c020865696132c247e58f45175e4202584cca316123f6a587cab91f0e2b123eecb370fba2752141d31d17ca0a0a585d63b16692c266518ebd1e392be62318f4a892f58847c144918582124424b4af78dba47ea579c5c72a5526fe355869f0b5a14ec64489bf0c1a2d2a577c6df03e90af67e890a7057a3d2a415c82b21552abe22a8f2a942b28547ea40bf83564cf405f42e585ca465a552c1b1130902ee13c80ba954716b44c84a8f8e3a001c0334a898c661a7c3558b4a93470dd44d148278b52209a148c459052128be16093f68567506c1594a1b997e34b2493c50f124d232601088c884fb165c13e4945839225124fac1c7154505f6101817c805b1bbc0164993838a264a013c4d7004d27460d2934c9397165c700401b8326006a4d1c6f719b5209e0e2882692b307244d148998082226248dc0a512350ba674b82e892571bd46b34743814a2bba20dc0ad0e85085e4fa821708350a1e1438aa503224ae210bc427042d0d0e1a783330686286a04ec09d1fa1138604989ca891f164ca239388882b123c0d043f59e0633ac85340e385320a5c07192aa867f0ccc589833f157109f613e93d085ef138451784e113a224ac17b83f516322d1c5a2841516210bde59a895905ee231c58349d194023c6a210ca890842108c4e84a89939e109457b4a879e6229ec088886e94ef1e049824a2f956e2b0455f8ac3082a2ad250bc1e105d126b619c896d91d247ea454c8a9214d0b06366896c856b0b0489f82b505723ffa160d13f1f2a3fd2159c2c1135a3d5415990b0935b0ad415d8f428583423484f82c11e81242e70f829490bb027c03c80770af5213e0ce86e50eb903662c7837301b205041ba82d910fd1fce1618e068fdb1fb486b440b8816089ca0a840b0162213c121957309361fca42ac27b268d102e05882270a7a00842d686f518262d3c98a42278d7a089a12ec1b90869089e1138581044e0c54088825d109e0084058853d125e47c4006800f028e126c42e8f5921b5102639291f91915089e35e8226853f341c42a42278162332c11380b10a7a47c410a800f2ac248a460f8aa684bb02c429e8b4f0749089e058853d125e47c400782270b22130c1ec4227816214f48f88011041e24bc6658309109e089c5a7825d077a090c263835b09360a546f9890a844f02c429e91f100220034107892f19960c24427824305da098c26684c7086a126c204885d2b12089c0fa850b1b6a242a113c227053d10261078309081a35b4204840b00aa529249ec39100a224f2485ce352182014486d8f4b21be43347598fd12106148c48549a5a35e420a438cf4b21be3f4416190df1c6a3f44438904a925f4d14058492b96262c8c58484151641247e0a6840e90e314c4268484f9cf602c2415d0a3208a42a4427907e8ef3350c18a472d9b6a142c3964613806e4d7a248c61309210c9616c832509bd1d8e85d8f7b1fad190e7a590d708ba42d2312c3730529139611484e48b9318940e743bd81ce52ea1c2c643161d0aa6107884681cf4c6c07340b5aa9e02d405c83bc808f03fc02341dda63610ba073c5c92b1213fc97640b181ce132c05882a90b0219e429a88471d9e039c1c2825f050607721c2c0b101ce14d415486bd0afa12fc2a78ecf026e0e142a782431056219a1c2c38510ce007c60f469d9fb641540fd8e3e870b114c22788671a1633d422a8d1085530c4c154825f0162083c073922905061adc0eed5810b42131c6a691bb03b90aa635e86b701ce1be42e580b104c6083c07395810486168421793fd0552131c1c242a98abe114c8bf9317097e47b404795010552248ca7192c308c2142c2fd8d7f1f96558432e8a8e813b437c85a809d21ad185614a8615066d039ea9d80e68b9f1a7c3558c5c8a5f1a7c355885485031de467a40e781ce1a4c14083652852097c21a8da51199039e14080b10a6a10d424d85cf0b022bcc09b88470cba19e4860904b216a38d486c90df2c42131401991ad0a5e1e6c30086030e16435c841924101ce58422e7c69d06ca173a34ec49b086a0d941768679061613344958763123d173eab0854f0a16126c21a85a105da1adc35286b10b9e2efc4d6428181621a741b986930502160476786d085031a741ad80b10b420bb410788710cf210d424d892f044e4e64140492f935a0afe15f90a690e302c434e869306e614d43588854857f437c15f8fd08d3b02c429a82ed0d3a211c21a849b014e54b2415ccf5101a1de67bd8c808d3b00842d680b10a6a0bb421a849b0d3a0dd41858bb9053e48a4ab08a9d1ed6142c5df469d81621af4176829f093610d434e867910ba1d8ea018af88d3b558428586b7177d0a7e0ff829e89cb0ce4140449ba38e109421089ea865b17248c140b1aa7602c2166c69d09c902c635b86bd0161008e4388022828f06e45ef40b18b420bb40a380b1042a3ecc4db8a81152a298c0d5842514ed0aa6585892308ae42da058c147014a02c40dc85a105da0aa412f89ad065a0b341c5876302490b360eb81d1023e0104166817e865b0bb42d089ad03ae0744263849b07161b6430b933b259e0e12154c147016206e42d082ed065a26b40eb81d105da098c10e89a505521b6416a832b17fd0cb605881470b42) (ReplayFast.packedGroup 6 0x519c0b68161013217142d98365014a1a4c34784b7182e0684208896912cd1b9602781fb1bb91b6e1b2817304d90d7e0b985b300dd0906120835f06ca029437291f70b82170c00a8315022201bc0b993490e2509061b286db0dca171c2e1824104da05b40b08be101f909061b280a523ee17042e18015099a171c132962b04823d94306948d04351b6e37b8365014a1b6c12785f104da24140b99467099a1cfc96846db98061bdc1b281b10ef614dc5748cff0daa1b6c47e93630222216409148fd89fe03f4421d2a302551dee2668c030dee0d7c1b280a50ef6229447e8bef108523f637b8365014a300c266877b13f2397ca358b6090871bdc05289f9002a2bd45ad8bd501f91dee2a980fc8e874b7407e43b98c5e244a1a1c9032a710936296877a829b23f4a9840e5886a1afc2f487430b524b442168021272a03943708d11029a23741dc894e829b0dcc1a18cee81cb10d435f9395085a171401085a917de17a43a184c325a2028c32a8c5d01ca177c07e8d6d06290396261865518ba2fbc55e86bf08a603940a68b21082223744ab895f055a15ec72440e58caa2fbc55e84c30d7e114c23f8dad01ca2ee41c58b21049a210a467c197119d30d661a80a30a6a14f429d89371d6a3adc6eb8ead1d76350c0124c358b5e4a9a618c6831ecd06560ca893a950b140c27f8a851b692abe6188463155d30c680684591e45263e37b85370d3e16a42f0898f1fc130760108c7898374ff4a5b4bdf814e482c4f14759825a4a6c1878759108249b25b9c42924152d76507951e95ef047c3c04aad82664c92555c5e92a6920ee107883a8e430f1c39087b51d4528361bb86f709be1a1c45281e52ae1272e21492a09027204c3ca87270f764a2406046ef93961bbc70c49cb95561ba4556486ba3723cb44358294815f53d40574931983a2502450cc3512a515f62c085b50afa153c37a84df0d3e1a0239fc5e50c7718ac57a46098aa25802303d21b092a2bdca5d448781c257f21aac4df05b2220a093c577173e049c35d8355090e1b8436d94671952186425f88a0890f0d542888577173e1c0c09386bb11724c542f285e92b7e212c3c78607097e0f4c39e8d4d2376121a303d3150d7605d4243d2cf061e2caa1aac577173e1c0c0938355061222e498a85e92b7e4dac01085730ada147432d8a0d090e519c371448782ea0d9c3718cf5090e181c13391ff188a0f8c618448799ea0fbc68e43558aee2e7c38181b9004215cc2b683550a3a04ac2bb818f032e06640888c5913964c721aac577173e22e438185e506aa51ac42543558c1215dc5cf88b9262a1c0c2f285e926d656fc2b9946b0a2217ec5b9802103ee20fc3c78c890c76121c4d38354890f316c5ae8b472812099c8ff8ec91d0e121c1779475039d18ee5b9863b16560bf449f940904ce47fc5ef463b893a24c41aa4609824e04a40bb86079a9a3742093c577173e22e42f481b90e0600842b9856d0c0e147460d86090e7e01ec31d9467024e04444e54c1b8ae600842b686070a3a15dc5cf88b90bd21c0c18486090e7e01ec4e5863b28cd1cfe132906f2811181e0108577173e1c0c2b688b90bd215cc30389f88c1309b441894088c0f14442bb8b9f11721c0c2f280210ae615b43038609107e306c39f8577173e06e40cc8125117217a42658de52376286c13694089bcb007c6a6824105c62f74a044ddd806253926ecc1c7114608fc11e833910dd37164f780911475302e2c981c70b8a19546df934b27a2005c60584109b7f02d48fc4dad909619542284dab8b6602c26d3d0871c5a08247e24d318f6e34c41ec4da19e3a3d446c6c2091bd90ee61dc8a2e9acf0b740f74d4fa54e028a6a1ce7f1bae082475b414f834a053a696c8ad1075349ea9490bc9a17166c11e496f89be0b744b74b11a2fe3f547a790eb05862c42679d5df23e133ae42b9061133d2b8e29e80b095ab2b8c8c38ad486530ca416784de940f38a470a8e591bfa3eac734433386660d0c503833e930b58bc0474515814a2612283c5811db2141c29a8ecf1202219a0adc15b0a29336e26e948c997f4f44b18886099234dec0e84c8b8d2631ee37c86be96c31a8431545558aaa0f0250ec729145107fe0ff8b61069628725d2c0a50a8227e25a6d60929192d169e28a0e953f37745a2450f974a15845d142f198f60bec1788b4c8a0f143c283857c94ff3cdc82f845d20b5231e54f8a83118e29fa62ccc590435321e1a58abe98b7316c8094bd1990e4862564c53f2b510cae17d82f115910bae27f82ea8107020c1958bd11ee1317605a87b696c32d845124c51843607e25f2cbe514120d2c56a4c1f9e863f2485086c720fd2f961a4834f14492f7e3808eed090d152e3808ec9090e152c7434acf89722f8a503cacf068a281a144c5df05123ea4a634bcd9a4e454a1a1c343067d2d2633392b4846b08d47ae4b27964e34bc5a44bbf9ce2324473a46158c2a28a25dcc38b066a0cfa5d7c7310ea1187e30f8b0e9037206c3fa8f98849b0c3c31e4155a1ba429c834824d02a92d7e60d88589697299c99b8a6e95632f345584b479e6646e25a2ce531c9a0f9c6ec4af9a16a2be486c47fb8ff63f2c29390ba9647198485f8ca31fb52aa67f98aa89643123c1714b19854a3cfa3f9cded0fe638fa584c30f16112c4e58f8d2f16812af677e86249073)) (q (ReplayFast.packedGroup 6 0x101433c946a880b0a04a35835986ea47540e881d70dc20dc45aa428185021dec446428183ee090c14086e1192e3444648867908ea2d3494b81268503114c23e8280858f14ec4c7852e84d32aa4226417999ca319c0bc406b836201ac092835900d600841348129003a19cc33d82db058e062c48885e5205a008448885c70bca17e42028bdf11422942163c06b003a04a41ac82db0cf619cc0868113032e11140d8964b06e6052409b8299061e122c92482c7091a1214595448d86b201ac222801d025206c4b25810d026e0a6418782db0992241c5348435014d122ea36854d0a3e45fc3ac8b08890b114c98a92ce888b0d64035867902510d660d8806b2c9628747b2432f93e64cdc4f04269821e06c4010832f2c7d01ae07d80ff088a0c3408f886f06724cec03593d10a2229ec7b2406b84d2111408f837301fe00840d880fb027a4cec4eb8313061a21bc19c8bff045e3d94121811f00d60c3418981010362008432e8a2923aa140c4cc8fb31a662852134c445023e21bc99d807f01fe03ec19c8311027a0dcc0108679090a0d6411781730916062c34d8e7504d1122e205826c890b01fc13e8d0b0da111168e980fb00420dcc7b291d50532308428585030c2219a220ad1d511a902d605a9422880b0dcc01089e30936482c34d862287db105426f41958f1e06521dfd2711b510cfe36a86cd0dbe359a196c9b514de29c469d8a6085671b3416c8624850f0dac34584d5090906d69ae8128833f065c32b9348833b108c335414586ee16a42d780210bc6283453980b50bd64c6c9fe8c5d1b7e3b740f281450d7a133a0c5c5b3036a14d40ce856d0bc2179c0c589f50f1e067c35e848e833f06740da8535031615b40cf820f0bc2179c4fa878f0d7a0a1a0dac19d065a332c15984050ada15dc0c585e90bce178429a8021077e0b14051862328fe06d432d884b0f1e20fc26284452ca2278c19f432d85660674202856d0aee062c2f485e70bc2219c32d878f107e1af417182e71cf20ab44e142e7865a131c46e42b38bc200840ce856d0316236a0cfc5b30bd222e4202819d0ada15dc0c585e90bce178429a802105660efc311819f0cb61524425878f107e59444f182e7067f1f8c04e42e78a6a31ba0cfc19d056610142bb85e905ce59444f1936b033d0b9e0c580210a6a06742b683bf0c4629cc2c982e704210ace0ce856d031617a42f385e10a6a00842c882b3255225cc4738655016a0fb2159c5350b22062c2f085e7004206742b6851d0bd20efc32a8445098a028c41f84050aee1af4682895d056657d431e833f05c6255c88f4445926a2e046e94405804217840ce856d13450efe2c78a44833b16cc0ce432d91722e7a0cec19d03161a940cc419d8316179c43f95870ce607e20ccc5e70a6a00843118805124a15fa0c5c5e90332179c0c592030bc20cb4683819d081e278a0ccc5e90bce062c9018d11033206742bb84052936341c65083bf143633e4a4a8cee880b07dc2f481d1048610145fa804f091633d42228c9e891714d4a6a4405804215b447d824303ee17a42f3818b240606742f089e3081e101467a81d117ae1c6c64044458a6637721dfc8dd088a2b72196c5510a6a15fc2d981f90ce60cb42a885e90bce14d4010851d0b2221fc427848b058a0efa196c5510a6a15fc2f080210b6607e433989110bce1444196823b091a20345288a7d14c6087c666448d8bc23072245ca1b101a2942202c5510a6a47c49a2800d197a0f042228197033210143ae432d86ee306c05a884b09250b9e07385e70bc214d42a8832d1aea177c1de820f091a122c4ac82e69163001c90a4233803e003c11988b0915315b410d42af88ce0aba3a1c7430b0122962988031057208140e948658a4e210610480511bb91dee07d8d608c5b12c404745fb88c621022e4c1710242047c4a4457d99f6239459d4515814a25a43c0445b955e403a08ac11503650b2e47494ca83670d940d9826c853f47dc60141b386ca15f2023c3650afa011a0c9c0990136145208cc0a50dea15bc2ba89f881d302dc477404786ca011c136406f81f603a2023c06f02320d9405284cb0b6a16b402386ab0d3e10d424d829f0c5e247208ac4cd2689011e08a809b099a4c540234115899604641b2849b086a1f0c6d582b5022a0d9403780a50b5a04640fb84cb086a126c3e1865d123a17ec12185c8822b0d94265811909361f0c6d58435056a55842a79609245204540d985ad0b6a029426684c50d4a1ac44338bef19ea064c6a395a108b628020cfc9a7212904561b287c31b56132c08c849b086a026412f82b52676067cab096090a9e154c08a80e31152420c825909505962c1a0cfc3650f8636ac2d685b5014a067a2e4cfd121be4a6c2e4406f86ca01bc2bec09b02e6029404c8aa486bf1b34432406f86ca01bc29a826c80df0d7c08c84cb00de36aca3684350936341c2be42f185e227020c9c1931da10d7e266931484831ab4350883f1fc104662d984c509960d7c21681190ae6093c26683a51f82232a08cc4cd262a1dec265835f085a4e3c2d983650aa61ebc9a38119002e09045748cff0c5a1a3c9de42418b660d9405285370afe22941208bda8ef70d9407e8de32bee52341af85b306ca132c216863baa2a33fa1afc5b306ca09b41af84cd0b8a1bdc1b294670ef618ec968477b86be) (q (ReplayFast.packedGroup 6 0x62d0802723fa43441f183e7004e3bac078852d07be161c00094db1ced000678980011f023c62000cc4118860b0c40784650e621d243a88f0d0f4a1fd43ea846b2c4a378490e80010012032c0668ec1089a538c24084a9079e129470581ad0835016e0b98d4d1119009e86883e3004e42ea02bc03b1282520c5478750804f009ca2b90ee804f43441ef83e701e2439c1d6805700b6203c3a688070e9e2024232852d06b2010ca2b858700e648242d384fb0bfe17f4161880f0e9e202423286270cbe19943c487510e3a1fd43a4870b007600040798149013e01ec03180271812301421c8a0680c736146c0810520ed009e6ee8063076a0ecc1f98dff004e0dac1a8407388ca0b0c40787510fea589438e874900760e4c06390ad04b6431c71d8d1920da014407980631f5601cc0d2875a818f2034051405b81e2090c124825324ba26048394057a1ce0eb423280f1058600ec021852d037a43441c9920d26fa13fc23580c70782012400b805700b60a7422f80cf079a1c444048cb2853b36c4389809e818f4df4235920d0a060eb4873804301e24344240921b0796398c23282c3087e1d243a887610fea487407980c7019a0524886809f01460a7403d8243062e4a4c83c443f8076203c91c824324ba458a1e5c465058614b40678601087e1efc40a84b2875b0d647a8410588723eaa078c0f1020909a626684c529c5041686883e3217503c670a90d107ce3a4402180f108f205cc6a6810481e343447a883e71d22515c41e8503207632bc81a846504d2406c9be846b205e033c0789397243a1cac1d687bf09023db2078d45720764df4235902f0c02033c81a8465195e00bc1d68481243610fc3e4873301e205246a68298875b010c679805b00ae1c4ca5842bbac6e1d1a134c3e71d22515c41e903b0a3e0eb415d902f08d60f2c30182691fd50f2e81a903b08ca0eb413493971fd603341e5921c857740d481d8465005e033c30088291b860aec7fc903509063a9421f87190f8233843d381f70bde2a147dc483d87ce48347484829819e00bc241897701e91f6ea6d81288967115c65941898d5a3534b198c2d09661c5c0c484f1086a10b42e28c6b08211c5e08988510fb5117e16185290c02117c38b8440901b052407947318ea200ec16187308fc30b0c01d8baf101d1ed614088988b9332a44b242cb850217220e3c1c705951b863708d2c8caf0a0432b4785838a2a223bdc70316e50ace36e82b280df043403747598dba233a05dc05501751c162d88ae28b1b0e7c465454583e6142c0e284ff12da07b2016c1ad0059150e1218ffa81b3163406c414186e605021eec6f707b9125601089ac854f0cec153441d814a27e21fbc537111d014e0298e9a878717dc0c585f486e30bbc4ed43298dee0e6a173c5c5085906de5988b29083a274a0a7c0ad02660f1c0a787350f6a1f641fb86c510510676445823c82e3292452b8a5f0c82067201ac2e70eb2496401a85c50be605c49be84c7085905c6173964926d61d6492c8dbd006a3ecc0db81710b820ca4534824310d63e0418740358eb20b9c92c85c3036e05c42e281250786043cb24936b1b7a1c14984939506e2090c7d98035281e1f8201ac24324b217142ea925d006a389c943951100ce15142a18c5e86e33ecc194d19914a105c63ac82e726d606dcb249395192a047c92c8dbd0e0a4c241b8832906a6535c0b882668653513c9848329194e46e430e42e785ce54ec55d8c95272a54ec1ab928d0eb24dac63b8705036e561c3bd8357251a0dc42f28495047608fc642888a8ef717d491e9487092b028c8dc419d9366297c52d819d14a90b9e63b936b05ce17949ca83572c921deca018c9506e254ec2e4928d092a153c2bf85370ebb24dc3c2449586e22f1a173d39506ae59243bd9403192a0dc4a9d85c9023e4a343ac8c770e0a06dc2fa923d128e482c45c94d723721d7424a8adb05ce43623aec9610eba1e143f183eb1afd1dee9b58c770ef614dc1b88705272a1a8c402857e8ef74e5438283572c920dc40db87590ef61794441830e8ef717d491e920b234a0c3a0b8c04102e205fa3aec04508e64c3a3acc6bd27291c6e61a85a28dd700c401d8df68d371a6c37586ed16ed1a6e5d486f316f519ae5bb842716f1188e1368e2504cd18767d9821514a10386a5384b10a22582c2278fbb01c117e61058b488bcf1b440fc45e189062e3a2a4c5e91d9914be29386e4899f0a84845448f87f21872246c0a31d55122e29a9229154e15e2242c1d703a252c402a80590e25039607285af0316085410d91f1001e003437b85b32ae61adc35e86a5098e1b7c74e848b0bee3d8c242951317d65292245c1d703a21bdc2d985e3085a05144b744858dee00842fb8f630db223da072c4cd098e121437b85b3031603942fb85c513c624dc75940e58d7a16bc26684c70d4a1adc37b80e4890b16cc26680a28513177c7d4954705110a1698e8285115207d223ec49514f21b3497d433796a20cda23acfa50b8e1eba222cc0f26c51016140804110b90dd606e92f685030a04691840506b20dd467a440599020a04691808b06b2301c674835919ea00fc40694cd0e9e202441e437588c234421acc17308f2282a140c1d1050210141ba8c811a2e33b45eb83590cba07f4401887686eb1014140837506e20bb4a408b5a880b) (ReplayFast.packedGroup 6 0x12d62dd84b50bfa3cbc3c744b5898212d4a58860291334d2420744078782101c2b1488188a6132c4409315268a29dc35a88990826278c950849a9133114c1d28501074e003c440800b268a140c1ec8011089e29dc26581b1113210b4140872b0eb21f9a44cd1ab23360f9c782407f81fe03ec7b2933b150e01fc6ec4297852a3a0414b40ef807603bc0ea48418356550a0cec841033a1444514488fa66a56da445c4e12b0d22165f8826691071c0c2f8488182021dfa43fd307260921f62d785a90e9521de31486d090cf1bdc40242c78d720294163486195de085242fcbef0c490c7e098831e8e2f28240d381a5138d05f60be8716831305f40c440e182fa0382078c17d01e10fb60be83ec850b05f414243bf82fa0efa163c17d058d122e0be848a90bb05f4445419f82fa067a42cc17d131d06660be819890a305f460e484f82fa302a1aac17d06a915560be8554832b05f40ca448782fa121a425c17d12dd1cfe0be873e908305f465f450782fa141a0adc17d02b5020e0be8082907f05f4592483d82fa2d8241bc17d18b120be0be890a864b05f4192482982fa2f82413c17d16bd20860be8bf6903f05f4551417f82fa05fa2e7c17d0b9d204e0be8ad8880705f4201480d82fa23e2403c17d10b107ae0be81ea900b05f457a471382fa1c4a014c17d005111a60be846887ef05f41fb480382fa3d5a3fec17d1ed116660be859882d705f40b547f182fa2eb23efc17d1e011ef60be8c368f1f05f46f8478982fa31e23a6c17d153919560be86548e9705f46d4474782fa36e2395c17d178d1c660be8c4e8e2305f440f46eb82fa2f02371c17d17f91b460be8b828cef05f433b469782fa209a334c17d1329197e0be88ba8c5705f44c8462982fa22b20cdc17d033503460be80d08c0f05f4441460382fa22022ffc17d10fd17f60be887c8bdf05f443045e782fa217a2ddc17d10a1169e0be884a8b0f05f441f457b82fa20da2b7c17d1041158e0be91f48a8f05f4402454182fa34d2287c17d0f1d13960be86e289c305f436844df82fa19a2268c17d0c5512ce0be857a81af05f406b44a982fa137a0d0c17d0341124e5c2841913c9117e0be86f70d222012223c17d04f62212048c09115c9050e78e8f471ea237b414e88408123024451c40e3998e05f419b80210c6a18bcb1a84470dae23a40718ef7047652d400f8143145a1aec19a40e3866e18bc22f86bb01c64b7a22fc17d2c6a0c4c19b86f5088e1b5c31a862f004223a46d18fb31d620cdca49831106261aec8378a4f149a2924525833d27fd111e0be96352a3219da21fc00f29810cde186864f2c6a0c3432786f5087e0cdc34092c5061a111a19bc17d2aba154c37a92c5061a00841498693106623d48fb892b1f2e0cda223cf39025110fe35d830d0ef910e60d585bb015a204c3c3441da15e3aac1f790a088373f5c12990ec880305f42f343f38daa1a5a1e5c00f07950fae10881e3043615cc2e3802102522f2c98e88c1045223b4093865107650f360be81b112110f2e00f84e4877706e43de43b5a622062c91e43b382fa16cc37b8de90be1032e0be856d0316008437b86e301950eb62d885ab0dfa062c0108c1287571a4c2b143958b8a0f0a1c9c3f9077501ce7a880731ea90dde01a831486e705f433a866f0ade21fc00a436b854a3cf21acc5c528463f921a8cae913350c9e29c8f78864753bc1fd84bf08590196330806486172f9455d8b1d069a28420cec17d03390b9e2d9829e85770d6c6454097812e1384504429d8a5a149c87641c383ee070c7d9428185ce10d2131c03103f6019202bc2c300ad074629684d082fb519ca6d81d104c62f5c0278c8102fa0a7450d4263853a0aec1408cf506e60ddc61183e51a02367413142bb8576345c185829d18450c2e67a83e507d634046088d0685770a7470d8cf48503519c14086bd1a390a0667a82811c1d0a76140946684e3154c76140bd9d7202f486e4249809e1f3433088030481091624982708483080c3ef41fd819e2f420d6c453105e4b3a0c6c1a71935045e4db8419151504163758f29005e3842079c50f152103c64b988611ab6521c3ac84de819715cc120841c818f031c0658f5103163c746f6803118aa1adc7aa93152ae6122c2298f4d0cba1804a3b86bd0af9032e06584471ea9032e7a786610196114c9a240cb9e3a37b41048f910e961c3c3a7880923e5031e78e80c71cde010c35e8e6b1e86091479d40c784a21af47a140739e9e19840398f4508c2186c2af85030a3e3c742a0803f01a61e6c3d1879f0f3a1c2c38f875310121c3c19381fd1e823cd43828c351e96031c16a8ded041231cc4538f470afa0ef41918cd0818f186c79f830f28dd01ce78e8d8d0a7a3d4c039800b26fa3d347378ea107ce3d22039c53f1eaa14f47a9850309fe157c2358f4f1e9a19840398f4b0be6175c54a8bab0d060c2c0c68b331e8e0c3c15d89b9053101ce29f8f5508d63d347a7853d1ea601cc0c68f4680e714fc28f8f5508d63d3430084531e9e19840398629056e15f418783951e3a06f429e8f530a0635dc7a48587018e3cd42a387f10ffa07f2063d5890bbe36d46688401022e0c8c30340738a7e3d5478e853d1ea620743a98c7d1cde37b491d8f911e86090c92e40638e62339a013cea108d60eac007801117d90026040896b07ad)))) (q (q (ReplayFast.packedGroup 6 0xec2243c5250a7a0fbc18c8455184a00e426c84d70f821f143d3879f1b9e0eba18cc53d07de002c37d84b9063213c424383e50a4a31a46d784630acb13e45fd453d8df612e418c84f109de0fe45679607091f034437543ef87de35f2243c4b12c16121a1f7c52507ca318c2318319184a13541f78b910992123a1f7c4bf06310fb635684a886330c6461284d3012627aa18cc31909a628da18cc00b0d6e0f94292839f184a002c26a84d3098a0fbc25c8c75011e338c266933b0d762edc5b68d5f2b92118c18c8c4687cb1494612800b07da0f9206ac7b101a912e62928c2500160f961f283ef0d6e366a1f6c00b0a7a1adc00586fb07da0fec2c184ef0b0e57e423d84b90aca163a2c1c00b2bf211ec2928c2509ae134c2c58bb507de1adc2c1458b8df60fb41fc800b2bf2362a1f6c00b2bf20fb46c5858a87db1bec2c59607159e17ac27884ef097e582ca7783ec8bd710b437d458f984a149401c8db71a7a37046e580d508aa4c04123458b89b2135c5c344b98df6002c25c91d48b0736dc22a8dc08973002cafc84d909ae12e490d8b868973002cafc84d509ae134c1fe83f91af62e645cd84b909e223122b2d48d064620f229ecc2507de14960058f8119ed128e29b85ed09a2151c2bf448f89aa12f451a809313d111e68f78d62888747bc005425f89ea35243e740d58c0a035422142478a4a0e820fec5251c260e82038c58f09a1002e0058c2500e2010c0fe8453074d07f60388043074e01c4235824700e24c4c69284d508f2097c6388db3005e07f41618cb084bf091c692825f18da36bc2c5959c84bf091c692825f0f9e1efcace87ff18d111e65fd8d252b3a1efc40a8d250c02091c0389313181230045e48d5d05862f3a12fc4d709a6128a123d4db00e101d603e807b00e901c60388cf6818f31d41f18c6480e3091c37d8d2500e2300401980c718da097cacf82af1b5e1e6c258870b24e613041fc8d7c818f031c6e083e31092364a21bc033007a2f221e7c3f90c122b3c21684f101a101c66928bd908c201c2125c4d909ae134c25287cf0fa61c2c3cf824a84bf031c6e083e31b25091e0058247185d01c626b84d300e1091e0058c3d0016349426b84d308c22f14038ce132359002e0388d25018e146400583ef0c8d002e0058505004e0f9c286400b87de191c1b6800b08f21c5403185dc80170fbc005864680e301c41f7848f19ee0f3c12f80711a4a10dc26b84d329b6009c235824718ca4c546738d970ea21f5429e84a38cc2128a247ccf7079e097c0388d25091e363cace87c90ea6536c6328ce71939123e67b83cf04be01c46928d770aca160c26184d7262a002c6d9848f17f5160e26c84d509ae134c2c18bbb176210a45de89f70b4a024c57881151485160e6bb8d8a8acb1eb43d487530f8a56741238ce729b631a21e7c3e700e1097e22980711a4a0f3c1f7856529b603741f38d651aaa097c78a860f278915961f7853d08ca318401383e718c914f66b5802707ce364a1e7c3cf07de180a1e7c45329b6002c1e784651b5d123ea428d78879f002c6344071818e37040638c0d018e123c6b983cf00e2361c27cc4d909ae134cacc43cf818e349423294db18e901c6063848f1ae635dc6cd8c0d018e123c6b98071018e349426c84d509ae134c29e851f0a72372c65a86610412128c3e787d30f4a20041e784f90ac914f6063853d1b6e11ac1d2454988e656a229ec0c72b2e0ea463a448f818e00e46e08d2508c2135c2698e1320390c8626b84d30949097e1fc94511ebe3552123cc9d004e329203accd500ea3592063c247018d092e7da83b081ef178c6a540c781ee17ac063825f1a4a135c619850d1aca00e461a8d9308c20c846cb85e909161af46a5871b0d4a1ac42708d5719ae060c1258ade8643135c269848e848f097c07b8c2507ca33da07bc5eb018e097c69284d50e1a091c2c183212ae64d1428284530bba03dc35e88aa8643349412f80c70e1a17ac12380eb1c8a0c8465885e9155657742c784e102510c861618321128207dc2a48d1886430c842f48d1886431d3c40487490f4a4d14229853d0642168c313865d2bba365c03a8cde8b07160c62185e915564c542a48c192bba114c0fb82c30cba24c2123c2471cf63052123c53d09b213541d4871518e2319462685e91556152403885310b4616140fb8c53079e091c30987b28e1b39ec62b8d2504be4d1422995772ae61c3460c8c3d18721cbc5e2470d9a4a1c3439987ff8a4632943f0c20900ad1cce26a84410f921ccc3a987ff18521af4647472f8e6230a22f5c6fb0b22031c5558d25186a16dc68c8d130bd619840108c130e5d1c363868bfa8e5f13642698b8d08522ea2301d59b1ad1123e49c901c818f097c6928c830486031c67b8c25091e1d443d08d1308c2034a247c4e90d7a33c2063c53d075255cc0638d130fc2343212fcd2504be180c13086fb199e320c6788bd900621cbc3a4870b0f4a01d4681848f098233f23c7c6ff0305180e3018d4f0df5180e12f8d250df617a46678d190f1e028c26586028f1f332c1308c8319ee33c401f872f0e921c2c3d280751a06123ca548cfc8c0713542698ba1098a028a12fcd250c061bec12f807b129a17a47358cf717b2320c68c804118ae119c3c746038c061bea3c7c2c3114d180e12f8d4e8983136426b80510761) (ReplayFast.packedGroup 6 0x50c20b2d28d004202841ae816303fa06c407b8193062a561c08881652ccd07f635986a70a6a3b3c44584e106aa4b743bc41cd839a0e5a0b1d28d02c61bd443f41cda6c62d6a0b1c24b03fa07340b1819301420d7407b84cb036204442f7885d059e08d47c593fd0be22a6c4ce424b839a0284426819283fb07340c980a106ba03dc7d981fd23ba21320fec1631f6607f416e84da846b09e43fe41fd8e5602820e6c1770141058e0b186bd0141058e0e686d70326028419d80f7251a132c0b7817702c621dc7d981fd08263e7c905885a83fb3ecc5a5830f2372165c43541cd81421aa426580a106ba4a340108607039a12a40b7816303fa156c31481f283fb0cec7d98f9f061e2d2a0e6c5f70be2104c3a685a90b5e0c3c160890116b60c5426d823483870d0c419419986861f7a0c9c193061e02841ae927f098a070c07b928d0332133456b419989964a3407b80a106760d7414584c5039a064c0d581fd0f1a1e0c266819883fb0dec3b582fb14b507364e389cf138a2734a0b876a83874b3c0bb8880835f4a3443f419986ba2b4c19d828b249e1314575419381ee028419d928d02b32ae44e184cb158a108c99b40a181ee4a34050857d02b2062655c8a490d2a0bd419b8ab482b3028407b928d099615f455c89c3158a06bc37992550f2a1fac2658ac5084613aa050c15905da03dc050928d036206246a084c5099a1ac49f3933116b60bc40c18f1e82b303dc05081b102b206263c082e32606164c0b2c85d047d056607b80a10afa4a342658d41098a13349f38159120e144c589844f259d056605084cd27ce1314a5986b10d4a03dc162857d251a132c2d485af0072056484f8f41211e095c233884f0fba2c4a0acc021062a29a40cc8bef15e63eca050ca7702b213148fb84cd01ee4a34265816d1f7e3504050804302ca064c34a818919fe10842be8b0f15da290456241898d9606220c9d1f70dea267c0c4c5fd0d1a1a4c14d838b259e2afa0b2c0a1008635041af91f720de059437a83ab133d0596837816506a20a7a0b2c57d166a241c0c48165164e2c4c2b092cf1eee106c26e844e83132c2c7ae816585da4cc45ad415986be03dc2658a7701160b142be8abb20de01ec6ed8ceb09ca57940e1832c81ef03dc1b2804705ce4a9a07bc0f702020d9402382e7022a4a34265849b21be436c85a8e3521b258845b88b93004a082c69740f783620d9407b8c990f0220fa07bc3650362064a06acfd11e961fb486f40c784d24b3a03cc8f10302309a03ac11f02421ed201ec0390dfa18d401083b88073062c01c803d12f900e601c86fd0ce217fc33c853b004218bc46c874a80e31154854403d807200f431b93e6807b178c01c803d0d3e19da01ec0390d2e03f201cc6fd00420eb401c85e9186a16a460940398316367a005c5370b0e1472001cd1300ea01e4658800b018e19e400185510a6e01e401c852508c600f426b84d30bba2f3c5e1857f00e212940fb80491b921f5a063d4ed007101e601c852508c6031a03ac0390a4a118c01e84d709a607f2038c0030a4a177465a860907c63272001c00319f900e601c800b00e2573c0388039001601e40b280d500fa01ec090844300ea324c5f48d451aca33543d98031040a1d9c3a980a304864a4c0e6831705423ce469540d5807205949ae407980e203dc01c802100f203540ac80d111dd0356038803926ba01e601c800b00ee01e4462856323aa1eaca2b80751ad2035469540f7800611e4005407180e2062462b407180e231a421b80f6818f135c26980c681ef135c2698455094a135426b87cf0fa61efc3cf83190875031e70980d280e300e402d800a8007135c0018071075e031c5fd8db30ad2082465240c78072002c063836d01ee1c5406e888c818f002c1d7824b0d6e031c07b83e507c63702063c24b00161adc06383ae849711b4005418986ea00e207bc3af09b2135c2698463094a097c125407180160624190860b00e21464052c6b901ee029447a40f7858e1a7c268407180160c84305803907de062c07b8261014a23d4038854f0d561a7c254407191ea14dcab080710a3903de29b80f71a6e1a7c268956087df062468f4321800634320c4c32107de0624229843d1ad613e45f4443d8a56114c001800b087a10dc1d0879b0e1613042368bfa887b11ec00543ef8642000c005864706da141431f852b07c6182c260850d0e161e6c8118d550e2906262d080030072002c1d783e30a560fbc260870b0f3606246d7902300b631a20c4c00303120fbe01c8bfb01c22fca0c4c4c10e161e6c1f29023018f00e400580e1018e05cc0c443e5807203846c943b7806207ec8e443af99ee0c86005853f000600e48de845308e215946d740038072002ca2b8321000635aa190c0030072002c190845308b2016c1d7432189ae134c19087c10fa21292190c4d909aa135c21e843b000e13ec1db87a90fa60c821d7c03900163e4c630400389b2135426b83e508aa0ebc21e843b000612e21d7c4d909ae1f043e287a70f3e0ebc1d884f51f690f9601c800b07ca117402d8c6c87cb0f943cd870b090d0f9626a84d70b0610f421d8003063313dc1d040398a4a0f9429e83ef063200e4636845d2b26160e3e087a7090f13046004039863214f41f78c250a4a00e426c84d509ae1154243843d087612e600384f711ae)) (q (ReplayFast.packedGroup 6 0x4232037c145010201d4010806f0ce219e409c406f80de02049468f6523ae037404580fb0362051409f807509960c540888713015206440aa86e10d9a1b5436e80cb0be23ecc55089bb15061bbc9ad415583220bac5aa88e31052010c13f80e9183d04e666180e281bb06c403a80fb01ba05540d0813910de397435d8145027e020494684cb106203140c4816482ab1aec64c40fb8362051409f808100ea008426580fb01fe055426286bb0d5a1a840ae881329161f2c418833912d611a40ac86dd019617c47d98a5d1366296c5238a5314b205ec8024159828a1fc439e4155823e07e20a2c6b700e904fe03a86b7001104ee08f813a8007000c3ad411580064ac207bc0030e8103c600186c881d31abc35184a881bb1aec3c040b7a38a10c4321408980fe32dc7e5407f807e00ec7a2400980ea133435686a1016e0374004807f0196086a03fc4cd010201d436e8089066e4d8c72f860d00fe3ce2044c15d01fe01d48ea8f650dba01d435086ad036202040108211106e477407480890e71002606e815d01fe01d48f780fb016e1aec26686ad0d4206c4010830906262bdc72f81a100120ce44b586e3042a3a7c402873f0ba5037605b80750d7629da05bc0810dce02dc09440cb89a2201205bc0810dce350403a86bb099a06c494684cb06120c4c72f8a2d1eca05e483780b70249031e58780c592520a9c58c8f1c816f0bb40898a0f122a187a040c081036502862668e5e812b3d147a483e31ea502060238115004236ac2d685b5077e16cc265849b086a04546d5909500ea00844df928d134d01d605080c7016e01d40508081295a086a040c0f7016e05cc0ba84cd010202840fb928d099603745808abf13aa2d0458f80f10156025421186f30baa032c0c58eb71d763ab41668567018903de05b817500ea3dca06ec0b702e605d426280810996037409f81550a22051407b823b05c5051605b815d02d2020403a8145014105560b98f312676369439e933b0b2601fa09fc4cb1eca03dc590883081ef2b1456189c3156e2b0421184e681bb037405b815d02d2020403a80a1027e03dc90d8a7a827f037405b815d02d2020403a80a10d1a194430c813f028b0a4c41b413fa436500a06ec0b702ba05a426684c5010201d405080dd04d2112c07bd227106d03c65a18b01157e27545a080951a75032e8fb835f019502de03a84cd016e4c5461840b7856e45fc5954081816e020406ac6f70769020605b80e9081a03dc04084cd098a01d42658149238a0ad486690a71fa250bc4a582531ade350486e80d50a26113a074c4c51b4a4c6c44a40c780ea031a05bc075014202dc063c047043502de04080a109964a9c2168145113e33fa040d38300eb132c074836506ba031c03a808127f247140aa4081818e4a9a03ac0c701d20d741b280b700ea028494684cb061206c40408413098a133435a8403061e4efc17b4081818e03a41b280f106ba0204265813f02ab03c407483650676020403a928d12a63f4477c8158827f108411c91c481e31af407440c781d21af437b80e906ba0d9419d8081016e0bb4050928d0996031ca278947099a05bc107842d27fa03c48dc8add15a9031e074835d06ca020403a82ed01424a34265872b0b8a171c26284cd290e46e456d8ab115da0c3c06386d9262a0852065c0cb053d03a6040807514ed02060bb808100ea4a3426584cd098a05b4074807b027e1c4c17680210226228c2f38043259e15f43fc413f832e01d498240e981d202dc03a82ed251a132c132906f033e1c4c2be81130c3d03a605b8081251a089c03a84cb029213142668d410a26113c6a7849b01a9020604080a101ca4f9c2d982c5031616a42d786f700ea008426584c50d7a1a9492f80e9078619545f7842d1b7e2182074c5c50bc6171ca0789e307e9020637b80a1004202044828e82810305dc14f407580ea1b6c03a80a1099605d48fb835f010204fc06580e8827f020403a81750142132c14f80e982ba05a4010830901f603fc08f8813067225ac0ce8431238a1854b108154810305740b480a1004252b41d4821509fe18a4184811f027615ea03ac08102b6028418980751cf636ac05082150167062c4ba40758142020473d80b71b56008426583090362040408f886f016601d40d0940303c62c8409f895f15ba540205bc313014102ce07f83cc810339ec6d581970142132c32b80810dee062c0598281085a051405b82150d4a212a059c6f70bee171454c88cc810300840598a99010203a2059c4cb086a065c6d586571199028607b80a102c6065c32b817101420d1c050817102c600842658193016603a20c9ca99085a23320c4c69503120cdc1958a4f05de292a0b1c0a10326058a0b3c73908d1056e0b3815a8327047c4094171814205d40b182ed014205cc07b928d099620c40b8819302c905c68fb84cd01ee02840b9883102c64a34265826902e21bd44cf8693100d05c6176831505aa044423e8b5d02e1064e050815d02d20d7c26680f702e620c40b1928d0996064c18a8b55118a03ec07f88e3055a15745a2419381ee02840b988310042132c4cf834308424a9c15f41659572270c1988ac482c703dc0fc40a1825203dc0b1819301420d74010928d036207f42668165066e55b49a493bf046a20bc1874235899608d44c18be6846b132c80c807b1306) (q (ReplayFast.packedGroup 6 0x70c09c85710ad600242e3802105060fdc4698bd3045600da09cc5c7004204e20a8cff32436197ca71811d04ea3482003d4830ea2001c1b141458c66029209fc3cb2c7104f600484a2806f1bf42b8856b08020a0c1f9859b006d04e643e8cc2824f34c4204411ba3de1a02080c6a107d903ee098821f035103de9f080f681e300242f940dd81262102062c0db12c502de05b8e511c9e118c73040b79bea37ec22a8df88137148c3f040998406092204ac66100760b0c4a093a30e9e13ec4048d5c810f002410a407b8a6e1bdc42c892080df15147d940638f2e03c201cc06300720024501831300c700e403186fd0be249c401c86fd00c617c42e28f090b82513c49385db004201bca58840519ba3ecc33e863926fa27fc5468a6901da0252037c6fd00c600e4265839a80c71794989802100c6179401080390dfa12140cc40638f1203f202fc7af01f9015e3278da2807f1bb442040379a1208fa014cb0300de27aa005c91f113100262b9818b0ada00840048063075239cc39e803f005217b400580fb1aaa362a005c18b0ae6018c1d480090e7a01ec02b93fd1daa39cc1fe80210ada00a401b800b0aee049c46e810304ce021c451805e80c7002401b800b0ae6062c2b6812905da083c9b59349240e00fc03184130bda026439e8ed52a5e099c16f92c70e32049a04cc1290f8600fc01b936b00c617b498a83090022189420982ed08ee0c3c3f74063807e1bdc1e14057801200dc0058577031610b44f189471ce60f844a987c323fe00341338cbd129d00fe004818b0bca171473983e1087e1f0a004c009007e282c0948009007e282c6a6800b024e15dc2b9920d016e0c24433917f16560c3c92382b3252d00fe0058009024e044c0d88173024900262b9808b006e002c2bb818b0ada00849b58009014635340808309080a4a5401f863d166a467451782992c2e284458e8d91162900fe0c58573241a00240808d4d0612101401f831d053100fe06286bb061d00de263800b006e062c3818573241a02dc2fa877b131a13c42b6812702fa00840b0817702e6221428a809b0132066c38981eb112e02ec46484b4806f062c3bd80370e7a47fc13380210ada39cc01484f10bca2d1c381800b0aee07dc01f81271b1604e4412403f88a6132449b8d0e806f062c3bd84e3001615cc0fb87c307524c5423b846b001a003c22984bd197a0f54169803721923d4c14890e2806f383401b82911fa643942968056806f3f348658eaf00c6430a005c573031615b40fb80210baa00dc90680b707d2237c85c90e91faa17b401f88491622161c00592c70b0a2f9c12640378ae6062c0fb90e91d6a3f5474283e7006e0ea498a90cf1e9e114c013847721c203748754029872618241fc800d0032046c2168acf09e200a209cc5a708de56846aa8701097e2b72080c1290ae6483403d80fc81f7144424840b783161b3c2f285c5016d038e00a80a281bb0b0c7d040cb8a1e3bea063d0dd1fa2090c12989530596429a05bc5f51e12232a03dc0b711d601ec2bb85732ace062c01a80c704ce46e46f58eca818f00d405b807b0aee15ccab3818b019650c449f8831024e031c4d340cb81ba00d42bb85732ace02dc6f580cb2131037601a80b711d601ec2bb85732ace062c76589a7031601ec13680b711d615dc2b99567018e049c74240b780f615dc2b99567031602dc1d48eca816f037403d85770ae6559c0c58021006a269c6f581e704ce23b411680870462322437b80b7100d037603d85770ae6559c0c58021048624fc41891b9006a04042a189a706ce32240f38236819715dc2b9956717962d4403d818b0ada049c83d866915ba09b413383eb018e49940fa40c7a43622fc913407b82e652c40b9935d0aee15ccab3807700f60a14063807b00fa15cc0c58021181e15dcab3856d088a1bdc41340c78ae6062c03e80b78bca0ea44654081990e2b5a03ac6df03e101be055884080d7008446c403d84de0544474401580ea005431b8101027e06ba00ac0dd010201d400a803d2676350472e403d81ba03ec0d8808100ea01ec01e8e5f19ca1a4c09e86ad1a8228b4462933104fa0b64254403d80ea183437a8635066e01ac0e38606802b0374040807500423d9405b801519ca1424280859709be397a00ac06f1eca037407d8145027e020403a928d09960054062906f156e2b140c480c7007a0f2200ac0b70196139437b80dd01f606c40a2813f00ea008494681490d46057c07485c70b8611a400a8b55249607345ad909d20fa3f1c7a08f210a5a033407740cb80de3d9406e80fb028a04fc0408075251a132c0bb80c520de062455b89c315722b1456383c909da00f601e8a40816f01bc7b280dd01f6051409f808100ea4a3426586cd0daa1b7406585f101c6031426294571a82241cb1980b7027241bc0c48ab91a5e2b1209cd489086a4fe2071c17701b901be7b280dd01f606c40a2813f010201d494684cb00de182c0ac8139007a0c54a46811101c61abc351815f02b6196416e944f1f662954550842b118d056e0b38b5481c703148378abe807b19c433c803d01c5056603a860b0102008467284c50a1214042cb8e5f0892055632684de827303ec0a2813f01024a3409c82f11e420e5c55f413981f625c2037c081251a3d948eb80dd01f606c409f806f02724cc4178413982ee) (ReplayFast.packedGroup 6 0x57ac1f883fb02c2381c7e68fd70bf23f520b0c7fb05720a848e482b10e92356438581611c7e38b429d86ab2442217a0b0c1610d7243ba0b0ccb90d72432a0a5c4db1c5e3f1c84d8d890e9228ac48c870b2c860e8caff9090813b39cc04e873c82771dc40b08f751fb50416004821a81f7144473a40ef8a6a1d0a067d26f0f0603ea062d291086902ee2e385c52749029e1558dec813b47fc2ce880c811b29a45408a75118629f2033c09d21be009c0bb80271e96027486f80c500ce11c486b80cf08a6023486d8fd10a4e520c0468c8c80cf023486d8e35004e3d2c6468fd10a4e027486f80c50a7e1aec8de90a7057a252c7598067029622c2046c0271e9602349bc9094811b031404e90df004e3d2c17681790cf23f4471a8105037a04ecaea90c1072201440bd8fdf00b2029c0c5835921064374066852d017607540778e0b0e921c2404694571d6502ee0628243279e06ec4a990a70176010c0b5920482f738d404e90df0276009c7a58fd102f2412c0e890dd0316173a09dc0271e9638d404e90df1fa205e4107904b03a21adc86e40c5804e2be404e90df018a05dc45940c5804e3d2c71a8af9216a027486f8fd10eaa1b1c8259083014e42544ad8d70814f18340e285370cf2083c03d918e813b009c7a58fd1058614c404e90b5018a04ec05383db1c3a420c30b90d68277027485a80271e963f4416190d908ca328a063ce730316141a062c09d216a3f440138f4b05864364232819d212902760138129004e38d430d887121b2009c7a58fd10092436c01d8553041e027432e8fdf0316031416482d5134903160f787f70629027686c80271e963f4429882c30076119462490d70c2e420c066881b28dd0126232809a804f05ec73d809d004e3f4486d852721b205fc86f86610092420c3f1946f103a1d4c7d18e34809338d486c809d21b605fc86f8661004e43740bd804908e6435c3009211102e1c3c40e87531fa2061c91d8f910482429c0dd80c5209501267e8809d02fe061c0e490d921b6437c330817b008a32342938fa7018e38d43ab82631bba43048258049027625fa0c3d0d921b6437c33090950d0626220bfd1ef02f7027464680271fa242d47bd824302f64f3c0dd89532b76429a0bdd0b5004e3f4404e80d30f3a1c3c3cf8809191a436c86c817b21be19848f9417b804e42d47e8809d191a328c0bd9083054a061a0bdc17b004e3f4485a809d191a3dec12190db01a61e74387852701b63bd4159904b2ba217543de417b804e3f4485a809d191a3dec1218c50804f436401390b52c42115486b817b004e1adcb104027a1b205fc86f845721ae009c73d837507c105fe2298ac8813b43640bf90d7013a11540c7409d82fe435c7e890d9013a42540cc90df0c0206220cccfd1013a42540cc819b216a06766b88e34833711ec29b95a883330ae415890df0d76429a04ec09d0a6e11ec33c82eb02b90276a5690b5013a38d47e887e3057e1d54825820f05aa03145428475108d017602e8874813b3f4404e81f71946063ea5690b4813b52b40bf809d08f619e466d8a6b10ce005405385c724ca54aa0c4ce350a620ae433294751149061e35c90a682ff3f44237817f21be061c29a8e7b0312425415c8497031e064e12180e2831f436486f90950cca3f4415c9621092e2e5c4a58c3f125906260c58e7b0a6a588485a8fd1055238d43aa904a830f11bc0c388eb2169061e1cf858d109239ca0bfc6b723de42d40bdd5f90b1905e67e880eb1df203ac0bbc6bb057905ce088924282e301040bf401f803e08cc14d416f8a6a05720b6cc21103d046ea0a91c4814b02943179608821b049c9a3405982e2016416d85532a12044c0fb810d023638bc7e39099213e00c429881d30ea21e843ea91ad211e14e4a3f88eb0a9205748488453212e1974253411b85b604a2086c53705b6154ca84818f030e044441b81f7021a044c0cb81c502ba19d4337844702da0dcc094811b185a05ba0b8c2db2c3a063c0c38111106e044c00481f70aa607140b885370af204a4223837323de1eac0b7c39702dd05c60b882db0ee105c6088810d0532140cb0e800905b6154c0e285790222043414c85030a22065c0c38f5b1842390a0b7cfc72132423c43d909682db14dc2238631007a47ea0b3d0a521420f8c85741558a1214040ae41458a8e0572059c6d30a7247c4009800d01661544772947f02aa0572059c539074a47c40098167028a0574ab3816d098e14e48f8800f02ba14241ec80b300264c4c21a842d010e17b48fc8623047a46e43a3951f14a105b622f84bf0869059e29c816d074905163c48b4e816714e41d285e9028a1b4c0b795dd016610d4ac0816682df14e48f8801302de23d42f4800f26261bd433984e10bfe1d3426f86930d222aac2a8842f0f6e2f720b7c539074a17a48f880130a161444b04862b02db131c14040678076312c033416996de10644ef4167844e54d20b2c6e9050d058e38189ca82c30ae4267415f9bce576c923415d8afe00242bc415b8086028c04f8ccb2c5505662ef8210824f1bdc00481f90252062c91e80370b8e008401a8bcb240e4c749ab85532a1208a409581b9085a12642a99509025606c40dc958702b223b4261805d03d2049a0acd265173e4644ab741398a6e47bc3a140378272171c01087890272062c37e85c70042))))) (q (q (q (ReplayFast.packedGroup 6 0x35349e181f282fb14d4136804705b6101409284f100ba10d20bdc53504ca09b48fb824f2c5605ec02385390a6a4d741c580671196241c25f808e82f714d40bb8503008e537413641778a6a0aec25681888247140c2a986f50aea4d1c3d792f500320a6c349835b12350276010890309a1017e090809d0d46017c09080090a6e02cc3a141218bd2179401086f70012070c01b87890f5e02cc07e40d98a161444281862b2bed03560dc817c818b499409140a584861e641878ee681370c942e44025802a026c01280a502f610d4052d5b1014a1c1461a40a5814a16dc26586f90d7a028c94880d9066602c649b8eaa814b026c05884f30816029406240b1816202cc062c09b0d7a02c49a29291042a1e14205409b81361be40dc920301aa048435e80c481ab026c26381770242132c0518ecd01a9039678e82091ea1026e090843500ce126c04d849b0316126c20980e4833b0a3c6d341858dea046443641718826505410b415585121eda08bc1210be600842168121110617042e181d90e064c240dc803529b60494a698087111d03962f981210be616c463785f30b6216ac07e81170bee05b45e5840f01c9045e2e284db022e019a090c5b30135039638181848137062c00a80a3013600d406ac6bd0616067a068c0d1080d026e00a80258d6e03949a285b30146002401289371cde3adc6eb8ebb033a026c73f40258b6603542f1818b0242005408f8171006a00841858025033e05544108376833f3aac68a89a8804b035473d818b0242005408f817103ee021c34b89371d5a3adc6eb8eb5004a3aea06ac8b90316048400a811f02e216cc49b80d51a863f7403340d58dee062c00a830901ca03549328d5083272d44388416da3061c942ef82e92435057e4838066814b002405240078a5a001ca8741558b5e16a4480874c817702ec30341458266024ca2c8d290e6a1b043ec84ae821b192430c40cba7da262c9f540bb852a02ec417407b8012460c0b6405f80ba00241bb818b018e04440dc84cb2c561ee4136405d818e378c00495f700be0174216405f8b66008403d863a80bb005406385b304da58ac0ad935d04ca378c0aa86f7019614dc2568e09130a2fe423f91f927fa01741c5803500bd032e0aa81452ace1a4c9fe8bf8818f043426380150146062c0af80c70166047439e80cb1d0a1794010878906be253a086c0150146062c06380b3023a17b4704842907ba1cf2063c015014600240869315018d04360c580210219059e56d806682bf064c418411d8a6e19e437b86a10289008e011884480e342ac03890a080bf130c23584cd08de11b401086f700be062c2d985af0b52039435280a31b8e30c418a8bef0bc617147e088cc80bf131c37b839b098e1bdc02f920b0309017e261846b099a104c02f811d035e07fc0af8265011e059a0afc0a313563aaa08ec5e50d26067c343405f88d6049c02f80090986057c37b85e50b4e104c266846d02aa06c41af81af095a06a4051811d16b63b2a0d8c00904e203f20d7c6f70bca169c004927f08da11bc235830f09861334263833b0d521cac0cf8127169606bc02fc009288a017a0d7c15503523df40ef41a988a220e46a6854a833f1bdc2f285a7001200844458789062a196422888391a9a1cf207bc13101ed06767378ebb08ce3ab2037c1f700dd066e00a8404833304140fc41918cce2a5a0c7cf9f00cd062621a817a830f10b40c2c9e300cd05fe250909882f7126c033417986960d2450441778b6624ba0b6c00906b105ae128836a82c3105c21c4123821e048a0a7c419029d020e0c880828297090c43540d98b260362041c185010504f658e89d3166245bc599413984023eca086c6f70c7617d43198e028207278c2e28bcb081d03ee369876e81df00541b340cb87f210b4567960709e213bc247409d8bca04f2020cb3516f60d2c51d402b96a62dc41778b2a804f0dc44ef40138866004a006c00d0082009c13380450082047c090809c804f00340228daa80274714033400d808200ac1338013020a086c108855302060034615802707ee2d32013c0410056099c006822b002608440f08c2b0436154c082826d1326140c2ba802720f6196c3954027819604ec0098105120e10d4013400d8196004c10d82110aa600ac020800f001a07d496281550c45032e0098211008200ac008800f1ce20a5477d81e101f502be4838b1d166602bc57d40138026136c00681df008200ac1338855002204340658efb0dee04da009c041005601140098ecb0546494417c401380220104022802b01de004c7658139258a3bec30685110a0619fa09ccc771a7103be020802b04ce011400680ef10aa03f4793410d801a011407f8581258a55ba07fc10d01f903be020802b04da004407580152cbe0d6c07f813901dd03fe13686f5019629a409d866f01d103be136833b2bee3bec09d8b35136a27ec5338a6502621bb42df402b808a00ac0a580ef0316545c32580ff014a510a07fc14b0056062c29a884703be2a542af8a9302d6058407f89fe82d7109c4db41618b42176440887eb12f5052e01582110aa614d408292f3002602940b6402b801e00ac02080450486052c26d821b14d205840138117136e3f74212926315290586022804102c23bc415c82b112461ae44ec4161808a1fec01580130022003cb2185910746) (ReplayFast.packedGroup 6 0x28e40688b95152a2ccc17d8272801b005451c800d002a28e45d5801f01a22e5404880cb0212560419d8ae513da069459982ff05e62a545ac8819160a02ac1c48b6b019e1cd432240cb974e2ccc0688b951756005451c828d0fca1cdc04882f310f22d641c48b6a8123007c1c68bab01a22e5400f817f174d007e06a82ed01ba2e9c0488b7924aa1e543f580d1172a34bc146801f1755024600a8a39166603745d38091067603445ca80ed06222eac06592e281bb0374079831116f103ce04880dd099628e437f833b05da069c1bd87950b9627b42098978801b00345bc40dd81a22e54599809105da132c51c80ed01ba0d841ad8b7916d64f641bf40dd89962eac0688b9516661884048893701461aec75d40918122035600a8a3881232ccc048834b069e2de4a9d8ae48123052401289ed01aa022c136809081ab03440a48b95166603b47a184051d550346263843513da131c5d3842300cd032e098835716d5032629981cb0bf5031600c8c02817f006466440b980320ca2056c04d01921c22042c46b2941020e2af82ed0cce36ec54b4053803217ca006c00d174e126c0299336801b0034029c34b16650036ada93d913da024c8d9935b160a02b40068b8a803f104ca0a849a801b007c54a84e306f20084006801f152a27b404993d900a60604613905d15ca4fa45b5405393da024c0dc81490042014c4208413081a4ff40f181e50bbe0344089907b01aa02140a387e7004a39ca00fc9ed03724f645d5837903ee0c0400f80b9010606040978053118a50aa041c9ed0126288c599407981260572029d4230826037200fcbab16f207dc2c093d900a6007c2638b9480a72de418089ed012627b458280ab16f23b7c05f401f93da2c1405581f70b0206945d582ed003e2de464d93d91f661e443ca878d03ae0cfc8c188230f1649bc9e28277173a1b143368aad097e03ca00fc1f70b0206e40a48707060a04e2006c9a703c20bb46cc92d90dba194c00f8a6d0372132c1dd80c5001a0c2c0298dea801b269c0f082ed25b2285c2268d990dba194c00f816d035e00340658b4d0a720adc6ca405385da269c50b81b9099603140c581e125b2366436e81f702da090c03c808300a65094054818f05fa059c5c6418f93be2de451288f316de2dc409b841f01821c8c25f873727ea2dd2029c243134e0bb496c816d0592391c82290a300a6059c479848c82cf0bf44f78bab1b8a54fa041c0b91f52020c4624079899605b44e98b1d1422059c9ec807882db0be4176810482d30bb4a7389a682cf56d40b4816702da108c5d4418b8bbe0f042ac924a82db56d40b483011fb905a6ada815f0935059e4db830113dd057e209814b803203c2081c0190012586a022cb6f02d2467c98f815c8033009402284130032040c45e8044826f06940d58a24808b00942d981f900ce17a402240fb815602b457f4019831600640128c508033062c02285ab0b62009400c4045804a086a00cc16d01fa39ec01281288023052c022934901f6052c09b830d00221ca449d401180220974a0a8011029604dc07d8313061a1bd43949519053200643688fb3031d00460af80110f9604dc37e80fb004a34fa0afc6fd029604dc07d830d0c4a171408b4045808a0054ad1414b81f6052c0b3815f0dfa009409b85f082cf19c4080415f82be536c21a830f01f60bb40128313062204dca98815f0826059c18694db03721bfc94a88771f65059e54a8167136a299c265878713f61e544bc833b18f5057ea6d941502be126c6f94167987629ba0a5c1371f02402a09bc0fb06260c34012867b001614e405985cb26260ea409b88d10a9a17042e3814b00ce0c3c0db414b8296059c0d9cbbf04ce08b466c413781f6138409b80b3004a545209bc0fb0a720ea49a480b30626008409b83271d8e06c608d8066835f084c4d3411b8826046a0d4c2d71eb5068e01983a0833f198c54b41839fb243c487680951ea505ee1e3814482ef0114429400d801a25120aec41927a9056e7d980c786362a5a05ac42f2b6101fe03f81d4815f009413680c6813f056c13640138252002e29b8679023a00840ae8b4d22ba15442638013086a002a023c979116d005e2a9815d008e140429a809f041e02bc9a380172962188a057c0af013e083c0bd80b505ba171c39540b5861a1602057c17b013e083c1b083150ce602bc13d872a815f027c107956f0a6a011c745409f813e02bc29c82431975027e05a80470a6a14e40578ecb001a002402c809f0b7606e421a849b212902d605a80af0a7214d476540b5816a14e40238123a96203fa05ac17b0b021bd435480b50e4a155c41940b5816a160409184352846004a05ac0af00b24bc2057c17b06c205dc057819f0dea15c40919415030602d4009419f85f2140c0048575134e019c0cf8f3102762b2a0cfc9fd056e057a057c0af033e068c0f0853504ce05dc6ce85390e79068e0bd836105f21df40cfc17b06c2154c0cf8b5b254615c412e812a833f15d40bd8361134d02be0bd8361067605dc281855f033e06a400481e1022246fca73812b1e62068c09d80ae835305ec1b0825b05f200e40ee8122833f05ec1b0819f001215c45ad419f82f6096c2a98047296210bc0bed31b03e905ee29a804702f6083c136962b036905ee0bd853502ee09b4023817d0a6a0d7c2818553090a)) (q (ReplayFast.packedGroup 6 0x1efc1f18fcf2bfa0914662406f880a015c78e957d1a9a52c403a8fb300de56e47e583db0e5a3f12037cfd71f6601dc03782c905aa3f147d68fd480eb028c01280571fb2101478e957d1f7a090ca58807f012201f47e78085262601d2042c08507c63f2a048c0a300ae52c4121957d1f7a101478e807f004a3f64adc8fcb00ea021c1f18fce810f529c25b8595111501d67e5838f0c36381c03a8faf004a3f6429485890382090c7e98601010e1d943a281db105a3f3c09f847f1601021e7e58e070f42068a03fc55f004a3f642c482ed03ae4d1c43a956f041a09bc7e282c90ebe0a3c3c587770eea1f1c8f5882d044608847e7876900da06fc22084b11fa5015e20280a3048655f46a694b1010e015cadc809f00fe37b4936809101c9027e443869d01230214048407f80ee090c40787490ee601fc04280912a3e1cc482681fb1c6d024629c8043268e21d4ab78fbf093e125436b810d1fbd01fe7d9806f05920b540ce4057a96235340518243080a021c02b4075a4da04b4233869c80af45fc02b8e330fe6388a02bd17f01220094656820900ae01fc3a887f5011201d4499812d01ea21d40669080812337b403a8f44810f002ca2b90751f6624cc6608da7010e118c6d0408780ea029c71140758412388c02b800b1f663304502405781223b5c43a830e8043008402b405f8042053202ec021120100de01088fe803700842e640098032288401b8019124e02cc00480fd105203fc3d7864f0035015e37e8912808b0034335842705de2d5a020c029001900e637e80191b764a649848056802f038c0208039002e0d84af9929100b900e6020811d28ae002400a8122802f005c02084c729420054a588009008a104c01c803f06ee03fa022c041002a005c26394a11a9a006403380451ba21dec8bf8492808b006431d40178082038c00a8019008a027c31d805d0072005c07e4045802a52c402080090dee1aa4abe80450b8e4a042549313107603fa022c0e3002a55f435494b11a9a12b402080090dee00649a380450986021c02f85710a7201d417c84050731017e37b80150082038c25686a9296200249a3957d008a006426180870a8e167c054805f014102a600480210b8a0362050c00901fa077c059885b00cd017e35486f70082151c02f40918d3a1fcc161926c80bf002402f40878a8e35340048cab109249cc07e80750a810116a588009268e151c6a680192916528403a80450a22170414d859f0bea038420980fd259e0bb41878b12808b5284a588009268e151c022807d07ae150407e407580120064281857105360be40c3830f2416104c3f740459a9a522c2a380190b3e011494a89a080bf15040c340458b4e17140c3404180a6038c05c84f12332006401c8015296200a4263937d1a9a1bdc984953900ea03f4a45888e807f019c01f8041085200d44ef8b6f006a132c5128b1d098e2dc4076814f012101060208029006a0282020c015006a00fc5bb8a25008247943f480450d364d0a022c0670c9e0c3402f4041830e00fc5128b7713be019c2e280930d8602a40c080ab15fa010434d936d06164d5c0ff404180720c34754403f802a02d4176802900ce0c340588703008226bc4f789d3034e0d2c26380c113ca279c310803e8083019c05884290e0602d4186801505da0de401481ab0182021c37680450082145a060c4c703720542058c0b5061a02c45d482ed002a28dc0c6879516620d2c4bc89ea816b474c0148379019e197417c80c10162019c00c924b26c6032c0eb828b0356326c3c6926f0f0602d451b80d517124c6458181272c3503562e286f70d0e12a45b4868906820c7a05ac4290169033e06080b100ce033c02fc6fd00bd033e08880ce818302c4327811101960304067d2f11751032e08892f113d5030637691d300520de432782f90162019c05a8429146e024c4208181025203ac58d8b30816b04449788186816334bc1bc80290143019c17682f90242595a02fc68500be2d92043c1ab00520de417c83830f2a1c9c26584c7010e2e1403c8a30810f06ac014837905f20e0c3ca8727008a06ac0508079010e2e1a050ca3309762842043c4bb1651011651d8079171900fe320849d1aa500a6081801500320284043814b082600a41338009067602d40b191ff19a601141bc816d01a21cf444185c10f2a00fc35d81b31cea05dc2788c3105ae217201fc0190e7a104c19d86bb29b60c3c4e98979142100a6669804506f205b449b803f0d3634bc014403f808a0de449b8cd302da002400c8163007e03044f789af0dda122425f89e8810f028ca5880190012513c0108087020a0c24a5283b28143002400c80a12a7209b407892d11806171402d8187010e13c4a698124814301140658019019e41bc66980b110ae376c05080a281a30df41bd81ab13dd033e058808b19a601144e48ae715661bb40af91b281970de400a830a816301141bc8015061602c2050c019014233fa060c1ab01f6210406086ed23ca28ec3c994fc807f272457380fb007d01169b581030012006457e89df002a300c51281370b8a02d40498044816b00640048328808b0114048c4bf16e9007e00c944e801b003463b8b790312132c51c89ed034a0034a0a84130372007c25f80b51746024c0999185173a024434c8b590216000c62e8b048123062425f8ba30996) (q (ReplayFast.packedGroup 6 0x1a8437a867710661aec0238b51066a00540ff402b8c6a18dc00a86f518ee01d403b802d0d7600ac01e8a2716c60d3c03f808080571aec03a86f5005a12a431b8c770cee20cc31780150252193401590990cba011c95d926521e644740618917223100f6039807f02f100b631b8c770c5e18d401e806b172a2c0400d802d00de01e410b8b9309560cba03cc06f005a18dc63b862f0c6a00f40358b951602006c03c89e116fa02ac20f807d13a204cc25f8b7e80fb18dc63b807913c2024c037407980de00b431b862f0c6a00f40358b951602006c9a087950f1a1cec937807913e238ac10e807d0116010ca0a80110d7612fca778bcc80fb069c31b8153176604bc4ee86bb255501e6037802d0c6e18bc31a806b172a4d043ca801b012605c4933406f805a18dc63b862f0c6a01ac5ca801b002a26c45138a3d060e06ac37883812a7e1e543dd83e71d4500b631b862f0c6a01ac5ca803d1602006c03b8c77002a0cec03789b11122224c5138a3d035601cc3788349083e00b451f816105de21cc50c402d805a13aa037c33b0c6e31dc3178635007a01ac5ca8b01003601dc00a834b069e25445b1895513c22df420f806f00f22e4a037c9e1097e01bc5bf407780ea18dc63b862f0c6a005437a8a1313aa2c7c03b833b069a0d0455f8b1700fe006c0358b37172a01f425f8b3f00df1c84037407f906612a40a0822f00b901f65a0890f121a275400d803d00d62ce45808b9500f300b44bd40778c6e31dc58f8077168201e44348b9480f318bc31a802180d6027401040778c6e01dc25f8b3e80ef18dc63b8b1f13aa0054509862f0c6a01dc035809d24c605ec59b40778c6e0054509813318ee2c7c4ea936f172901d636b86d5020101ce19e834b143d01c600589bc80430064010406f834a01e2036c09b100d01a6330824080cb00642d1405780324c2202ac0190be10136021854a808f036c20a40458176100a021c043008e006424586b7008a009409d8047004a1adc3c780192886192ca8b8159042214d402e85910c9227d432786ff1842234c07c8aef00aa1044aa5804b885e019a023c6b7004a1a0c10d84db018d01160228047053218442858a2d004a010ca21816f009608640ad404b8086011402382990a1600943088a2d288605bc0dc821b1085011e06d80df004a4b340214045804a539c021c0190311009e022802680830cec01d8361157500ee5088b2f163a05144e94031a8ae1ab435084cb2962155425f889d0d76131c01886bb2522132c20281ff03724a5409292b90c1a05ca018d0a3215642a403885e0805f116c05b820903f629fa003c5d5007e01041bb4005802a3534abe80a30486101400380052b724c4c906806d042a140c6da8029262608540eb9457241a01cc28f81f701160bb4187802f077a039c1818afb163a2b2c17289d2800b028c1218025008e012c0028fd921da38f443290c8800b001c1848047000e00c401d8005042a52c40fa94a50ab603a2018c007008e08542028d4d296200c400280428077001c051804703ee1014187803a8097001c02382152afa0c241de4047800e028c012800b18b6083c20281f70486012c005804680973c747e58fdb1c0e3ebc157804f10c5011e8bf8f7b008d00ee121917f16221d8c59180a4805f00bc7eb8e071f8a3f6c97c8fd4805f073c034803b0ea21c74025802f19c2431a025c03b122a421449e90c4805f00ec3a8871d00923384a2b90ca800b09bcabe931b0146001c3fd8405011207dc121833b011600140258fbd1fae381c1f18fcf112a162478e8c7f0962202c0178fd4809755f40518243080a001c0fb80051ef61aec8bf40058ff602247e590671c6647242c487490ec2088c0028ddc8087360c36c403183ee028c1218d4d004a42f47ec8f7b1a4e330410a402f8096091a003c4050146090c6a68057005e001c0188065004a0a7404491c90ea21e84021804d198227fc0a18a6901da034c746406580ae028c0178007080a00c4abe806f04860136012829d008e01346f68f350a5e3d42026cf7b08c638e4372904e808f38cc372904680872c448bf876301a638cc7a28049217d00c6017800700ae1014051957d011632acadc80430f9601b4026806f24c2090c0238ded1eaa3cd47a78f5100620192023c025053a06f4121833b05da00ec97e80690e9201d420989b713fe22d453181a5008e02b40018a8102620d4c53e407580ce014c54a8075219e0f7c8744075853a060c37285d720a101be073918280d338fc71d80951c71013600380430f9600bc02b84050146090c53487f31dae21947884007a626015c0518243005e00940058cad080a02248e487510f4201348bf80d31c66002c1218025195a02248e487510f4245fc0698e89000e42f2026c00b004a3d4c7a283e31ef63d24967807d010d00be02b840529623c74017800b1fb64c4c7e5804d1f5e21d41ed8fc4809b3f2c703804f00163f6c43182ae805f028c70384051e3a00bcabe8fbd00ae022c7eb804d00861f2c7ea8fdb01324be4a648faf1f8a49d47e6404d9c0e3f2c02684631fa901367e580251fb23f5c290858918fe090c19d88351faa012e3d1871f0f361d841ce87cd00d20014025804d034a03dc1124057880a55f46a694b1004a015c7ec8e071e3a01bc7ed800b28ae1fec7d98fd51f961cb481184630f36) (ReplayFast.packedGroup 5 0x1e00c8017000e1cf200ac0170032001c39e8007002e006405983e08003001c00080170032008a000c007003e000410580250002157c05f8029003e00041058a970cce001c000855f003e082c12a8020800300540038019005a02cc000402d802e006439e40258abe03f400b802900321c0401c81908043005c01480191cb61a0c0cf401f802a001c00c8017153e02cc00f8017000e006400a8a9f0166008412c80170032009470b4021802e001c00c8015153e02cc73380290106005c00c8020802b001c00b801907c1001e0168007002a00a4093803500f600ec3d74035800e00b436980fc805b00b4003803500a6005c00c80370dfa00ec4d38eca8077104c01f4037802a171402a4035800e146a016c7db000f0054003802b8b8a0312003c02d0056104c003402d802a1714428402b8dee0e5400ad1ff002a005c00c82670331005600a91ff006a00ac1688fc117c6031400c801704ce00a405784e101de226c1bb86f7064900ae25f8186804b13f46ea4023a13a3aa41f390928003000487640219cae39946ef4009801200940dc84cb0336008419d8023078a1be426395b1097e0c8c35d960b00da12cc2b78fef06ae0aec3ae803a804700ac004819b004a1cf2010c02b252200240cd811f004a06e426580210046131cad8801d1cbe1cf4013cd05101a569c0d04023991607fa010c0250839002601180210e0606e426580092829008e01080350e0606e409594e729b6043c0b48022804306e45e594e716a256c4217907b0996009c37f8021098e12fc00d856f0d0630840078411011e0f6476c8155106d009e013802b898e1dfa013c1b91796035c02194e720f6132c37c84c7097e46ec2b7800f004e2a7c0268ec91d0e08145a6821b0545009e4018acd07b1008e07e80590052015c0f64021832615442ac8684803b006c010802506be007408c8cc68043007400d80430309007600d8043133e1a34347805f003a131c0c4401d8dea006c021899f23ee1a4c34688d32a62563c4a18015003a4994475880725860c3409a956f28fe07fc011882a803b4c548bf857d1655006e31786350042006c01686a10d6e1aec015862f0c6a18dc00a86f5085e00dc0138677095219345a8958f00ba20cc00e8bcb24ca29ec95d805b0aaa0cd41e88411011e0f1468d803b04d61c5c56f8ae115a23a6450440278d42006c217803709a21bd435d802d0cee20cc31786352b1e04a410381f914f601fc046401b805a1a8435b86bb0dea006c419867709a2563ca0a813d001a019c0139122803718bc31a801b036100b63178635005a01ac00d811b009500b635d86a10cee0e1c35086770252)))) (q (q (ReplayFast.packedGroup 4 0x2f32006c1ff2bf60032010c001005e1db200fc1970351002e12180e3002a008401186bd0016131c00f80091d25008e02188308043090c35d883105c614ec032401f8b4a006a006ca7d13fe0d1453440018002003200dc00117290066000842e802f00040c480170d6e1aec25f808f04ca01c4837861c802f005c26380010869005e00081890036397c19181010d5a341435086df097e13c404783d3004e18a4170817c802b00040c4400b9c7a002ca6d80148017002c00a8e3c8017002c7c090f080173f6471e8f53001643b402490e8801700047a98129001643c41618cad0a7238f405982a92626414c05e804f03f6018200ad0e9217a3f6429980151ea6408c3d187530032032400b943280333f6429980332392222496a820521e2002c84e4017848603240a480a2802b005c878805b002e43c485e8fd90a663ae439e801501a61e8c3a986bb215e20c40b583b7130e42248298ef52139005e00090bd1fb246b4230879b0f461e7c3ce870b0f7e1d4c3e9870f114a42740cd8eb91ce61cf427490af02ea00648718601002e43b41e790c91d1e0144241820f076210ec2cc8e4a803318b42378267012d005e000866100d256f482990c9115e0fe4240899708610056230845521e257e4871400786d2018c0684001802a0004003802b022d) (ReplayFast.packedGroup 3 0x56c425f84f10032209462e400180022cd45968b2f02ca2c52001c0031f0256c42788003104a4d2494a80430df21afc8fb95b109e2131c00c83a5074e13fc00787111db5000e00e95b1008612fc27884c70df2132c00180130d7e322c41281250d1206b4088801b160216f41b7804507162cd458683851426275459e8b3f0dd20694055810b02660452001c01d2b6212fc27884c70826132c9a48825024a4a5446285e7020e003428582eb14524b3c1c58a1313aa2cfc5808093034a04cc001400dab6213c4092810f104a131c25f93490bce4a5446281290086007420986f909962e940fa8017003e4ae4010800d0062)) (q (ReplayFast.packedGroup 2 0x3a003c3ff16cd0006ad884c7002204a40018361111e07dc278812502220d6c14b8243000a39b441284bf2692179c17680b30b721aec19d84e300262cd41c28b1d00022cd425f84c700362c5c59f86e90d16001a009c8e102ae37346e194c910ca3d541489032801f002c30e400dab62174400c40038006) (q (ReplayFast.packedGroup 1 0x4a40ca86bb0996002c1878040800356c419180030086000409480050e79000600186a92b6213c437c80b3104a049494a810f0222003437180070002) (ReplayFast.packedGroup 0 0x15001256c425f800300021cac278812500321d641e286f92692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32077 : (runProg 6 (evenMask 217) (s32077,get4 s32077 0) p32077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h110 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R (R Z7243 u82 82) u108 108),(R u1 Z3 1)⟩,⟨Z979,Z5071,Z979,Z979⟩,⟨Z2010,(R (R Z6011 u68 68) u108 108),Z2010,Z2010⟩,⟨(R u49 Z2920 49),(R Z6747 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R (R Z7491 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R Z5258 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z6904 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z498 76),Z4362,Z7585,(R u76 Z498 76)⟩,⟨Z1412,(R (R Z5466 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z7014,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4640,Z7747,(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),Z5747,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2698 u100 100),Z6589,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3578,(R Z7132 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7266 u82 82),(R u65 Z29 65)⟩,⟨Z1045,Z5134,Z1045,Z1045⟩,⟨(R u38 Z2044 38),Z6043,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2981,(R Z6772 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4178,(R (R Z7512 u24 24) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1290,Z5295,Z1290,Z1290⟩,⟨Z2254,(R Z6207 u82 82),Z2254,Z2254⟩,⟨(R u126 (R u110 Z3209 110) 126),Z6937,(R u126 (R u110 Z3209 110) 126),(R u126 (R u110 Z3209 110) 126)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4430 u36 36) u100 100),Z7640,(R u76 Z603 76)⟩,⟨Z1471,(R Z5536 u90 90),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7042 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4710,Z7806,(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,Z6630,Z2753,Z2753⟩,⟨Z3639,(R Z7164 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u72 72),(R (R Z7307 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1075,Z5175,Z1075,Z1075⟩,⟨Z2108,Z6089,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6817 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4246,(R (R Z7532 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1307,(R Z5334 u90 90),Z1307,Z1307⟩,⟨(R u110 Z2378 110),Z6256,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3232 63),Z6968,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4498,Z7677,(R u79 Z656 79)⟩,⟨Z1503,(R Z5568 u90 90),Z1503,Z1503⟩,⟨(R Z2593 u82 82),Z6446,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,(R (R Z7083 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),Z5902,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6683 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R Z7191 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4028 u72 72),Z7397,(R Z162 u12 12)⟩,⟨Z1122,(R Z5208 u90 90),Z1122,Z1122⟩,⟨Z2150,Z6131,Z2150,Z2150⟩,⟨Z3085,(R (R Z6869 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),Z4298,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z447 65)⟩,⟨Z1387,(R (R Z5377 u36 36) u100 100),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6342,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6992,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4560 u36 36) u100 100),(R Z7718 u108 108),(R u110 Z706 110)⟩,⟨(R u126 Z1541 126),(R (R Z5653 u36 36) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,Z6530,Z2665,Z2665⟩,⟨Z3517,Z7101,Z3517,Z3517⟩⟩,⟨⟨Z948,(R Z4852 u72 72),Z948,Z948⟩,⟨(R u38 Z1928 38),(R Z5982 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2886,(R Z6728 u68 68),Z2886,Z2886⟩,⟨Z3756,(R Z7218 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7248 u82 82),(R u1 Z12 1)⟩,⟨Z986,(R (R Z5078 u36 36) u100 100),Z986,Z986⟩,⟨Z2024,(R Z6019 u68 68),Z2024,Z2024⟩,⟨(R u113 Z2943 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,(R (R Z4150 u36 36) u100 100),(R (R Z7499 u24 24) u88 88),Z244⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨Z2212,(R Z6184 u82 82),Z2212,Z2212⟩,⟨Z3124,(R Z6908 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7611,(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),(R Z5510 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2530 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4660,Z7757,(R u79 Z744 79)⟩,⟨Z1655,(R (R Z5764 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6596,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z7142,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7275 u82 82),(R u65 Z34 65)⟩,⟨Z1052,Z5142,Z1052,Z1052⟩,⟨Z2064,Z6059,Z2064,Z2064⟩,⟨Z2989,(R Z6790 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z300,Z4194,(R (R Z7516 u24 24) u88 88),Z300⟩,⟨Z1295,Z5301,Z1295,Z1295⟩,⟨Z2295,(R (R Z6214 u82 82) u108 108),Z2295,Z2295⟩,⟨(R u126 (R u110 Z3213 110) 126),(R (R Z6947 u24 24) u88 88),(R u126 (R u110 Z3213 110) 126),(R u126 (R u110 Z3213 110) 126)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4454,Z7644,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1482,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7046 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z762 15),(R Z4751 u72 72),Z7817,(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5784 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 Z2781 126),(R Z6636 u108 108),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3647,Z7171,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3996 u72 72) u90 90),(R (R Z7311 u24 24) u88 88),Z88⟩,⟨Z1083,(R Z5194 u90 90),Z1083,Z1083⟩,⟨Z2130,Z6098,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z6836 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4260 u90 90),(R (R Z7537 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1341,Z5341,Z1341,Z1341⟩,⟨(R u110 Z2387 110),(R Z6276 u108 108),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u63 Z3247 63),Z6974,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4508,Z7687,Z671⟩,⟨Z1511,(R Z5581 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2608 49),Z6468,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,(R (R Z7087 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4789 u36 36) u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),(R Z5959 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),Z6702,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4036 u72 72),(R (R Z7404 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1126 u88 88),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2162 u46 46),Z6147,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3093,(R Z6882 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z455,(R Z4314 u90 90),(R (R (R Z7559 u24 24) u88 88) u108 108),Z455⟩,⟨Z1392,Z5397,Z1392,Z1392⟩,⟨(R Z2477 u46 46),(R (R Z6350 u24 24) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3269 63),(R Z6996 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4566 u36 36) u100 100),(R Z7725 u108 108),(R u110 Z710 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5668 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),Z6547,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3527,Z7106,Z3527,Z3527⟩⟩,⟨⟨Z960,(R (R (R Z4863 u36 36) u72 72) u100 100),Z960,Z960⟩,⟨(R u38 Z1936 38),(R Z5991 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2897,(R Z6732 u68 68),Z2897,Z2897⟩,⟨Z3761,(R (R Z7222 u82 82) u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7255 u82 82),(R u65 Z21 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2029,(R Z6026 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4161,(R (R Z7503 u24 24) u88 88),Z261⟩,⟨Z1260,(R (R Z5272 u36 36) u100 100),Z1260,Z1260⟩,⟨(R Z2236 u108 108),(R Z6194 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6914 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4396 u90 90),(R Z7626 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5517 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2534 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),Z4680,Z7768,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5769 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z6608,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z7147 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7281 u82 82),(R u1 Z38 1)⟩,⟨Z1059,(R (R Z5150 u36 36) u100 100),Z1059,Z1059⟩,⟨(R (R Z2080 u72 72) u102 102),Z6070,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2994,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z340 79),Z4210,(R (R Z7521 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1299,(R Z5313 u90 90),Z1299,Z1299⟩,⟨(R u110 Z2326 110),(R Z6223 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u126 (R u110 Z3217 110) 126),(R (R Z6951 u24 24) u88 88),(R u126 (R u110 Z3217 110) 126),(R u126 (R u110 Z3217 110) 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,Z7650,(R u15 Z621 15)⟩,⟨Z1494,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7051 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4761 u72 72),(R Z7848 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1787 u36 36),Z5823,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2792,Z6662,Z2792,Z2792⟩,⟨Z3665,(R Z7176 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4004 u72 72),(R (R Z7317 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1093,(R (R Z5198 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2135,Z6110,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4282,(R (R Z7543 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1364,(R (R Z5353 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2401,(R (R Z6296 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6981,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4525,(R Z7692 u108 108),(R Z694 u46 46)⟩,⟨(R Z1522 u62 62),Z5606,(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u113 Z2623 113),Z6488,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R (R Z7092 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z887,(R Z4796 u72 72),Z887,Z887⟩,⟨Z1911,(R (R Z5964 u68 68) u82 82),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4122,Z7411,(R u1 Z201 1)⟩,⟨Z1141,(R Z5232 u90 90),Z1141,Z1141⟩,⟨Z2170,Z6159,Z2170,Z2170⟩,⟨Z3101,Z6892,Z3101,Z3101⟩⟩,⟨⟨(R Z481 u12 12),Z4326,(R (R Z7566 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1396,Z5403,Z1396,Z1396⟩,⟨(R u110 Z2495 110),(R (R Z6359 u24 24) u88 88),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u63 Z3273 63),Z7001,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R (R Z4576 u36 36) u100 100),Z7733,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5710 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,Z6562,Z2684,Z2684⟩,⟨Z3542,Z7118,Z3542,Z3542⟩⟩,⟨⟨Z966,(R Z4876 u72 72),Z966,Z966⟩,⟨Z1977,(R Z5998 u68 68),Z1977,Z1977⟩,⟨(R Z2907 u88 88),(R Z6736 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3765,(R Z7227 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R (R Z7260 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5120,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z2034 38),(R Z6035 u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2961,(R (R Z6763 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z281,Z4170,(R (R (R Z7507 u24 24) u88 88) u108 108),Z281⟩,⟨(R Z1285 u90 90),Z5288,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R Z6200 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6921,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4410 u90 90),Z7634,(R u79 Z555 79)⟩,⟨Z1452,(R Z5528 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z7035,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4696,Z7795,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5774 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6622,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z7156,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u72 72),(R (R Z7286 u82 82) u108 108),(R u1 Z42 1)⟩,⟨Z1070,(R (R Z5154 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2084,Z6079,Z2084,Z2084⟩,⟨Z3005,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z346 79),Z4232,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z346 79)⟩,⟨Z1303,(R Z5329 u90 90),Z1303,Z1303⟩,⟨(R u110 Z2330 110),(R Z6230 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u126 Z3221 126),(R (R Z6957 u24 24) u88 88),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4486,Z7661,(R u79 Z645 79)⟩,⟨Z1499,(R Z5562 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R Z6432 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z7066,Z3455,Z3455⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4776 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,Z5847,Z1808,Z1808⟩,⟨Z2806,Z6668,Z2806,Z2806⟩,⟨Z3684,(R Z7185 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u72 72),Z7350,(R u65 Z128 65)⟩,⟨(R Z1100 u24 24),Z5203,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2140,(R (R Z6116 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u127 Z3063 127),(R Z6860 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4290,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u65 Z437 65)⟩,⟨Z1371,Z5371,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6986,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,Z4538,Z7699,Z702⟩,⟨Z1534,(R (R Z5614 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2634 113),Z6507,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,Z7096,Z3501,Z3501⟩⟩,⟨⟨Z922,(R (R Z4823 u72 72) u90 90),Z922,Z922⟩,⟨(R Z1922 u102 102),(R (R (R Z5975 u24 24) u68 68) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2882 u24 24),(R Z6721 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3733,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,Z7476,(R u65 Z225 65)⟩,⟨Z1167,Z5243,Z1167,Z1167⟩,⟨(R u110 Z2180 110),Z6168,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3112,Z6900,Z3112,Z3112⟩⟩,⟨⟨(R Z485 u12 12),Z4350,Z7576,(R Z485 u12 12)⟩,⟨Z1403,Z5413,Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7008,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z718,Z4624,Z7741,Z718⟩,⟨Z1606,(R (R Z5714 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2694 u100 100),Z6579,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3563,Z7126,Z3563,Z3563⟩⟩,⟨⟨Z972,Z5057,Z972,Z972⟩,⟨Z2004,(R Z6006 u68 68),Z2004,Z2004⟩,⟨(R Z2911 u88 88),(R Z6742 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3773,(R Z7235 u82 82),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R Z7245 u82 82),(R u1 Z5 1)⟩,⟨Z980,(R Z5074 u90 90),Z980,Z980⟩,⟨Z2013,(R (R Z6012 u68 68) u108 108),Z2013,Z2013⟩,⟨(R u49 Z2921 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R (R Z7494 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),Z5261,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2191,Z2191⟩,⟨(R Z3121 u108 108),(R Z6905 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4364,Z7587,(R u76 Z500 76)⟩,⟨Z1425,(R (R Z5469 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),Z7015,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4644,(R Z7749 u108 108),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z5748,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2699 u100 100),Z6590,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,Z7136,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R (R Z7267 u82 82) u108 108),(R u65 Z30 65)⟩,⟨Z1046,Z5135,Z1046,Z1046⟩,⟨(R u38 Z2045 38),(R (R Z6046 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2986 u62 62),(R Z6776 u68 68),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4180,(R (R Z7513 u24 24) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1292,Z5296,Z1292,Z1292⟩,⟨(R Z2263 u36 36),(R Z6210 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 Z3210 126),Z6940,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4432 u36 36) u100 100),Z7641,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1478,(R Z5537 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R Z7043 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z758,Z4712,Z7807,Z758⟩,⟨Z1758,(R (R Z5780 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u38 Z2756 38),Z6631,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3641,(R Z7165 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u72 72),(R (R Z7308 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨Z2109,Z6091,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6818 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4248,(R (R Z7533 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1308,(R Z5335 u90 90),Z1308,Z1308⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6260,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨(R u63 Z3234 63),Z6970,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R Z7679 u108 108),(R u79 Z658 79)⟩,⟨Z1505,(R Z5569 u90 90),Z1505,Z1505⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨Z3464,(R (R Z7084 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4785 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5954 u68 68),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6684 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,(R Z7195 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4030 u72 72),(R (R Z7399 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5212 u36 36) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2151,Z6135,Z2151,Z2151⟩,⟨Z3086,(R Z6871 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4300,(R (R Z7555 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5378 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2454,Z6343,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z6993,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4561 u36 36) u100 100),Z7720,(R u110 Z707 110)⟩,⟨(R u126 Z1542 126),Z5656,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2670 u36 36),Z6535,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3521,(R Z7102 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z949,(R (R (R Z4860 u36 36) u72 72) u100 100),Z949,Z949⟩,⟨(R u38 Z1930 38),(R Z5986 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2888,(R Z6729 u68 68),Z2888,Z2888⟩,⟨Z3758,(R Z7219 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z7249 u82 82),(R u1 Z18 1)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨Z2025,(R Z6022 u68 68),Z2025,Z2025⟩,⟨(R u113 Z2946 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R (R Z4152 u36 36) u100 100),(R (R Z7500 u24 24) u88 88),Z247⟩,⟨Z1235,(R (R Z5269 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6909 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4392 u90 90),Z7617,(R u15 Z531 15)⟩,⟨Z1429,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7022 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4664,Z7758,(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R (R Z5765 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6598,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7277 u82 82),Z35⟩,⟨Z1053,Z5144,Z1053,Z1053⟩,⟨(R (R Z2077 u100 100) u102 102),Z6060,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2990 u62 62),(R Z6792 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4198 u90 90),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z308 15)⟩,⟨Z1296,Z5307,Z1296,Z1296⟩,⟨(R Z2317 u46 46),(R (R Z6215 u82 82) u108 108),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u126 Z3214 126),(R (R Z6948 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4458,Z7645,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1490,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6411,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7047 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4754 u72 72) u90 90),Z7821,(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),(R (R Z5786 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2783,Z6647,Z2783,Z2783⟩,⟨Z3649,Z7172,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3998 u72 72),(R (R Z7313 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1084,Z5195,Z1084,Z1084⟩,⟨Z2131,(R Z6102 u82 82),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R Z6838 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4262,(R (R Z7538 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1343,(R (R Z5342 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6288,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨(R u127 Z3248 127),Z6975,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4514 u36 36) u100 100),Z7688,Z688⟩,⟨Z1512,(R (R Z5598 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6472,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R Z7088 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z875,(R Z4792 u72 72),Z875,Z875⟩,⟨(R u38 Z1879 38),(R Z5960 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),Z6703,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3708,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4038 u72 72),(R (R (R Z7406 u24 24) u88 88) u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1127 u82 82),(R Z5228 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u110 Z2167 110),Z6148,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3094,(R Z6883 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z459,(R Z4316 u90 90),(R (R (R Z7560 u24 24) u88 88) u108 108),Z459⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨(R Z2478 u46 46),(R (R Z6352 u24 24) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3270 63),Z6998,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z711,(R (R Z4568 u36 36) u100 100),(R Z7726 u108 108),Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5669 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R Z6551 u108 108),Z2678,Z2678⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩,⟨⟨Z961,(R (R (R Z4864 u36 36) u72 72) u100 100),Z961,Z961⟩,⟨(R u38 Z1937 38),(R Z5992 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2899,(R Z6733 u68 68),Z2899,Z2899⟩,⟨Z3762,(R Z7224 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7256 u82 82),(R u65 Z22 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5108 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2030,(R Z6028 u68 68),Z2030,Z2030⟩,⟨(R u113 Z2955 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4163,(R (R Z7504 u24 24) u88 88),(R u38 Z262 38)⟩,⟨Z1274,(R (R Z5273 u36 36) u100 100),Z1274,Z1274⟩,⟨(R Z2237 u108 108),(R Z6195 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6915 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4400 u90 90),Z7631,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5521 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2535 113),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7028 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z4684,Z7774,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5770 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6611 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,Z7150,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z5151 u36 36) u100 100),Z1063,Z1063⟩,⟨(R (R Z2081 u72 72) u100 100),Z6071,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u126 Z2997 126),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4214 u36 36) u100 100),(R (R Z7523 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1300,(R (R Z5317 u36 36) u100 100),Z1300,Z1300⟩,⟨(R u110 Z2327 110),(R Z6226 u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u126 Z3218 126),(R (R Z6952 u24 24) u88 88),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4474 u36 36) u100 100),Z7651,(R u15 Z622 15)⟩,⟨Z1495,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z6428,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z7052 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z787 79),(R Z4768 u72 72),Z7852,(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),Z5835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2794 126),Z6663,(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3670,(R Z7177 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u72 72),(R (R Z7318 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1094,Z5200,Z1094,Z1094⟩,⟨Z2136,Z6111,Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z6846 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4284,(R (R Z7544 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1366,Z5356,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6306,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z6982,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4526,Z7695,(R Z695 u46 46)⟩,⟨Z1528,(R (R Z5610 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2624 113),Z6490,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R (R Z7093 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z888,(R (R (R (R Z4816 u36 36) u72 72) u90 90) u100 100),Z888,Z888⟩,⟨(R Z1918 u102 102),(R Z5968 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,(R Z6713 u68 68),Z2855,Z2855⟩,⟨Z3729,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4124,Z7441,(R u1 Z211 1)⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨Z2171,Z6162,Z2171,Z2171⟩,⟨Z3106,Z6895,Z3106,Z3106⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4332 u36 36) u100 100),Z7567,(R Z482 u12 12)⟩,⟨Z1398,Z5404,Z1398,Z1398⟩,⟨(R Z2505 u108 108),(R (R Z6360 u24 24) u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3274 63),Z7003,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4580 u36 36) u100 100),Z7735,(R u110 Z715 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2686,Z6563,Z2686,Z2686⟩,⟨Z3553,Z7121,Z3553,Z3553⟩⟩,⟨⟨Z967,(R Z4885 u72 72),Z967,Z967⟩,⟨Z1989,(R Z5999 u68 68),Z1989,Z1989⟩,⟨(R Z2908 u88 88),(R Z6737 u68 68),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3767,(R Z7230 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R Z7262 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5127,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2038,(R Z6036 u82 82),Z2038,Z2038⟩,⟨Z2965,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z290,Z4172,(R (R Z7509 u24 24) u88 88),Z290⟩,⟨(R Z1286 u90 90),Z5289,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,(R Z6202 u82 82),Z2243,Z2243⟩,⟨(R u127 Z3165 127),Z6931,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4422,Z7636,(R u79 Z556 79)⟩,⟨Z1464,(R Z5529 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2539 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,Z7036,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4698,Z7797,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5775 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6623,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7157,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u72 72),(R Z7291 u82 82),(R u1 Z43 1)⟩,⟨Z1071,(R (R Z5155 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2104,Z6080,Z2104,Z2104⟩,⟨(R u126 Z3008 126),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R Z349 u72 72),Z4238,(R (R Z7528 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1304,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1304,Z1304⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨(R u126 (R u110 Z3222 110) 126),(R (R Z6958 u24 24) u88 88),(R u126 (R u110 Z3222 110) 126),(R u126 (R u110 Z3222 110) 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4488,Z7665,(R u79 Z646 79)⟩,⟨Z1500,(R Z5563 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6438,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R (R Z7068 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z794 79),(R Z4777 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1812 u100 100),Z5853,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),Z6670,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7186 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4020 u72 72),Z7359,(R u65 Z129 65)⟩,⟨Z1110,Z5204,Z1110,Z1110⟩,⟨Z2144,Z6120,Z2144,Z2144⟩,⟨Z3068,(R Z6861 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4292,(R (R Z7549 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1375,(R (R Z5374 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6332 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6987 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z703,Z4542,Z7706,Z703⟩,⟨(R u126 Z1535 126),(R (R Z5615 u36 36) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2635 113),(R Z6516 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩,⟨⟨Z924,(R (R (R Z4828 u36 36) u72 72) u100 100),Z924,Z924⟩,⟨Z1923,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z6722 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3735,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,Z7488,(R u65 Z226 65)⟩,⟨Z1168,Z5245,Z1168,Z1168⟩,⟨(R u110 Z2181 110),(R Z6172 u82 82),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3115,(R Z6901 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z486 76),Z4354,Z7577,(R u76 Z486 76)⟩,⟨Z1405,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7009,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4628,Z7742,(R u15 Z726 15)⟩,⟨(R Z1627 u24 24),(R (R Z5715 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2695,(R Z6582 u108 108),Z2695,Z2695⟩,⟨Z3564,Z7127,Z3564,Z3564⟩⟩,⟨⟨Z973,(R Z5059 u90 90),Z973,Z973⟩,⟨Z2006,(R Z6007 u68 68),Z2006,Z2006⟩,⟨Z2912,(R (R Z6743 u68 68) u108 108),Z2912,Z2912⟩,⟨Z3774,(R Z7236 u82 82),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R Z7246 u82 82),(R u1 Z8 1)⟩,⟨Z984,Z5076,Z984,Z984⟩,⟨Z2015,(R Z6017 u68 68),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4144,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5262,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2193,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R Z6906 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4374 u90 90),Z7596,(R Z510 u90 90)⟩,⟨(R u76 Z1426 76),(R (R Z5470 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z7016,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4652,Z7752,(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R (R Z5761 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,Z6591,Z2700,Z2700⟩,⟨Z3591,Z7137,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7270 u82 82),(R u65 Z31 65)⟩,⟨Z1048,(R (R Z5138 u36 36) u100 100),Z1048,Z1048⟩,⟨(R u38 Z2046 38),(R (R Z6047 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2987 u62 62),(R Z6778 u68 68),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4184,(R (R Z7514 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1293,Z5299,Z1293,Z1293⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6211 u82 82),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 (R u110 Z3211 110) 126),Z6945,(R u126 (R u110 Z3211 110) 126),(R u126 (R u110 Z3211 110) 126)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4448,Z7642,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1480,(R Z5538 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2544 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7044 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),Z4716,(R Z7810 u108 108),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5781 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u38 Z2769 38),Z6632,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3642,(R Z7166 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u72 72),(R (R Z7309 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1081,Z5180,Z1081,Z1081⟩,⟨Z2112,Z6094,Z2112,Z2112⟩,⟨(R u63 Z3031 63),(R Z6826 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4254,(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z379 u24 24)⟩,⟨Z1310,(R Z5336 u90 90),Z1310,Z1310⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6264,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4502,(R Z7680 u108 108),(R u79 Z660 79)⟩,⟨Z1506,(R Z5573 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2597 49),Z6455,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7085 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4787 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5955 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6686 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4032 u72 72),(R (R Z7400 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5223 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2152,Z6139,Z2152,Z2152⟩,⟨Z3087,(R (R Z6876 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),Z4302,(R (R Z7556 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5379 u36 36) u100 100),Z1389,Z1389⟩,⟨(R Z2475 u46 46),Z6344,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3261 127),Z6994,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R (R Z4562 u36 36) u100 100),Z7722,Z708⟩,⟨(R u126 Z1546 126),Z5659,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2671 u36 36),Z6539,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3524,Z7104,Z3524,Z3524⟩⟩,⟨⟨Z950,(R (R (R Z4861 u36 36) u72 72) u100 100),Z950,Z950⟩,⟨(R u38 Z1931 38),(R Z5988 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2891,(R Z6730 u68 68),Z2891,Z2891⟩,⟨Z3759,(R Z7220 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7251 u82 82),(R u65 Z19 65)⟩,⟨(R Z992 u24 24),(R Z5103 u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2027,(R Z6023 u68 68),Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z4158,(R (R Z7501 u24 24) u88 88),Z249⟩,⟨Z1236,(R (R Z5270 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2230,(R Z6190 u82 82),Z2230,Z2230⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6911 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4393 u90 90),Z7620,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5514 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7024,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),Z4668,(R Z7761 u108 108),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R (R Z5766 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6603,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7144,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z7278 u82 82) u108 108),(R u1 Z36 1)⟩,⟨Z1057,Z5145,Z1057,Z1057⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6062,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2991 u62 62),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u15 Z309 15),Z4202,(R (R Z7519 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1297,Z5308,Z1297,Z1297⟩,⟨(R Z2318 u46 46),(R (R Z6216 u82 82) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u110 Z3215 110) 126),(R (R Z6949 u24 24) u88 88),(R u126 (R u110 Z3215 110) 126),(R u126 (R u110 Z3215 110) 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4462,Z7646,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1491,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3413,(R (R Z7048 u82 82) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),(R Z4756 u72 72),(R Z7846 u108 108),(R u15 Z767 15)⟩,⟨Z1765,Z5819,Z1765,Z1765⟩,⟨(R u126 Z2788 126),Z6650,(R u126 Z2788 126),(R u126 Z2788 126)⟩,⟨Z3651,(R Z7173 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4000 u72 72),(R (R Z7314 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1085,Z5196,Z1085,Z1085⟩,⟨Z2133,(R Z6103 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R Z6840 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4266,(R (R Z7539 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z6294 u24 24) u88 88),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨(R u127 Z3249 127),Z6976,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,(R (R Z4516 u36 36) u100 100),Z7689,Z692⟩,⟨Z1514,Z5601,Z1514,Z1514⟩,⟨(R u113 Z2621 113),(R Z6474 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R (R Z7089 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z885,(R Z4794 u72 72),Z885,Z885⟩,⟨(R u38 Z1880 38),(R (R Z5962 u68 68) u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2849 127),Z6706,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4040 u72 72),(R (R Z7408 u24 24) u88 88),Z194⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5229 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u110 Z2168 110),(R Z6151 u108 108),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3096,(R Z6884 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z478,Z4318,(R (R Z7564 u24 24) u88 88),Z478⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2479,(R (R Z6354 u24 24) u88 88),Z2479,Z2479⟩,⟨(R u63 Z3271 63),Z6999,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4572 u36 36) u100 100),Z7731,(R u110 Z712 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5698,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,(R Z6552 u108 108),Z2680,Z2680⟩,⟨Z3536,Z7112,Z3536,Z3536⟩⟩,⟨⟨Z964,(R (R (R Z4865 u36 36) u72 72) u100 100),Z964,Z964⟩,⟨(R u38 Z1940 38),(R Z5994 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2902,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2902,Z2902⟩,⟨Z3763,(R Z7225 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R Z7257 u82 82),(R u65 Z23 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5111 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z2032 38),Z6031,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2956 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4164,(R (R Z7505 u24 24) u88 88),(R u38 Z263 38)⟩,⟨(R Z1282 u90 90),(R (R Z5274 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),(R Z6196 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6916 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4406 u90 90),Z7632,(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2536 113),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7029 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4688,Z7775,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5771 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6612 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,Z7151,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R (R Z7284 u82 82) u108 108),(R u1 Z40 1)⟩,⟨Z1064,(R (R Z5152 u36 36) u100 100),Z1064,Z1064⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6075,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u126 Z3002 126),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4215 u36 36) u100 100),(R (R Z7524 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1301,(R Z5327 u90 90),Z1301,Z1301⟩,⟨(R u110 Z2328 110),(R Z6227 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u126 (R u110 Z3219 110) 126),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u126 (R u110 Z3219 110) 126),(R u126 (R u110 Z3219 110) 126)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4476 u36 36) u100 100),Z7652,(R u15 Z630 15)⟩,⟨Z1496,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2568 113),(R Z6430 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R (R Z7054 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4770 u72 72) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),Z5839,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2797 126),Z6666,(R u126 Z2797 126),(R u126 Z2797 126)⟩,⟨Z3680,(R Z7180 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4010 u36 36) u72 72) u100 100),(R (R Z7319 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1095,Z5201,Z1095,Z1095⟩,⟨Z2138,(R (R Z6114 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u127 Z3061 127),(R Z6854 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4286,(R (R Z7545 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1369,(R (R Z5363 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z6983,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4527,Z7696,(R Z696 u46 46)⟩,⟨Z1529,(R (R Z5611 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7094 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z889,(R (R Z4819 u72 72) u90 90),Z889,Z889⟩,⟨(R Z1919 u102 102),(R Z5970 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R Z6714 u68 68) u82 82),Z2859,Z2859⟩,⟨Z3730,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,Z7442,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z5237 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2172,Z6163,Z2172,Z2172⟩,⟨Z3108,(R Z6896 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z483 u12 12),Z4342,Z7568,(R Z483 u12 12)⟩,⟨Z1399,Z5406,Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7006,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4582 u36 36) u100 100),Z7739,(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5712 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,Z6566,Z2688,Z2688⟩,⟨Z3557,Z7122,Z3557,Z3557⟩⟩,⟨⟨Z969,(R Z4886 u72 72),Z969,Z969⟩,⟨Z1998,(R Z6002 u68 68),Z1998,Z1998⟩,⟨(R Z2909 u88 88),(R Z6738 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3769,(R Z7231 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R Z7263 u82 82),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5128 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2039,Z6040,Z2039,Z2039⟩,⟨Z2968,(R Z6767 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R Z294 u72 72),Z4174,(R (R Z7510 u24 24) u88 88),(R Z294 u72 72)⟩,⟨Z1287,Z5292,Z1287,Z1287⟩,⟨Z2245,(R Z6203 u82 82),Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4424,Z7637,(R u79 Z557 79)⟩,⟨Z1465,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),Z4700,(R Z7798 u108 108),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5776 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6626,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7158 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u72 72),(R Z7292 u82 82),(R u1 Z44 1)⟩,⟨Z1072,Z5165,Z1072,Z1072⟩,⟨Z2105,(R Z6083 u108 108),Z2105,Z2105⟩,⟨(R Z3015 u90 90),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z366,Z4240,(R (R Z7529 u24 24) u88 88),Z366⟩,⟨Z1305,(R Z5332 u90 90),Z1305,Z1305⟩,⟨(R u110 Z2375 110),(R (R Z6238 u24 24) u88 88),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u126 (R u110 Z3223 110) 126),Z6959,(R u126 (R u110 Z3223 110) 126),(R u126 (R u110 Z3223 110) 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4492,Z7671,(R u79 Z647 79)⟩,⟨Z1501,(R Z5566 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2573 113),Z6443,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7080,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4778 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),Z5854,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),Z6672,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4022 u72 72),Z7380,(R u65 Z130 65)⟩,⟨Z1111,Z5205,Z1111,Z1111⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨Z3071,(R Z6862 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4294,(R (R Z7550 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1376,(R (R Z5375 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6338,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z6990,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4546,Z7710,(R u110 Z704 110)⟩,⟨(R u126 Z1536 126),Z5636,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2636 113),Z6526,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z7099,Z3506,Z3506⟩⟩,⟨⟨Z935,(R Z4842 u72 72),Z935,Z935⟩,⟨(R u38 Z1925 38),(R Z5978 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2884 u24 24),(R Z6723 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3738,(R Z7215 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4134 u90 90),(R (R Z7489 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1171,(R (R Z5248 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2182,(R Z6174 u82 82),Z2182,Z2182⟩,⟨(R Z3118 u108 108),(R Z6902 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z489 76),Z4356,Z7581,(R u76 Z489 76)⟩,⟨Z1407,(R (R Z5454 u36 36) u100 100),Z1407,Z1407⟩,⟨(R u49 Z2524 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7010,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4634,(R Z7743 u108 108),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),Z5725,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2696 u100 100),(R Z6583 u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3572,Z7128,Z3572,Z3572⟩⟩,⟨⟨Z974,Z5062,Z974,Z974⟩,⟨Z2007,(R Z6008 u68 68),Z2007,Z2007⟩,⟨(R u49 Z2914 49),(R Z6745 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3793,(R Z7237 u82 82),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R Z7247 u82 82),(R u1 Z9 1)⟩,⟨Z985,Z5077,Z985,Z985⟩,⟨Z2016,(R Z6018 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4146,(R (R Z7498 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5264,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R Z6182 u82 82),Z2198,Z2198⟩,⟨(R Z3123 u108 108),(R Z6907 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z512,(R Z4378 u90 90),Z7604,Z512⟩,⟨Z1427,(R Z5509 u90 90),Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z7017 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4656,(R Z7754 u108 108),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R (R Z5762 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z6595,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7140 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7271 u82 82),(R u65 Z32 65)⟩,⟨Z1051,Z5141,Z1051,Z1051⟩,⟨Z2050,Z6052,Z2050,Z2050⟩,⟨(R Z2988 u62 62),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4190,(R (R Z7515 u24 24) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1294,Z5300,Z1294,Z1294⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6212 u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3212 126),(R (R Z6946 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4452,Z7643,(R (R u76 Z614 76) u108 108)⟩,⟨Z1481,(R Z5539 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2545 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7045 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),Z4722,(R Z7811 u108 108),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5783 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2775 u62 62),(R Z6635 u108 108),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3644,Z7170,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z3994 u72 72) u90 90),(R (R Z7310 u24 24) u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z1082,Z5193,Z1082,Z1082⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z6828 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4258 u90 90),(R (R Z7536 u24 24) u88 88),Z406⟩,⟨Z1311,(R Z5337 u90 90),Z1311,Z1311⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6272,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨(R u63 Z3240 63),Z6973,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z669,Z4506,Z7685,Z669⟩,⟨Z1508,(R Z5577 u90 90),Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6466,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R (R Z7086 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4788 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5956 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),(R Z6688 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4034 u72 72),(R (R Z7401 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5224 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2156,Z6143,Z2156,Z2156⟩,⟨Z3091,(R Z6881 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5380 u36 36) u100 100),Z1390,Z1390⟩,⟨(R Z2476 u46 46),Z6346,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z709,(R (R Z4564 u36 36) u100 100),(R Z7724 u108 108),Z709⟩,⟨(R Z1547 u90 90),Z5660,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2672 u36 36),Z6543,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3525,Z7105,Z3525,Z3525⟩⟩,⟨⟨Z951,(R (R (R Z4862 u36 36) u72 72) u100 100),Z951,Z951⟩,⟨(R u38 Z1934 38),(R Z5990 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2896,(R (R Z6731 u68 68) u82 82),Z2896,Z2896⟩,⟨Z3760,(R Z7221 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R Z7252 u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z1005,(R Z5104 u90 90),Z1005,Z1005⟩,⟨Z2028,(R Z6024 u68 68),Z2028,Z2028⟩,⟨(R u113 Z2952 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4160,(R (R Z7502 u24 24) u88 88),(R u38 Z256 38)⟩,⟨Z1259,(R (R Z5271 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2235,(R Z6191 u82 82),Z2235,Z2235⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6912 u82 82) u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4395 u90 90),Z7622,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),(R Z5515 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2533 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7025,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R Z7762 u108 108),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5768 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z6607,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R Z7280 u82 82),(R u1 Z37 1)⟩,⟨Z1058,(R (R Z5149 u36 36) u100 100),Z1058,Z1058⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6063,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u126 Z2992 126),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z320 15),Z4206,(R (R Z7520 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1298,Z5310,Z1298,Z1298⟩,⟨(R Z2319 u46 46),(R Z6222 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3216 126),(R (R Z6950 u24 24) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z618,Z4464,(R Z7647 u108 108),Z618⟩,⟨Z1492,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1492,Z1492⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7050 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4758 u36 36) u72 72) u100 100),(R Z7847 u108 108),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5820,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u126 Z2790 126),(R Z6655 u108 108),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3661,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4002 u72 72),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨Z2134,(R Z6104 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z6842 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4270,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z415 1)⟩,⟨Z1356,Z5352,Z1356,Z1356⟩,⟨(R u110 (R Z2396 u102 102) 110),(R (R Z6295 u24 24) u88 88),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u127 Z3250 127),Z6980,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4522,Z7691,(R Z693 u46 46)⟩,⟨Z1517,Z5604,Z1517,Z1517⟩,⟨(R u113 Z2622 113),Z6482,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z886,(R Z4795 u72 72),Z886,Z886⟩,⟨Z1897,(R (R Z5963 u68 68) u82 82),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6710,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4044 u72 72),(R (R Z7409 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1129,(R Z5231 u90 90),Z1129,Z1129⟩,⟨(R u110 Z2169 110),(R Z6152 u108 108),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3099,(R (R Z6887 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z480 u12 12),Z4322,(R (R Z7565 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1395,Z5401,Z1395,Z1395⟩,⟨(R u110 Z2494 110),(R (R Z6358 u24 24) u88 88),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u63 Z3272 63),Z7000,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4574 u36 36) u100 100),Z7732,(R u110 Z713 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5709 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,Z6558,Z2682,Z2682⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩,⟨⟨Z965,(R (R (R Z4866 u36 36) u72 72) u100 100),Z965,Z965⟩,⟨(R u38 Z1943 38),(R Z5996 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2906,(R Z6735 u68 68),Z2906,Z2906⟩,⟨Z3764,(R Z7226 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R Z7259 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z5112 u90 90),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u38 Z2033 38),(R Z6034 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2958 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4168,(R (R Z7506 u24 24) u88 88),(R u38 Z267 38)⟩,⟨(R Z1283 u90 90),(R (R Z5275 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),(R Z6198 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),Z6919,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4408 u90 90),Z7633,(R u79 Z551 79)⟩,⟨Z1447,(R Z5525 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z7030 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4694,Z7794,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5772 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6619,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z7153 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R (R Z7285 u82 82) u108 108),(R u1 Z41 1)⟩,⟨Z1069,(R (R Z5153 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R u126 Z3003 126),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4216 u36 36) u100 100),(R (R Z7525 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1302,(R Z5328 u90 90),Z1302,Z1302⟩,⟨(R u110 Z2329 110),(R Z6228 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u126 (R u110 Z3220 110) 126),(R (R Z6956 u24 24) u88 88),(R u126 (R u110 Z3220 110) 126),(R u126 (R u110 Z3220 110) 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,Z7660,(R u15 Z634 15)⟩,⟨Z1497,(R Z5559 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R Z6431 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7065,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4774 u36 36) u72 72) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,Z5843,Z1791,Z1791⟩,⟨(R Z2802 u102 102),Z6667,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3682,(R Z7181 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4012 u36 36) u72 72) u100 100),Z7340,(R u65 Z127 65)⟩,⟨Z1096,Z5202,Z1096,Z1096⟩,⟨Z2139,(R (R Z6115 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u127 Z3062 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4288,(R (R Z7546 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1370,Z5366,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z6984,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4534,Z7697,(R Z697 u46 46)⟩,⟨(R u126 Z1530 126),(R (R Z5613 u36 36) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2633 113),Z6503,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z7095,Z3500,Z3500⟩⟩,⟨⟨Z917,(R (R Z4822 u72 72) u90 90),Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R (R Z5974 u24 24) u68 68) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2871,Z2871⟩,⟨Z3732,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,Z7458,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z5240,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2179 110),Z6164,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3110,Z6898,Z3110,Z3110⟩⟩,⟨⟨Z484,Z4348,Z7570,Z484⟩,⟨Z1401,Z5412,Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7007,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4584 u36 36) u100 100),Z7740,(R u110 Z717 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5713 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2691,Z6578,Z2691,Z2691⟩,⟨Z3560,(R Z7123 u108 108),Z3560,Z3560⟩⟩,⟨⟨Z970,(R Z4889 u72 72),Z970,Z970⟩,⟨Z2001,(R Z6003 u68 68),Z2001,Z2001⟩,⟨(R Z2910 u88 88),(R Z6741 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3771,(R (R Z7233 u82 82) u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7264 u82 82),(R u65 Z28 65)⟩,⟨Z1025,Z5131,Z1025,Z1025⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨Z2969,(R Z6768 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4176,(R (R Z7511 u24 24) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1289,Z5294,Z1289,Z1289⟩,⟨Z2248,(R Z6206 u82 82),Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z6935,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4426,(R Z7638 u108 108),(R u76 Z594 76)⟩,⟨Z1470,(R Z5535 u90 90),Z1470,Z1470⟩,⟨Z2541,(R (R Z6395 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3359,(R Z7040 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),Z4704,Z7801,(R u79 Z755 79)⟩,⟨Z1712,(R (R Z5777 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2750,Z6628,Z2750,Z2750⟩,⟨Z3637,Z7162,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u72 72),(R (R Z7293 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1074,Z5174,Z1074,Z1074⟩,⟨Z2107,(R Z6084 u108 108),Z2107,Z2107⟩,⟨Z3018,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),Z4242,(R (R Z7530 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1306,(R Z5333 u90 90),Z1306,Z1306⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z6240 u24 24) u88 88),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨(R u126 Z3225 126),Z6960,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4494,Z7672,(R u79 Z648 79)⟩,⟨Z1502,(R Z5567 u90 90),Z1502,Z1502⟩,⟨(R u113 Z2575 113),Z6444,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R Z7082 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4780 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5886 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6678 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7190 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4024 u72 72),Z7385,(R Z139 u68 68)⟩,⟨Z1112,Z5206,Z1112,Z1112⟩,⟨Z2146,Z6130,Z2146,Z2146⟩,⟨Z3083,(R Z6866 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R (R Z7551 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5376 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6339,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6991,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,(R (R Z4558 u36 36) u100 100),Z7717,Z705⟩,⟨Z1540,Z5648,Z1540,Z1540⟩,⟨Z2647,Z6527,Z2647,Z2647⟩,⟨Z3514,Z7100,Z3514,Z3514⟩⟩,⟨⟨Z941,(R (R (R Z4849 u36 36) u72 72) u100 100),Z941,Z941⟩,⟨(R u38 Z1927 38),(R Z5980 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2885 u24 24),(R (R Z6726 u68 68) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3739,(R Z7216 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4136 u90 90),(R (R Z7490 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1174,Z5251,Z1174,Z1174⟩,⟨(R Z2186 u108 108),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z496 76),Z4358,(R Z7583 u108 108),(R u76 Z496 76)⟩,⟨Z1409,(R (R Z5465 u36 36) u100 100),Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7011 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4638,Z7746,(R u15 Z731 15)⟩,⟨Z1629,Z5733,Z1629,Z1629⟩,⟨(R Z2697 u100 100),(R Z6584 u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩,⟨⟨Z978,(R (R Z5063 u36 36) u100 100),Z978,Z978⟩,⟨Z2009,(R (R Z6010 u68 68) u108 108),Z2009,Z2009⟩,⟨(R u49 Z2917 49),(R Z6746 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3794,(R Z7241 u82 82),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32077 ok32077)
