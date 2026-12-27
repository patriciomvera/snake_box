import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 7748434233061047418900) (lf 57349)) (node (lf 1319067) (lf 1008900885470511148) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 837755300651417628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 860280996443275272) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325703) (lf 3244369) (lf 1044953867785797668) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 1080969474624847936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470319301) (lf 8855392010868080934952) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663525096) (lf 122606687322150) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1225023081257508878) (lf 3449251) (lf 13288128572) (lf 1225023081257508878)) (node (lf 102816619585683) (lf 7084234350616960499728) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 123156980039726) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 1004418178778546244) (lf 8389615723) (lf 8389615723))) (node (node (lf 13745439023113) (lf 1080953530968047640) (lf 1062957271447273532) (lf 13745439023113)) (node (lf 1581121) (lf 756688308335345688) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 13825409102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1827007) (lf 74772159692808) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597575) (lf 3522863) (lf 8560262109091584475156) (lf 1597575)) (node (lf 2214830105) (lf 95665565229102) (lf 2214830105) (lf 2214830105)) (node (lf 1513262256791076880) (lf 9298086840443081441308) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13429788193594314407980) (lf 1062924286098661384) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269899) (lf 3277145) (lf 118758396592166) (lf 1269899)) (node (lf 25841543503883) (lf 16107724912) (lf 25841543503883) (lf 25841543503883)) (node (lf 48934106488855) (lf 100067101294636) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315731) (lf 1826876) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 119859854393379) (lf 129755526299716) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855193839290336739344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 123157516910646) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 122608834805830) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 13087506460) (lf 1098997064119550012) (lf 10268876937)) (node (lf 1613893) (lf 100065759117336) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 138553095848026) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 108860778528776) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13153894436) (lf 13221568645)) (node (lf 15100813465) (lf 1080963977066709046) (lf 15100813465) (lf 15100813465)) (node (lf 133605361377491) (lf 7600833269868454576168) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298240007368016167084) (lf 1044916484390510612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611119761) (lf 3539297) (lf 1044926379995136038) (lf 11611119761)) (node (lf 59926403964965) (lf 1135020368882270286) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106603545) (lf 117659287601196) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980549875) (lf 14496292952) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046451145187332) (lf 927848735286345744) (lf 14496235600) (lf 10182981046451145187332)) (node (lf 32439015923739) (lf 117657408552976) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555735073) (lf 138550948364346) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975724) (lf 14966030416) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698127515) (lf 774711505823563816) (lf 8707836088069808390212) (lf 14698127515)) (node (lf 118211393151111) (lf 138548666662936) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 9298239990318203011150) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 882780299929878536) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 129749620326436) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 1008908582051905594) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158341) (lf 7822284270745919422504) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 118753631862820) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3309933) (lf 93464662868010) (lf 5301985295)) (node (lf 131403384971431) (lf 1008926176385433690) (lf 131403384971431) (lf 131403384971431)) (node (lf 1008925627905638552) (lf 9298140892434703007788) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577781975) (lf 1004413779524010034) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 819744752580083736) (lf 129757942218856) (lf 1237015)) (node (lf 68723570860077) (lf 9298167898639304491024) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 8265069192104676802624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909375) (lf 1062972122102333528) (lf 909375) (lf 909375))) (node (node (lf 10478164998020038606868) (lf 92369916461096) (lf 1098993765584617552) (lf 10478164998020038606868)) (node (lf 15772377291) (lf 94568469331996) (lf 15772377291) (lf 15772377291)) (node (lf 131957033582820) (lf 9298167939321234718810) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490073) (lf 91269397528596) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 909808493555843092) (lf 548869)) (node (lf 1826977) (lf 107213927415852) (lf 1826977) (lf 1826977)) (node (lf 131405532717199) (lf 8265006121918684200988) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 882810539452432392) (lf 15772246187) (lf 15772246187))) (node (node (lf 6198790635083801870468) (lf 3162451) (lf 134148203970596) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 13826023502) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307415701) (lf 9298122875837170237480) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3219847) (lf 14496235580) (lf 10805715081)) (node (lf 16443138197) (lf 6862891436130552741904) (lf 16443138197) (lf 16443138197)) (node (lf 1126021967331803290) (lf 927837188803641390) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255266875) (lf 1044942872669577284) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573015638421454868) (lf 1135014318682636312) (lf 1044946171204288572) (lf 10330573015638421454868)) (node (lf 11806492703664705601568) (lf 94568200896536) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 123159530176596) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 91268592222216) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3309875) (lf 11140382756) (lf 1335443)) (node (lf 2214797329) (lf 878304194132918326) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 9298113862040845713436) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177963) (lf 9932890132) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3490139) (lf 134151559610406) (lf 13624270987)) (node (lf 102816082665643) (lf 16912769148) (lf 102816082665643) (lf 102816082665643)) (node (lf 103366625961301253300994070) (lf 7600896322462261133356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 13289119814) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 13288308806) (lf 14161436819)) (node (lf 12953510057) (lf 7822194185559232315408) (lf 12953510057) (lf 12953510057)) (node (lf 794719) (lf 105565599039546) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 111063492853834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563942553) (lf 954870333855924252) (lf 1099008059235991612) (lf 14563942553)) (node (lf 11953940565910645915652) (lf 9297996766251510611992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 16107110512) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 118756383326216) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3408193) (lf 14093533220) (lf 1105927)) (node (lf 8265006124671490523280) (lf 1135007172595253302) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8043744303020015894674) (lf 7084333443002902364200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960527) (lf 1099000914557960212) (lf 7449960527) (lf 7449960527))) (node (node (lf 1286277) (lf 3260771) (lf 107763548586026) (lf 1286277)) (node (lf 1351139265865949220) (lf 1080980466318344227) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 66526963769429) (lf 11543707692) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549845) (lf 1826908) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 16375513168) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9664659472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 9298167921729048674362) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105000128748) (lf 134155384815696) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14698111115) (lf 837761900606865448) (lf 8707908145663846449220) (lf 14698111115)) (node (lf 1035941177349128326) (lf 981868289704280088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 8855419056655101018196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 74772965359624) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3293511) (lf 972885277557686308) (lf 1122313)) (node (lf 30239724199943) (lf 102265521111098) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327672078421) (lf 116559507521576) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926084186217) (lf 129749620613156) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3408241) (lf 9002956957358282653738) (lf 13892722831)) (node (lf 1071961176664260750) (lf 1135026965952036954) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 1080958476622889004) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 107758515421244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 864780748853870616) (lf 972875381952970802) (lf 5838921751)) (node (lf 68723839311901) (lf 6346382606463792283672) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 954868682172563520) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 129757338239068) (lf 2105583) (lf 2105583))) (node (node (lf 87971467575444) (lf 819749701120606252) (lf 127550328897616) (lf 87971467575444)) (node (lf 15906463941) (lf 9297933718055750565916) (lf 15906463941) (lf 15906463941)) (node (lf 131957033582760) (lf 122604673818632) (lf 131957033582760) (lf 131957033582760)) (node (lf 3490077) (lf 97866467393556) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 7969876226739257507860) (lf 1106053)) (node (lf 1826971) (lf 11678277678) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 113260167282716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68726792478765) (lf 1004411577682149384) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 756688309946753158) (lf 3293523) (lf 93469628776486) (lf 756688309946753158)) (node (lf 1333122667058085896) (lf 14362894422) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 972894631594852500) (lf 1080956277599633448) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8255332403) (lf 891817740988891178) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3506557) (lf 16375513148) (lf 3422724115)) (node (lf 30239992635415) (lf 8264843985735028801552) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 981880384332185646) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 1099000917779185732) (lf 16980599003) (lf 16980599003))) (node (node (lf 84122774184073) (lf 878296495806578716) (lf 6174670908) (lf 84122774184073)) (node (lf 565315) (lf 774702706844860440) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 119861129461846) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 747672311108517896) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 91265639432228) (lf 1409359877)) (node (lf 6509830161) (lf 13087719478) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 9298140883638609985564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177957) (lf 882786897200971796) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279627) (lf 3293533) (lf 1044926379994873894) (lf 10537279627)) (node (lf 102816082649227) (lf 963883583041880142) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 7600923344060025405484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306045013) (lf 655423) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46730922074131) (lf 878296495001272336) (lf 13556645962) (lf 46730922074131)) (node (lf 1581209) (lf 9297942718657935556624) (lf 1581209) (lf 1581209)) (node (lf 1843423) (lf 8855301948771138011194) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 111057050501194) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 972885277557784644) (lf 3959660571)) (node (lf 1026937276495052932) (lf 9298023787849274884120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 8855392031758801862734) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 134149546344456) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 15838576676) (lf 4764803079)) (node (lf 352291) (lf 13087752250) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 7822239234749645635624) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 1826852) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3211625) (lf 115460130095146) (lf 1171471)) (node (lf 25841409253391) (lf 981902379597906006) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987498068) (lf 9298086849239174463532) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147507) (lf 15839256684) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525703317) (lf 89619862323216) (lf 134154512400466) (lf 117108525703317)) (node (lf 1126004372998078634) (lf 927820696129224720) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752589668512) (lf 116561118134336) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 1044950569250971730) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 13087604776) (lf 945864779573641286) (lf 33537051025429)) (node (lf 50033081278475) (lf 6715371533333206204444) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 1008922872817385556) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 8707908112678497615880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 1098986069003108388) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 12886237248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327403610133) (lf 131952670539816) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323209296) (lf 1004400584578973734) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706439) (lf 3539313) (lf 107764085456946) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 123158389522528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398212635) (lf 7822284274044454305838) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943320) (lf 891820491177246788) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429659287) (lf 13087473688) (lf 972875382221635634) (lf 14429659287)) (node (lf 532543) (lf 85772107743256) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 9298167925027583557696) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1099008066416705644) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 11544059948) (lf 1098993765584699474) (lf 778273)) (node (lf 15839346884) (lf 783712105122873372) (lf 15839346884) (lf 15839346884)) (node (lf 7315742795) (lf 122609640030271) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 111060607123476) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 972858889278717972) (lf 1597573)) (node (lf 1564815) (lf 963877534318641198) (lf 1564815) (lf 1564815)) (node (lf 53331750412305) (lf 123155772080156) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792429613) (lf 1004421473286946824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885902347) (lf 3424599) (lf 107763280150566) (lf 2885902347)) (node (lf 15637749897) (lf 15033983072) (lf 15637749897) (lf 15637749897)) (node (lf 1098997070629994644) (lf 95669054717996) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443662547) (lf 12819251250) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 3441023) (lf 115461874925636) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 92368640737296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725987057749) (lf 105565330604086) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 108864469598278) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563877015) (lf 837759151358033948) (lf 1044950569250865212) (lf 14563877015)) (node (lf 1614019) (lf 7822203197156533583896) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 138552827412566) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 7231889363602151653384) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 972870983906312228) (lf 4630683653)) (node (lf 12953329821) (lf 981884785264377910) (lf 12953329821) (lf 12953329821)) (node (lf 118211795902611) (lf 6715389554328785485864) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175177901) (lf 122605479264276) (lf 16175177901) (lf 16175177901))) (node (node (lf 1286283) (lf 3440993) (lf 9002920926362240368678) (lf 1286283)) (node (lf 8633913990596238000266) (lf 1008919579315667022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798001593970114710) (lf 864785694508711980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918087124272316500) (lf 14094426194) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 83418980732527781374738436) (lf 837759150552727568) (lf 127556905664586) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 8265006115321614434320) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 116560715481146) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 115461539381328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85232590957988797898440714) (lf 89620667629596) (lf 945863680062013508) (lf 85232590957988797898440714)) (node (lf 12027664488512300269574) (lf 119856968712216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 9298122896727891165262) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 74772965195784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 5369200676) (lf 11208302727)) (node (lf 1466531) (lf 963872585778118714) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 102265856147496) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911055) (lf 122608834625572) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3178861) (lf 129753781469226) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 117658683899990) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709622509721) (lf 9298113870836938735660) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986896983) (lf 16375513183) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 134154915053656) (lf 10537312389)) (node (lf 35738222026797) (lf 954842293893496848) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 131954281152576) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 118753631895640) (lf 1007711) (lf 1007711))) (node (node (lf 10478020867438799962132) (lf 1008898686447255592) (lf 8560262138778398425162) (lf 10478020867438799962132)) (node (lf 12175328519691862294538) (lf 7822176177757792567324) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860044840) (lf 9298140915524447191126) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326229) (lf 945837291111481364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098951421958) (lf 3457359) (lf 127550328799268) (lf 9740061028098951421958)) (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135043605) (lf 8265069178910537269288) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 1004413778718703654) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898505) (lf 3342709) (lf 11946131506) (lf 44531361898505)) (node (lf 16308953267) (lf 131954482544752) (lf 16308953267) (lf 16308953267)) (node (lf 67626072629275) (lf 113261375242286) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710259417176) (lf 909834883244310596) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 945863679390810172) (lf 14429642887)) (node (lf 1581247) (lf 92369177608216) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 117661569302606) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 666607517010395144) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 963864889196724268) (lf 9003056061838852423768) (lf 188431)) (node (lf 61028331806791) (lf 7600896313666168111132) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 666607518017028104) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 9932865556) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 9002812830075578630164) (lf 90117)) (node (lf 1319063) (lf 1080958479508570156) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 9297996768450533867548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 12818907144) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432581) (lf 3260753) (lf 1098997064119549988) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 105564055994432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117112149942421) (lf 954855488033030184) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 1044926379995160614) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728584) (lf 3506553) (lf 13556596796) (lf 10035389081661512728584)) (node (lf 8929061901273685835922) (lf 8264825971336519286800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 131953073193006) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346069) (lf 1080971123154092056) (lf 1098986069003108412) (lf 48929945346069)) (node (lf 1441187619047702560) (lf 9297915701458217795608) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876069) (lf 138552290541646) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 972852292208590856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3162419) (lf 1044916484390486036) (lf 1204363)) (node (lf 2214830097) (lf 107214061633582) (lf 2214830097) (lf 2214830097)) (node (lf 1513271052884099088) (lf 8043735265026314502172) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13429788191944845590572) (lf 81370236092436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1400971) (lf 3359067) (lf 11140825126) (lf 1400971)) (node (lf 58827026571307) (lf 1335416) (lf 58827026571307) (lf 58827026571307)) (node (lf 65426781003847) (lf 7822239236948668891180) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 13154902084) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 734170311808974864) (lf 134153572876356) (lf 14161207443)) (node (lf 1581239) (lf 7084324422609508073488) (lf 1581239) (lf 1581239)) (node (lf 12839492374438441861148) (lf 131953610063926) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 1062958370959122502) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307280490633) (lf 927831143905607708) (lf 127550328897596) (lf 119307280490633)) (node (lf 1459221260487139394) (lf 7084387477402337886232) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 131956428636256) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 111059801817096) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1220741) (lf 3277117) (lf 13288128548) (lf 1220741)) (node (lf 12953329809) (lf 1080971125167358006) (lf 12953329809) (lf 12953329809)) (node (lf 120410953375891) (lf 8264916056523206393896) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 1062954525352886292) (lf 1957999) (lf 1957999))) (node (node (lf 1286289) (lf 3162467) (lf 1098969576328888358) (lf 1286289)) (node (lf 59927477723179) (lf 963886881576763476) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526963769431) (lf 119858310889516) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443662549) (lf 14967046232) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321931657363) (lf 954870333050617872) (lf 753744) (lf 86321931657363)) (node (lf 67623924949035) (lf 119856431841296) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537232) (lf 9298086856935755857978) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606975724) (lf 129755190755408) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 878297596123529256) (lf 9002983993249698086980) (lf 12550627475)) (node (lf 127007486173319) (lf 8855392002071987912728) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 8265105231896812109908) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 134148203708452) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 1008913531397734458) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734814781461) (lf 8265006128515753967656) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 122610042732580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3342701) (lf 1062942977796046890) (lf 9731956875)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311374647448) (lf 8855446056262632734764) (lf 119311374647448) (lf 119311374647448)) (node (lf 16577781943) (lf 1004418177570586674) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 134155988795496) (lf 1677910023)) (node (lf 68723570860061) (lf 1080943083460100112) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8855365002464456196160) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 1099000919121363032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020239958036) (lf 107213658980392) (lf 118753430536272) (lf 10478164998020239958036)) (node (lf 14698504331) (lf 7822194192156302082076) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461608) (lf 1080987063925211232) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244315) (lf 93468420816916) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 945837291111677972) (lf 155655)) (node (lf 1269911) (lf 1135001675037114412) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 8855301932278463594524) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 882780300131205128) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 684626317392527492) (lf 3195219) (lf 1062977062656868388) (lf 684626317392527492)) (node (lf 57727112241189) (lf 14227767331) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704738771093) (lf 8265123222106065813544) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 12819185706) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 3375485) (lf 753724) (lf 87970662170760)) (node (lf 2007189) (lf 7084252365015470014480) (lf 2007189) (lf 2007189)) (node (lf 9224371956382669815962) (lf 954858786567913518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1062957271447494724) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330573011789929414664) (lf 756694358065217564) (lf 1098989367538040892) (lf 10330573011789929414664)) (node (lf 1441222253865320480) (lf 7822194189957278826520) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258149) (lf 131955623329876) (lf 7047258149) (lf 7047258149)) (node (lf 8658067553) (lf 747672308961034248) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3326259) (lf 91263491948580) (lf 1597587)) (node (lf 4362346521) (lf 864791194952532022) (lf 4362346521) (lf 4362346521)) (node (lf 50033618214931) (lf 8265105201110486532124) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484331) (lf 14966489108) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3539291) (lf 91264834306086) (lf 11476885643)) (node (lf 96218878664843) (lf 16912449603) (lf 96218878664843) (lf 96218878664843)) (node (lf 103367511432038939215151126) (lf 7822257251347178405932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867123) (lf 13288333382) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 127556637229126) (lf 7748434236364146507923)) (node (lf 12953510041) (lf 8264916043329066860560) (lf 12953510041) (lf 12953510041)) (node (lf 778331) (lf 7600923351756606799930) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 122609103142986) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14563877001) (lf 963859940924637212) (lf 891820484533469252) (lf 14563877001)) (node (lf 11953940565910645915652) (lf 105563317338136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 138554572243056) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 9127559176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 14496235556) (lf 1006706695)) (node (lf 1335331) (lf 1135014320695902262) (lf 1335331) (lf 1335331)) (node (lf 8929188018558074372242) (lf 95668786282536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449731119) (lf 122606686879780) (lf 7449731119) (lf 7449731119))) (node (node (lf 1417349) (lf 3309923) (lf 108863060230186) (lf 1417349)) (node (lf 15906218155) (lf 1080980471888609364) (lf 15906218155) (lf 15906218155)) (node (lf 53332287332377) (lf 138550008840236) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547861) (lf 15570821224) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 118761349382226) (lf 14295408787)) (node (lf 102816351084699) (lf 138548129792016) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 9298239979323086733370) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 140754468897004) (lf 1004421478253002834) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 14698373275) (lf 878304193193394216) (lf 9003056050843736145988) (lf 14698373275)) (node (lf 1035945575395639430) (lf 8855446045267516456984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 981901275053113428) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457297) (lf 1044909887320621064) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 107758314094628) (lf 13745036271623)) (node (lf 56628540203047) (lf 107214866939962) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133264076821) (lf 117659019165736) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129722695761) (lf 134155384815652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3457393) (lf 1062942977796309034) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1080987066810892384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 7084369475098456277038) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295513) (lf 6375997500) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893331) (lf 10200834072) (lf 97862709379122) (lf 10268893331)) (node (lf 68723570745373) (lf 6420169582758764707864) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 9298113881832055013440) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 134148203970623) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 878301994438541356) (lf 1099008059235991632) (lf 270363)) (node (lf 1663173) (lf 95667980976156) (lf 1663173) (lf 1663173)) (node (lf 131957033566376) (lf 122606687084582) (lf 131957033566376) (lf 131957033566376)) (node (lf 3522845) (lf 9932603412) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 882786896999645204) (lf 1138821)) (node (lf 1237135) (lf 13087653934) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 116558702215196) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930661) (lf 909832137216704520) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 756688309946753156) (lf 3342675) (lf 765703200144965670) (lf 756688309946753156)) (node (lf 11342766217) (lf 14631067738) (lf 11342766217) (lf 11342766217)) (node (lf 1098997070630109332) (lf 1134999473396580392) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7718199347) (lf 93464864456746) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3539325) (lf 108864805060676) (lf 5570207763)) (node (lf 65424633258023) (lf 9297861653864642740240) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 8855446057362144362542) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 909835989198389318) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 878297595318222876) (lf 127550328799292) (lf 10268893333)) (node (lf 581699) (lf 9297933715856727310360) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 123159664394326) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8707610875103090622472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 1062940778772611108) (lf 2483101701)) (node (lf 6510092321) (lf 927841589735833654) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 9298167905236374257692) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057823917) (lf 1004410478975811604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11611021451) (lf 3318163) (lf 1062940778772791334) (lf 11611021451)) (node (lf 6862972516324592599178) (lf 981897979403911246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191327264458147414166) (lf 7822284272944942678060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582389332) (lf 1564752) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944596496389) (lf 878297594512916496) (lf 115462277578826) (lf 15944596496389)) (node (lf 1384601) (lf 100065222246416) (lf 1384601) (lf 1384601)) (node (lf 1827035) (lf 864793391090106426) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 122609103241290) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 1008895937198424092) (lf 107758314192964) (lf 6107144219)) (node (lf 1630279) (lf 113259898847256) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 954876378753957966) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 882780298319200264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 16375513124) (lf 4765048839)) (node (lf 417827) (lf 927843788759089210) (lf 417827) (lf 417827)) (node (lf 51133264076883) (lf 7896026211044618059816) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194287) (lf 107758515421220) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3228009) (lf 118758665027626) (lf 1140973579)) (node (lf 61026049810471) (lf 1008923975214694486) (lf 61026049810471) (lf 61026049810471)) (node (lf 12691792317210438565912) (lf 8265096202707324796972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8121147495) (lf 15838576735) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 107212048367632) (lf 14496268376) (lf 10268876933)) (node (lf 1126004372998078618) (lf 9298086833846011674640) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564909216) (lf 117660629778496) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056863) (lf 1062964968028889170) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069845) (lf 963877533915988008) (lf 9002956972751445442630) (lf 51129237069845)) (node (lf 12175328519692063694914) (lf 6862945485923151052828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044900) (lf 9298167936022699835476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195157) (lf 9932406804) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 972888576092618788) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 13087801408) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045637) (lf 11275272232) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 122606687060006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3178869) (lf 11946033202) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1135030262339436640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 8855301942174068244526) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515496) (lf 891820484734795844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 1098976173398655026) (lf 12282159251)) (node (lf 516155) (lf 8264843990133075312664) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 9298239982621621616704) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 666607514057605128) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 13087637548) (lf 9003074072938827055186) (lf 221207)) (node (lf 1695823) (lf 100066027552796) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 122610042732607) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 9932767252) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7969939277134040809492) (lf 1138823)) (node (lf 1826959) (lf 981891932828155950) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 131951865233436) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 74773166784520) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3473751) (lf 108862791794726) (lf 5033385995)) (node (lf 127554691580040) (lf 16107044899) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761367) (lf 8043564137036567134252) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 14966734898) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 3506559) (lf 118760409858116) (lf 10403094675)) (node (lf 12282388647) (lf 7600815242275805528080) (lf 12282388647) (lf 12282388647)) (node (lf 53332555767837) (lf 113261912113206) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 878304192388087836) (lf 1098993765584617532) (lf 88520954912905)) (node (lf 1630403) (lf 7895990173451506008088) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 123159932829786) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 97865662087176) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 93464662720548) (lf 4630814725)) (node (lf 15100813469) (lf 981891933365026870) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 6862963506918730334248) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980484325) (lf 1004418175557320724) (lf 16980484325) (lf 16980484325))) (node (node (lf 1417355) (lf 3473761) (lf 972868784883367974) (lf 1417355)) (node (lf 8633913991695749628042) (lf 1080977171206242382) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777753) (lf 9298023798844391161900) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 14093639762) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187346) (lf 864780748316999696) (lf 129755928952906) (lf 10182981046451145187346)) (node (lf 33539064487963) (lf 8855301925681393827856) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555800657) (lf 119859250413626) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792886373586534460) (lf 122609640030288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 107212853674012) (lf 9002956971651933814852) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 123155503644696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1008919574282502222) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 1044909887320457224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 118753161871396) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 963877535123947578) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132995625029) (lf 8264979106917989695528) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040911023) (lf 111057050353700) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3195245) (lf 134151828045866) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 117660831383638) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622493337) (lf 8265105209906579554348) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986667575) (lf 16376389748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 878294296514854936) (lf 15570108508) (lf 14295474325)) (node (lf 35738222026781) (lf 8265123208911926280208) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 12885884992) (lf 876647) (lf 876647)) (node (lf 974959) (lf 122610042765400) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875818004) (lf 1008913530189774888) (lf 1098989367538188362) (lf 10478164982626875818004)) (node (lf 99740291233317385788735498) (lf 8264898035527627112476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028456) (lf 8855446079352376918102) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375385) (lf 972858889278357524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098951421956) (lf 3490127) (lf 972892974139195428) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 963875884313002048) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307530437) (lf 8855364989270316662824) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 122606687223846) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44532435656713) (lf 3252619) (lf 127555295051826) (lf 44532435656713)) (node (lf 12550824083) (lf 138549404860536) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 116559910174766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710125199448) (lf 1004413780731969604) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 14429905047) (lf 981891931351760920) (lf 972885277557686332) (lf 14429905047)) (node (lf 1564859) (lf 7822176175558769311768) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 119860592590926) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 9127100424) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 963877534184423468) (lf 9003074076237361938520) (lf 778263)) (node (lf 61028197556295) (lf 7822257242551085383708) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 1004384089891045384) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 127553281785876) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 882786895388966932) (lf 155653)) (node (lf 1319055) (lf 1080971124496269356) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 105563585773596) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 14966390792) (lf 16846250187) (lf 16846250187))) (node (node (lf 92918464454789) (lf 3293521) (lf 127550328897572) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704470319253) (lf 9298113868637915480104) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 1044957720237375526) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023081257508872) (lf 3539321) (lf 655420) (lf 1225023081257508872)) (node (lf 1466517) (lf 6198808649475800924176) (lf 1466517) (lf 1466517)) (node (lf 999919527894007962) (lf 11677925422) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615675) (lf 1004421477313478724) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 89620399194136) (lf 1044943972181000252) (lf 18143619751945)) (node (lf 1441222253865320508) (lf 6420241640352802766872) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7315726437) (lf 117661971955796) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 74772964999176) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3227955) (lf 1098959680724238356) (lf 1335435)) (node (lf 4362346525) (lf 1135014320159031342) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 8265096193911231774748) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314358828) (lf 1004393986301149204) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1663115) (lf 3391835) (lf 127554489745446) (lf 1663115)) (node (lf 58827831894059) (lf 1597560) (lf 58827831894059) (lf 58827831894059)) (node (lf 47834326425623) (lf 7084387488397454164012) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 13154115652) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 13288210502) (lf 12013756563)) (node (lf 1499305) (lf 94567664025616) (lf 1499305) (lf 1499305)) (node (lf 12839492374438441811996) (lf 12214796342) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732084829) (lf 1062972120894373958) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14563877013) (lf 927848736091652124) (lf 129749620588604) (lf 14563877013)) (node (lf 1459212463387459588) (lf 102264782405656) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1099008067021611204) (lf 15033368672) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248821441) (lf 9127460872) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1613957) (lf 3350935) (lf 13556596772) (lf 1613957)) (node (lf 15100813457) (lf 100066497855542) (lf 15100813457) (lf 15100813457)) (node (lf 133605092909203) (lf 8855211866882985787432) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 1062930883168428052) (lf 7584211023) (lf 7584211023))) (node (node (lf 1417361) (lf 3195235) (lf 8707908129171172032550) (lf 1417361)) (node (lf 59927477723173) (lf 981901280086278228) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332287348761) (lf 123156845821996) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664461525) (lf 1564764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268876947) (lf 963877532305375248) (lf 15570108496) (lf 10268876947)) (node (lf 67623924883483) (lf 123154966773776) (lf 67623924883483) (lf 67623924883483)) (node (lf 106389051217826615441096736) (lf 954865383637680186) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 140754468946164) (lf 129757338239056) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111123) (lf 819747502097350696) (lf 1044942872669552708) (lf 14698111123)) (node (lf 1035945575865442498) (lf 954846691940007960) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 963886876543598676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 8707745983091911983112) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 891820483057057828) (lf 13356032135)) (node (lf 1368103) (lf 1080966176089964602) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 9298023796645367906344) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946257) (lf 6376095780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 3285391) (lf 1098971775351881770) (lf 9731956871)) (node (lf 855780147877691534) (lf 119859854639194) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159866687640) (lf 1008900882584829996) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577650871) (lf 1004421476105519154) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 134156257230956) (lf 3691192343)) (node (lf 35738221912093) (lf 9298239956233342550032) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 9298086860234290741312) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 127550328922204) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 1134999476013858856) (lf 1062968266563715152) (lf 10537361557)) (node (lf 129207314800843) (lf 8043555121041219354652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 9298240000213807661152) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391773) (lf 765693306687799316) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 81370034962452) (lf 155659)) (node (lf 1269903) (lf 878301994572759086) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 864776898415689756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 1004410478170505224) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 3227987) (lf 1099005860212703268) (lf 756683911430455428)) (node (lf 57727112241161) (lf 14228414548) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470204565) (lf 8855446054063609479208) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 11409285162) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 3391869) (lf 15570108476) (lf 1204243)) (node (lf 16376021140) (lf 85771570872336) (lf 16376021140) (lf 16376021140)) (node (lf 53332555817045) (lf 8265105211006091182126) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 1062972120760156228) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573015638421454856) (lf 878294296783290396) (lf 115454224498748) (lf 10330573015638421454856)) (node (lf 140750441922720) (lf 7895981166252251250712) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852630117) (lf 14228062292) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 747672310303211528) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 91264834125860) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 12214255651) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222141603906) (lf 9298122869240100470812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 15906726061) (lf 1004400583371014164) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624369291) (lf 3244381) (lf 972868784883204134) (lf 13624369291)) (node (lf 129204361732267) (lf 16913031292) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215052822) (lf 9297996777246626889772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 14966898758) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 878294295977984016) (lf 129755660517446) (lf 1220629)) (node (lf 12282306713) (lf 8855211853688846254096) (lf 12282306713) (lf 12282306713)) (node (lf 778327) (lf 7822284280641524072506) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 1004418179181199434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7969714099905612644488) (lf 963877533110681628) (lf 9002902928456405270596) (lf 7969714099905612644488)) (node (lf 15369674949) (lf 8265006119719660945432) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 16912449656) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 127552476479496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 753700) (lf 1543577607)) (node (lf 303139) (lf 864793393975787578) (lf 303139) (lf 303139)) (node (lf 8929206032956583854226) (lf 6863008542915004121128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194347) (lf 1564708) (lf 16175194347) (lf 16175194347))) (node (node (lf 1417373) (lf 3342691) (lf 111062083518506) (lf 1417373)) (node (lf 15839109290) (lf 116561319755860) (lf 15839109290) (lf 15839109290)) (node (lf 66526426865689) (lf 8265069181109560524844) (lf 66526426865689) (lf 66526426865689)) (node (lf 1135041812513980628) (lf 15570108511) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321931657349) (lf 1080953530431176720) (lf 14093615186) (lf 86321931657349)) (node (lf 138001260109995) (lf 7822347307946563190800) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668568) (lf 1135009369001230394) (lf 140752589668568) (lf 140752589668568)) (node (lf 1056891) (lf 115455097012306) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 864783498371137576) (lf 9003074065242245660740) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1008889887468552216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 9298140914424935563348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 8560262102494514708488) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 1044942872669356068) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 1135009371618508858) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610181) (lf 119858042454056) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242088) (lf 12819152934) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3482023) (lf 1098971775352143914) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978131) (lf 100067235512366) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926621122665) (lf 122610042732604) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893319) (lf 10939990040) (lf 9002893911361545863218) (lf 10268893319)) (node (lf 11658900734477227884572) (lf 6862891440528599253016) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925351) (lf 8855446067257749012544) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 134155384815708) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 837764099630121004) (lf 972892974407680082) (lf 270359)) (node (lf 1941707) (lf 8043564128240474112028) (lf 1941707) (lf 1941707)) (node (lf 1925227) (lf 1564767) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 107762072190996) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 8560172037099036901396) (lf 1204357)) (node (lf 1564823) (lf 927848737299611694) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 117658213859356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662957) (lf 105012487913480) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1138699) (lf 3359063) (lf 97867675353126) (lf 1138699)) (node (lf 15637749927) (lf 14631329882) (lf 15637749927) (lf 15637749927)) (node (lf 9002984002601856041108) (lf 6862972516317008347180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 1044928579018416170) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 3359103) (lf 111063828348996) (lf 5570256915)) (node (lf 65424633258007) (lf 6346436645261274316816) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 1008901982096457774) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 909835982755938374) (lf 16846315739) (lf 16846315739))) (node (node (lf 119307280507029) (lf 819744752848519196) (lf 134148203872316) (lf 119307280507029)) (node (lf 614467) (lf 7084333434206809341976) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 131955757547606) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 93467615510536) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 11408850980) (lf 4630585349)) (node (lf 10805813401) (lf 927848737836482614) (lf 10805813401) (lf 10805813401)) (node (lf 120410953392339) (lf 9298239962830412316700) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980517101) (lf 1004411578487455764) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187979) (lf 3375457) (lf 7969876236634862157862) (lf 1187979)) (node (lf 8633913991695816810658) (lf 981897981551394894) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061571222) (lf 8265006130714777223212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681444) (lf 778320) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 118760812511306) (lf 46731190542357)) (node (lf 105565331456152) (lf 105562780467216) (lf 105565331456152) (lf 105565331456152)) (node (lf 1827031) (lf 9298023806540972556346) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 1044946171204460618) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127819) (lf 1008913529384468508) (lf 1098986069003206724) (lf 6107127819)) (node (lf 47834057990151) (lf 116558433779736) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 8855401038958056620110) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 74772159889416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 97860561813540) (lf 9597689991)) (node (lf 1368227) (lf 927848738104918074) (lf 1368227) (lf 1368227)) (node (lf 48933972369477) (lf 8264961092519480180776) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943823) (lf 122608700391460) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3309929) (lf 11409260586) (lf 1140973575)) (node (lf 61026049810447) (lf 1008923977362178134) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709622509781) (lf 8855392013067104190508) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147479) (lf 15839518828) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 1135014318145765392) (lf 127557845188696) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 8265096187314162008080) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 119859653066816) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1062972121699680338) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 981877088682983464) (lf 1098987168514932806) (lf 51129505521685)) (node (lf 12175256455500754599946) (lf 7084306414808068325404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282160193960349040680) (lf 1080980466855444564) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277077) (lf 882786895388770324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 118753162035236) (lf 9740061023700435124228)) (node (lf 96218610196615) (lf 927847087293972544) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995510293) (lf 138549740404776) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 1004410480183771174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 115460666966066) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1135030264486920288) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 864786794020339758) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259515480) (lf 1004411581708681284) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 891820483057057852) (lf 14429642899)) (node (lf 516151) (lf 702645112806801432) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1135012667536113728) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 81372987424776) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 927836092177694764) (lf 1044953867785830488) (lf 221199)) (node (lf 44535523139655) (lf 7084387479601361141788) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266891) (lf 12818571356) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 115458653700116) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 945837291782946836) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1008913530592428078) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 10469965852) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630956) (lf 122604674056200) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033517067) (lf 3490135) (lf 111061815083046) (lf 5033517067)) (node (lf 1400875) (lf 16107462768) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 783720901215895596) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 1564732) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3539327) (lf 13154091076) (lf 12013707411)) (node (lf 12282290327) (lf 7822176171160722800656) (lf 12282290327) (lf 12282290327)) (node (lf 68725987057693) (lf 116560447045686) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1004421477447696454) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 864780749122306076) (lf 118753430536252) (lf 10805780629)) (node (lf 1663171) (lf 8264925054926368129048) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 131956025983066) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 9127297032) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122437) (lf 3506491) (lf 11945787428) (lf 1122437)) (node (lf 10805780625) (lf 1008906383028650038) (lf 10805780625) (lf 10805780625)) (node (lf 120410819158163) (lf 7084324435803647606824) (lf 120410819158163) (lf 120410819158163)) (node (lf 15906676909) (lf 1004421474092253204) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537279621) (lf 3490145) (lf 1044926379995037734) (lf 10537279621)) (node (lf 1417261) (lf 1080977173353726030) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 113261241024556) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936103172250566740) (lf 14966997074) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981044251920580612) (lf 13087408144) (lf 134153975529546) (lf 10182981044251920580612)) (node (lf 33539064422427) (lf 113259361976336) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313305) (lf 123157785346106) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067245805) (lf 122610042732624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 972885277826285636) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 131951596797976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 9298167932724164952142) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 1062924286098374664) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 6174507044) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 981886984287633466) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327672045651) (lf 9297996775047603634216) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040714415) (lf 12818448420) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3244397) (lf 801734197529428010) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159866687700) (lf 963864886311043116) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880279) (lf 1004410480989077554) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408773) (lf 774708756306296856) (lf 15838576732) (lf 14295408773)) (node (lf 68723839311931) (lf 9298140877041540218896) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 138551351017536) (lf 942183) (lf 942183)) (node (lf 974943) (lf 1044953867785855064) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 1080956280485314600) (lf 9003074068540780544074) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 756690507358601244) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404841) (lf 9298167937122211463254) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408153) (lf 81370034765844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 84122371432583) (lf 3178833) (lf 115454895603748) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 981890282822516800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704738771155) (lf 7896161319033439420456) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541484) (lf 1004418176765280294) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 129754318340146) (lf 1224996691971784712)) (node (lf 16308986035) (lf 138551552344184) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 117659421818926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 107764957970500) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 1008895936929988632) (lf 107758314094652) (lf 7896026202252887867526)) (node (lf 1564855) (lf 7895963151853741735960) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 123159127523406) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 74770817515528) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 981879287706239020) (lf 1099005860212703324) (lf 778255)) (node (lf 43435743043599) (lf 8264979100320919928860) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 74773166325768) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 129752305074196) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 891794094777925652) (lf 286725)) (node (lf 1564833) (lf 94568939716652) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 7822284264148849655836) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 122604673794056) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001391241) (lf 3342673) (lf 129749620588580) (lf 92919001391241)) (node (lf 1384489) (lf 13825761358) (lf 1384489) (lf 1384489)) (node (lf 134704738771141) (lf 963862687287787560) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255348851) (lf 1062972118746890278) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 3187075) (lf 14093533244) (lf 9731956873)) (node (lf 2007219) (lf 6420169578360718196752) (lf 2007219) (lf 2007219)) (node (lf 1126021967331868826) (lf 138550143057966) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255332411) (lf 107758515617860) (lf 8255332411) (lf 8255332411))) (node (node (lf 48929945329673) (lf 107212585238552) (lf 111056849027132) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 7084324427007554584600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 119860995244116) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 1062924286098178056) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3277107) (lf 9003056024455457079316) (lf 1597579)) (node (lf 6509830173) (lf 837769597188259894) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 954848890963263516) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091627) (lf 12819005460) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3440987) (lf 129753513033766) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 16912449571) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038939215151174) (lf 102266124582956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 14966882372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 118760544075846) (lf 14161240211)) (node (lf 1499289) (lf 7600833256674315042832) (lf 1499289) (lf 1499289)) (node (lf 1826911) (lf 138550679928886) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 1099000917913403462) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805780617) (lf 954852741669879836) (lf 134148203970620) (lf 10805780617)) (node (lf 1459221259480481796) (lf 837753101628162072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892455) (lf 138553498501216) (lf 1892455) (lf 1892455)) (node (lf 1157563658807279808) (lf 115457848393736) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 655396) (lf 13221666949)) (node (lf 15101075617) (lf 107214598504502) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056162730178) (lf 9297933724652820332584) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584210991) (lf 1062972117538930708) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611119749) (lf 3228003) (lf 11408998442) (lf 11611119749)) (node (lf 1351139265865949226) (lf 1008922877850550356) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 66526426882073) (lf 131952938975276) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 778332) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108257235091) (lf 981891930814890000) (lf 15838576720) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 131951059927056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 8265105217603160948794) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 140754468946156) (lf 134153237332048) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627467) (lf 878301994170105896) (lf 1098986069003305028) (lf 12550627467)) (node (lf 963883583311200390) (lf 9298122867041077215256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 8265123246295321624660) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 972852292208951304) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 945863679390810148) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 1080971125435793466) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133264076869) (lf 113260972589096) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856913489) (lf 127550328922148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745239183) (lf 3375473) (lf 9002893906963499352106) (lf 11745239183)) (node (lf 1071961176664260774) (lf 1135026963804553306) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866671256) (lf 9298167914032467279916) (lf 123159866671256) (lf 123159866671256)) (node (lf 1112522164304265398) (lf 1062954527366152242) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 97861904072754) (lf 5838675991)) (node (lf 68723839311917) (lf 6198808653873847435288) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 8855392024062220468288) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 129749620613212) (lf 2105591) (lf 2105591))) (node (node (lf 10805813397) (lf 878297596391964716) (lf 1098997064119550032) (lf 10805813397)) (node (lf 8634058124478159274122) (lf 8264916049926136627228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542568) (lf 1135039055815180400) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473693) (lf 9002776801278559600660) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 878304193596047406) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 9298023790048298139676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930667) (lf 891817738707189768) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 756688309476966532) (lf 3277139) (lf 1099008059235991588) (lf 756688309476966532)) (node (lf 57727112224777) (lf 14228676692) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098997070630109380) (lf 1008898683561574440) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8255332435) (lf 1004410480452206634) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 3416479) (lf 15838576700) (lf 1543675923)) (node (lf 1499191) (lf 8043483056850111528976) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 963865985822670894) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 1098986074036666436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573015638421438472) (lf 774708756574732316) (lf 118753162035260) (lf 10330573015638421438472)) (node (lf 1597507) (lf 8264916047727113371672) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 138552693194836) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 7969741112153366380552) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3424567) (lf 972868784883023908) (lf 1089541)) (node (lf 4362346513) (lf 12214362166) (lf 4362346513) (lf 4362346513)) (node (lf 102157552558725185994768402) (lf 8265123215508996046876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091621) (lf 81368088805396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3277149) (lf 91265639612454) (lf 13624500363)) (node (lf 129205167038635) (lf 954876383787122766) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311441748167) (lf 105564659515436) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 13556768842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496403) (lf 774708755769425936) (lf 134153707094086) (lf 15944596496403)) (node (lf 1581225) (lf 95667175669776) (lf 1581225) (lf 1581225)) (node (lf 778319) (lf 8265006138411358617658) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 1004421477716131914) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 981874339434151964) (lf 9002920942854914785348) (lf 1269787)) (node (lf 14295801989) (lf 864774699392434200) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 8265096221399022469198) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 129751499767816) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 15570108452) (lf 2617319431)) (node (lf 319523) (lf 12483584058) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 100066832859176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194343) (lf 778276) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907479498884) (lf 3178857) (lf 11409162282) (lf 774704907479498884)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 8855364991469339918380) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 15571083368) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 129756465823826) (lf 10537345173)) (node (lf 855786745484361882) (lf 8855364976076177129488) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958062240) (lf 113262583201856) (lf 123709958062240) (lf 123709958062240)) (node (lf 1056887) (lf 122609640112210) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 11275624488) (lf 972886377069412422) (lf 1286173)) (node (lf 1663051) (lf 1080947481506611224) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 8855446078252865290324) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522833) (lf 1044909887320719368) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 1062957271447273508) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 1135014320964337722) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972254741) (lf 123156577386536) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323242064) (lf 14966636582) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222791) (lf 3506545) (lf 11945869362) (lf 11745222791)) (node (lf 1466419) (lf 123156242038880) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 105564793733166) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077785) (lf 129757338239036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282175639) (lf 10201096216) (lf 9002956961756329164850) (lf 12282175639)) (node (lf 1564735) (lf 7084252369413516525592) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1008911877701107776) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 1062977062656868447) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 864785697394393132) (lf 9002984000946279481426) (lf 270351)) (node (lf 1941701) (lf 8855220867485170778140) (lf 1941701) (lf 1941701)) (node (lf 8255283307) (lf 122608834625599) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 108861583835156) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 7969903248337021779988) (lf 1335429)) (node (lf 1826967) (lf 954870335063883822) (lf 1826967) (lf 1826967)) (node (lf 62128917192783) (lf 119857237147676) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 1004418174752014344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033287691) (lf 3408215) (lf 11140562982) (lf 5033287691)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098995421161226388) (lf 7084333445201925619756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 3383707) (lf 13153992772) (lf 5570453523)) (node (lf 11437512784544503578646) (lf 6715371526736136437776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605853) (lf 1080959576134516782) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 1004413780866187334) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893321) (lf 878301993364799516) (lf 115454895603772) (lf 10268893321)) (node (lf 680003) (lf 95667712540696) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 14362280022) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 6567806576947399835656) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 93463857414180) (lf 2483200005)) (node (lf 10805813393) (lf 954870335600754742) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 1134992876326813724) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104396091565) (lf 1004413777510744084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119755) (lf 3408225) (lf 7969885243834116915238) (lf 11611119755)) (node (lf 8633859947400709554314) (lf 1008919577168183374) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061472918) (lf 8855301941074556616748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250681428) (lf 1826896) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182728842672787832836) (lf 878301992559493136) (lf 13556744266) (lf 10182728842672787832836)) (node (lf 1531963) (lf 7600923328666862616592) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 113262180548666) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 1099000918181838922) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 7969939303522319876164) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 117657945423896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 963883578008715342) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 972852292208787464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 107756703416356) (lf 10134560903)) (node (lf 1400995) (lf 954865386523361338) (lf 1400995) (lf 1400995)) (node (lf 64327403610195) (lf 7084387486198430908456) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 108858027065380) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342697) (lf 127554758180906) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 1080981571400237142) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441764505) (lf 954857687056285740) (lf 119311441764505) (lf 119311441764505)) (node (lf 8121147447) (lf 16376127604) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 734172511369134104) (lf 129756868477016) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 8855391997673941401616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 123158187999296) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1099000918718709842) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 981891932425502760) (lf 9002956974950468698186) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 92369446043676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196222757368004648) (lf 8265123247394833252438) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293461) (lf 81369229459476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098481635332) (lf 3359055) (lf 6174670884) (lf 9740061028098481635332)) (node (lf 127005338443943) (lf 954868685058244672) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 7822347321140702724136) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 1004411579695415334) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 3309941) (lf 118759201898546) (lf 1187857)) (node (lf 12282388627) (lf 131952335061104) (lf 12282388627) (lf 12282388627)) (node (lf 67626072694811) (lf 9298023799943902789678) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872496543863466164312) (lf 909834889686761540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 963859940656201752) (lf 107757508788284) (lf 12282159239)) (node (lf 516143) (lf 9297861658262689251352) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 116562057658446) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 7231790284410349322248) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 954870334929666092) (lf 1098997064119582808) (lf 778267)) (node (lf 61028331806795) (lf 102265050841116) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255266859) (lf 127556167467103) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 118757188632596) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 972858889547218964) (lf 1335431)) (node (lf 1318945) (lf 95665565057059) (lf 1318945) (lf 1318945)) (node (lf 1513271053890756686) (lf 138548935098396) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429734148749317144620) (lf 1062954524547579912) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171595) (lf 3211609) (lf 11140726822) (lf 1171595)) (node (lf 32438747504683) (lf 16107044931) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426915254343) (lf 9297942734051098345516) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 778300) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 107214061027363) (lf 127556503011396) (lf 14161191059)) (node (lf 16577388711) (lf 8264898028930557345808) (lf 16577388711) (lf 16577388711)) (node (lf 68725718556701) (lf 117659958689846) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 108858027245638) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307817394325) (lf 10940022812) (lf 1044953867785797692) (lf 119307817394325)) (node (lf 1728707) (lf 783709906099617816) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 14630715482) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 107761266884616) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 491556) (lf 10000343173)) (node (lf 12953329817) (lf 1008913531129298998) (lf 12953329817) (lf 12953329817)) (node (lf 133604958691475) (lf 94569274638376) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980484269) (lf 81370236551188) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187973) (lf 3514795) (lf 8560262118987189125158) (lf 1187973)) (node (lf 33538124898341) (lf 1135020366734786638) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526426882133) (lf 116559775957036) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576213) (lf 14497079384) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046450943836164) (lf 927831143100301328) (lf 14093533264) (lf 10182981046450943836164)) (node (lf 67624059232299) (lf 116557896908816) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555800609) (lf 131953878499386) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719085) (lf 12818546768) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 8560262135479863541828) (lf 12550643867)) (node (lf 127008023109831) (lf 10201530392) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1080977168320561230) (lf 16577781959) (lf 16577781959)) (node (lf 3260681) (lf 7969876220142187741192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 127550328635428) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 981891933633462330) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995624981) (lf 105564391079976) (lf 51132995624981) (lf 51132995624981)) (node (lf 8855513644349823500462) (lf 115455096930340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 3260781) (lf 93463857561642) (lf 5301723143)) (node (lf 96218744414351) (lf 1008926174237950042) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008925627905638552) (lf 8265123224305089069100) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577880247) (lf 1004411580500721714) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 878297595049787416) (lf 16375513180) (lf 7822122132367603810436)) (node (lf 33539064438813) (lf 1008885489422041104) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 7896134310629814681664) (lf 942187) (lf 942187)) (node (lf 909407) (lf 1062968266563772504) (lf 909407) (lf 909407))) (node (node (lf 10478164998020239958042) (lf 1080971124227833896) (lf 972892974139195472) (lf 10478164998020239958042)) (node (lf 15772278987) (lf 9297915703657241051164) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 8855446081551400173658) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424537) (lf 1062930883167944724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 118753430536228) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 1008911880586788928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311307530389) (lf 8265096200508301541416) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541480) (lf 1004421475300212774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1225023080250851336) (lf 3424633) (lf 13153894460) (lf 1225023080250851336)) (node (lf 16308920467) (lf 5756068777307456864272) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 119858445107246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 945863680263340100) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1044942872669356092) (lf 1253401)) (node (lf 1564847) (lf 8264898033328603856920) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 131955220676686) (lf 1597603) (lf 1597603)) (node (lf 1958079) (lf 882780298319003656) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 981891932693938220) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197523471) (lf 8855274910680699322396) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 1004393985495842824) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 134150351650836) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p37785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd22bfc57f26254d7611c92caa4af14d492b462184aa18829adc6530cfd4d66085805d05014d5e0c4935591721f7e48087de85d309f414185bd05d14d4e829872920994d4609f934fa5be0ea2405c9011015227645f889c905f2404417534d847a042a9a5c6b907524d2642e88f6a68f044498e534584720e3211fc23f07194d0e3eb88f6a68301942e183cca67f03bc075802c87530e441d4533d8ae20084140533b8a521e642a3533586b64cd299cc7110e89112e1cf844aa66f0d9499ac51b262d4cce1bf80e7248d4cc6112835b03620772997c1c901c6087244bc7910a5a4cac21388a3114a245c48788b5112e4b6c0f684aaa65b16642f347eb90a61faa98bc233262d4cae0db870b084e13f297fc71306a141ae97f90671faa117c835454b8a52152a1d8c04107614ca629a853109b94c9e2dc85e6a64b193c3268580a64722e447fc90111fd4c8629482270a36151a98fc5b90bc5409681291c708c647c298ec391007204f496f83a888971a94225531b8f3618dc3a15319a2463ffc2319150889704a42254baf93c6261c0378952974f2ebc1ad8ba6a62f14a43cc85472536483298ac39d0c121602989c57100420a0a1a9c37b06a54c4608f844ca61f00640108088a61b35a4983530ba616116c2299068a61741ec2339066a61314d429884e0a60f016414153058a6614d42234d698b8216f43c14d4585520d42178c25305e1309e6138d4506b635a2981c39f023e112a980c71306a54bfe97f8fd908b63f7297fc47508c641f2948c79b25214bf61cf844aa36b23543e0c8b30f8146be1cd85b7079146b68d691af07ea46d297dc2550b7209fa97cc0d705b90d561bd8354a5ef0dec3898354a5eb182405782b885d70dfc17552f38b12175a978c2e725df196c32b8580874b0e441d252ed898e13146d252eb8b120ea2974c7890e694b9e0b884b490270e542fc881325c54b96100820b03594b8e128809d054d0eae2c783aa90bb22cc42e52e1a4a204f23ebc8b30fad4b7e42f87d9908a1f6296ec7730eca1542909c5c324254b6e2648546882314c40748410a5b31e942a852d78f3e1d1a96ac41d04624b4e06b92d191761f2e47687cb02014b3e3d2824707194b36323837701ae0b6a474c90d121e23a2965c79f07190e263c5837104660d9c1c443878f1a0e1a964c5290f2a10742a452c784860e32962c3910b1e0e9a940c58d00664a0291ac58d24694b0e1cd85370a6a0f32960c2452551154e3d28552a57f061c238813c9047241c41145538a62091c2a951cda57e16542c891cca57f41bc2c69070a57b41041449098a57704a4227431786ea0c5a3dec7bd10ad4a5e1b89296a57300d41d350dd84a2094c86e52b78a6a487c01681bb04394a7e1b8879525324a7c95ac8471037245c40d52b39fa60a247f052b18a5215240ed92af916e1f9648787e4a55b1c3c3868580a557090c954c0e702154a9e823909f05123e92140c2550501484e12a9212a54b166c2f152a38e221d1a950c1b309fd4a7e323826705b9490629b80f324814a762948233252e152494dc84f117b22fc45e529986ea4a5e119838aa52b010c08c802ca5271c2c0db8346a52319343c1526b8ac249ac311528f88f2044409f528d8b160982945c5b100a60ef2944c25f250f01d4942c7fb0f7b24243de52838ca619f2940c24d24ff0b14131527d82fe01da93dc7130f0549e63cd8740a4ef21b43fe52758c36157c35d5273849a0a3c1305271912a245c3ed526f851e097a936c56124d7236448388c2a4d31ca423b86baa4cf17c430f5265849a0afc1315263819e07940f3821ca4c3188c46ec85910db23ec46e47b18f6223d435d419b90da241c42a41918336064410e525f8b2600e423c83aaa4bb19d43398782a4b71194089813ea4b3165413152578dca05ec25a5255844e07fc2a387ed122e22d2929c13f24a31ffc3eac8e50fa91fbe0ff88a5121e1fba927c1670daa49360c686f924971f8445f8902a493194433e52478ca60baa922c6f9248720b448b88fc8d031c4428340938146033a048c09300220242312c5310aa518862dc8295063a018414145578c4a155c310467b8cf61da4340523d8be2188a91cc71b06a1046e2ad85d4800f001c002923c8233046c08c821c900b48e440252418cba104291fc37f05d140ee29b865d08291d2e161903a8e931d243b2874aa457018c01640098012000c915523d8d160bc2404c53708211ee63dc880890d322cc4344861920e21b23d5c7ab10c148b60038005245948ee4309239920e233a406c907101948de431886ea46b1cac311523382e20872447c7b1111d48c6004800111a316b41dd47ad8f5a2342917c5d70aba1aca916c3390d160bca413c7b1104d218e3d68862a45717c41eb481387ae1ed4409522990da241c46c48758f1219c2172c37f05c91ed63da8874a44f12244125225920e2012412c3990761203e41288fb101d488e45d922191da1f2a90fc17502f200b290ec17702e600b290dc16d02d600b21c6c3790719486638881c10a0d485e06b8102a42b19f42cc867ea427019414152118a660f74208520f84720e32906c3710711482e03f8085005948263b6876905560ba212fc24d04bd481e3b68765037e0d4a902d10f0cd64432901c76d0ed6480602e80610439407622a8467203947fe16182c52069) (ReplayFast.packedGroup 6 0x501646488990959500e388940183824eba9c2d3850cdd4ffe2a5935503194ff63ce93868caf0b94175865705714fee38893b6a7f3165c9fbc03b07464fd613093f39006217a9f8c81b0f894fbe1208624a7db48349f5d38303194fa60708402a73314749cc53e78e3a142a9f2c13503114e66113841d25924e6445d81f50f954f8e0b484aca7c318e433d53df836214741139396a7bb10749c853db81ae4f6690693d7a74204029eac0e502154f4e154923ea7a323c433753cf839614229e6c7eb12254f2e102821303594f2602c8280a78f0fb440453c5858242429e1c5b905014f069d0920ca77f059c0c653bd847615429ddc5b708194dc632880e90cfe48549b88412a773070428453b7886a140a9dac1b30a2e4ece38184fea76303643228103051e19c29d7c3dd0a114eb693b8622a733089c9cc53ab87ba49029d4c3dd274f072c38e8508a74b1ddc25b53a38f2e48329d0c7cd109d4e7e073923e85934834164881910994e763cc920ca73718ec3628740a7334b249cbd2af03bd4e5631a9248a727039c9bd53918f32483494d8548a71f166c2f3538d91d619c29c5c1b103bd4d269a486bca7131c4428448f190a223c29c3c2450aa11f763f287dca70b4df42a553838fc2213a9c0d32b01194dfe0d98703084e13f29bec8bd11dd4dee329923ea6f3197491f53778482136c31253758c960b729b9c59d26e316dc2f3536f9f523e7c2368fb08f9f040c3e78670a6db223c42d536b8e0613f29b4c8e5116d4d9e146904ea6cb21743f9536382ce06229b0c8c711694cbe3db88b4a657015402b821ca61b16642f152f983fe232a978c1010cde1f3e3e788f0a5d7194420952db8036022296cc59326954afe2cc931ea57302e401648fb8e0623ea958c0d902054a86820859320a54a7628e8546a53311847f652918c724a0a947c65305cd4a367d7858f1f3d498e0219262a4ab14a492a522f8b0e48ba174c25505d1225e36a8896a4d30dfc978526584aa4c3292cc2272561493e263924ea42f00c495f4d458f224b6a48ec58d24d1246e1b8929c923314cc99749178a564caa48ac03525d51c3e387929090270274409490f86ee4be2486c37f1a89242629892d8870f0dc41c343ab87220eaa483c391257124063d1867c91f714ac95048d18726234247ac03724b123b62ca9264917f093494648b38f324a62454c039251d096e126825a87170dc41c542db86ee0b6a153c251054d0f6e1ca83da90a708bc90b45498a5215221dbc393076d0ef61c983bc86330dd418c426f849e09ba136c24f04d909c6127827085bb0ddc16e42d786ee0b5a1ebc39507ad0b661bb82d884c30934130425d849a0972131c24d04c50bce12982f2870b0dc41c2438386e20e0a1d3c391074d0e8e1c883a288630e5c21843b987260ee21ddc393077510b61cb842c885f0e5c21744fb8a5613ea27fc52b09fd100629784008fdb214c3f6485190a6214241ac8531069208642988208f9f214c3e741ff917e07fa3f4c8bf0fd121ee45f887a908b22fc45447cd917e1f323f0c8bf0fc1003e422800e9007211440147c3908a1f0a415c84510551ece45987b2916322cc458488591662212448c8b3112123ae47688ea90f323b443c481f91da207a40cc8ed10312266480889891cb243c48648a5921e229241cc90f1071205e4878816918f245c46347b7922e1eda451c9171145225648b889490ef245c43b4837922e20da416c9171059233647288f4915f239445748a191ca2282421c8e5108506e647d81b8915b23ec456488191f62202438c8fb10e1210647d8840913f242444f487f921221fa3fbc9070fed1ea648387a89113241c4444763923a1d8a465c91b0ec5232648c8762918f24543b1456191921582462c8c70ac1230e46285608fef230c2b047f5919a15823f9c8cb0ac107fe3fa81fe8fe31fcc0ff47ed8fee07fa3f1c7f103fd1ede3f681fe83731f8c0dc400f8f6e003a3d9c7b3001d1ebe3d7800e8f531ea4007527f849a163493f434786e60d1a1a4c373069113f629584fc894f14b425344ab8a5a12aa254c52d095112b629684ac880714bc20143d5872a0f521ecc39507b10f4e1ca83d288670e5c21945478a52151a2a1c5290a8515162948544a03b11bc80e533b84664cea97fc37b25fd0ec61cc83b08d0314cc340530784aa4c1a973c53525cd4c5612b9314a6030dec9805311873e4c42964c23125914a5e3cc9296a5c717e497152bb8d4a4aea92fc39124bd4d7e11d8624a5270dcc949528b87264a2a923c37f248d489e2ce9226a4730dec91c42e786fe0b9a176c37f05d9105629b84148567095c15942b784ae0ada15ac2570569140e299850287cf0e741f3440f8a6e103a206c5370819104e29b841286430df41904447873e111a1abc37b06ad0d461bd8350869f0dec1a7428384aa0a0a13fc25504fd0a1612a82848573095c15c444f873e113a224c39f089109f612a827c87970e6c1e544b98a6a12e225bc535096d12d629a84b4a41303ac904520f86f6483a181c25906050aee12b82ba879b0e6c1e643c987360f221e2c39b07890f1e1cd83c6889b0e7c22644b18a6a12c2259c53509654d0632892108a1714cc28545078a66141a282c5330a09142629985088a9f14c42a7454d8a6215322a8c5310aa14c4e1cd9340a60b0e7c98252f584ae)) (q (ReplayFast.packedGroup 6 0x98cabac80110ba0e9a3f0c8330fc20622ab9c6990d9955c61bd837d2adf04a43528302a44f011c913461d90da1872407c003000a0a9c40782f2aadb191c16c882190421d8aab5c37b06fe5592ab4c37b06fe5052a34c04728d1559e2ce8824aacb028c1595563806e558609e9251117d557e2d680510779557601b813d24a20982aadc5ad25e555662579302aaaf12bc2db83caaaab1a4c08b8430aaa7168c24383b0a8d3168ca345551919a1ffaaa7c047104955362d183b0aa9716741d8554986fa0dfcaa3c05904f95436263950caa8b0dcc38288c6aa8720b442355418f2e4f6611793d8aa7f21443b14b3daa7e2cf46be841b16892cf620e8417167954fe5a38d7f0832368a9f9c03b07464fcc12f553d8ade0f24351553b84ae095417346a3888a12e234fc6a30d3d5236016933f291954e601b825aaa6f1e849c35535a47e0bac15682770b0154ce12081710c4a54c63b384b6aa5f09143d08624aa5b0814404552b82e206b2a94c077250a0982a93c04f006a01dc3de83a4a4570874a6f922aaa4b072c38e8506a9631e2ca58552381c603940165521837a06eca8fc08300fa00b2a8ec2412a371e742a85519a7420e2a1a3c1b10e0a0d1aa8bc79d0c7e1d1aa8ac6e30641544e3b4920305d55446118841928b5540636d81690631483e17586570ed2483aa0dc36b053e506aa7fc24301ce53fca80923eaa1f14740ef550d82ce1b54255550b8ba24552a84c2ef2a0f1aa418655058b2e0ea2a81c72b0e52468a41ac835118153fe19194feaa031da41c654ff865e028c12b80e704860e343b2876905d615fc955803d00b24c1c016856d018a0ae40e194fd85f60d4aa7dc47d09714a5605182572529374e28b85151ba553e66d28b5f96be36a2a7bc41718354e5e11381b30a224e5c2a354f582ca53ce36b83189b87131c2668dc2a9e32eeca77d2ed1b25536ea6d8bbe97cb143c28e8be4a9db185c39d54eb82f612e29ffc22d27fd53a6116818ca9cf53946cb84cf176d539626184c5177d538e36a86f4a9c30594a6b54df824e048c10e54dd89963632a6dc4c917695366009801b011d535e3c8822d099e4ffaa6ac37b037e0872a69c1bf06a953465a48da908363602a36c4db104948560e083e10a1136fe3b287170e3648542c044a9841a0ecc20384a9084a14126ddc15103592d8e15b865528d92d7e20b8d8096a32d446f18b63083236fa5a8cb51083a106c6dd4b5196be105c5a854c981865322a67c65d01e6104aa64d4c928a62d246d4841d1b494e7614f83590e1606dc9ce8349107320e442454cd8146206630082b6902b191c1ac829f058e205440c881b109a0b6c0f793a2a993030ca6454cb84664e72a64d4530f3618d492494c79b4a2d2420c8d8091cf08bc96687971036211c1c545eb918e239a2f4c5e90ac617aaa62c0d9044610649689420a8af1e541189456a98703bc13c82ea828f051c0aa802c8fe31fc40804183846214a408187c524421edc45d81830a95530601e80cea97f10d425a532f8a5213140b3932f0a954ae632e92b8a97b0b941098320a9771c0c39b54b9807e022aa59c519045a52caa5bc17b096d2076472881ca96b05c425b54b3899652c62a393690e6952be41a8762a95b113c24b54ab84ea195aa54d33f05d55296a5284350ede141aa53c39f073a141295cc0f305d505b60df81e882d705b40b580c92571529621a8505096a0f8c90f54a3a4824bd49bc54a187c60724284549b87ba526aa4fc1690db64be2a4ec1c50439526e3b2876929331424a4bc20d101152569e681dea9271f7c3f154918086024aa47c043019d5236155923ea91706cc27e5489841a1422a43c7ad1185521621a9256a907170c03283caa90310d41e5537981e64de2a3fc7ad10ad51f63ba8746a8f7132c99d53eba7d60e2aa1cc37b287151e601f932b005951de9b48546a8eb3ee4857828920b951ce106810aa8e30d94a2f546f8fbe212c1c5546d8c1220229d7c711275d51ae31b867c9f7b3ef4859828920c11f761108135031e1f740ed5355844e132c09a9355264151a62468824a72308cc9c853cf856e0acc30493cea8cf03443db4fcb898a059c2a584a9113222e27c6cfcb1f020a2c7c65465a5ea0fc2a31c13503b5518645288b6a8bf48340ef945d8fd2213aa2dc0d9020151669f983a8a8af191406c92f0a8ab451c1629046a8a71e749de52918f424a42a28c6512819507e9e982a9071a0804102941ea89f09e4180802ca89b1e8c96352b7817a4adaa0cc1b12831512e0dd81bd005951260e1821ca8330d8ca0c544782ca0632965c24325951fc691087f091cf239c33754458a964d569aa818ea8871d9c3b78746a8831e74a1fc7130e8d50f614f90c6a8771b743c154398e2e0d4c34fc69f0f0550de11c94358f460e32a19c64b05b550c62eb942f8f5a1feaa16c84f0fe722f42a547b58f6a1fcaa15c05b011550a621a85070ede12d2a13c0d70c8e4bc2a12c369070d4f7e1b193dea847035c08054218a3a1e2c2a453d385521d943b48355041a4f4aa0fd3d3283b1dc41aa541b836250663828348a82f1e842a854158c020ad2a09c5a3104948ce29a9232a8231e849de540f8f1a502aa06c7a30cfd502e9068737029b23944244143829a050c01653958f364e52a04c29f0691501e9a083dd01e203b4282843d0059) (q (ReplayFast.packedGroup 6 0x53bab06c059011d582e08f844eac0f14d42999606ac131a649825607823e1122b02c39f2575580e18782f0ac03016c1e355ff8f161ceaafec79d26bd308e614850f184557ee38e81cb06a92e8e1b483631745001e2c988f311ee208c42e80070751502e3c68703281557e629485190d5e351499186f4a9ef53dc60855f789020ec293dc79b24f557d6a3f85d4aaf3161cabc48918fae224409e84c7086157ce029826cabe316e4ae855ef91121f42af6c7710a0520a64488828abd71ddc33b55e98862002c1de55e78dde1342af2c7110a05578e15b856d050157860d481990439576e2d6805107755756219959511a1574618d8282ab7716b42eb55ab827a10c40bf95a98936138aad3c6c70e8553ae37294ea9083098c1b688410ff955d608b82f32aea098aad2c037067204441538811101a209c3fc82f30ab2098aad0d36d0751541601d9504ab133bdc37a557590461fe29d6d3ad04c1517e112945e9dfb165c01d8efca46f045c91b55298b2e00ec13154598b2e493e01d9458a46f1a4c2194f0f9e1e3a72918d58f119509a6004824f06f60dfc13582690fea1ea42f6809505753c3e7268f0f1d453d1e0c380769e8700341794f0f8076165c78788011e5321747894f198666139a789c59700760e9a787c263057a0afcab58e8a9dfb0af4a2c4ef790a22412778c2f310561fd2773c22b07153aa63c986f5120a21441c54e918f260e2a736c3691959390e2ba86cc9c3f13ac219436f86de393270ac5af26c9384e912826c86df0dbc2cb8595060e3c3a30fc5f30c3d383e14482609c03013c144952886df3a8c1828e0106dd382614c837d06f206ac19a436f9c4e0dbc1838ed686df00ecab88e0904c63ae46f6836e9c130af4ab58e8b057e3a721b7c68908ca044c1cb8009049e0dbc3fc88010ffe22243eb88cd086210cc92d813d0d721aec26386d502ce1c0c28b81b304421e1c37c924f1206013c42281ff0f52025c27f4e019d4600ec004828b1c250026ad580091c9a380401d95d29c03380491b8e4d2baa162c77888be9c03002472695d50b1638047a1825d0ff220043d5885d1dee0fbc1d38efc9c033934aea858b1d523804019825f0ff220043fd87ab0f821eb446b4e0180123934aea858b1c0200dc7078ef71c1221aa707ce0f1cda0df41bf8ee71c3e390c02c95bb0ade0a12700d5d5001239342c5825f100221741d395d291af16b402885d500ea106c1dd40099c9a57542c58e6d2b120df41bf95ab1e2656840048059050a15b4ad38eb31c0217cc74895df11ae3826401825c9c0357543358e4d0b163cfa004d5ab1e26183400495a11c9a57542c583eb1c120b0475195a51c01382630680091c9a57542c5825f2aea38547044f139c9a57542c58e6d2b123ca478c8f130cd617c479f82bd058256147484f3f84ba3ce693b861e9e533934aea858b1d66577c46b880304ba183472695a91cd9383e72695d50b1609349188e0f2bb601141f58ea9072616b4ad5825f0ff21ff43fd886d0f5a5744aef8f291e7e17c491e87f70e521a4c7a38f390b46120441255d1aba2383aad5d5d51c9a39b4143828f2b55577e2d695dd8cd61752aedd2371c1d56be03a91b50ba948de1d092371c993bc6400885d074e3a8a707ce0f1d453856aea8e6d2b123bc42d68e4d0b160a3c028825f0ff220043fd87ab0f821eb41dd80750baa106c77e4e0f9c1e48c470a55abaa92380aabace4d2baa162caba4e159c9a57542c595751c9a57542c582629c1f48c47368ea31c1e55241438e4d2baa162c709d5a3074d383e9188ea31cda0af4ac28e4d2baa162cac483a710aa2184ad58e0f1c020b0470f83ed1c26385404e85f907ea0f5aad5c85f100648c472695d5051e22fa918ce4d007648c47518e4d007648de73683ef07d656a4ae952319c9a00cc01d95d50b1639b491b8ef710d6200c12e82872a920fbc7044ef79cda575472680332b5600ec000958907de3bc41f68ef724623bf291bce6d2b5e002672680330076575473695891c12383c70f83eb1c2a0024709523187ea0eea407c339101d00261fa8009246e48c2754ce6d2b123aa2aecc5ad0ba9575e91b83d6abab3b2c736837d06fe0a5497d55d39d4657461f78ed0a50b4a14a9c55cf8d324bf2ae6c59b090e2092ae5c72f2b0557269fa83a6ab8f1ef41d455c5806a0ea43de8074ab8755d412f48678f62219aac2c37b06fa0dfc15a9585056557063e095b2ab7f20bc3f1487990f2226aadec1170f5156ee1bd837d023a0c0aadcc16729c656de9258188ab6b11e49a355b380a201daad8c699023e121497e55af85265522ad2d5a504c156b605182baab5756241be837f0b4e16b414280591c1d56a63ba837b0efe0df41bf82bd2b4e15b4305828500360acaad3c37b06fe0af416082b51d155696400885d120d568e42f8803117d56861bd837f2b3f182405782baab3b00cc45f491daaa22472acdd4870bad5666a1785d4ab2f17e41eb47f38fe620caac6c5872b1956564478866ab27162ca1888beab234a1412f558f8a5e03840ff556182225582ac6c68b2af1562e3ba820f0902141aac4c37d06fe561e2e18065050956162b6801b0509560e2c8826324ee48f2abbc597007655daac0c14f09cd5166a2c8262876f16b41db557f895e55f602d83caaaf702742fc83d8aaf31bbc23886b8aaef) (ReplayFast.packedGroup 6 0x12ec2778e751cb204b41fe8dff035a061c5dd94e5176d396629a85371c56589c1f58e7d1cf212746bc853d87ea39ea277c53f097611242c48e251e4238ac725824d09de39f4b03848508a23a0472c853c89df0e4c24e8455075221543d5888909de1fdc34486931d120c247384f219e423a027b6c5350a66044c0888e7d2c0a39c2790ce250a7e16246e183a910be1f6442a87ab089214c429a85331e4236446c983bd0a22002c0248051182a04e46ff80c9018605fc0454f218a7e16246e185310a6a14cc24e8e7d073e4aec738811125da4c72712c03b1c950ff61fe8deb87d639e21fec53f1bd63a041fe8e251d110ff637783fc9c4b0fac73c85350a66168c74095f71c4a39f272cce890dde39fa712c49d09d636426e1c4512652370a6f7c8691001370e2288dc32c1237bc7b684711eb537be23b846b1ec5370e6e1846b08be3d2a6e1cf4f08b23d6a5e2c17f09c914fe29a85371d5a4c4c73744f188fa582224fc4650d7111262d685af0b4e14fcb2b8bc5093e59dc73b85a92cf211242788e2a8b5306ac0209652889316b42d78def2ca214fcb2b8bc5093e370c2d585a90aaa157429a85270a6600c472c92730ff220043ff88890fae233471284492cf538960898465086204f421986b90d76059c3768703280937be5e2849f0b5a16bc29f9657179b121c9944bc58b5a16bc5e68bc508a211e423196512c1259ea5e2cbcd0b5a16bc29f85ab0aaa157429a8537178a59446f793132c0259e471283071ce137be5e680390aaa16b42d7853f178a59441d48855104616ac2ae85a71cee37bcb3a96791c4a0c1c76f4e2580720ea442a88891046595c298853502224c74178817f03020c64270883308fa2274b3d84ad086137be187831b1dbe04441784bc5979a00e45e28e589b8714d429b8def262637aa5e2c5550aba2f125e6c5ad0b5e14fcb2b85550aba38ac72c9637261200ecb3d965108c22f169a583a90b964fd23e8d55104c114fe29f85ad0b5e1f44b2886ef2cfa2f347158e59178a0ccc0ab81a119060a3cb3c4bcd8a7e16b42d787d12ca21bbc25d85a7025a370c5e2c531179a2f147904dc3842e08240d68333064e58049838e768a7f16b42d785a70a7e061c71296792c0239dc14980592ba114fe2d785ad0fa259f46e196510dde38ac29f8f209c4b16b42d787d12ca21bbcb3e85550aba1ae447988230b4e061cb3c96011cee3b7cb3a81112c051f46b3e85ad0b5e15542ae85a70a6a14cc3e8967b073e4aecb35960909021a64712849f089e00e4086801d07524c749618855030e39dc7088edf10465a1ab3fc03702791f46b3f84252cfa16b42d785550aba169c10b821106160c1c72c8e25025600dc0899685027a1f443ea88230ffe098414796792c0239dc76f9687ac0659d2b42c3990efa086c0c396792c02010473b8255052601649e4802d014648fab3fd67f084a12ecb41c30b092159fe24f967d2cfe59a2b40c86d0c3559fe2aa81131b864c72b3ec5ad0b5e59fcb3e9650acff11a4790567d88a216b42d796092cf6114c790567b8a6a14dc73e93131e3559e629a85371c224c4c6ff56778a6a14dc1e2559d851e5672b3ac293260d59ce91287baace30c147154e598a6a14dc72c564d81460ada79ecf3d2c9a3c72b37c7c310d54c260d29308acdb13acb26530989164c22ae4c03b2b9159ae2429606acd30c2c71556678a6614dc05283e69e5b14dc7aa8f3b1e5a3c6c33583f51afd599608b86931de158e66f296391b8151fe3f58762a5e751fc9795431a862097ab31c3f52c7959862d7804f051a09b2937c58b24dd597e30082b89cb316bc2d68e4b2626396248ac39708c22452b2ec2330f320e2c94d933aacb706ac2724e258a6a14dc2d785ad1c4a4c4c71a5659983a14446d2564d8a6614dc1fa8d7aabd314d4299844988f6112229fc4510a7b14c429a85331b3e36946cb8d8d29ca14440a88c1c89e31224b2644ef8abe156caf4442b88560ed43d4449f8a6a14dc2d785ad1cea4c4c77a43fd8a6214d429385330a6e36046d28d9f1b2e0ff41fd853f0a7a13c427784a1093e4be2b2bc5350a6e39fc9898f1cacab00fc0d0965385265832b28c5350a6e3a249898f26ac1714d4299960aac9f0694272564d834a4c22b25c0472c9316844124f218a6a14dc2d785ad1d024c4c79056478c021902b22c4eb246d590e6ce84171af5590629885352c7f364c6e2c4171b29370e6e185310a6a37142628dd09b8714c429a84cf1b8558f602985b1077558ee3448bc924b558e620b8daaac6f11fcb0356358d161aeab19c167045a13143c593570a8d58c62f8888d111e21c442d83d900060eaab17c10d263958b63ec8138ac5713ac3948dcca60b13ac3948da08893112498280150ace2092b14c4812c11580629a85372c011ec63d8885aac4f120cb035625822604e2b11c47b0761588629985372c3f02bc30483e6874b1f5442d83a48947129425183fd07f64be206fc01b019d037606e80df0f5158760a68732ac3714d42999604ac3314d42998537078a0f1c2b6801b07cd585e144952697934d0c35d4bc5841208442998bc90a2214345ba8bc502b607a2a19c0e128655856b028496913f227c42b538d8f2e1914117841b271a0e2a9bed37d0ce1584e3cb8384a71b4e344265611829a1cd2b07d59100f553be2988535099e)))) (q (q (ReplayFast.packedGroup 6 0x3bdc37c4bc3809e59423d7c7af179613245e147af899e13346e741b983721ebaa6dd4dd29b558260189608a04f40547969026ad0f016402b8320ad0b1e4411684cf0a95037e00880de971b2e3c2618b8c99b7133c2638cda99bb2e4467284c519b959f626393beacf706ac0cb84b6a85b08cca16567989aa0f12b15c0132c55571602895c4acef131c9455543a9ea550c90656738f560ef2b38c0311efd21a64038869251559b605182e4acd34d5c2a5542d8f3250b4a6551b5a36a01d2b33c70b26c1599601180ceacaf1b5c37c5651806a59429b2d36524bd594e02d91ae999f1064667565180ea1ef44835641a646152ab1dc1bf06a5311e07382e4987730f4623835d187558de073962f846e042ab15c01b0115582602796612ce601d2b03cc6506c2315ab01c05b079157e6345811105e557d6afa83a6abef31941b58bd48fdf04443f755e984020d4aad3c7710ed2569aae8c5670ac60c6cae8801d060501c60198070abbf0e5cb324f3f8b223cfaabac6932ae956e626395b8a91b54eca465535a5de54d2a22c22d288936fe3b88dbea65f08b4997544f84b2513a79bc22f1e6d15162868544abbb1614aee53098f0e4c229f9c59727e5558601b9560a9db1e24a7654578836515aa87c2272a1d52ce3c594b2a7b708bc9ed48978986225a932d54924c9563e236940492f3089c4bc4e59846239626f5c5111bd5556e01b82608943117c250527b86f649eaaacc5852bbd54f61bb958e9ba714446e954dd899e5372a89c0ef2a2554ce1179422a7330dac9cc53dd84624f729bfc51526fd35162948d44a4df00cc93755178b4657da351c6dd0d45539626c9532868f0d8c1a354cd88fe5562a5bc7132a2d52761129424a843089ca1049098486242247ac24d11e951ee16594cca43303a49754e858a6648621fec3fd1d0951c6a38947b14da0d6c4de547b86ba0da44cc5471949a2a141b1899ca8c31624483524f8b2e11d49274c8188ca3202a02c59307514fd632b82b2a72f1434a3d534b8dca52da989c5b30b6a1e0a984c4c92bf14b2636b8316a5870aa4afd52bb8146027c91f4b439b362d0c20c8d7aa4e7070428352538476153a6ddc2351b75408e1f383f09edb1c540e084410a0d3da600e81752a793d6e14c80909e9f16ec1e44f418efe1ddc29a8179096e3cf602f821c9e6f0e0c95a890e9e6708dc072821c9e5b11cc23c90229e4304445e64e978b5e09b2740c30503d101c6144959100e139fe00482891c0539ee29b80e90439377e115818892f314442a3497792ee25e42c04aff844a08bc1158afe95df130c6ef48ad915a223256ccad9098a2bba73cc6550b0139ce1ee8e71a936154410082050a12398e3b888089cb3035c20e92d12591392e113879928e1246e3cc891a9c4b036420d86450805387e05182b89c3b1da43b887409c0f08f448c951f1be714cca4e4deb836637aa2a2c4bd122e51842a24df1844e07726f5c22703bd377e3c894e29b8723044289296990300dcb1d4c779e6e588474b47ef8d160bc2278c5310a66366c60b851d1b4104e609c96290a7e13c41f5877d0ed614d429b85c707de19dc3f78f411e9e3ccc7b4866b07ea12746da47ef8fde1df43b585c70cee0ecc29a85371e5a12742758d792c823caa3f7c5350a661fbc24e8d908fdf1df43b585c70cee14c42998f551e7619ac29d8dde89e313c409c8f5b07d63cbcb148f4b09d614fc1d983eb1e7a3cba250c1131c3d04e609c9668876b1274aaa4139860e04e47538dc30b124c7408683b507a3044c0888ee2876b14d42998699089d04e61fe813900b23a9c6e184f10a7e162401c83a910ae1eb429a8533076a1a6422780151d8605fca77808f050e556a1dac3b50a7e0f4424e8ebc87a314c429a8d930a6a133c6cb41399d4e370c278858900720ea442f88030fb204b4298853502720f4425083b5092236142628d888943128470c92731cc5128629986990a6a113c0868187027e075c70343d1827213c47ad81871c390ed62788ec2827304b42788209042e06b429f8ea71b86162401c83a910be1f0c3ec88550a6214d42998537176e2ed45dc8bb3177625ac63b8c810272044ca728f4a82730ed41c98527027203743d4822703660f442508df31c323d2c03984a508321fc2250c527094212746f887ef09f5320629985350d3258bc2274c77825a14d42998511092204e434c810d089d2f3601b925304c113c62788bcd1d4d308e63b8c7f082e320247ecc23184914f644a88fc89e314f42788ebc8a7b14f42c48dc30072044c1d4885f0fb204fc76481d71d412d5e3c8939689df36c46e7841916ad0ff61fe8e7f09de38acb1b8e7d1bd64c24744845d1d0137ae1fe8e7f09de38ac72596371cfa162c126853f072611246f58e890d12396473a8e250752215444487f71d0217b4b338e792ce259147384e599d1258dc73e87730ed614cc24483eb07de39e47408e870e8258aa6f5c3fd1cfe13bc29ed3091c5513be7408dc30a7e37ac73a8e250b120ea442a888910c213bc73e8f6d1cb239e427584330abe14f41e94e599b8637ac73a8e250b120ea442c886d07da599c73d8e870bda19ac30d872f1ce537ae2778e7d1d0214fc73d966d1bd52f161fa84eb1af513be6e183fd1cfe57a473a85892bd239d429a8f6d0a622f1498e43fd8a7e085c29885350412) (q (ReplayFast.packedGroup 6 0x5e6e38181b30a2e13f2b53c77103865a9c1ab4d4d85520b3261bc4bb2f35300661b835d06d2300261bcc3706b63532b83c6fb09ae5c1ab20c7910986590457757a98d5e132428c94b0af4f10646a757a59dee1bdabd1c08b05355e86029826eaf3f106467c529d8f0e133c94e579d825a0622418c81f10615e6e67b94e6af330c7414d4b0986ba0da458457979dee538abcac7710ed25dda585c22b04422c2abc9c2330a955e464728730af1f5a9c016531b8ee24c6c31b95a726495e36094844caf171b5cb4457898b2e570abc3c03d01155e161008550af070f0403357818ce65d3aac8d59100ed53760bf94db29ba13346c4577f859a0e3405182012edd343e2628d0e9a1b133c2638d0cadb75b6c5dd56a78efe1df409096a6ad2b071cb4a577d899e2a5ab8ec5730af2197a6b8c793241934be1cd971c9813302469783631ae15dee1ad8d42aef3047c0af57778d921d12bbac35d17ed0f362dd83ccae3b0e74b8e977381d2103a6b6c7910f2635b2b44c7932d115dc60728066aedf1dc41a99762a51300cc944576d80c25d0a85bc051009e42dabb5c233044e08b45b75769ac0a124abb3c4cd098e3612bb2cbb5176e12fc5df57638c060aeabb0c5110a36361abafd34b29cd58262cd970c9ae71674b864d318b760f12605cd7318160d8c69854f18eee12e4b04839f1cf1539ea7394f09a3f059c0b28d1ea6371b0498d4cf7adf633dab7ac2032de95d765d6822118115d6e5528a9909862a42bacc7930f2e36a2babcd531ab612fc6a85755898633f2ba9c4c31aa55d462d985bd05355d3e2cc970caca3163cb28571d8ae25c72ba1c77f0ee21df43b49742ae9b028404f821cae970114067574980be0f22b3dd6032cf55d1e2848c6cae8b02ac10e57439ad20a12ba0c4bb296a5cfe6d484c31b295cf61779292a8e70804a3954fba9f61392a6ed4dd1b495cee1068356a9671c141b094b2ae731334b92573782c20c82b33c5292cce25e2a87c39f2a4a2ba2957c51d255e543a3dcc7b911f15cd644e884ead2f0d9409a85152d2d56deadb86f8addf1e1c11084cd026a1abcb9156db882e2ecab04d6ef097152ae2be857b05fe0bf4a55802c8fe708b4b6d88b911fe133c3c881650fe65824a7057338d825c42b98c6c10d4d52f612b825504b252f2b97c9f313e21602b96c87b109d490e9219656ae57171cb2b5729846210642a55727844a0da41c38ef72e115a5e110969724195c9609a822b06d2147c1c396979096213c3ef87e92d2d5c8e0b286d72db95c86b638be2ae3f071c15b56f58426042ab77d6ef096d5aa621b84b4972318d43a0474f8e9e2e44b548ce48e9f1d3cb7a8cd2a6af05949ab571d8aee197ab8dc2532bbd5c663b887690e8d5c5e1e494ea887710ec1ee8502ae2b17ec32057138c065932991d3230ded5c463b887690e895a5eb4b8188ae1f16cc2f1570d8b66178273cc6591cf11bee26b86fa89f313e4200570b85fa0d4ab84c7870d5e1bd2b83d6fb0b015c163bf877d0232057ab81ccc91712133465f5701837e4c024fdc39f073627eca7589eaadff010c0af56fd896a12c40bc83c8adf70e7c1cd84b0ac135824b2b56f984b20e7c3528580adef331420b8cbcadeb1d3cb548b8a9413281c5048580ade700f40475357899608b409a935726415bc61708320addf10dc27356ed84ae09546234cf7a43e12da3a7c4cd09922e3a37dc43725cd1bde37d874f0ded33c66788cf6add71abc39a56e9814e0adab73c20b097149c693894e8a79b1c0c0d98735279a0772678ccf50d5e33c29f6c16727d95b9647f94e30dea1b5c62956e386ce0e1a9e4c4e52792139ab70c47b09714f2621a94eaa6b34f249ac5309845a4c24357875529655b7e09a81e0adbb56dc37a56db899e5b663c8854aabff05ec190547784421e1c28e84cf28ee57fab30c1690955195eb308656ad6f1424b5b5609ac1259a2b6bc06905352c9e20e8417164d5b561168229163d4abe957854699231e4464856d380a2557cb378074ada3016c20756cf8f1614642a356cd85ea0c32b65c2010a0d5b26938818cad8f14741b49316ad8b04b424b53ff82ca4ffab61c4d50c495b0617a9300ad7f082c19052c982ca4b229c5c35f27155af62848503038a4bf2b5dc7912d695ae636a84acad6f4c4497356b5845a1fcab59c7950a955a66b4c87da8fe753d426787f2ad6316b4ac956af80760ea28dac051236a5762b56c11902f95aae2678d5aad53132c2678cd6ac1f00ccb075493a92606222d2c6cb0b495a9e092821ca49b1b5c0b2924cad4b1c8c46356a389ce10d427256a18396070c226524b831a492c37a569f80760982709ce130ff15a7600e808aad37106c59255c38076570a7ccc03300763e6230ec61d0ff957ce2d895f2a48b4914a804cdb99b63372b4cc82d06312296452884883d7105c62141e383665254a5d41e183c207ac0f1547f806e097a0c7c52928fe543a0c5c18f03da062ab4bc1f303b921a623c945884db16c4029886904d95a560e1920a96431e4c9f64b1b96422c6cb49c417163d5a460308282a7db08ac9f645a5875a1692b47c04101152f3e02b84b88f5f1ebc5e78dd50996378ab46c06505011ef63de807aad172ef4b36cda9099e368ab30c0eb2cd920162d79661100a1752aa1c7930456550a6b1cd63083235b2b44d20d1797) (ReplayFast.packedGroup 6 0x34dc11997d32189608e20b8a9cad0f4b2ca55865f0eee0cd43b887690e8a0c1cb4396f2b043016c7a757d3a9f21744be9581f832e08728cfd04728b2445a856d19f215a0a2c82d581da096455414590a09547197c0d58aa2b0375b84c0b4383831a4e0c1c1581980b25fdaae4c20b0a0d4c66056850103994a662cb95c883d707ac62250858b2600e423c9084a16342c494c9318b02f43048865813b0263ffc2398fecb02711dc23a9122adcb411c8a2828b213d430681f828b212d40c628d851519153e463c9838b2dca212a5d3cf9120620a3c14490c08b7b16f413f4b75974e2dd2be9d8132f8d5bde626835b17a14316be997c6a1170bd497f5033adee331a7e8c58b00a24a1a7e6c30706413e3e7e68f8f05163e0a7c9d16118833ebc147905083d707ac6204f879f0e431484582891fa13e1e8198f8705163e4a819c28f206560566338c6f082e31c2c09c8f12f65604662f8c3f06ca2f5ac07d7d3274560261199808b01b1b24273580b88e60ea2c04c22718095b6eb6d8bbcafa723c4be05597813a565a9a4ccb317c60d6c6554fcf802e5f4a7c8cf911f0a0a2c7e75085a6920e9a818d085051a40c2c03c2570599601613c8334b0075ff419a508d8b264232819d033051a422ac00c11308c64c72bffd4591f3d5ff618d830caff716548b257f98b1e162484551c98b1616442cb91c8afef16f414057f5a2ca11e47fe57f38a761482bf8c7ab2cc55fbe2d797ed8516564abf5c47f2ef14a8695085950b2e448abf4c2892f955f9e3358faeafcb434c1609156afc7456423c8ff6afc3448c88d84711fd93e269b38fad1f123dea9b3d7e126ce40a2bf0c28f05124292ae2d0432b8a4102858d31908ca11e488c4f89851e0a2c7c4502b919a3eee34486ba9f1740ac7dd8f7d05163e2a815d0b120be0a3481550b185120a3c85843d783360f5abefcfaf1ef60b047ca539d9b1635dc20b8d88974b2eec5c48bab174a2e5c9ce8bb8afbb3ea485097538512412ab99d1470582433ab8ec1cb260153c618581ac8cbf197cb8c44458ba25d9a17fc581079600b417f844529e1197e31a94ab151a197a7c6cc4b18be31c461f881518b134deba98d5a951b16cc986465f8bf652ac30692cb0efe1dc43be87690c864ff431f863b018602d405f83ed2e225ccca3996f50d922a34bee823d269a039407396e91e9e34bcb8e865f06aa00b46b48145064e06b425d93371f1a53e4bda85d11a6e44ac1fa9138af6b368cbda8d58afbb139ca6d97cf266d2a3632e80e90cb234bc9a694db15195f6e1479286afb312fc6c957d7a1ae443415f904eafab447ca2c904eafa700a412c815f06195f46b7a9473021639ecba44071809e01c2be7cfa920960a3c8aa4a8dae5e2a342c055a789ce13740b884b898c71dc43b487432b4e1b049924c5b98c62f6c1ad8c5aaf9b3f1c83a8289217540b66398c6f098631aa69bcd4f1822360468d8d37044a17441ad978a9f1b40b47c6538592da30da85ecd571b4a368c85e8c18a66f31cc62f8c7118ce31bc3c98233270942f611285d12ed9196e32d972f25de2a3654b8a8d14e24cdc4cf507998e631a42648c6ea05b41e4146828f205941e683c828921795f2e0279286a95752acb8c528780664a1c13047bd920e00d43de578f84b25e3abc6c6a52f193dde01b8f76af93164413057bd8b1e4732bd2c6c90e815df68ff977caebb413c86b82c122c15b86b708c05195e0d7c69451ffa3fe436415f905096e72dccbae577da18e443c160903ea6fb1e549be56e1adc20d941ad8ca6adc32f841ac8bf69a77139cb7084e4907706cc0d88d3a903f20ec40f9432aebb5dacbae57678f265e941c5576584565d4636a9688ae9f5d94bb38d8d0982365ab98c23304562eeab82c233045625f2b53c22b044a2dc26f8c1b30a2237c2a6ecd572f7a3562a55d3fd29ba1974b53808729561ddcb7680850cb6580c0138c3701865e54015839902be139c7fb911b22a611d454754abad4e18fca6e96ed0c764bbc360808501ce5bb43bf87710efa1ddc05a8109241652aca6f86a6ad4f537407396ed0c764ff49a696f507da02d405f865d0eee5a9c1cf839b097230dc2729141224e44d41fa8a88ad4f5ccc97754dd8666030ca6e55c38b2e2f0a551d3fd2b8525b6551977d12d9570ebca84e6a9f7144454954f18ee21ddcb9854dda9e20a64a788107021218d405f80b507de51ec31d863f27fa17ec14394dd00fe34bc143877f0efa1ddcb8e8f4f186e482cb53811929be53ec24895c2a9f7139ca7d8496a9bb34bcbdd97952e0a139cae194dba9b653745dd55c3a2aa446c82591531fee434c2c495c308ea34e414f8cfaa9e318d41f6863b27fa17ecba883250cbe03a4207974f29e20a6abe3c79707155f1688d978920955f0e25b94e6af831e5c3375299a5323fd2bdfc11d02bd5ef620b8d4eaf775c7cbdd82591cf15eee17e971ea70b105c9c24831863220c416c57b98f2a4e12bdbc4cf1aad518e1109462af6b331c60d93371b155ece3cb866caf630f74207576d8f2e19b447893a2a9e35db4a789482ae3f4bfcb8f9300a9e309542de97430cbe0194a7844a78daa129abd7cc19099e2dc2bd6ccc5099e2e226a4cb89026a32fa5b9d76b045608945b94bfd9a920d741b48bfc9a9335241ad8c32af57139c21c84e4a9f7139c272817529f5))) (q (ReplayFast.packedGroup 6 0x1a44775891850e4a62477c75f03e207f43a9866d11de1f3407e536d88c24db2c38d8931ccd37de07b8df70092016c297852d0a5261cc210887d0f560ee472b4df781ee159c297852d0a526244236847908c237dcc39842110fa21fc3d58857258a00041dc8e571c46397ca668e609bef03dc2c1852f0a5237dcc3883a6b12303dc2c19890a6db0ea49b6842d8a5614b4344842c9bef00ec6fb98938b3239a2c48c52f0a521084c2e83a29bef00e4017856b0ad2149c6fb8e410212041c08c80b5005922b6295852d0d121174c4888ad0859624629585290e521174290588f814a00b2c45c03b0a5614a4c4583ab10b622bc78f988d8e521482c45c4731e3d622604f9887814a2022c42c52f0a5617c41e9588380ea1f0c44343b78a5e14b41db58818cd6107ac3fc11f005961f63d5955eb0f714a42978d7cb0f3080c25958778f421532c3ac051077161ce29785291e2661c6c2e8420b0c714bc294986285e31a4c17843d98be20f629eec51d06d24f72c34c06530d161bea96854eb0db09042a7586b8ed2104a900d201050961a62e183c8b0cf1b8425b40eb8ca6491c07582e68d4315b42b285e68d3b1a8434e8782b0cb1b743c186a1097141f6239846120f903ae07582b8b0c73c4cc2e841e9eb706ac7ad5861a35e16dcba48065248d617e2dc8282b0bb220442c46958d2e1a543c1585b852a4c9abcbc7932f2e0e2ac25c22306d6077a21dc7150875575638185130e614dd611192f09be305240ac933e8d1f03849ba454b86d237c2276c79904660e2c42588ff0daa1be442788bd0a9661240b3984b0daa1e64119852906e2105c333965d0716212c42387df1132231c6ef96b92a1a1a3c276811300a2575291dc84b109e226445e96b92e52576491d88d0b0b316642f047578eae1cca337c645083619bac29c22f30a5615e36a84c70df1615619985e8b0a7546408158518ca2613e3d0867eb09b01bcc25d4e927064a5ac24c1670daa1e4c1c5884b0fbe226447f8ddf2a1a119437a56b982ce131cb5c5847a7065f1a03dc79500f561163ad867080f708c420e854a80f301ec0008078b0870114ab35841a2b2457c2339122b07f16fc3c1583da6261782698d48305d61974698583baa7600b499f805905d560e612a82ecb06f08bc90652518a26109c8f848218a5e0ddc325882105b90406a8c810084c300dc1308137a4a204da9e0c22f278203f2721c59f1c861902c1ac39d073215dc2b4864107e160c6c13840cb05b1a642235821a22e450c23a8ff2afc715bc2f057e18c8e231a2bfc3330afd2a3654697e32fc115fe11d857f0a9d604e2b79748aa27126424886c3089d480ec09911d22be11e47fc502388ea44627c8cd771b1a2cfc6c58d5118d217449c6457f8356504496780c3047615443c284bb09b2514cc1084db064e15fc6398b1918d2317c357822f1f2115fe11d8327282203342a884d928a61da42f484db017203247c48255290615fcc16920300ba06fc0e08413204609fc91f92f52a261594300946d07e1408ea2980cd01720324a0885630ada60cca369022b05b3e2419380cd019260b4c18828307e260ce2b1856d0c8160c64128563305f0c9c141582d9f1209540a780b901920e7401681bb03d160ae046805500b6104aaa0c41b2a8160a61e298278796017c4045513857259340df9513028607a2c12c05b011960866ae8dab169631d46d68d99045e174436a8bcb97960e2ac0cd11d229a118c7fc57f98c7e1d22becc22306d6078abe9c7710eca19e2bdec6c90e915eee9029104af6b1dc43b2867caeb717742ef92acae8304e476753d18f2e4f441c241418226557209dc141000a04eab59c5b70bc95aa62cc856d0bc55a3614a85e897a70d745e94c5798b22f5c1ad8c5e986b2f54632836318ad30261ae8c3497fb2ff460456879b4e355c1b48c18ab1f486c7034c818b2a320244bc50d112d55b62cb97f8aa171834bde4b0b84522c2aa55c6dd2d5135b63c78d6ca7d3192c9f44f698dba3da2a52c0352b1d501e38893b88df71b7437d537d8b865a32351c1750d45485638c9214894714bc251522b873648aa215c39308553bc61298ef09123044c448533786ee55b27c6d4a729492f3ea5394069547016c5e744bd95463e346d284bd1b2d49969be96b299bb368c6ce85111835336e25c84e4971b337466d8b8ca17b3c4c2fc809d07ea0f5a17fc2ff2e312b6600a801d011d2b4e5698ad913092b4e85e897d098e2b4a85ec4cf098625da17fc63505fd42b614590a685ff0bfcb8c4f8d95461324bec4d2f8b6616742f24aa39b1236342618d84951b5f844f8c46d08de3ffa4cfc80b1095197e145929885ff18fc96582fe8cb7005c00f808e85ff196c32e863b0bf634bcbdd94ab0cbe606432c80c327fa2a8c546860d0efe190c69b90ad047a020c0cb807d1cf60fb405081af2ee60bfcb708f8d2dca42f44f88a71133e14ec72550adaf2a536a69bd6e12211196e06193fd0eee2a8ca55860d0cbe6084b438331296a196c85696e11a6d42b69fe87770cbe60845519687296a196cbad863b0bf61dc43b487450ee21b04183971f06a2095c977465b8c76197ca5587710ed21df4b43832724ca2a8c19880c327fa2a342fd860d0ee21da43219337215a5b843a297952f6a1b04183971f0cb6542c5524d378c861ddc81690bd2e82) (q (ReplayFast.packedGroup 6 0xee4711c4b51c43080c2a74e1b83fa1d9c2a64e0ba8ba48321eac79d0a990ee621681fd005e382c1ea854d0a9e1d9c3b48203073e14bc295852d1b2235ec5498437096e20241df83b887ab10b40fe8ed90a5615343ce83d49c1707f46fec2050a9d0ee61ef858083fb0ee4295852903fa366a6fcc40d081e1ddc443c213097107f644381fd11b60ee46fc852d0a5212bc6c94df9910e07f44454b918a5a14a46c948db881a103c3b894889117140c2828771292d221e2978529077235f22e9c1cb27cd0ee61dc889f03fa39c43e483b99db2236c017819b03fa13541dc88870ba62e44297888a972320242068205077e15443d085e0910f3b64017819b03fa135446d85d32e1a5e043308eaf1da6163471487291d8d0ee6293951b0ba608144438b91077220225c8c52f11eb14ac6bd488b9116360238ac7150e32160246dc19b0976135496788da91df194440448db9b1a1d740f8875317963542450c59508ba1cb47dd4885aafa51ca0fec52d0a5e07f41ee8d7903fa0f742978d8103fa0f740cd802f1db214bc4508f65110a174c6bb4885833610d44428f50914307f41ee88a130f522b63cd8b90914307f41ee852f09aa35dc293802f110e3b64297888b8d5e360a443d51b0f3a1c441038b91307907f625d852b113e10b426a84d903fa2ee40cd8ed90a560f546cf9453182e04d43ae81f103f61d4cadb41fd89aa07f2442c19b1db222b41f68f6e90fb03a4209480b8a56366a2e9cf6508e611dc784954f1c811346b8685e10b6e104a216c52b0a52366a1eacd871b421abc6cf43b98ca25c321dbc5b50dba1602138c66b1bf9066e2e983b7033619ac76c852f0a5209c41dc845108f63d342168e3111150ee61db8271033600bc2684271833619ac76c802f0a5e14a41dc8e21083e220c457827108a211dc41280471c450ee60178ed90772114423b83b11bf10ee676c8587033619ac3948271115e22c446f88f724e90ede76c819b07723c1c76c819b077222b477f83b70ba619ac297852907aa107c2b788872afe200c705959d1ca50ede76c819b077219ac2978529076e202c77943b7833619ac6fe852f0a52107c43e87ab076e0fac78a480b876e2194440841e8ba73b640cd83b90cd6161c017852f0a523b04377841f110621fc44288a111b6235447a85d308a211a42ad861b0e563ba4268c3b11c36388473243db808e120c41243b98b0e134c43f88571015066e76c8e6103363c2c1dc84731ecd0ee62c38f0b07723d7c1d188550f5622241db842d1e4623bc7a9419b9cc23aac75283ed1d5e14bc2948ed90b0e066c1d1885710fe107c330885b115e2154430802f0a56393c1e983db0bda3a543208e930e4214820cdc58708e611e42308f311c7e3d3472784d1076e3c7ca66856f0aea55fc74a8e1b1d26241c0cd83da89a314bc29584d09d573b047308ed90b0e0ee47524df9aa9e37e274ac52f0a56387cb2693a7248235ea746c045104939861f78ed29b6f14bc2968db69cbf17fc2c04e5791022192727c5870596393c1d3885510c20f6c7464e4f8076393a718c87f083d0f6e297852b013a17e41ed4e298be26214914861a9c4319ac2978529083e221c401959c9bfb14bc2949885083e148e43f886e805f00bc291859d0b42388433d866b1bf938862d08ed29bfb14bc29585291afe368c7398d9c9bef00740af48f58a5a14a4af34873880e5d22291c02f0b3a399c2d08f6f0b063b64297852b0a5201141f58f651e6a1ca4c42887310de2184457887f11b2148c210923d039e03dc15e82c101263a52017c02f1d490f5629785290cd622b420f8eff10fa220c3d588af076e09c4779847708d238c4a668f02805f3b641ea802e91df12bc44f83f107ba1f22269c52f0a5262021eac5830a5e14ac294880b10aa217c42b87ab10c2200c43f83b7083e134c1e783d507a6000c04a809d0abe393c47a88ef1d5523d615e952891df160c9b683b91d763b042b284af113e4e9c15c8e9308e64a642e892d8913f14ac2968d9090173c4c1d184731cc9134e755858307723abc760880b113e41f42698e5e913f00ec9b68eba901714ac29684af0f920f746c847c98a5e14b46bc44d3885a223c42d83a289a321943d5887110aa0f5400183a6877314b4294846d0dde0e8c44f84d0805f3b640178ecd0b320ee426947c788f204ea269c583120e38846fe803b25890ee642d88af0772388470d847304e10ee642a87ab0ace160c297852d006a4db41dc846d08e611e47ac8f4d1c7e5334c3a8f1e8773216c4578ed304e23b1a017c02f1db107f62958d86805f23bc2c1852f0a5a00bc024805b03fa0e8c42a885b0f5622bc1dc82711e3d07f6017805b009223bc297852d08e607f442a87ab0772622c72b41fd9e263992017c8ef1bee160c0fe88551e264b141d1925f005e11b4711808b034639820fec8ef1bee160c0fe803f011605fc0d187c70746134c42d47c788da1d7e2398f5889a722bc450852d0a52134c1388f5883fb07f472742718a5614a4c4641fd91de61ccc31803b1e26217c401927f10b622bc46687d9244a01a42c1875f0a5607dc0f881fd0a5203f43e487c50f8e202c417881b0fca61c416d88f50c2e4a647148479210a148435d81df0aba1a2c09f813b2592002c138829091eb3c4c42f880311ea38a2c38c2c12a5123bec38987330c6) (ReplayFast.packedGroup 6 0x23a626d986c90f31b5426381670836191406c840110f212aa336c8e90cd93cd60b796909e634d3c09d4f23987e2c940378b889e3f1b94aff4f158ade159c2f04f0bab822002783c2251e0e5f1a784c4bf0df13c1e42787cd045e516a07fd3a101fd3c0e0b295bf25913bfe0d8836303bd078e28b81e29df319441e084129de7036420d93d69dd314d4a1d4ed986460a0a769c56f0ace179a766c4352a493b1e3d086390cf93b0620d980e9d77071421e850483df08dc0f44105807e61fa07fc0ff03de0412757c78f1096213447f88eb308a1be2755c37502ca1fb2752c46b08d23ffa74ac207042a06b2749c20b06a539c63c681b30a2e517a734c0d92a810be636f82f90641399e14686f89ccb1c5cb854e63b0d24d2a40ec6170e0a0a7c399881d2599398615980a72e89397e03d841d25a5396e0c58e53845651ba178c11705e1393e2c5825c9c8b08acc244e41ad5a087271fc5730ad61782714c5892119388e08f84b48bc715b42b285e29c4315cc2b585e29c3715b42b285e09c27095cc1c4df586fe1e8432987829bb71dc41a94b03845608bc5814db9899e212c47f88990fbe08cc3a987912d72059cc2b8aef309a53a42c380512475137e24b84de9b6f14d429b83c49b6b0fbc33e4d5f87ea12746bc43d787ae3c4a3e8c5950fa23eea6a3c77d0ed619fa3abc78d0c2e1d5c9e84b9182261194549c6890865245e48b900308c2400248bc47908c645ba47ac1c502551f262c5828f24de50bcadd47a59c26097a3aec51d044e52c23a9c07b25365f1a204c1c1080f08ec0f442718a26245a0f8c5152915066e992867e805f14bc017819b11e900be297819b04e24b3c6a782711526066c017852f03e25044a298d470d9a167c6c08d7f08123b4a0f8c271080e1f2426c8a93033614bc3a9875d03e230423aec19b0a5e35da3a9c19b0a5e2eca0f8c02f03361aa43ae852f03e207ec3a987a51b011f260cd87c89527101c138819b0a5e14b426a8d78878b16dc1e2489f87aa168c2a78201113e1d6634c84810d99101e0cd852f0a5635ec1388553033614bc1ea875915260804120889f080e10d46bb8d831a9e3604b9c8bb29527153c1384759833614bc13892531821101e13883d50aa6066c01786a90eb214bc0f887530a5a357c6dc83690a9a36dc3d084071b69227e28387650a99222e0e48e28910f00f4c4747a5826a1334b6e442d846a06b2138d87b033709c4a4d819a880f1024b0e8d7084e314ac2948d9b0a5614b46c8819b0f4214ac6ce819b0f4a10b401786a90eba14ac3a9827109761bd448288511aaa07c43a9838a84e3066c3d2842d080e00bc2958d55110e168c2cf840904e21b2c6c34409805e1aa43ae81f10ea619ac2044887833614ac54987672df6101c3b4986f0a9e0f7c10284d30b01202e122854e885b14ac6cf44078a56101c6cf819b085a00bc40584070f4a12ec2958d550eba1d4c35486f5120a21440f8838a9017101c405889e829b1cd40a68d709017066c216802f0d321d9c711442d885a101e017869903361da43b283dd081a101c40443b9910e104a0cdc52903360ee4405419b97220ee40cd852907ba222c21a8d889baf0f74a4c4b9187722e42615d539006e044497043b98772153426a819b0a560f967398d86877339cc44f419b87ca066c228802f0a5614b42948dd71c360ee46158d470d9a168c2cf83dd07e1351e34b869924e50ee629685291bba1144293851f1bea351c328869507721b326a3c52d0a5214ac6eb875903ee07c46ed8ddd0d524ea46a38363292a4ba270dc19b005e14ac294852d1bae1c4422883dd2d7a1a64445487f83961c741a9475f9226214490643e59ce60f92205c5b72af90f9644f819b87ca14ac294819b1b350ee62cf859b0ced066e0cd82050c4a12ec26c83e5077110261c584059dee1bca1f2c19b0432149c01784050d2a08341ee8e73275e114401786cd0b3e166c33b802f0b36167c2d185291b4a368c1f28f0b1ede39a42e8929887cb00bc2cd85a30cd60f9478444058336102c20488da83371d7c908875f03365ec42578405111521be2b5857d0d991d7e0cd842d09b212ec1dcc52b07722ee2285c59b0d990ee62958d9f005e1aa43ae81f103f61d4c1dc44d38cb20efc20943b9adba04d49de8c168337066c2a6842c84e311447858f5f08de115472293111ea507f61ce859f1cbd066e908819b07ba09c20cdc02f03fa1a643bb96fb0caa19640cd858084e300bc2d1859b07720f9477c82711e110f961f298851e6a396c335986287cb218442a886f10fe134c7898e66877300bc2cf8ed283fb1ddc70d84b5080a142a0cdc5291ce62a5a017c1fd07ca153401781fd07720f9472787671c42390476c852f0ebe35da017c1fd07720f9472787671c4239040cd802f1db214bc4128011008e153c10184b7235e38fc6bb4e219c4252fa727c52f0a5a35e4720c3e51ce60ee271fcf5d08e23902714c1c500591d7e3af846d08d23c1a3afc75f1e050f96297852907ca35f2220c4410dba5bf21f0c3e10a050f961dc81fd005e14a4714839f1722110454b8e791c7e0efc38a858107ca526271fce79081a104c1f2821330ce1602718c65105325c3a714c3b907ba222c1dc450b8416084c731850a880f0834203850a9c3712cc25882130eee104a1dcc42d0a5a14ac6c88e1b03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x128a3aec9770eba52c4116895889471e2c29c839b073a0e7c4bf9009200e38bc805900d0a3a5d144ac94a70a0608b40d7820b041a1dbc37e8771097210544d684a3134925fe354853912fe2af47fc4a6ba8b23f724bfc78b12ee0e6c1ce839f0ba6529c281820b0ede12e4535836312b226ec4bf89ac94d71e2c4bb8a6b12ce296c4bfc6d502ce08b4b6e430986d60d844cd41178a7225dc1ce839f30e6045c567830922e245a428e974506c2174c4cd497787320e7c25d8977202225fc578901d15992bc64bf84bb12ee404483d497f89760e6c1cf89770966080cb7d87670c4a40441cc897f15e21334ad0848f1d021b2457a4ec1a6ba29ca740c39f073212ec4bb9011073612cc10196fb0ece18944bf8af1099a56842478491061204b4354839d0ede140c10587210f0e3a0455e89b504420d4c9e6497792ee3b04c478a909d830e7c25d987495b719147604977897615ec2b485770ae262544bb900f1d022b6c2668ac2a01f12ec1cc839f201e4076b41848ea01f62544d685770ae215a42bd897700560e6400c839f1586057c09a901d2026114c807589592e2131c552589387360e7420b97731511623e55284bf151d41ee265907a959b2b344ba588d8e6261ee382870314bd28761b883770fce2872c38c6450c8e5f9655c95e7143956865668ac6a61703644a1507b8992261a839c33106ba29ca81cd5e7142d2b5e54495e71425251656b944d1289407e1448f9aa03708940d981dca02f1c0c3c68734a0230e6c1cf96d8911b5f94825482b84221e0a08bd87130e60af4013857707320e741cf901120e641ec83f81170d2613ac985843311262234415887105e655ec19b82b920714046808839f22a6116c8a55011a2a661ec1cf914b0076165cad04acf87320e741cf90110922405c80d901f09d6116c56755a1ab425912b4fc5972d3d622ea4e9885866229cac40c7b1074540ae81588deb0ff06fc1a7587b873a44d2c3ac39930e92b3e1ce839f158a57fca5395b70a062b3c10087650c4a5c2ac3ac157092161cec389577209561c61cc911ab0df00cc2c88f3904bd1e962d887a4b0c71f9c5095753b0fa21524e8d04b0732446c2cb8fa907362744143912700a20e7c8a58325065e0ccc94393f9154a28c4539897108c2118c3c9822f2e4527462b489d120965d4c14790a1264e4552bd0c5b12f416116a758ada9497292ca758adcae9310649a28a8894c714742878a62a83f0dd41bb8a0ca68b0e6c1ce95c09f1705c47c54abdae8a2af44df47e78fce53fc53947cf8f1e036420d86450ba21f3a911c32314e5258e1918962a41f0e6c1cf85290a5a14bc55c897315621364b6c4f8b87360e7c26c84b294a30e741cf8a510ba62a5251fca3f29d62b5249bc93729d625123f3c7e71279298e49495b7128d1f9e5398a630fcd3e1e7c38af10f2a2be27c3c78f0f222bb277fd2232a213b667c38ba70e5e3e2a740c399073e056c24849df93be2b8c576850f174d298e19780210ae23b640668027241e083411c8577268a3a043b4920705720b9a3f3ca73004e00640679845259e26841cc839d0fce298c55e863f07e12af6ba48af494c729cc0138019019e4b3caf38abd22851f9eaf38abd283e5d1411187e71dfe298ca628a548fcf088c3f387e5244222dca10945b15712af61cc839d07e218e455e8aed08362ae255ec419083a2af2c2ec99729d626b2c22c39d073e529c281820130731d941c657498a222ba29efd3df28414f365708a6306c64f32ba2d7450a2e14745705745936a143c4d8570bae16147c28e8ac6ae1726a428c89b4adb305c425956c982b6125ab56d411004e0e6400c839d07e218e406756ab8d92123aaffc39d073e5792af3c65d07360e740798414a3ef082c10181e8a3db0e641cf90eaa37b0e6c1ce8651082943ae8f691bd08c247da3a5d0eb0e96421a875c2bf058a43aaae0c651081956fea0889a0ab6f0704a5353f1aa224fc4a19558fa82255fe0669834959b133c566556d87360e7c0b28167146d40ee079903aaa8308d40a781e8946f28dca758ac2a99b06ec0a481e8a9331abca4bc4cd2e45525611c81e8906b08b494e88352591522e90992b8a91308d4a6a546fad562eaaa2ec35d2f5120e6a0c88392939512695c8f4f05d550ee2379458a85f167c60553e7b0ba108a9f1c69d08994f5e2db932ca7a30bd419053a1895e125a9b6c4d90aa54d4626b92e6a69f020cac752e9815a0f9a2fdc5fb0bfa1e0a8b7c4cf02ca53a2846d16f0719352e329908c99c718f43168580999f0b7ca24965e98174bbc2c08601247d30262648b7b099e320a5ffcc0b18122ffc1b48d4a98130d6c6044b2d965a333c6714c7b98f6106464652e182920c3296cc54f0a9a08143b4923ea5a741a483d84631fb54a6e23793f8a3931a64226506fa39255b4837858520d92f761ef880896cf2f6c5ee84cf16cd49d621c8494a4e30adc159923b8c0e0d4a914d01508e2472a15ac601056945be10282eaa11b1e6c33f507d81460b32801c7670eee19fa800c6370599224622c88909e870ce47a182a6856b597c15a80a705d53dbe30082cb0c813d9e01c847526a13d9626381672d925ae27afc4c302ce49c4b5c43cd8ca20f327aec0e705d53d6607488ee9ea70f3c36d93e309560ecc27984150c86231a7a8c6010596387a7a6c2312db1) (ReplayFast.packedGroup 6 0x77606298348267036406b97e4825f04bc06296ad039e0e641cd839d259e0fc4539860d2d4e2a8449e878d06d2078c7348a9511b62a22097c1cf004e006406795373069045e3d0867c812f0e043f38a0f06460cbc51489cb04ce53d2007c971155a0fe408b800f129e29cc04b8ae512ee14743c582270a8e22e447f882f0fbe0c8c51d94f522de595c146832f13ad025e4bb851d0f16089c2a388b70fca0e641cd839d073e174c24b94a70a0604b40d7820b0ede077425c83632c66296a007c9770a3a1e2c113854711822144007949d14e5003e0d989770f16089c007836b255d003e1c087e7061204cc097851d0e0625dc3c582270a8e22d445181b309fa23ec45c88990a5211441c7854b103a0c8ca0f889501a207e404b80d701b2035448f8a0d142a003c41a8f531126555244ac22712ee14743c58547118214a47558a30903b25dc28e878b044e151c45e8529112a2072499c39b073e28d4a758ab092630e6c1cf8936903b0e043f38931103a51345024895818a24f22a5c3810fce15ec2b485770ae2288c50483770a96035c4a0454b92ee089c2a388c10a520e6c1cf92551d56059cc228a46861325dc28e878b044e151c45c87df06121e2c28e8977044e151c45b87e50a96488a40ec9e706ee191c46586d50dae27ea1fcc11707320e7c1fc96c912b10fe608b8399073e0fe4b6489ba87f308b4556878b022e14e4294897707320e6c1ce839f103a1f6c3ef889511725a142a3849702b625fcba285d3294e140c46d899b04161dbc4d2954509720fe4b5c89ac903b045c1cc839b073e2074a7596c90a7225dc4d6816729d201a427289d0903b08b41cc839f092e25dc096815b031205944cb43098312059451841d18ba629ba08bc9770d52045c57e879103a20c2406680c3306a25549a297291581074608b8afd13121aa40e889be861322e447f830883a307443f38a25103a240c184481d8f2208b44bb839b073a0e7c45e897915d2529c28188db035e082c3b78ac12a7a12e40b38adc86131e444bb839b073e0c220e8c791045a25dc1cd839f03a20c2637a8aef0dae292a0e8c9771206241445e885112f24834a87835b14dd045e354845112ee1e2c08b881d06120744af387e71266253c4c8897f134a1bd448188bd2e520314494494f92ee5b1a499c39d073e26ec1b4851d0eba1bf4381850315c9074608b881d0f161aa429c8977073a0e7c4ad8503157a0744539976b267622e445b88c111fe2394428893313762b941b49016926725dca12898c83a30e7c1ce850308a20c243c586a90a5225dc0e887a31266261c4bd895912be260c381897906ee191c45a88c70dae258a499c7a30f1615ec2b485770ae224cc5048a2315f239644a0c0c512a524ce4bb822d0a8e22e447f86f50dae0c8c518492d87360e7c50694eb14310746354878b12ee271c1168547117223fc4ef83090d5227cc4e3878b03a24b1c1978977261e274c499892d1386035c1bb925492674c3c4e98977045a151c45c87df128224cc037818c92830ddc4bb822d0a8e22e447f86a9261e274c92a80d101ae03844a989410dee46f42e8894e93a70e640c08fc128b23e124e3c95913a6257a4adc6a90a721bf43b2895b294e2af43ae89c712b2257c1b48a7313a74b1c49294c51cb225cc9a28982938f1aa437e875d0eca1e2c4bb822d0a8e22e445d88ff2442278c1b48a73138e288c19792c7175e254c06b80fc938f1e2c3548977045a151c45b88e50e62183445c88ff0dea1aa44bb86d50dae1bdc2e3832f258e4cf49878ed907360e7c4e994eb138d278e4bb89df9376263637a897f87360e7c36a86d730b9256e3b886fd0ede1e2c294839b073a0e7c0d7820b041a12e420a895b0a3a25644dd8993135a2694116837702ce1b544b3495b87361dbc1cf820b097208043b286fd0d5225dc3ae895b14e64cec1b488b9137626b447f8aee92b700842b88323065e0a149639435261e4a945d389e312b624b44c689c3045a4a744bf8363139525fe29c839d073e174c96a89de86131aa4184878b0a7214a44bb839b073a0e7c28e974512b226ec2e994a70a0608b44cd81af041608343b786fd0ee20dcc20a84b9134a26b40b386d512ce264c3f395892dc5259e325923086130af43c58977004e15dc1ce839f12ce1f9c15b89f306d61d2c18489590c1a174c11689b10a8e1c0c4bf49f387320e741cf875d0dfa1c0c37f850315ca26c44bd9477025e45f48c391972c6210ca4b3c97712cd207608b86a91039259e1b39316903b04b43c5897707320e74adb89670a1e27fc572897b045a20741b396e31096212447f88e507e21bd430687550e6520764ff95b70a1e1e2c3f38a731436525410681bf0186297c5318361053e20749f88ae3237a2ad24b3c12d0f1625dc06689f312ce151c118822d018624924b3d5b70f1622dc46088e510a2259c11696e314e652540df988d0c2e61ec39a8361286e299a4b3d5b712f61c0c39a836106ce259c53984a3837e525208bc451022e056c2518acc93ff56dc28780cd13fd2b36adb878b0d5240342878ae512f608b44bb839b073e56e4b918a6b95a253ac51d44a3ab6e1e2c3548977004e15dc25182bd06c20d9c3f38a73056e52540df8a5f12ce1c0c287822d1fca151c161897faf2222da251d5b7019a0e644ff850f14d6404a08bc1170916)) (q (ReplayFast.packedGroup 6 0x6dc3f583612f521cd4119890b0fce20dca04892c8fd7003c4bb84dd30e51c262a581fb154a225c3849073112e1b5435787870e0a5ea439a82310466242c4a387e72a8a0c2450d864b15691c260fd8aa50d5e003c4bb84e112f652ccc3941fb871e2ab20efc38f155a003c0ef851f151d077e384800f0fda25d40ef82253109077e3f681fb241e1c240078aaf0ce22a943c381df142e1f9c1b18aa50f0e06c4a2f41df86c61c140d883730c96077a0fdc7090ce20d8c55287870e0a06c41b9800f2bce0c249a28a1712862b2c11180d70c8e224c0fd81df8ec61fac0ef47ed8e1219c455287870e0a06c41b9800f044255b43f6881d142e21dc55788930612035c4a1489392ee0e6c1ce839f24aa2b1c7398df9081a152c32192f890ef14bc4b3481d801e55b411095e70fce2abca4e852f109e07fc062930a8fdb1c241b18aa50f0e06c400789f70fda285ca2f87e68fdb55b411081b1283620f43f4953d30962abc18489428e13073c2bd8569001e0e3c366802b073200641cf870902be42c2384caa50f0e0d8c38286af0e6a244c428988a871f57fc1c7470784565f1a1c7c3f9071d19c6552800f07360e7c3f643f987320e741fc83f0871f224c1c74545801e2a3a1c7caa11f0e2a9400789770a8a2b14570838f156a579c1848a1b103a251a1c7c529106a0dcc4bb839b073e191420b8877118e1c1c384838f1362089c0d89321118219c43f38a7314360cc4070897b265e3aac535467192ee4cd21c7c4170c8a24843908ec112ee5e4c4608851117623ac119838f241a5ee433883590b9217349354877882e25dc45a93212f263b044d845458a8a2a62385c4272cc115167c3800f12ee151449e83090e1619143238aaf142a1434b2e87e68e17003c3858a8e8fdb1b5436b8a368e173e1c2a2893d0fda105c385852b06e62a944bb839b073e225c2868543116a231c36b8a3129d62a423f6c30906e62a940078977155e225c49986d72cce030c4d24545836e1c2c2958373154a003c4bb8231083a01ec45a87ed0daa151443b47ed8fda2a9243bc8c70c8a191c81c8aae8fdb25dc03d88b50a561fb443b86d7118e19143238ab12bce286243bc97704621d4c40e87e712591fb64bb807b118222d4118839b073e21dc49b88c70d9e12e40b087ed01ae036447d49378c8a191c47dc9332bce24b243bc97700f622d411886d7118e191c50987530fcd20d61cd839f0daa1b5c53547f38f160d9c99d9369297513e636795a687f3009c00c945327fa18fc067409785fe3d72007caa5106a025c449800e812f0e6c1cf894129d624dc54c8097001e57fc1ce8df907f223ec07b87912bfe25dc27c96850a8625ec28880c312b113e645a8877117223fc3c8897712e228c454481650dae5ad4b2b94e11296399c01887f32da64fa21fcc7910a522cf44a9893d116a08c44b88aa1152a0fe45188a8910ee059436b864501b21edc27c88c692a725dcb428f4d1249253e6e19792929708b4b344941926e003c1cc839f09ca5aaa49bc097001e1e74548839b073e1354c3c8624925325dc7a688bb244208c44949423142524a64bb8f4d1182214494b87e6923f24f420c841d15124d1455048fbb1262a8244ac79d26ed025e04b8835801e0e641cf86c902ae125a04bc09712e10ffe3c88978826722244798fba812f003c04b95ff1529025e00786c902ce225436a852d12ee0e6c1ce891f126e24a441a809706e21e4c590818d1eca1f6c3ef882d02661e74bca87450dfa1c4c46488fb0f6e03441ff841514aa0d6c4d248fb836623ea04bc83502ce25dc04b87db0319025e539879f06f21f9c41a86c902ce14b424d95ff005600840138399073e20b404b8133936a28744a581b302661eda494c9371252059c4bb879304564faa49bc91f112a003c49b87db0fbe212c4a089290f263b9a4a0c8351d2220d441686c902ce14b424d95ff005600840138399073e1f9c53983790f3e250404bc531048e125c3a283230e26507c0e680971c8206dca334937801e1b240b3889512ee0e641cf8937106a5e7424b4941929601bc19789da926f25dc00786c902ce0e641cf89292d8a377a494c00f259629ca48fc00f0d92126c29c84e507320e7c24748fb835e06dc4cd93012d820bbc964899690cf161c43388d0912b003c1cc839f0d925b22449c399073a18d41f84835844208a4494481d8462397a200c1671bbd003e1cc839f001e055c20084db092113d6073934c88032ab454c84f5154a003c2008233310910060078401152256dc007878b02ae25dc1cc839f152a143c2a388b911fe2bbc354849689eb26840078a9912ee5b1cc42440189ae4042097c39b073e1b5436b8a3e801f003c54c81dd025e26844bb80210032022c4e884d5025e2ab4adf84f502b610044b8822b09fb4b3c53944f58f121e1c57c4401ab6e10041cd839d080e083427a8643082a2a2227ad5b7080213d449e80d715ad13d6adb84fd103a152c27a8aa50daa2a4240ec37106e60ddc3f38a730946283a2a5c52d0a562b4227ec703152913d6adb840104760e6c1ce81e9035e083497c840f12e6059c55844018a5e25c45528aa1152224f454a81670f0e1b54322841b01b208a438183f911964be444e887b2a1a13d420043f986e20ddcc31412f825e2ab20eed53703b904be007812f15310c261cd839d2ee5) (q (ReplayFast.packedGroup 6 0x1cd61a7820130720d42138c1cb04e11cc626786f48e171e4cc2947098f32614a380c73b0e9a1ce237ac6d702ca1f7c41788ff03124b2437a812d2a1119c62cb97e88ba716e414b93068af712bca4140078d16001c35c457786a60d3c2b8c6072c9915a6074810a8a970a34147902e8a8b615c29e96b88803131420045439b4e306428b8d9a89fb16bc2c5828b0bad13e62cb8589209d13ce7fb8ea51ff1115e145956088a7010404643fb8f1a58441c243f9a9f62a5a1cfc46d08ae46e21cdc46908ce114c8dd43998a2a147c28d8de08613089c1128223167109c612c82570e3a0d5a0fdc22b308e377a0f6c41d284d077e3cc894e83bb18e4166412f8db61c2a010c8612b2d00663c58546801f077409789a112ee2a940108a99003229441ff88c110a2003c965929714e50776061812f80422a9454c893d123e24a2010c3f9001f2ab40ef8aa504e214bc3c387030af615a400786cd0a8a1abc2898f6b00425754485812f03ba0fec46386d703f628c2010c0210a8a144c0ef412f87364752010c12f1532151455286af03f600842b881ed0fce0a142bd8569001e1b340ee85f10a8a15ec2b4800f0d9a00641cc839b073e471c8ea91f1204a430c2c78305049e16c4aef917283db07ec2a28aa50d5e15ec2b4800f0d9a0e641c081ed1f160cd414391c7253242220f6c545154a1abc0f641fb8a8a2a94357839b073e53ac0f6c5450af615a400786cd00320e7c0f691f0825f2ab4097870303bf0064528412f954a25dc556812f0a8a14640ef879103f60e6c1cf830929d622dc47285390af615a400786cd0e6a1cc426e84fc873b1c0437f88c2861325dc552812f0a8a2ab428c81df117223fc00c839d061228a21cec977154a04bc2a28aad0a32077c45c88ff06120e7c1ce85d312ee2a940978545155a14640ef88b711ca07ec3c88a3b0e061cd427987e706d20d9c4cb80cd13d513ce2bd8569001e1b340fd8aa50f222ab42a28977025e14640ef88b711ca5754381873509fa22f429c82710a5e0e6c1cf941f141a192c27c88ca83f72a940fd854484e3151455281fb04e22a642a2812f00322a944bb8791155a146427981df116e2394aea8a5089e700645288977154a04bc2a2851903be22dc47288b911fe1e44138857b0ad2003c36687030e6a13f4279854489fb25dcc3982c5210513ce552800f12ee0e6c1cf95a70d9e5c221c7c427095607cc9b543098dae5c22138c545154a09c4ac7838e84e31514097857b0ad2003c3668019154a0e7c55681ed0d5e47820e8c6ad0d564d92097c00f151e13f4184857b0ad2003c3668019154a0e641cd839d09e60fd409786af14de2b041f89345081e10347b7820d283904be09784fd061215ec2b4800f0d9a13cc1fa827103a20e7c2a191f083a30064007839d073e2af4b8581d08a8713f409783090af615a400786cd09e60fd4138897708b647b4007839b073a0e7c2bb84dc84e315ec2b4800f0d9a0064552839f071e09c45568a5124a22a42279c39b073e13cc239846123a113ce1cd839f09e504beac7812e89e7474c22d91d4825f150c2a595b7061215ec2b4800f0d9a2a941cc839b073a0e7c2798a1d15c20fc428992510c1a47c456a812f0aef37e454444f38a86152c184857b0ad2003c366839b0a3247541fa8577151104be1fb84f3084e2ab4017897707360e7c3c395d51222242c45e88c70dae04bc20c8417267624c4539944d128a53ac52144fd89fa0c242bd8569001e1b341cc839b073a0e7cadb854b238e46b48dd84eb156a15de9a2957e8a972a94357854381860334ac78955306a5d2457a44fd861215ec2b4800f0d9a2a941cc839b073a0e7c27e85430a961abc4df950f0a2a46e48d5842707ea2b746fc8ac08a970e641cf91c7237613ac4d8851f2a1d150e2bd8569001e1b3400c8aa5073229bc52f86af0a26471a27ec57b0ad2003c3668019154a0e641cd839d073e174c46d8a6f14aa1abc8d6438f87360e741cf849b1bf23e2c4998ac1134a5bbc4b943098af615a400786cd073a44f4138caa503f71abc55641ed9522109c52841df8f22150a0eec39d23b5053636b86f480571dbc3a2402785fe19f200cc00f151e0e3c00c802703ba15fcadb8aa503f613f4382835d005608bc115892480571abc3c38977241a0534425851311fe20d4b84402783be268200cc1ed03be2a940fd89b5001e26a413887e7004e0cdc2bb82bb14e61abc2bd8569071e1b34015839900320e7c18490e921ce118c7f3833102bd0c260ef8aa503f626d400789a904e21f9c4c98a730d5e5c2c382857b0ad20e3c366833712ee00ac1cc801907360e7c14f98730662057c270875d29d60ce4181891722d907b654c800f151e56dc55281fb0af615a4007838f0d9a0cdc01580270aee1abc28c827103da1f9c18182bb22e643b419c91a684e31c14119945c83db2a940fd87870e0a0dcc007897707360e7ca75854b04e219c45638ac5158606dc1848aaf03da213c465864b142e1f9c1ae94ca83db22f444e88450a8e150c9d981ed07ea12b2184c9772bce0c249a28a1712862b2c03d864726c109c61cd839f29d6152c55281fb0f0e1c142bd8569001e0e3c3668373073a1abc3848ad5025e2b841388427108a475c8e988cb07f661c455c934515d91c260fd8aa50d5e0e6c1cf94eb061e1e1c382870915a2) (ReplayFast.packedGroup 6 0x244418c873304d61aa435786ad061a29dc0ad899d07da1ed488144ff8a5e27bc297893f0a5e2a144138257059a09641388351069e1cec1f68a7d0ee208344ce86390a2e202454088bb22850c5629782c3003e095c00b84ff062a27344f78a4d0afa51c4060889304ce28ac4928339206a0a244598f94924b096400f8017207a407c459c3270111224e12c825504ae424419c90948afb14bc4e680c511250c5645980c505860c5427f852f0afa09642b5857904aa15cc12b8a0b13da24943c690971d3e431c13382d313d20e1478f884713f2551436a8a0891670c5427f852f1166282c4f6892f124a1e3411798371d3e2512459c52f104e224e00f8255002e425c81f8289011a3e7218ac4ff05860ddc12c825504ae27944e089c911661e34062892b212e3a7c86390ef01ae08bc44982d30682213c42381ff2a8a058418a86cf064227123dac3950e0a0d1ca0c87330d1617e43da957a92975c1453f822d12d1249649289ee928b213c42382c306ee096412a8257212e431c877826705a60b441a089e92a8a07fc4a1c6cf2e6d249e536850f14b922ce4f2835d1391209e06694708a934b442a44813846a05440f44811819a2662336c12d2a0d13fe297825904ae09c41a8834f0dfa1d940d78201037e19b45428ae7137a0894408881309fe14442a88af2902722ac428838b0f262bea408c66d13ca24cc52483370586099c12c825504ae204484b466d84b2095c1a781bf040206bc1a8876512660cdc29782c304aa19b4409892704ce250c4ce88b3102340a4848909525c617e404e95a5102220347f088270ff20c2c4a290a8916709c44d785511366143c45988a52765251691688ec92870b0c297825904ae0d3c0df866d102624cc493826704e20da453e851704aa428a49fc0c51275203e349880f2ae9249e51583691329204e4e68369131519b629782c3124e19b413388131381249e12c8257069e06fc4998271145628e473889949027096412b834f037e09c44e689d513161e34112875c8cdb14bc19b827104b2095c1a8834f037e09548498201035e1d94161866d133a26bc3c683851096213c423882f108a206ca80868f1356249c40993b2924f143c28989b32d86269a336c255215e096412b834f04020d443b282710a3a145c2a88ade8a5f096412b852f289a0314197893f0cda250c5058789128a0d4437e8926928b24fc29780c51286282c3c4866d065e51344f68705124f0b0c4e082670c8e0ddc12a83311c42281c4ae85d10dae53d474194ae8cdb0b0c49f8647065e15ac2bc852f289a0314320825904aa095c493827130fe24cc51c8995138a29244f4851706d61e2430b90b320c20a2c33649278ad615e4297944d018a190449382c3127e191c197852f018a0ddc12c82551e3e0cac4a189c1141625744f689f90f121c142968a070daa232447f85d130ad250e2b585790a5e51340628641125124fe2b585790a5e5134062864104ae5df4501493384b2095412b8351069e1dbcb5f492984ae5df2493c2572efa27a20f6c60d03d914be197852e8cdb19b4a5d452f802e007c046856b0ae6273c2f3852e90df21bc7e7423f803e095400b823f207e425c044883585123e720eec25703b9190e2be82590ad615e412a85731e3e0c9c569452f84aa3e22161ca110a5e0b0cb768929106a106449f894c858714bc4998a110586096412a82572dda54ec94782e512561ddc3218771129a034410694bd06ae0cbc49c879504ae24ec1198927125e0d6486790470582603a493c93b046624e449a8529124e0dd412c825504ae459c86f89432155249e06689269187143453b42c3858624cc508825504ae54ec1728769040a230c1c689cc91870b0c1978a708cbb095419989691506133ca70968500d222e414d88ff2e550b0e29782310a52284432e825504ae0b0c461894b29963bcca9d82e50eee190c06894bd128a28ca4a5c2c3128f096412b90f30672433a461c93f15390b0e508852f0586096412a82572a764a3c17287712e76299241ac65d04aa095c9478aba858708c432e825905864e44a658ef314a609c455985110a1e268cb808abe8587197412b88c314a60b0c4f682cd0c1a515a161c25728ae0b0c16290368a5f20d4508865d156e24cc4ec893f15d61914297825904aa095cb76953b05ca252449487770ee2034410694bd06ae28f45308945065e29fa4a2c37504b2095412b8797045e43cc867909f12870d044a0c34306220c4c97c493f84aa095c94749339422095412b928f126524f626496ce926f1b3c190493394221974b768933126e24a44a68419157524de2b58573050e09542f296e492672844b768287106a095457589291c425b92498ca7f12d2131453d4929906a284432e893112522522498c8351422197420e841b156d24b6497841d1401249e49d893906b6249a494c417127d23c6bd988f12c2524961ae89ec924324844c7835b13d924861ac83651331247e78f84e2922f27bc5428361149923ee4fa835914a5230e12c8257069e0d4410687711c2522ee20d8a74912f08bc56d489386ba60da32ec0f30cba384a43bc57d0ad615e42b9972e906b2844a9d825504ae0b9440ec2050ed215423f6cf890536273a3f5c645082e5f023f3c1872ac11d7612b82cd0c1a078a3a6c517202d1cee12c825730fd1ce612b863f0599)))) (q (q (ReplayFast.packedGroup 6 0x7dc1898333130a53244a88af70452092cbe3431383ee07b471f831513c107de0f684bb1c7e096412b818f25fe0c4c18a89dd03ee272218ac01f04aa005c7c481ab011107de012835903ee174406689c086271e4c1998313062a248c11597c710961bd41928934862b0c4c012825904ae063c97f82c3045e0cfc3a988e7062a298414f80cd12590cfe0129453031d0c5616180d704aa5b5c385431386661e4c4a68981045e0e2c42586f5064a290216ac4cf2d0a089e37a88b883db0b54012818f2bfa38fc12c825725fe0b0c00f8255002e07b453f8a4d1276089c449841d062627341338f89116628aa189c3250cba28aa0f6c025031e57f412c825725fe0b0c12a81ed05360ccc192806912965f1c425884f0fbe20bc3e68313062a0cfc1a48a61129225f4473833925910d2616184cf12461074429433f804a063c16194c910a6254218ac25904aa095c86990f721420ce41888a6129d22592189c961148a28f449a84cf0ea507b6012818f2bfa096412b92ff04aa07b41898643303a434c87b8339139107b612c8257031e4bfc16181ed14c224e44e480d7253d07b63cb82c304ae0d64449826713b224ac4e0823303da0b32189c2c304aa28f449a89c501ae10749b3870885ab00940c795fd1c7e096412b92ff058609545328a8105aa27744498267303a190c52042d595d60ccc4c082330f320c9494b8af714821cc442541f784b2095c87d833921ad00961898025002e033c0fb93fd031d0b4e120855085a3096412b818f25fe293a138c79d254508fe166863f031d089e3c8879515ed07de0fb818f0c7e601c0fbc1f704b2095c0c792ff0586095418a89ed131e28040d8822705aa0c6484b834305a60b4413889e9069227bc3cf92cb065208fc4e0427185860b44169852906ee099c4a089c10f3209c216ac529131e089c12c8257031e4bfc4f681b105860ddc4908339067e27bc198895d140e1e44267832313d21b5c37a8f0305aa23221a4c52905860ddc12c82550f32532c427884703fe250c463431583ee096412b818f25fe0b0c14f8a6104b2095c0c792ff05860a7c4cc82a10546009400b831506ca293496580ce862b095cbbe8259031e4bfc81f83ed07de18d488190ff14ca441420b83d684e30cbc4f741f7831e009400b81f725960c4c06741f784e2096412b818f25fe0c4c0fb89ee86271ce40c7427184b2095c0c792ff06260c541388a4c862b0af40128017062a033a189c25706260d7c8634315a596063a189c4ff05860c4c4db8647070a0d644ce8331065e0c8c4ab89b91316265413381650dae20c2189c2bd04b2095c0c792ff289a07dc4ce4271857a096412b818f25fe07de49090c6831f009400b81f7057a0c4c067818f03ee0b0c1389537062a0a7c52743158ad615e40fb82bd0c820c4c0c78315155214bc12b90e30c2e29944db8839150109c61898271031e2aa40fb82c30692266428e8a60870b095c8634313858607dc1898349853e095c18a90c6862707dc297818f149a2aa43c68271062a0af42b5857906261904a088a6107121464493884b109e295c0e088990f9a030c49c82c304b209541f693db2a221414284853b14a610d43b787712682103452c821309520c840b48a2684e30c54885418f8afa096412b83510eca0d3c0df82711552063c9c383870a3a0d220c7c25904ae07dc0c78aa906a21bf418a83850c1a5df21c2c78d0e6e244c42883848afb07dc12c8257069e06fc27fc2bd004a005c0674387935e143c4d943498a2e2b7a189c92903ed063e12c8257069e06fc297899d155209c453e8517126628ac10081af06a21d9437e831505860ddc12a855122d643848578a7f06260b4c3c5818e862b2aa40fb82bd0a5e096412b836706d6245cc3f899c8497213c3e69533058507de43b824b062a095c166852f05860ddc12c8325066607dc554878d06d219b4066947112ae26e44ca827106a20d3c0b286d707da26bc37e8771035e083429589671012268a0fbcaa904ae0b34306878d03ee19b41c3884b109213fc472873306921cda27fc25904ae1bf4381870506a226644b28a2714d213fc52e86f50812133c530434983ee19b41c38847106e1e34161837704b21aa4392830d0afa14ac28786ad09fe06dc066834912ae26e44ca81652a860b443db46ad84b2095c1a8834f0e761d941008551136515f60fb857d0cdb08bc11589230182255a2bec1f70afa03344ca457d8afa03344dc457d870e212c3ef82590d520c340968257059a03344ab886f135e05946ef84bb098e26ac21a83ef091d13fe096899912ca289c534815b2932295a0fbc78d04ae0b3430682c306ee0964112949d0eba213c42388490fd2239427f851d0afa1ccc354830d025a07640fb81af03620d3c5138a690c721b5cbf08a648afb096412b86fd0e0a0d445308a5d018a18e4739893914ca39a452944ff84b20784336870084970c542978a8513de13fc1258a4d04e21cec53e899d066625a454182210f0e1d72125c52f150a092c3c38a82849714bc542824b14fa03344ce875d04420ccc4b4424b849614bc1928a2a86330964877424b8a5e2a0c297833312d2092c1148221127603044ce424b8a5e24fc0b284e90a5e2a1416180d7049603341618377133a06c40ff802f1dd5092e36b87870e0a095c166860d058609641258833107a) (q (ReplayFast.packedGroup 6 0x3becb108e8e8f6316543d84997932239444c48393049a26042288e891c923dc478885b12a165abc42a899912d21a0c4cb49998a6214d4b27497b932214c429a899912f639224ccc9910a6214d43948e4712f7593c4c88e5113120e4c126898108a225a4341897b2a161ca47448f110b625abc42a89978fee17c42f98c7692f725ec7b849898ed61dcc3a089810a6214d44c48e472c4e12247aa8f61093a265c262498993021dac3b987410a662624244847b1c921ca46d08e3b09d60fac71b49898ed61dcc3a085310a6a26247248f632c4e13147ab849d132f265c2878d92932f14d42998d90931314cc39484c51c7a589c6d083eb12e913164c085310a6a14cc2628dd91bba144429d8989185a265c5e344c5930214c42998da71b4214ec26285111782307c4cbc1511c71264e29a8993132b130c6cc49938a62369a4c8cedb0ed61dcc3a08ea1025a082410881d70e5a263e0f48c1e931b0b1412e87ff0ffa233443689658d76157c91a43fd87fa3b6c4c68ecf12ca26042288e511d4e0a2c9fb498d9d9e1dcc3b58d4707de1d0429885371d6e3b5433587292c71262e5898b0f0a1e2c424acc959183d26262628d9893034ca44c08ec2902320446d7498781b2191430b92f0930b00dcbf6498387de3d824c0c5310a6a12f24bfcee3093a3b7a4bec5190a1a33824bdc72d1ddd25de3b9876b2eed25d679784eb1e9525ce35f858092e3006c04649698932582c24749678f8223224b2c5870b1639aa4b1c12d09252586264932092bf08acaa1978b02ca09942e396d7164125763cd946a92b717444784959aeea30124abcba316da0d745b749558c5218c42c040898026006c0558089034e607a408c4190836373a31bc79b0c6e204433e495392a62e642678d0a92a713242658b9e92a325446048c8309962e024a8cb7f191e133463f494f9b02133c5d9494d8d16163439585f30d7623cc40688231e85252e07680f1028d25262c984730e521ec41d54947840a15424a2c6fd06ad250e26393ec924f145c493493f886a12ca40fc29f103e506a49dc66d035924e62cc8640926f018c79e49358a2e5f62499c79f2eed24c60578609056d24be1328d690b725d02496c0f1005924ae0e095409253143c63648138382204a493c1b326d62294a4e4925a6fa4904c34492388365a4a490c001001604f248bc1130865244e2b9856b0bcd24462b985b90b6e019c01648fb8b021c3c2f045db89aa189410194be8bb31a6424092fc8aab176c2aa85d8919300c47a348c38b7660fa45dc1c101922f3a007c00f269d22ce0078c0a9127003ca17488b801e338a443c00f29510416007810490ef003c4434715801e1c521dbc00f076d21be007888a8337003c0cd4853801e60ea41ec00f256d20e6007944a9067003cbad4831801e37c2415c00f2f1d209e0078c629023003c98d47db801e5a523e2c00f1cf11ed60078e068ebb003ca8f4753801e54823a8c00f29191d3600795228e97003ca9a4143801e050a0a3c00f028d1cee00792948e73003c9774737801e36fa0b5c00f02d51cce007944e8e63003ca3c470b801e4c92384c00f24d11c0600792ac8d5b003c90e466d801e486a32ec00f243d190e007920a805b003c0164581801e16022bec7290aad14be5439823152d14ae088868b1de10e0e11583828a531dc433f44ff841e20aa254c3690e990e7e234839e88830da473843d78ade11021c4c2330ea50e1e051976e83ef10dc0fb43498f325e4a1a1ce7f1c990cfe0788ef8867b165c714433b8f464a0a18cc23316050c5611797c6862714c46fa4311805e3ad2168c00f059e0b0c99f423f88364ec20fbc56f2e2d07b61478fd0836f088494e418f8f26595a0b0d733208d00962c7861a802f0b0c12b801705a250f40fb82d1002e00940c782c306ee096412a80cd0c6a0cec19f94430a5606dc0f6892f01ae08c411f89f50c961064a8887f10f8a058440d88370642243c949831113d108fe0fb9395031d07de0f68025031e4d7412b823f002e0c640fb82d105860ddc12c825504ae24bc50189ef01ae191c11787972746431c84b8e9f108e0d041a187b71282231c0b0893713d107de16880170586095ca1e4017802e07b6061802483bb03a4404401783da0c4c18a801703ee0d6419e852b036e077411782c301ae0ddc12c825513820ccc4ae8a070f260e2c42781ff02ca059c4f48f1f13f10cf618981f706b207b419dc18f0f3600940668635254627f20fbc1f7031e07b43cd833b14fa18d4951433b83ee07b40ee89ef067629fc0c782570c6a1d243a586c911850ceea088024802f07dc18982c30692005c1c38a2a802f096412a8f1f064e0d240fb8a7b0a5a0a1c161831501ae0c4c012818f06ee007c00b8969011208a4037816706761edc3ed818d097657f4498433b84b2095c19e833b1f2d0d261a48389128e0c4a1c4c3150832063c0f6879b004a096412b92ff019a18d492488fa870f099c4494385845e1f14910881b109a243c3a8838a869307b41898359067f0094066941114010c560fb8313031e07b412b893b06b24004497431384b2095c0c792ff03da0c4c4f686352ef90c4e01281cf04b2095c0c792ff1021092e03780fc83db00940c7935d03d907de0c7935d004907b671f81ed03ee092c199801f04aa005cbd1424b862a27320fbc025031e) (ReplayFast.packedGroup 6 0x266e00f8cce8bf7007c2fd4999803e4f8a4cbc01f2911264600f95e0931f007c7304983803e61924c0c01f307925fe00f974c8d3b007c34e4695803e1a524bdc01f240125de00f93808323007c0c84975803e3cca4b9c01f262524be00f927a8d3f007c34f486b803e48aa430c01f29a91cee00f873a901f007ca6f4731803e1cc23f1c01f28711f0e00f932a8f7f007c931470f803e1c3a3d8c01f1ad11e0e00f925c8233007c08c4781803e1e0a10ec01f04391df63c396ea8ef304d4a4b4773844a0d6c70593308ed749045b145e587ea0144c4184228b63007c49b83c88a7f007c12a873d0e7e18ac6b48580803f007c76445378cc217a2255c28727f110a621486d9095514d60ab94e68a67016414b93c28a630da49c84527a4ee499a278c41d18f113162b785670bc9129669082671a0111263fd87ad2bb10ff6019959287f300cc70043d98b2656d21e8c6290cf90e9659a8b091695086eb3783d8842f016410442118066013c144807684130a54af84133826612820eac3a50279074e24e83d92b2a555206ecbb91776143c5e0401f81ba007c4c081d50e42086c10881d304120a4c02c8453018613c2104c2170a6214d410481ad29ce3d8c39489828423260400f821b01ba084210dc265043508461e8849883ab2604104821112ee07541fc812d03ae263a1fcc1d31c550f460ad84f083a726040ad81d283ab26044bb80dd1dda075409684c483ab007c132898103aa086eba086cb30b5075606e89810a6a14ccbb4830c83a725dc27841398672203a06ec5310a6a596c00f813901ba26043be87730ed614c4299853703a611ec1f583ef0cee1d0427880c3167a3d2479d8f2b260a3d120e9c1d30272007c06e85310a6a0754b278e2a83ab260409684972c363a6c76785891db6260422883a310b6233442f87d90d1622a435d81cf0e4213c20e9c139003e099429f8e0d00a23954767828f006614c429a88bf10021f0493e84e48273007c06e89810a6a14cc2d882950b7226649938ed30b3a125c227801d305d037613287810ee61dac4979741052a4e3a00fce5104362604228801f1d9e36dc06e81d30272122c243847d0b6238cc73a8ef51c1a3c040bf803702260a24ad987bf0faa59fa09cc1391d85074e0e9813981ba007c7678db7043614c429a84bb29ce0f440ea96291d5a3af429885350a6612746c88d9309d614ec09c43d18976260410b85310a6a082429981ad1b7656c42468f011dea12746c88d930a22305206ec21b003e3b3c2cd898108a2085c298853504120e842cb83a30076215442f87ab0f860fe406e84bb29ce05fc0ea81ad2cd60ff402895b32c2e0a1c73e85e7093a169c1de41d5930214d429985370532068435085e92a260054011801d011a0f9c1f880c31321037606e81d38f623b0a06ec0dd02fe16c476140dd87f2086c00f8ec313021aa4245847d1cde260422885970746217c3ec88550f5600ec1c8824d0a62149c299928b2c7a585c6f48dfb1c2e0f4408984a5039e074c0ea80dd0fc623fc37b899287f3007c7678db71302114473b83f91e3a1ec42d88e1102fe585a1fcc98108a2165c1d1885f0fb20e8429885350976539c0bf83f90342585c70843f99302114429a85332a2638d4086967e87a337ecb128e1682730fac795401f843621844cb83072c5226042438037025a04e422885310a6a14cc1e8801f08ae3b9477183f912fe3b7c6c88d9325161444b16886a87f3085c10485332c0258640d68ee109d62ee200fd6291302121c1d683af02721124354801f2c0258644bd858b089214c429a85330a6e38644ba8985030a5fa46cd8d7b1b221064b20401f87a200dc2c58139051611242e3824d130211443be87790b8a266c7a58ee507f222fc5e683970d26007c3fc81cf0fee13c42f68972933711244bdd4ef13090fe61e88217042204b409580370b160a2c126898108a214c42998f4b1e3a22fc5e6839700a61fe41fc87a9012a00b2430c997025a086c09c898108a2266c4bd84912c36267478294ef10c12676145898108a24fe24cdc21b02720a2c4c0845127f214c429a821b09ca05fc4c08997027211441838860932f086c4c085c71c56122c09c828b0a6214d476194e7205a068414d4993acb2367a4bdc449130925a601c8f3090c3395422b8edc8d67073c04943fd9c3237fc70b83d9893a4a2a10dc3fd07b21acc4bd88610b32260410d8209133225a42b780c302160a642f289918c6a13c629885330a8613c4288850f183d26260d2833490c30ff44bd86b310c20a640d0809092f71acc4c084990f6221867378e511c0a0a244c08451254239449fb8ea68f6306ac2d846b387de0f622d8c5310a6a13921ecc3fd0a6a14dc2d883d9078a3c9a1ecc5b11ca226443b587730e820ff44c084510b2a1ec44bd8db71c6a3c94b1384890e523c6c78e868913261acc479886111120fac78b84eb001b0f640068a9292f714d429b83c51de91ec62d883fd0a6a14dc3d88729078a3c923d8ce510b2a260422896af10b623341d085b107fa1a0c3d884971332123a3d8c5350a6e586c1e28ede8d071654b1a45b19ca226444c08451131225ec4cb85950b62266471984972d5e586c3d8868b1c5916c61c9898112d21a0c4cd85b11d0e39d401d894893371654126898108a21ec4b578f0d0d7623cc3fb85f10be6))) (q (ReplayFast.packedGroup 6 0x8722fec5fd0e2e1602515c0111455296e77486e10b011fce28787f294b3304c25e8d8d1b122d5c6c34a57845a2c0252ac69d092d294e5a6841716a91b8eb0f83f08dbf1b8c36f858094a319b410e4a4f8f1e1e446d14a13859e0b0c16f82b1142505f6011817c949b41a47ed847520fd292e6ac8d231b52550c5de4a4990661d1a523c2070432042a522d80d09ce5eac0a5849694874e842724a4180625b4a09fcbc9027d28fe01a8589236928f60618a0e91a75a044694a3b85f604aa51cd7ab19b528de6c49761182528d60519270946702840674a3183860872515c01d10a528a62c793e7120d289e106820503d1283e5128a0f180928961b38365183d22ce00b80e7144a22ca511ca2306ce0d946144a258ca64e4ca3987e31ea1288e6b5836b180d01860518061291d266e34c93148ba7194c95d803d10a60dfc00b8f511336070c35681210ba60d4c3b2867e943b028c30492f52a4a0f9a50dcc1b06ca356250cc05b30d2512250bd5f706ca0d9c5ef4a158d2a1a7c186482b9cae108a3dfc771002e00f4084807f0fb620ac1a9406181461efc0f380610e751556a5286ef0aaa215a0b7c0e702120164b79930710a6070c0b74a138cda265a3cfc79f2119284639f86948e6f005c39b4a0f86d63572506c5892be9282e0d3819712fd23560d38197043917562d7858b0baa3ca446a4a09809e16bcad74a0788ea4fda180c03d00b25934051856d06020aca03ac9cb30d1008601a807500421eea39bc73706a928164e596529407202459e4301802e00b414281c3060215da500c0a30566005c01e807f0fb615dc17d802c93ff20e410e49f7823a00b24f9c7290e5e44424f6c0552da127ae1bd82fb12fe00b24e7d4b513b92576c1985e08c9b17744aa464b93e62c9229bc7150a05114e3b387770cf902b605680c50c9902b63268299012202b431c9854815b0a6404881a72a9623a4326845313da01544f5801d003616742e3806907d603342f385e90b4e16cc4ae89010cfa1d943b687c3015a12041838503064e073419b864b2262451c82390f3227e17c42c8971a889f1cbc39691ea815b3d6caa580ad025a124c14c8ed3012227b422980570b3a179c00e805513d6594c4e7864d07d6113c9d383272ade1a84ad685e90b6624044ae85a7019a23a42e380690c96450c898914721ba452487983950be214da326c2990c9a0244aa588e913da114c02a89eb003627dcb298057139e0fbcbbe8f5b164a27cc4ee914093e727cc65e49fd8bce0cd42da8fcc8c9b0a6432685e893f31dd4284464daa960a64b29845300ae273c03e864d13ca0fbc061859d13da27e24fdd04d21aa0b048ae49f98bce539c2d985b512020cd419082f51a6d193632685e893eb12e43b3876f0eee1dec33e898093e7106466249ef8b2a556a4f6c5b9052e26ea280d2770af9064632e84b2815b0a6428040a9815a02a40c845619a9e106c6ac45018ac202440d585612a960244474850093931b5c4e445018ac20244aa581570ac2594c2298057139e27b47fb89ef2ca63fbc7138091003a364c6be849d07ea3fd47f88ed3034e113c28087c28ac3594c2298057139e0164aa584510b3a01f41f783eb13e6202c4fa848d0906179ca7385a70ac127de35082b693eb27cc405845300fa594c02b89cf29ce3fda4f9c4532ca6015c4e785e900fa1936a9b84e487a319341e849ef8a763fe24e7d54b0b3a273c2f3847b0b6a12e24f6c9ed1fe6552c24491412a961224405965308a6015c4e7807d29cd27b6aa5809102ae3fca4f5d2471a5e0baa4f2c8e910160242302c60507cd192e32589e313ca279c14889e99632106463349e79666106468d429184ce0a424f2d79f165d278ebd38b348c975a1c6378b451a4235f46808d5704ce192c79b49e19696360c20c8da693bf1c5428449db8b1a1ca4815857c8a6f1a2c29b48c58be20e542c6868924da499a2b0d157229644d485091530ac24562447d053208a4144814904d20921586127800c8a6f163439488c510da14dc30d400d8b1a17c41ca84eb0d1223142b08871111e00324ebc0b500590f8e1f1850493a714ec2a1445388a60314229804113a65734aa585e92a5e26ec2dc9333011e08f42da9653296a1b242b980c30b6615b41f7964d020e02d41f58db50cda00b475d876d0f4608740e189d7111a44245fe915317ca32b46ae8be906b644224ebd77d13b9274e020808f30aa114c020808f035626ecaa5857302ae16cc11e89d313ae276c3a649dd999233042618cc493b7124c094830c93b314742878c1693af02d4249880f005927560e381c30059274e3b68db4938316744e8804113812746328970e939f619c4dd45558f5a15524e6c54f0a9a080ca9849cb87da3d624e4c267248905be1be816f0439271e6e19684938b57ecbc649c3828a054c168499f847a039c10e42918522267c94b49c190fa60aa4dfc3b719ed0f8621a83e0937b507491f49bb8b3a179a4dcc5992d6526de3ce8624936b0b4417649b380c2017410e49b1851e4fe24d7c597268d22a623c88a925be50124d6c1e5043912961bf837d094a0022449c6c3112526ae26693e4935302ac10e49a78ba21bda4d2d05322c60a3c7d849a385c25d8a4d0c7770b7e07741e4499dafc61b3249bc59104b9007e00f89369187007c4614089803e022247dc01f11f5) (q (ReplayFast.packedGroup 6 0x328239bd725197d19c66658caf17c21104661442399ce2e3c6728cd32e722f9a180ccb519722e1c65d9309196505be2898cde822f161c50440219a5a0d7c603400f82de18d4a26801702de0af4007811728e65bd4180947b004208dc4308576860319d42cc93330b7222ca010c11702de0fbc87f9105207e008433080f72726431c2118f9d01ee4df43389096822f05bc007944d002e0084084810706024e4c2998117150a030c05a8297265a16d4399807d00ae4f4419a4733807a5bcc518802c822f0c049c9853302de045c1f68074822f28140b74075a18e441484b9101013a440a007c16f001e1ccca3d8737266605bc33080f700ea045a399c00f0042198407b93932fae1ccc39bc00f289a005c29494732dea1cda399d03f1f3a045c2c5803326fa282484b400fa89a28f40b7830107de4e4c083803d002e00843308e9d21fe1ccc02c97f72c1a613c06180b5001e27662a1910a8e6740fc4ec97d6860304240b782bd28f60c04999442387da4404211910285630d4c158873293b3283484b45438a86276460f85111b412bce63a8c6f0a3a2f5a578c6df27a121be437850493f3083c4fc4aefa0ba3ee414791a295db31d41b38c5e9043167c36640e181c22082575cd8f1b122ba628e8c1295cf428c8a190d5226e0274894438382ca0e0a572cc93170631946428e4519112b8e34a86cc95c3260cc33858095bf4e1c2724a9382ea2a4a56ec33d31012b6e272843709712b5e1938a6c95ab06aca974ad3a24e450485090d3013a44d2568d2bd1f3d05be0b7867a959f14346184acd8ece57aa565d3c52051283601d85af05162832563ca0f037e08da562c6ad0cda0cd2504c28d1411148e2b1856f0d99108e1fa84230a46565a561c99f26b120aeb3183f5105502762fc809d07ea575cb314a298f8608740cb96f282df5df401086a1057a593470f8a2925061e6c19d80210146194c99985b902de58dc507910e9453008435082bd2c9a387c99993270b3a2b14941879b0676028c32985b902de58dc507866101ee2b0c563986107e628a487f4ac78042244c35082bd2c9a387c99993270b3a039c05186530b7205bc941934d0ece54dc90c80bf186e2b1c27284e70dc73b343714ac780421a8415e964d1c3e4ccc941879b0676028c32985b902de58dc50791089587008435082bd2c9a387c99980a30ca616e40b78ac2958b4a0c3cd833b0042028c32993330b7205bcb1b8a0f220927064e080ac95873dec560cfaf058a3e724e9d047220a0b148a3416f807a05ba14bc29713a62fd41b08c0e93931e4c4e449c1a6e6270255fc6070f012aee7318f1e956f135ca954117a07e44347ce828f022d28fe81f910d051e3e7250ac4e52211277e8258fa922aa07b489348539d163b441608e4c815702ac15c82b70386194c42949d386b20d9c601498592ae2dda39bc23710c20d4a14bc36506d60d7c69a4237846e35741b08d28846f0d9c1ac8d4080432614010867b052e0a6c1328009289a03dc3308287057a0fbca3996f50a52274c1aa96e10e6e08dc2e197d093a714a4a2680171ea251ec1a98d4b10c11cdebeb8737057e5f5c7cc90cb1f2a162c8da4985850e0a5c010829b0cf6198407b8075022d1cde7bd9043147e410208bd03f221a3e74880858b006646d2010c297289a03dc3308287057a177414a9333022e0fbca3d9473148e1cdc4c28abd2dc208dcbe883ed13a640a47bd903520864114820804f07ea00824e9c2bf219a432c7ca8f990bc9261681f90971f3a570c87f4117852a4ccc2ee85df052e513400b8661050e0af4bbe956b2e2624c4ab281171eb251ccb7a867d146a1e6c4c28861941e0bec11b80bd0e9a21824c2d6f528e6005c07b9105207e425c8878f9d2206013c01985e5220246bc00889752ca243fc41289df221626144e99108930b1144ae6847b222227cc3e891068bab455c162904a8ba716bc4c24297850e0a5c149867b266651ecbeb83ef289a198455b8a3d207e425c2ea90fe8603174c1804a01a07e4a6487f429794020a5c999947b050e2aec50a8a859d160afc7264a158ce619d40848017016a19345428a14957b411c15f90ce95770fbc882903f212e43fcb4f87f90f562aecb2983ed2202598c8814abb940a4862500c29726660af4500977c9573412c94c911a956f1e6c17f867e8c5f1e6c317819a956b16242c29120956700e47e94ab1975a5edc6b74aaf8b225fea556cbc117562dc42208bb8954b042454240278f36009a550d6fd042620223f0c1650fc253d254ec2130c420baa54cc6df06411b9e26b86e714ab1a5452a4a978f424fba305c60b0b012a5605582b8952710e42594a778b3229da548c97325492a3e5ce8d0d1a292a269939514950f1d349a646f98f1e1be2542c1070232190a541c5930b2e542c8474a819e1e203a53fc5b730cd29f630583b694f7052c0164a318cda28c2528c107021200f43a980b114a129de2fd8640907b02c441e4a75807a029443b865d101e12d2539c0b50cb929c6ab784968e3f17ec38f4a6f8f3619e21abc1c3043a04841ab45798af215ac320417d803605f2294c7650a5129b64d9827c94d71b5cb934a67ab0a08145334a69ad7a111a533d6e90ada25ea532c58b04c1298e36f87809457006c5154a6198be50b46374a5f89765d7a503c597140d29761248335063a) (ReplayFast.packedGroup 6 0xf4b0694d9056a2b7c9e893f530365df461f4adf8ece1b9456f42b581225bcc02d80c300ae00f4b0683ed270e1d9c3b493d1056a5b8403a4daf812235ec06184e52de6016c0488109007a5834a6c833527923c7c17a88289af7024400796f30bd2016c07b803d2c1a35ec1f783eb101620ac52f8334905745048509155224e455c89a866b105535ee04881090a9e5bcc02d8091001e17a401e960d066a297c6b44d6f8c7e5ef2565cacb214d35ae335915c9a5b19ac7fe4b65a28234b48aa412596ca379420c8dc0824304840924d69b03a2ae26a5c3f108264ba26a3cc3f199217446634d378b3e17ec39e86409a6b162ca184ce39fda116c7fa4c2da04e338c6164d2f8b723d72696c66b22ad342e88b9047229221a47f94cb9851642a2594ccb916512b869d28ae099cb33045c484c71991338e8138f2d08ea47f2531c37d14c5338617a971c99bf37bc9454c03a916533a156c2ad18052da63038b69057111e68df902108f247e266dc51b0a32307a66acff308ee4522667d0ad20a132f6669972119b132e6669841d19a932b6656959e996b1ddc3b886a70f8931166218b15083a3112656c87f2c3d329682895772241324e22d91ee99130bf4b50834e98f753dc60c4c7986d234a263bd84118ee446c239915298ef11b4234911c98cb3a94279847122bd318e851915b05164132604c5670c812c6e57e8cae9247302488f44f1963631ec58d892309e1314e3e28412986f1ce41754c35a08e55dc88b4c31a9861d42616d1cb08ee4712614c2f506a61dbc9e8402b8ece00aa607d03f2aee43fa605cbaf2aee444c88a9099222e02748644c09a1320a2c820474b8e9640f24a1c79312850ba6aa480592a8e039c1744c0384f616025efd12b214a451486b809d22710ad69e882b480c356140304bd58066383a3bcc2210ef114fe31d853e87fb0a3c1fe4a6784562f7a454c22b17a9221e16f8a668c9b005c326474b807222a20a6c79302991c5ea9d88868e13005c3a543e3802e1c2217ec71705f90f8638c83e0839307241f1499f86fe267a4b0c79112c1255600b895497fb005c2c047b184ca1ec25fac52d293d2f9620d8f0697bf191c862475786ce1d5a5eac4bf309120161b2945e89db131c276428d851a2012413c017104d2f4e23e9572979f004c96d45d58baa44225e4c0f504392f1e82595772235075601c81d4929b44248ab90f722b225348694bb3abf658125d7d043208a40a4823809d2069182e00b860a8113029c0444ad9a7f246c24b8c01312e120a6b798ad9039a1f0a178d23710520bc2544ca890bcd07de27281f709cd2e9e27297ab29d52e8e34e84b4973b12ecbe14b998b6a16dc27384e50cba12e421c8910824b049410e4b9395e631bc9c88c5e971f2f5c63a836918bd023ea6c8ad9011e13943e18aa32d4607325bfc171296a1dec5704b7796fe2dda5c1c2252f165a2436a8c5296ff30d41b4835b18b92dde5ef8bd317a90bf617e835095f71e3457d44a5894a31ba538ca7106192da61a6830c968b197425a4af5886a141256ac35b1a81182e385860a801f03140074ac39a0a099c6924a938daa3c2253acfab21460a248264a5b8922203ca8949cb901e26624e4d1af2ca64f52055ca5b0f01009e132800900b251cc4d9400f804e02ac0078333187d18863108b8e8c9f33246508caf15fa257a310cb8717265b1c5b444f5971232849ff8cc4815713d40558027050e193c2dc862112270994004823d28e62b0a327c027064e193a459d0ab20b20a247da4835a07e20d484b464fa666009c19880ab004e08f42b4800f2a6e193a27ac4f5064e009a27ac027015613d4459828704ca0024013823d015651cc53648b381563e223a9ccc503be32ba347c6530b79193e3478cae8157009c3278197064e0a1caa48027010601f4141827d0ada4e4c055899e8c9f009c56a80270662009c32788b30ea60c9c4894753804e06ac143823d00fa1d4c0cb8a7f2cf64cb42294913801e171c99989c89167003c01381ab0c9e0684143823d00fa1d4c45991af032e1a844898ed301062c244ee89cf15264d2c1db874d005a166c57a821c8ea7244c0748f592432102c9b887670eda29d2327c027001e1d4c3bb864f0ca206acb3d89cb2a5e27724e5c1ab30391d4e4e5940d0ea5272e3b6867e8ea7009c0d5984f001e607458489dd139606ac0cb808300fa08f42b986e1096a10e43a6802d043a071c3a9981a9397009c00781ab303a27744e590032cf5272e4e5867a95ef3f4c1458fe0804f009ca9b944d15ee003c5a24b6d8d320c3205ec0b1017a00b25abd05b28b245ea5aad03f28b243fa5a6c4e509ce11fca754b459996331465796c701862f82211c301262e108a27fc1c109fd20f60bc883c804f18d40134b33844a0e2a590c36319492c4617a971e961f071c9194b09997e33142648cc896070d6c736468f998a32646508cbd252e099c34749ab844226aa38fc14902b200b22a5cf8f0a9642fc144908089ff083c27f81bf0e3d2bf6665836917c12beeb0e920c95f33df4abb8fb2939333246578c99194227246604af7801e12eca978a0c94fb1dbc53e415382a605140164af5861a071c1814a3d83861d72347d2b50d1d273e25d89ce946311442734a0daf5a3322502c03f15b2057a3d8c0090f6122ce3bd8e951d7e594c4e7486184ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc3f684e301820b2c9bc8e3530d20c34b7f86a31115031e13b863f0fda3a3c06386971bfa224a34bc2750fda3a3c24c815d24121532063c27304ca0af406080c70b3e1b34183830b0d2e243441680cd12b120b62cf957316a503066a88d8b176a363468e954329ea2f7c41680c1108e0c5459f40c7859603340634eb5a232448c22e911c937b4f4c3128201040a26f21adc35b1f393abec0c845f20453ab601a80391ee539167228d8e9d4f0c340ab980502b93a96820911f051e3e7a750d0532aee448a747c0c5057a18fc0668e8f167a30d2747ce8f1913256460740c79c760e6c6448958816f02dc063802c95332b1454c8334938b27141864e939d264df274fd48324ae561a74dc29b065a561a74ac40f081a03c4bfb4bc993660c745e443e3a6f261a41f1981305c93a4e19295869d1f4ea42a18e8998f23a0a743d047228a0a3c7d247ed84aa1fb2741d04d2f12447263cd04d22b60a3c7d54ad5a12e3e74a9390fe92b3256456a8c79066e0d8c4ac4e7f9ab236ac1b48c1a800f415c8318e7f20aa0cf40034e81a8b20a3c7d94e7fa0b61bbc8314e7da0be51648bf4b37882e107459b4e799b56369c20b8d829cef4df413e85bd00ba105273acb1918e210746374e71877e4d2a6b0c41b1ac139be39687d081c3099c070492d81da24b2736d5510ab139aeb0a830c8b8b1da42e24e69983a12fc60a4e679c6612d2731c32b09cd0fee1ae83fa923f247c19a4e6192e64c3271ed1e323ce11cc8d84e3b9c7a38ea72fceaf0e0d39661a8834f0eca5e1272bc33d0b2a162c8e54e55969636ac20d8d829ca35b9c2824e4986a20d3c3b282010c49391e6c78c130a2e361a658d7352d710e7e1478fb487370e6c1cf4c93996238f45be8c9308ce11a48e54cb19c762df48fa91fd08da4712649d1f908e646fa56acad51ab90e6e1cd8c9308e632c2649c39b1926470a722c50f1b0d39065da8c6900de2cfa71ece3d08ce11a48c14e3da34211cc8bd4e378ece38da644d5fb2f1a32221cfd0eb073e471c22a91f09c7746748d3846d22f938e60e08504985f30cc2898c2e9bef00446fb4c6198fe077c6304e378ede1ddc0554e35860a27164e290b0824f049c98c4c5798ae37c25d9c30d092e2ecc5384e338ede1ddc3bd80aa99a30c9c0474cb188ba46da4e2c9c52add2db6bc68b6d089932a66688cb106ba32a21afc35f06d63502717c76f2f4938b660c841918212e4e5c78b929c5748547b685809c5316441fc4e21803e08742d880ed0059209e3cd88270cf929263cd8a489c3319b403349a98a365972053c0a71351385e2ab9277126d384e00a9664832b0654708c97f291d2bb65768c3e9637283c58d402588e61ca40124e0f99425b84664978b195d292600b8a489c1b20cc93c4e0b901235b407883ca942f285c61f4e079886077c61e4ca797c20d8c6534e05a222443c394910a990705e4641401984620062700c5f318f9009601283aa9a573e9482391451362445a16ac22d05a9320e0789782957f55ac55f8e1e93c7278c6ab46c586c20d9c695402591ba009235fc6bf0d8a16025d1ca7f0b020edc5d14c7d8b223ce41314b7b98fa2dec2638c829bff16749934dfb8ca630c26fac2af06a93006329871697632cfc6c484191aed2ea62ce954e8a031644280825e93b717c4c3743c5b04e0f124c2c45d13b5187630e825e92af255c4c28bb106b62ea232dcc010cb51f8e98a87e325e937c658c8c5f18ce225c6384def98e2185c63a4de99c3e5df26f2c3f9212d378e15f904a93d327a46374de18ca2003cc44948e94c3604453045aba6f64f0a256c5ab09593776bff8f7a9bb3192c7e34dcf882603c49e14dc3817e275a6e0c9730b0136fe0ad84989b7b4fe47bd4605814a1812429d56b10a536de064802c9b6b167498f4073806a01ca53dcbbd0c2e2f02181c12106051af608c96fe8d6f185c6d345598d7a156435b415d82ba29ea3abd297109223941b387570a7653b25adc51716b536be92b9213096212cc2e096909aeb039cb744ab1a8de2ac26b6c7c508192df65bb8bff16fa174432d4d33af8e0e2c6b68de2959f0e6428c8ace8cb7196c69983631ae91d6ebb6875b2d1130262ba8c089af7356c2e88d5892b735dc6c68c691b163544322895a9ad330646cd89271b4d3036213892697c7143428c8da097bf35446c7836918252e7632980170c52255436f827b0b892df65bb8bff0ba23002365c6c30d961ce25a9d06b2aee45f4802845f22f12b7e3578afa824b049456f8b61083636f256fc417083a2d4a484c4cd16f919de1b4977a879b0f3433b482b82420c32414ca2319b232cc1b48be28cb7300460644fb85ea3a4c9e841e38f0e078a15ac1b309f5023e047837d06f20cd2047c2b5011e4b3c32d809102125bcc02b805b15be34ea32dc3ef0122003c2f481092de6015c02d80f7007a58341f5882a811f02440628091056a242415a8b9d012253fc96584e709ca00f4a6c960d001e0424b79805b018617a432d8bdf0b4a0fc44988d69011e20a43b3876f0eee0f840554d698bd23b342a1977d1a8e456a5efc3ed28f62b9c5ef8baf15e60a2c49196e52122426c85e909c973b00f4a6c960d01225bcc02d800f0bd20ad40848adf270a35a2415c82b173a2b7e3b3838c856b02440628d7b1b5e0cd4048800f2de617a40618057020e) (ReplayFast.packedGroup 6 0x71e0e38a3c891b121c4058017001e0cc419983070d92121c240848d0b4608f43d38bad032e01f47338ee511ea150c08380c5016a27743998297221523d6240848d2b1623d2772c0171d7e23d42a191529ccf4d4473396d891eb08f448c88f50eb92eb600b8487091a08f41d78bac9ccf399c370960300b60f7c4d04bad816a24ea52bc6632d490c6618c8a5696730c645d6822916713b8e89093f920a13176109812b12592f2615782cc8d5b005c3568bc906412b5641a8ad4975b0c6452b8bac90c70d641b38c5c8fa7218c3e94b7ba22e2dec8a044f989f241042c5911e9dc3337cb4f4edf804610e45a24d63a09e4fe488f4d61a2464fe48294a85950a3a72416c82d1ac610746b04a578462295a76ec367281d2fd600b802d17ea033a76dd11b27f2412a753cedb223936f66de8f9e97173a9c5c5474b8e9641047f68f2121e11d2e9fc874b20a53b6e9fc904c986744f48af84eb22a1116e239845b22a12c4e6108c3308322c4a76cc1a1011d2dbe0d5808e81eb027c07a474ba7f21d2c7e94aff95fe2dba5bdc46f1fe524264848b7a9dab18e400341d3a12e074c8804e7da1fe3fac23a910a9c7b11547ec45c58ece171271ac22f2a3203f26fad14d08c2457a6d9c6391c9133463b88508999b22fc2c59598986f1f040058076985f36cc5ac841b1ba92fd641c812a931b1cac4c649878f12261a09cc2bf0271294e3c98a5297ab321cb834b99a07639f257ec79d0e892b7600b8c3695b316545ea48bb802e22ea443c05d1c691c6e38d8df48c07083444342e38c060b8a4fbc32519a1250612c89f68dcf1d9c37345738ae62e621b9c373128127f63548adc8e670dec39943918b3627f20e8c39103a1244e79a891294fb1ddc53e42b185620d524e7c9cf141927ae12c89ea801b117400647bf820e1efa4c6c58d1319261e20d8986959f0dd45fa4a53899a5a5a512ca2515f918be317867a91fb23f45678c2e902338f456c44ef89de20445294b2d819a5bfa595c7692a592c9e5968b271656106c6664bfb86b22fea612d7112e29301e61281df180d204620e88109da3411c767d299222d3b268bb929920b13b0e300971f28293b063c793749d7b2af48824eb7a5fe1804b8f4ea799a6328cb5d8cd69c671e7499c42e385c65ba2643c7671c652e069a185588bfb17f41aa49099212321c2608b80921312fc484481d881a20742074ea19012103c32c83ca9d371a940948e889903320489f4e9593da022a632d18f23261bbc8ca44f398ca13cc8ac847722a539de909903b1ced335666a9142865b0a54149832d24823a6c73e4e8fa4824df474a4e89925a1f144044e81a2921cb48a14e7d881a103c02e97429cb3450472bcff322923e94823909f0b2a061c1fc4e51a29a3fe4232915e9c930fbc0034e3585be09f270ccfb11f5611747d34daf9296104a6b8d86924823a7a698c7652bd1343e7d083f51f4532268a4914308ba44fa605d10d0dde444259dd1e323ce11748ef4007818a001c6448b3b1816016401e808c9a1b00fc0d0808a99270054b4e433d9cae0cf4838858720d9322600382931676302e15e82cb07da302a62bd17d27f2417261ac92d0825271622889c497bf3f4c94c8fec976b118c88b4b9f8dae05949254b9ba09a4fcc88e42e585560b9256ccad920e92cee0628b3a96a700b4496988696772d4c0038333007a6092416c82d16752d4e003805b2f0d2cde9fc91768b7716ecabe4877925a21dc2074a9189ca5a8c7284a8f88e64fe24e1cfd328b23fb24dec295263d2606749829a92f734c407780f3078d001e0038599057a0b2c1f6968d0bc216dc605495b80860ccc0af4927a0a642a41448fb091271354a5643b7876e52d2139ca8f112609cc5cf490daf123dea449ca8f1a1a343a445d0411f3e0fe484c482d966e2ce23f6c2eb13864f2a351c73d0e7e2a4234bc73d0e7e2602261ce190059001e00392cf098518b64bd829a898703141f68007057a0cbc1918c35167a39d46018e771f110f8e0378f5e85cb0b44172431f87c64df213dd02928b24262139c4c3099e2e6a003ce8f000e15fc31f8273057a05fc19983070616303c5c789591cfe3a9443f957709f2413c7e985d13002356c6cf8c1d124e36b2139c0c51d1e001c12082bd0c7e15fc47482d30a9e06941998e892406391ca4d8f9081672bfc6b84007800e3e2414d863f0fda0af431e862d019a02ec0658335158a1b7c9e880b281830c1443f40b396ee303a003c63f1d1e0af400382cb019a0c1c6078e5912b1001e06280cd000e3a4c31f87ed057a0b2c31e83ed1d42303c7448c3512b21cb417e8d6d1ca9001e00380c10c7e1fb4059833504f609e41394277aaee3a92059c0070c7e02cc74782bd060e39249298c888167001c06087ed05be167c15e833504f60ab44498699178e36bcba74007800e03043f68335063e0c7418d97fd05964de406680432fd661a425c84e301763a9a003c0c11d1e18fc3f682bd0c1a0cd4187831b05964de44de80cd1926256473e895b000e3a9c74080b318ad031e6c68c690ba2362a060c27704ea18fc3f680c7018209ce165937904e61b0c44542738b3e138c3668f690176032c01640c184ea1fb474780c10476533405b40c1818e09cc13a87ed1d1e030426a8697176602ec0ae469785520aac0ae8a708183031c13b827304ca)) (q (ReplayFast.packedGroup 6 0x5df451a83eb2482169601380f709ce536c2d2423d85360994182832528e6030c0628027147a08f2038c1c7008602d4122810b01ca2504b7a94732582030c062832500e2005c489977d0ac60574aa78743181d0ace15b82b30c0e58ea310c607056d071e0e3864f0c411b8e007859927fa2572327c295001e16640628c251eba51ec1f6947307de0c9432792f714e24ff4b7a8027001e61642738a430b6e2b4a327c599001e2572310c1c7061a0cbc1928a4b018a005c14a8287004e003c07b8e1b0c42193c54186e31eba5934bbe8a0d133d1b8e17f87e30f4d193e00780bf0b3a3a34b7a85e1092616dc094977113ad18860078e1b004e030c05f80b5018a005c25d84e709ca1d2432e89f50dc65934bbe864f0c411b8e06280e70cae311c95c86e293eb167423d85e10b6e27d2525c3251496202a528d7031759292e2b482451392031495496f5061a02fc08580e513d6559400b874d0252009c52593870ece12e45d984e29497091405f801702161d341868129018a4aa4a398bf701ca4b3c9fe80c307d621bc3384a478f2a33a2521c4bb27fa009c00794db29ce126453f89df8b3a17823f1c4bb2dea51cc06180bf016a009c0078e3f29b6539c5588a7f1f1a17842ce849524ea10940168e571ad2320c4f947b5a9b61e9e8258a8d27f2446a2b4c2450ad11d061f787488bfb0fbc3a0430181462d8a0e3c1c705fe0a1c01380f727fa1d241f683ef03ba0cf4180849929b6267c2d2d86913bd0c0619e8287004e03dc78c862d08a20a42170cd5706ca30620f7cd5106ca304a0e3c0c3065e071c0628b1a838f0cbc521880b050e071c0f783ef1c762bac62b41ef818a009ca6d80270baa0c020e3ca43038e0fbc24c41c7804e0cbc1928a43101607bc0628a0d29ce02d424d800f0f4e1694192828701ee0a6ca39977d038e61a474985c30c060b843f1876a83df114414380f720b646847db918f27f21654bf4917b03de0fbc9024423b066591c2fe430188460c043da8cbc94870c3452180bf016a0a6c062832f050e292c749802709ca126c07b8a469497009c272849b0536096414380f704ea00b417d94a330d2291e58d81c6948702fca3980c5061a09641978325001e09149608071021660cc3a68bf702524e1c3b285070ce129062d0800693e7009c0078b5f099e5b6a4cfc99f253242d4bf48fbe933f41a48178bc31f05246660e8d5b1b3e11046d6490d9ab2306c6ce84411b5518b65218f1885d345148238fa503da4492161c4d52f190a466b18dbd2b8a4fe40f69112847b33246508caf2a862e220f7c027001e292a0e3cf9d221a3fac5209100822f00c408b41458e5a27cc8b240c7a2ba1cac8af4087964232ea03ecd1f176e05a45d04027804e053c03e820f03de009a03ec145004e005c5284071a8e618b2013c145010e01a411e807100fa1db43128ebf004e003c83c800906fa0dfc1bc84a515861324148407d921a03140a28197064e01f416780e7133e0b0c0e382e880fb0cc419380c5028a06840438071004e003caa38919018e005c0e3807d2dc2441c88484591fd5031e6348cfb018e347413390a4923305140cb823d020e0872174c2e90cad0a466348d5119f6031c6c482911a39051600b891900860514543491980e22462489d6e92476263a486c00f30a91d0eb708b1b0e261e743a1488b9aa2246c6c447bd9b3e17446ce4071818a01c20f5cbd7183a174460d407183560cc4199800f0bd208f4199888b28e64aa4523817f01ee07ac27c8ad700e23e243de890c83d702fc11e83331116042c07494732552291c25d800f03d651b46a385631f5a244c9b38c3e83d707ac56b8f8883d707ac703488b8666003c2f49473047a4aa4523833302fe03dc1938a6d1f12308c27c8be71115308e05f9473047a4aa408583ef17ef005cbbe874d146a0becab24be9a2c2413c162910c97cf4a643de8f7a93b32c6c4ec47b58f6a146c28c8be891a7161433588d32ab12eb665f8ca1195e33245f08a6b19952cde59b905895072a0c8e64b0f9846318247ac3ed2e222022032c25500ca00b23dacce70a3e2f9a2fec0170bf91cce64384b8804f030c013439fa3260e7c82c4027864e23d40d081ab002e009c787849100fb065c083808700fa08f43da873291eb031447a4071a0823e7c038909885fb48e417e4ad58eda51f2530d03f21fe20d49fc48f582ae23d448cc017047a24640d64a3dadc24c0458d4a299fd640fc87f89af21dd246605a80bf0cd923d611e83330662003cc2a84db004e11440bf8f0f269a34ac954947301d253748198c7b14da0d9456a475d9bde30fa039c073006a571a38ccf89302a2982246c5111c9510f6761964686bf10f41af8c1f06c22fda21ecca719950ffe3b787651a6d009e0618157004d04e62f981388573549497a82b90e32140a041c3ff2c85009e062800f010661541938331066606ac0cc84db09761234186843d1f1208f4954802704f90bf617e8580887b08f40078a6102164aa4523804507de039407489eb03d6263cbbe4083847a020c9e5810a8107020c0cb848d047a124c1938017087a10e43a6875d061a55c4587956e887b1234249830d2ae210f2174c0872a8e4c1c174899f0ada2a5221ec259087a5812399c107016a28a4399880f039910f611e843d12321d72399c10712fe1cca246c0c30919) (q (ReplayFast.packedGroup 6 0x4940ca86a72c561224052847f039211442fe8b3d1bf249047498a608d4f056c092819509c917f62a18aa0894b14745ad43a3a346464c8c29189178a4662129c2532b790516016801f0cba3d0444540c79c0a0514063436f817200b2128d10f218e441c87f90ef212e443412885f3072e1a4c2c78e150745086688590f906724352092c1251d460c2c10c8e4d1dae2a3c7624219850e3b641a141258d4e049410c820718450496252836f06160fac76b83a10eea1dfc10c876d0bfa574c75988091d8a1ca409246a7894a1a9c0d2848909cd1a9e3b682070c4a3afc3ba820f0ef6010c353882529b612f42b383eb2d6d1a9e75f82150ef6120c25a8954894b1db4103855086df1dfc3b6867f06de129407089f8894b0df41bc898886df1dfc3b6867d06161dd43b682070ef612941f781a506de1544273847f0d4e19324fcc77f0eda19f235ec1a30912281478c8245020e1af43b6855092fb030c4fc416f92fa05bc67349f98346324c01f808b00ae12240af942b0762159c71b84e313f24c4471e84b893f307043e183eb13f138f60d18c930122122401f815f1e321d9c9de4e37834600fc2448c9302be024411d8f189c1f3c8c1988cae9beb04446f7c1d71ecd1a5e2cf86270d2d378e243984292bb16644ae4ddbac12166c34c870a94ef1dfc3b487770ce629da53dc027001e29ec5c44bcb81ce308a5c3c7a126b5119e233847508de454a233cff708ce3fe222cc45925a525ee4bd94ce85c71034171840e96ff03245fa4aa1a3d23f2483b89b123650a8e15187f692e308841128b8690c7218c61d448f8736123c59f449f8d12127a36ec793179512c63cb83710dae54fc18a41e39aba35540f18c0481c31b7407084a50cea19cc1f7864d0d3a1a5424784b092ab0ccca7346dd81c2129433a86730b32005c32686290d3a1b7407583ed154112c61438a8715710e368698de3221103ae71b84b081c318e400780e1094a2e8c31a86750ce63b4c3b78971012200f4a60808d09fe08d43e140e1894a18a45d186350cea19cc2cc800f002e4f5c76989550b720fb4ae0987701d60384a6d8b7f1bb5038600795c130ee03ac00b86fd071a0382075d7dd13d24502070d8772b82005ca73902d254e29d429d8da51b26369c6be87870daa2b842a193a701d60c9c68080e11a412b860a8816b08590e369a583b715c20cd4101838c9bb712f454b974e974719d42cc89730bcd12965d18eb30cea081c3128ebf094a14ec7624ba38cea081c3128ebf042a18e4ab4864d150a2774a558b08954316dc1e28aa1174537062d184871d1936e6149808e9aef0a546da4d698b6e34de2cd85e09a3f11ac0eb813a8a8b1a2408987d5119a3eec09e86b90f0e151243cd5bb2bb2576caaf88792b6532f64fb9674986b005c01f8daf192630d265dc059194f00f4046419f80b202320cac19f032911262c5828f089249ba0cac02703292f3e0c3846f12d1282e5058bce83ef07dcbe740ff81fe0c524edc66b13b53246b6083348de71e4c3794c8f845e03f2646c04f0512296263bc20d0376244230ec5910c39318636484e288b73ad422d8df4907b005c41e4ae39b724a5a508c35f0a86315a445c4b709661d9c3b78509133120ce4458e451b11116622c846f1c79116683384591fa9189e3cd859b0e7a189c3398a111b8115862cd878110662b8a0a3c4bd29ce051c9e5452da07a407c84a44f78ac22cd21a2c7a126bd07fe0bf808e837300c42c3813f8d16044409f41158456131cbcb40998f1e1b54263864701ae08a41bb81670a5a1c1c473884b109e211c3ef889903fe231c0c6950d013213dc08a834500d601b40dc4c5d9b4659746ac4c4f804e01fc0474c23804e023c0854bf797ee1e546484bf7991a1e3c6474be7804e023a5e1d6a912712ede0138bad8532023a5b1d04727f2445a4cec59b13392c86051864295d731dc76d408d811e009c0464ad785323b622edc4350bb618943b796ca95a71abc99196ce950f12f4ba784bb152d018616f806094b300ccac84a518e5e188a525c2871401291e6638b25083a3312521cd7708362cfa51ec015003a023251ac331065e02424facb1b1401275e02d8d0c8ad315a47d6474b867a1d2a4e4c4db0669267e87d8f9b051e40f2489c20d18b921be1ba83711a311f8e60d8b0d1822225c60247a79fa63fec1478f748e870efc5ea46e38932480c327cd8b1aa235dc44b8b3e8c0f31bc5bc8c73189e0b563c882d48b833c8c6a38fac8b4b5ebc60e4577afea44822b4c1871ff5071e6be94331a0101c60e380710ad20fbc06180b50086031414380270aee5de4371802709ce536c1cd8eda8aef005c02196f5001e052c3a6891130b115a603881c728e6031414a8325060a0cbc2d28577018603142e38027001e386cb26977d0ad22dcc5068e0e8ad3005c06180b52dea009c12293fd0ad22724bb8815d14a116960738f5d1bb6195a142c791148d0956b1f8d78847b2c6c75b96e080e3071c03880c507de0fb40618043004e003ca3996f50536095411e96ff2f7e5de46fb8325065e21bc2d29587050a1704c198a3d09724ff45228e3b14b1169696092410b4a0a6a11ec3ef016a010c14d833d050e114407b814b00ca0a42038c32f28e601c406180b5018a071c1438305002e0a6c11e977d146a09d40ae8607147a2802303c0c528e6) (ReplayFast.packedGroup 6 0x5d440541c78596071c158843d004e023c1498c251eba51ea0e3c2cb0562071c12186011aea009c6118db928f63d4405187bf1eb9071e06182cb02ea18ec158843d17ce2c6c2d0863b050e3d4471d8c57166e071c9d4854285630bbc31d82b085df02d421e82cb2c8e55a403886011aea009c40c965f29fe3244100810a85630b2c061947b1ea20fb495593a713b1070e92192c882eb03141588175048a51ec073837f087a009c12b96470b424b046118b211ea202fc0e1880f0232087424b8a7309c50ac69fe81758a5e18eca3d852f087a18fc12b80c306fe039c7a880a307de05d426f92ab28e612ec1f680bf24820ac417784c50e310ac60138f510e2651ec158833489bf0dfc21e807082eb009c04781090fb6190c552821d02ea203c26f452f859651ec30089392c8e1684297914322b644748268f1310be200c2a8959d1f55154601382511b724ae2297cf510186009c2a196a32a4910f62cf8f6f0b3e180412b843d0d82160221ec63f0b3e15bc39f873d0f620bbc183843c85df039c56e429f8b6e025499642558f8a0772055c63b0e0202aa128c1c7004e023c042807f0322031412a800f2db614bc819829f14e6042408380c318f602d40168a810b7e12ec1778e7906d6214c013808f05262edc034821d1be604840d787db0a861f744c7825085df0954013808f00fe003c042852f14e6064405a8109005a041c5408a450b7d071e013808f065e27dc14f800f004e5b6ca6e80c50ce62134475884b105e1f7c423822b06e21834047808500fe01a422481c7031a05942a8429f84aa126c0738a190b55071e40d800f29f2009cb6d802f141a25b44f9966d1a02071c3238d21053e0a7436b92c91a7a231c17789d5128906460c883b10ad6010412a8a73001e009c12a81910762158c34a84e729b61b94b3a87770aca0104b2480c51eba40ccb26888c8d2b06441d885632c060954013869483230644007852e8323009c047829300fe09540c8800f008229cc34a8f4f1eba0f242b680c5016a0adc1f7977d20650646013808f04aa1b8403f96030ef6010400b869d0212041c05a802d032220aa34ec0b502b9064602084872a2e064234acd3b096d16fe25a84b30b7e0f222a8cd211a461fac68d4255804e003cb6d867129ba1a540138671001e5b6ca6e822b04aa01a42a846958fbe212c339c707252e368a338c0270c9b0cbc04745ab801e533c12a8027011e005c1498f5d0eee02d42d545fd9b8a35e22d5c027011e02143218cf70cba28e22a8d2ed277d13d601980371ef1112622487910f26355a224cda50f32356a215cd57083a35621e1c659081a0f0c0ee83c7af0e00f4199808c87470ec402088e901150e7e7c4829b187d0d3e14780510066296412f92890f92112411487f90f1e56e4c3e41e3808202320e4c5af199905be197824881674fe4823409587de03840e4801b001e005c01180130ce62d4c8d7864d0c72025433a828702de1a740f1876f0166569a0f1c287012a07240b786290bba1664339867501c2005c53180ab0f06139426e81a50dcd05be00b80230036004c3398b530c6a18e43ba8ea32ad25284542800f0c96450c72e816f27f107260e48639012a03840078629069e139c26e817101be078a1a7c64d0c720fbc070800f00fa1b0c339867514aa125c1be9569086e2eca0e4c64d069e19d4339815b07de07221a7c0951e3203820f1c639001e005c2ee85990b020254339867501c20fbc0f1948f1e1e295478c41e387de003c00b858103c63c3c05941e387de003c00b858109ce050c787869d0d3e2dfa0e4cf0f14a902561f694110cea15441018205040e0384169809509c618e42ee8673001e202406f864d0792260a04ac00f0cea154410380e10ce618e4326869f00fa0252059c3ef00fa295204ac695061901f61a7839f0f421544101821f02b6523c092819501be378426a83c7259e13d424480a507e218c431a860d08fe072404a84bb025a0c141d1832500fa2464556818903c61f7c42580b287474b3c26a845109762724544867112322ab41d181e30f260b2472d824d051e26c4019959d18ce31b4635917922ea10ac3fc434f89ea056c244948f014a0fc41cf8635008604940ca847f0392027c06f809314661144b158305069e17f42a18a1115de16aca3a45fd8086056c049948f08fe072424480a507e20e7c5198305069e18d42288287142113d60ad8489291e02941f8839f0c6a010c0498a3306be0c141a7439f82b6010c0498a330bfa4bdc1cf84f5259e5b8227ac15b291e04940ca848b091202941f8839f2c5617f423f876d008628cc04992f70392114425d8b3d2dc20e0419783230bd22a844c98a4f157a383c27a439f88fe122c0ad948f024a065424480a507e217f43b680431466024c97b81c9013e037c228812d0d4e58ac1cf476d813e23d21cfcb3d166e0a1c1cf92bf11651a9e1f8860d09aa4b3ca8d8ea1043e1f8c41d81d90fca21243538d59016636a2353d3a31a9e356c59a864501b2106c76045fd82b61224a4780a507e2183423f81c9024a065425d812d0bfa13549678b1b12322ab44868b0b03c64e8c42781fb0fd207cc0b381d9182917f60ad8489291e02941f8895d0086056c7098125032a11fca4781c901be024c519848908a258ac35385fd002e2cf45a9877106aa0d7a353c15b291e)))) (q (q (ReplayFast.packedGroup 6 0x362a017c84911ca213c42287e9108e009c01781b30e06145c9d9979b30960f3c9208c2f0f0e0a945648d671b620dc41b484a907ee52ec46386d311890a960138a4284d3094ca8e857f11d2009c6c78cfb1826362c06b86470446290c7398d8703661c0c13484411aa109a66c6878726da3614567832b1a39094e4748027167d08567409104841f1a2423281132b55070e26283dd2bd903968a285ad2249038e00780e3057a5df470d8d7481c70af4bbe80e701c608340e1904720a2413c335858524e2039418d860281cb041c7bd904f01ca038c07b9029141202fc01889411fa5070e103810703862b02103c5910b1645820e1c2bd2efa35d42b68205040e083c0e1804f042a429a0e1c1c3040d083e15e810701ee083c12997e9213d083e33580e301ce039415e820f001e094c14d8c7084a735d42b682050429081e07180e7020e039415e977d041e35d42b68205040e013c8528215872e0c94301420f850e578c7c4420781ee4a1a0e1c0f72fb506d67298dde824b120c5d440db85622c2c57f40098012393406d828b06863b2a06dc0db1dae3c3c10395531d7e39340da81c31d96162c0928e27060e3a640888e9d041e13345e681d71d89083e74e80db1dae3c3c10395531d7e39340928e27006e070c76588bf10021f5c68f8ec4840f39340e18ecb0b160024132837d06f2380c14d833502fe0fe20e1c1251c4e3c3c10a837b040e083c1bc81c31d7e3a740f4824f1c0606b40c3895707de2b52127c2991381070e06d8ed71bc63c3a0dac1251c4e036c76b8f0f06f6081c1078379036a3a740f4865b0d92552c7018de3042a0dec10383791d7e53c40c38b74836b04947138e4d006e0024bf78eca81b739340928e27006e00242ca80db1d960a2c45f87ff119a06d475c95711d321a2c0e1824f0d71070e0928e270386093e23b8ec48387049471380091c9a036c765828b006e22fc3fc8823036a3ae4ab88e990fde57e434581110dc63afc787847b0ffe233440185af0b2a093c1be837f06f21a0c5e6955d0e420d8c0bf833512be29e467887f504d20a9474541b58012393406d8ecb051604947138037117e20043eb87f911121a2423287d1122e496c28b8ec481b71b8c72681251c4e165401b80090b8e0d0c4f787f90ffe489444488cd01b63a64ab88eb90d12044c23287d1093e10c4aae87870a8a070cbd040db9c9a0494713834313de1ffc46688010fae1fe44448823244a00243718ebf1c12380c02785c70b2a00dc6f681110d161fbc4358eb908ca1f4412989172aaa496c24f955d0f0e06d42a282210ef6036caf9486b8dc63afc787885788f6610a371ce4d024a389c2ca837d06f211c442b8ecb068627bc40086e30fae3ae4ab88e990222557490b817f1c060a6419a43439e1e0a1c4e0834290af39340928e270b2a00dc004828b117e1ffc37188cd1d725634ab88e9890a7324c0af480f895e573a3f6c79716651fae5db808a8fbb24b420747db990e2d123e4c11121f91efe88281d722851ef625784dc8f1730841ae8bf88f0308bc36b86dc8eff1fb419a477b9d562414b2b477595ba0814312476f844a3a422fcc72b0b1a25920e8c5f903a11db65b7808f034e189239acb1b0e6a0d7a3a2c0e10bd11cee5f38a0a8e73016c04644f589ea3f5c0188f808e0331d462c8c67103e2f5a2c1c7bd18d90b7632382dc89fb06ac6dc444d9d1e2cf2000c5ad2b7634d446780012ce50f2e7fb86ef07963fb42368fd32a0a215c3d684fd1fc21c044d88f7487973f4c1e58287051e0a2c7ba8fe1033f01040cf43cb87960fac7f843cb9ff21ce47f783ad0b423ff42d18fff0e523f4c2b385830ac6171c2f88ff30cf619ac30d88e111be22c446683cb1fea11746c543cb9ffe113400e812907963fa425784f30d0511367fc92fd089a12bc2748ff709e65fca39cc5a11ffa168c7ff872907d63fcc7f885f111a51c661438b6e8e030a4c65d45fb8b021c042fd87468dcf007400a808c8273164409c4005800a098a372c03713de557461b88008dc71ffc4668801006e1a24448849e8dc30494552439797964d62129c39704a50656092819486af0dec1ab46a7802a3b7a34fc09514911a76092873a8c4318849e746958f424922339c0412855176e26a85da86332ce429c83188c6718cc5204601976e3d6a0bac00f02e916fe02180cf03ce04944d645ab841a352a1b9c90915c90d061a083728ad71f147054551a52e34ca297c03d10ed137e3188b9c84b3096474d43c5824a3842156c5b70789095e12b82ac882b070400b940328020f7473988bb1b561dc43ba8e391d76368c297878b098a109421a84df168e365420a82310766154411a8fcb1779154600b80c9017221aa297c0c3167a50041ee87711d76484426fc0c9125913161ee81dc892f135440542b78cfe025433e40a7814e0ada247cc3f0446261c3c48c3f18ce4e6449a8c6f087b39cc63642ef8f1e1e246d641c785de071cab486010c76095c643879d0e7a1e04360873928f50bbe0e38c6101810b0e16196048563088411182251601071e3ce87450e263d42060c3d50a9e08ec2a981752c8e16842cf8f511636071c739860d01821b8a0e3d6470a9a1e142a7823b0b4205d42cf8c090c1a071ca488498838f0ac498884f3038e2cfa158c39b091e071e6c38cbf1b1e24d46094175838e) (q (ReplayFast.packedGroup 6 0x5c0f281e7017a1d340bc821c80c7018c00e804303ca079c3bd48bb858a54a2459c59b30b522c62ed87670eca13322c4c58907511fd604a87f48d071ca4234868291234f2c20946dd845e1b72446c3152e5a389209bc037026e098a080c22f020107fe14381fe81c7038c085488b87024d241b28bfa90ef003c5db80710bd121ae14385e9011110163c984050edd1a5e00b869690b316dc4e748439bc615320f1c1e30e8121062c893ac9033394440c8ff508ba3ffa41fc94718a520f666b978b196520ee5f0822504462c8a415d59d00663c2a40cce5108be11dc8a840ab8d521d22004c00901551cee004873a8bf700242fd480d80122352181c0090605051600481448d2f002434b40a9801202a2313c0090c4d1fd60048ba281d700240754561801215823e1c009107901c600480708d5b0024356478380123982351c0090d451dee0048e208243002409043ff80120ffa39cc00913951cc60048a5a8e1f002452e46e3801229b2365c009136516c600485b08d8b002446146bf801223ea35cc0091331187e00489908c0700244bf45f9801225da2e7c00912e9151600487308a7f00243e1453180121e0a08cc00902310876004821c8a171074a16448d83661232282c7a105a513be004879b0e2225ca266d4bf086a5722253c009002e49e438786be893f016c653401f8012079438f81e7003d11be3628d4306b23592218ced30a15108e7f5910b21fe281c81f439991fa374c1cc8dcd0a3a371a1fbd8191d4d0f960d7868110750f2e2439412869f3f4c7f78ffb1eea081c1a74297801214fa043c297010d0dfe1159446810f2f84581808686fb35ec62f437ba09e0b148b0436d9f7a41849f9918085cb004c172436b8f460ada1adc009046a27fa172c02305c90b461d984a6857f1474298428b841a1412134c009002e1b8408381091056190a123c73f1f5e3e7418581e31f3e4a341238fab1eea11d401c83a910be200ca948f7a848f0b147bd41e38b461b24746409d83c6027431c8cbf0c6a363c1238c1306d63e72123cfab001e3e94a088d89176214ec28786511f52361c90883dd277238e446d80f12aae14a204ec09d07de091c7d58cbf1b1e3e741b583610e5a304c69c8fb1037e167c2114247857a37720f1c09d1b1e3e947d782471b16185c0f18cbf1b1203140668a431f5639cc72342478cc23ebc7bd85910cf6610c7cf950510b221b41348f950146114cbda8ddd057a091c6c4869506260fc4310961e848f19ecc21800f1f4a14e45d892490f46354404e8d8f1bba0d9c7ce41e3883a185c59f80c5197d02767d281e31826514c061809c83c73e940f1951b048e354414594b706b634e2145ccbf06ca3e720f1c009039e362404e800f018a51ccb7a939d197e4ebc73d8d87146e090c0d98e4b1aa102766c48b3f176210749ca8d8a811302240f1809d209e5d741b682871f12023c0d5981d051650ec491409d8112078c86b90a5050e3e2415f911f00821ce489596e5013a0fa489c42bf850e3e2404781ab303a0db423781e3209e0224beb945883c70db41438f89011e06acc0e81e308d6318a0f1c2871f12023c013803d0112078cc0b982505a20dec15f83ed175d0dee16880891f1200f4143808f004e609414584f912460db401c83a910be200c0f195292052410c1f69045013a5b92168c28b09f2248c1b680390752216443698170112078c66791ff0be62944631428b87de00247c4803d050e1ce404780271416022476c82cd29820fac2bf8a272dca103c15641e3a1220a2c81a408986f6430404481e306f6161c1438f89011e06acc0e86ef007a0db4238802702fe0b44491908512d21cac0e78ccf0596024a168c08903c60a1c7c4808f035660741bd86ef06da11c40bf83ef199e1cac2ac82d111ed0dee0448f89050e023c0cb81a71db20dec8b0981706da413c01b82871f12023c0d5981d0112078c23882c524fe1ffc3fe88cd10da17e21bdc009007a3d44186834b0f8627aa0f1d0531972458a044c36d03c600dc044437980821ce20f1cf8903c60dec8278379302e3e2401e8287011e06acc0e8027304a0234821837d20820faca8b90452db24124b7289ed1abd0df61b682871f12023c0d5981d02fe11bc4b481d718c50de62e789f715850226004837b03c6605c1438f89011e009c044828b06fa0de4a3d820686fb0af4162881922c10de61bc981685a31f5c168437b8012078cc0b82871f12023c013808906da40a485280370b160dec1bcc26310021f5c1bc437b857a0b1440c90a686f30db41438f89011e06acc0e817f05a3347c63141e3850e3e241bc8a2b03c60b421bcc2871f12023c0d5981d06da318c23592b9002e1da432986cb050e3e2404781ab004e5b949f784ee85a30bac1438f89011e06acc0e836d124611bc27c817f263a043401e82d086db3e241438ed915ee3fea153c2a71ff50d8e5ac8dd5083a37421a1c12b0a1260b2195c4db0d990a9e1e58ffe80070ce42c8872f0be60db441f8843101a1ffc153800304c50b8e01b88408563533c49882e2855b0b34bbe864a854b1944a678dce84d30b0430f40a78012029a017c241282e00ba129c651055a5702017c02711d200bc9b682691b1625ec521402f8afe23a4609951d11d2363c474802f293a3542017c25304d223a401782b107ca23a415242b191d2) (ReplayFast.packedGroup 6 0xa642528faf0bca0a6425287291f61179604a800f002e38345a544a590ae489c2ef80950bba005c3139843090e38342529249090e0a1c007801707d614dc2f287291695179600786611ffe452489e8c33006217945a19679225d1ce600781cf28221ce2252c095001e005c3139843090e383442b92270bbe17743d083eb0a6e12944c5862f0e731ce4394914918662d0a39cc9e111c118be51388ee8c5b138c16984dc8c4f215c9138dc1012a0a1c2f1cffd229e00c42f144a5894a2d742888b608bc720647fe916520a2172e4f788010fae1fe444487d11722145c92d459380fa13c670996fe8963150c5cd439595465e1a1c6d13f1fe651545da919e86f7164cc05436f814653020c1c41d04621e4403784cf24ca535ca22876103f207cc0c142e39c5a2c32123cf9f27e63dea10cc7b1050104e6bc49050826f035c080402b8b22044409b40038432033401580c3002e514c36086c9000604e412382e3060e5c0431794db1ea2023c1c685c085c700ac00194533019091e39e873f0c4e1e0a09cc02b061647dca2197190432000c047802b0d8e1b0406680c3002e4d741838335064204e43a384b10bf65df42dc97d30b8104e6015830723ee510c10c800326ba0cd419097012e32023c36486c7019a1aa4061801728a61e6c123931f02720b8c1f5804501723a3c016810d06f61d3c1b7437b811e5df470f85ed072a172c162837b28aa310427845cba21a441414784f0872b0c64828903f207a41148279047072a161433584f116a220b43d785cb1d520d643688ef085c74c7c00b81cf09f23c8cbbe80a3019200b408683390bc60dec171904d1bde4102171c2c522420b8c4d845e3a2163d9c87f43399fa63ff41628fea8273530cab2977d1e45000e495814f046a05fc01586c9019a4d74183970100060fbca668b6d11be34e45148d5106b232fa001c02b060e5c04193892b029e08d40bf86c904320334354935d28a61c840e781390f3647dc51394cd0c062db400192f51c3e4fd42b685e3242639dc983842d048e12ec19c862d1fa64134822904f08be13ac5878dcb0ba23722316c62d0fe20b141bd8ffd18821ce23f8d10d1fd60a3c39cc11314c918b6103862d069d0ce68249107229e44cc01982c52b0504e601583072e0224ac0a7823502fe1b2406681cf2e32510c5138739157e000ebbe813906724124883914f21ea000c8684339aefa231c3f88fd3207e40d419c903c918f3ff488790fd21b20ce622f833919551fc62c8862d1fd23fac0018fe28c5b044c09b4139a09a45348ae90d5221604e487c4219866618b401582190b3e1cfc06680c328a61b04364874f0fe2603452391408fe3005c04a819a8c5b00ac18588c70056086451387f10186514c1f68ebd1406005c3168b3c918f18d410c435b81920d6a3f8c02b043223d47a844b1a87e2afa188c31109611ef61888a5686830c441a045eb862217aa3dbc31129251ed618893368ec70c443f8469f86221eda33cc3110ec5195e18888ca8c470c44463421980561b24b8c82190d3e29ba10cc32528a60ccc01580cd0f6a1d3c33c828701864d740e788f7060e0c2c51382190cae55943de86231966334c59481de8f7b23648904623b01a119a171cffd08ea457210cc02b06161ed4066833328a6030c13287bd11f60864abb908708ea3f7a10cc0cd00561ed419988f7039e1c8406186a9050e5c6433c83070616289c14a82930f7a514c13288fb0432387c2f6906f0e9e188c471880304ba60345264219a0de48fc7498423069e11d4826821905c523ee5948b8a8f7b0a4c14a802b06160c1c3da80cd066623dc33c8287002e073c3de912111b2028cab282751b6d2366864842321e24104001911c8f7b00ac18591f7060e514c066874f01860054011801d17ea1ef427391c08f7b00ac18380cd039e1ef470f90c921e241047418003181d1ef6837802b28a61c842f692150c4660b446c88e309361eac401825d1efe41b4834955f0f7a419247bc02b11eb0c1cb8047b58cf200ac06683072e025194bbe467980561b1c746462d8d821b1c3e242eb85d62acc82042eb807600dc7f641598ca60ada015c6790e8223d401583250666056406194530e92289cb888e490f6a29c424c871329a618b4a3d82b105d62cf414982951a551ed614384e70f6923d60ac802b0666514c228874109ce2a3233cc6350056005c706879b1c3a19e20acc1590e91204602b94b882b3056c01583330c6a23dc061815900560a1ca2988f5167a3c64a6d881091ef056cb25415987de00ac14380c3002e514c199814902b6056427394db125a18d459e881086df2c9c8238fa5228a0a3c703402b86de0c34015935d144e1d24b8891f711ee0fbc53881bf132e324247bc0c328a61c840e783ed280e2024bc688e10c6a2cf2470d0471fe632048a4436f80564d740a78334813b390404e402b81920dbc04f8205041a030c00b88e102920c14418802b125a1ab2470ca2706df238400b836f01721c7a1b7c8e1061a0bdc064801706dd23860619453003605dc3a4971113ee18fc2df83ef118618d49018b3d0bd234aa46fceaf19c66062148c4f905212356a2984e687c30f8464348d391a6369c60c851f1b11234e66d8ae91b1d23160eb813690672ec441948c381e24f1a407c2c521fd1d3623e880e817b047c02180272ef2))) (q (ReplayFast.packedGroup 6 0x192cbef8acb05122eba160c2870b3a179c2d985a707d64dcc1ef85e910ee616c4e0984308a20fbc23d888f0cfa1e8432597df05122b2a15cd8770bd103ee20582b91ffe0b04018914907d60f4c2e3887707ea17a49b98c731632570407d89e9259e61dc62f84bb2ecd0fd62ce985b004a17842db912f20a65f243fc90a92fe244f21e9d053050e102c160824f22920fac1e98925124d0f4e89782890b220a1c2ce8051264e42e41fa93270bd2179c86186610b4e0f4c43283ba88170fbc8b243df93a21032160c24f1f610ae6c2183eb02ae04147d883eb3086056c241922722920fbc02282b920a6459489e8033018e560a15cd05322be0af43a483df057247ec8f991a90a7613ac1af8a0f2a4a154c6cd42b9857a0b0416290e52342466c0518093057214ec275880b1b350f7e8ee82c52315041602280ad13da1faa054cba9244e005c2ce80ad01520f7c7188105081630d2280c0250ca628ac65344b1a0a6516489144a79e463e7204ec08f0139129624c92fc883f5574400800b12cd067e0cf808887a717c4440887110da107c1e9850f0c350036126800c892334dc012938e891f1324569442d829e10b2242c72b20a110ce13f808887ef539c50a41d3a20e43bc0e9910887c3009433d42678dae45bc0b282672d310f5e333862287a3185c76e43b7802e2f542db83b6879331c463a8b19091e2f5a1c3c175273d0dee2c3828f0dc90ade377803713de564c3ff855d119a55e2157c5d1055b023c7d640058b2a1a2445084eb11e623e44448803000a10ca12fc0250535073602c80888203234c88540f5969604046ae40eb90a219e204ac05d01e9018e2338fed08d6446a02fc68f281a0cd2012c05f004a61dc0314065ac562044a5c80550b7d017e15783330bbe1774012809500ca017ca6d974f0d2a1e84229862525060adc1e896fd04025be41c3405f80ca025401285dd0bbe0ccc157805f093212444cd83f080cb025401285dd0bbe0ccc157805f002e0a1c229806529b65d3c34a85530f424d7c31296fd056e080c6ed870b096e2a341eb96031b7a0f545ef81871559019604a80250bba177c19982af00be0a1cc3b8017093212441f886990b020f7c00782ad1da1017e00b8e8d07d661dcbda94e700be182c2ba84372956097c075405faf6a3a34c3b94e708a6133400780170d4e129c02280a30cba2d149c28065005a52ac240867300be320c2c083d10f460dec0668bc90492073410e437b941a031c4f089d2855f0abc0128095050e455c82585911fee19841f591350baa149a157c025050e2ae20bccdaf112105be00b8b52815f4fe4890406380c60a640578535150d02be0128095050e19848ab904b0baa3ea45e3803328d24564280915280c700942ef8095050e005c330806322ae412c2ea8f3f0bda17c42f98c87226a434c0578bc707b6011c5a24105807e26fc3ed805b020902a6009801b0152022a031c06302f205bc00d91af01da23ba0b7c0630bbe0254242837b02f2177404a802500c6097c25a876724920f2400e80110bbe005c6438a7d07c2056c00782af033a05ba157c00f002e1dec0e682af2921097e1058203042623bc2d84179804a0fdc0bc82130406097c03185df012a177400b84852dfa1a7453e448587b60fc21fbc063004a177c04a8017096e29f40518025096e177c259811f002e1ddc3b385dd07ee38ac0ad86b887ef003c00b8095004a12cc2ef83db050e0dec228893f090a3834a4782bd09610dee19994da84bf5704031c025012a005c02180a500c6114c67b4063814a005c021865d004a025403183c108a6388c0164063814a003c00b80430cba177443985bf057a0fac01285df012a0a1c1e4801d00c6256c22894ab08a62e6c35f94bf0a8504ce0c38c2a804b04cc1858024826702540998453094a097c14388df0ac24fe47e9837b07ed129601280171bb611f4252437b84be0254828858f022637bc81f4025812a0dec012904d0aaf4574162910a804b0094c48825e804b025412f82990cc23dec8289053006a00942af894886f7198404a829904be155c3178f7b20a2414c01a857d11ba0dea317d04d0aaf0a1cbc4825f82660254890813305320a1c330911d20823e7c2c880330c5e097c3fe886d0aae1cbc87f462f8266189e40790408bcb00cc7bb45e38672270a2b0d11927f2412229bd191232a46342e59058826714dc09992270532177c04a8e8d08a211ec1f58045050e3eac00786611ff2413489b914d0b2217c4089986f179a0af435989fa8a6f0254099915c894b177c00b85610f3655ca099d2270bbe025414381330bca3a3423d8537094a1aa42f145378bbe3a3423d83eb012a5ed428180170bca1aa470686950a86489c1f5862e894b179439485df1d1a025429b80170d52383425284bb0b8e36b46c186271b4e1e4477f97288c4f12ec967941111d213546ae8c1f178236640eb97648a6f215c04a80170bca1aa470692270bbe17741f585371fea3ff49828ff08bcb610c24383eb20a611ec2438133244e025414385e3012a17742ef800f002e11ec29b84871c1a0ebc0999227050e198489e85f130de0af416090db012618bc39c45278a4e51fa2e5c0370b9504ce14c92271b8217940998f748bcb0a647d84133812a0a641f585df1d1a11ec7d784510e5216347d38fa30d1204ca252cde3012a) (q (ReplayFast.packedGroup 6 0x117c023825508fe047c18581a502be44140018e811909117e1508d2a871b0a847d281851fe6489c88b803506164524823950510be200c1c6910511da4fe4a2c90cf254e0af4a3d817500c10e361508fa5222e00d48a382a3a4fe44120c2c2a1030a09548238857222e4fe4953845b208e274ca2c418585423e94151818504aa10948a29047071a4494072959d05d20ff43fc87ab2abe576ca8680d90f96226a1c6c255095e0a84151817f1a5611ec27142a385461f543df813a85b70c1c87942a390b61ffc12a82a11f4a411c151914908fa1a6416d85a32b3a4514ae685e90d9a005424884ef23910b6ea8291168547411c42d87ff05423e9401889ef1d0e4a9c6ff9405222d095615082db0546452424384511a560b6c15191490916121c12a8ff285470b6c15082a3208e0e342448ff313de0a1c7438dff254d0e36151913f0d120b6c15084511a56450c1508fa5208e445c019969f12924a9c22d9146854744fc34482db0ff222241c6848905463fca1c6c80110ba0b6c22882a11f4a445c01a940485b744fc1508fa505b645248238033071a3fcc22f87f9100222243eb820e88bf0e347f9904705b6452415089ef050e3a1c9538dff04a90e361508fa5208e0e348a2959d071a451416d9149227e0a847d287f91002217422f8915222d117e444913f05b60e341508e871f4a411c0199149060a43cc8a18c892c8a1f44898872907d2451a1c6c2a11f4a411c16d9149227e489c88b8461060a43cc1c6909f15b21fe44449555034a56a21c6c2db227e4524913911708c216e41c6445b8b32616a1c6d117208e51642ce89d2804300849a442db85b644fc1858ff308be450a16dc2a105b64a9c4598e8685b70b6c7f9946916c50b6e89f80b3222e0b6cc21914485b702cc88b9047060e43cc34982a11f4a56743fc888905470fac8a184a122610a8638c82a316c606ac22884e30e32411c1508ff3006e18048a282a3222e22fc3fc87ab08c644fc27e909f093612bc945912485470a84aa98cd50e32411caa991490546588c2d09147131a4412151c7190542554c293914285430a8418591490546445c16d82dd88e6450a16dd0470542068c04782a30956445a151c97d0d790a860d1803f0116068c01f801d0542057c4be81a3011e411c1438ece8543068c2288489222e023c14380b284df162437792f284ab04b412a8599071a441212ad13f0c02445c823846327f20a1c99392a682c716dc1444161a28a217488b94611f49043e22892032622116a04bc64d176e27dc034808f050e05840b1826f02ea2ae427384511ac63b8c04b866b1776077c5d5409782c209bc0ba806913ee058c04782871b722edc6b18ee3021e185c33580971a4e36b4a708da682c35a2c5588bb7011e0a1ca6d84511ac625b46dc82a102c205d4771866b1da105865db84511ac6311c12a8ee30cd60582150d4db08a22eec5df86ef1ac21d5c3648bc084ab183422882551a0a3694533853b1d4d09563068bb708a2358c26786ef1a023584533859f0d8609441f6825484df023c1438bb713ee01a40b1826f1ac628c48aa41639ab22ef40b18d2284df023c1438bb709f236e462389f710de11240878ba112d625bc5dd8bab177e2e5c36b92972cba5cc42e486471d52211c55c862309ce1a1c392845113fa1aec86482a311e5043e4fb8069021e356c6928163ae6215449c1837e821f023c143844913ee01a42e4810f1a32355c9ff916f04a21f7c55c80c31172596c2738c0512f2355421a81c2821f1124b988e5b0aa204b4425884705d61f7c40d818d06fe07e40b1810f19da28b451782dd0c8e09bc16d880705421eca142c9f700d2001c5068b89198a3284664822d050a49348b78d470fbe0cbc4259297195d04060d2986d0662053c0ab85551c922c6c080455582ae592c0a7833106160694c3681a10cc2038446985550c722c6a2aad17d233a3ee48d391a315de1552226c089089a3a1a2cec5990511048632181070241160601d8eac8adb00e401b96708acb15b42b2828882a308d40a88ab68afb05c426b94288aeb34bc144421b8f261e346f34077806e4a1403b405380a6086c4644561923a27ba2aec4711a3e1cb45c045359ad6456a293d13f2292411c2e58ff282fb180cbcc817c88171944c1543f5806e0b14ae542c1913a195a010c88b00410a262f380250bc100361f5800d05120ae601282b885130fac2ce937307bd00362ce800d05120094b8642898b6626ea07dc8632c0e30ea006c00d07de0a2407d91050bd20fbca2a82890cc2031c8a38e17208d03ee2f4800f0cfa1e844f4400d87de02b407d984308a20fac16085a70b720fd4205888f228644c48a3800d227d102e2ce83db08f639621fac3ef004a1d2443b83d3818e3952160c02513bd0ae62ce8d7327761782144c289050e270495382871bfd0a261438289001e17a2144d843050e0a24913815702b60fbc02283050582024c15c84512efa28344a642c18512005c2ce9843050e489c15c81571382011405d82c12fba4dcc35089bf29cd0b062ce985a85130a1c4e080fb07de16741f582890e924c9c2f493730bce0f7c2d980c507de3b1c53a89e10e521cb48874289850e01142ce985b10ee179c35085b30512028c5b480932c9a387c0df94fd0e2d0a26143859d07d64dcc1ef887730b627041f782c10572) (ReplayFast.packedGroup 6 0x5400b805300ee022c1d680e4823b5eec8848c0b1b51039602083eb0f8a27b40728493087e10dc4968ea081cb0fac4f687770082120c65a80e5023a16ec297408b80ee014c00a8041002e11ec1d683eb196a27b404681210356022a090c109016a048203bc07707d6077420681ab0ce501de0298015002e01041f589ed00ee10345a9849308720f0cabe4053802a010400b955328d2545c2d183eb13da014c1e1957d01ca26841e340e5a6a22d1405a8394819f0814c3540a990160e8a03bc9ed03ba20244a594b880a735b420786990d36244a00ac053004e005402096492a96023cbdd829300e5014e020954b00a6022c02c8091002a5924bdd8073850e3fac81f910d212e00dc0e44053802a010441285672c9255340cb81a70356014c199808d0bf2015418689f706065a8425981cb037e1d24c3684bd07324672029c33306f1005600a954d016606846fb9786802b005c0f381e5019a030c05c853f02860192005c0cf01523fcc00a914121e6002c07280528017002c8a480730b4643cc1d880a91fe6411c088807700e6002c8a4801522821144240913f00a60de4047912502fe0ed4af7967e80a7411c029914501523fcc00a91411f4a3a1c3f34077850e014c8a280a91fe600548a09047006e01dc7d28187220a22fc40087d71a3e450a03bc07700164524aa6807280ef0a1c02991450016452403980a91fe600548a08451090244fc08980771f4a061cab1904680ef411c1438293213e014c8a2858b01523fcc01b800b229201cc240913f0226450c22880152282557445f87f911120fac89884eb085e131c2e9405380e6002c8a480a91fe600548a0824f208e3e9427a818700a601dc6da830701c243cc8a381110b22274c13188010fae59fc072c46b228501de039824f1f4a002c8a4805326e644940288015228202a47f98187208e427c9538e2900ee451c15e80e10d462f0a029c015228202a47f98073049e3e940c3800b2292411c2d18287052a009484f804f00ee084471482bd0f76451c3d583ed07fe058c892928b00a6126c89f8699090217642258447038a048c1a14073802a01cc0548b7b222e3fcc82380cf21e626bc0ff93f8819f002c183914880e700548a080a91fe63e940c38b7b222e002c8a49047135e0b6a005c0a91fe600548a086a908e2411c2ca80e5222e04940988fa51a564a9c0c38bcf1a160f6498e81cf057a43cc005820900e6004400d80f7019d04c609282870262057e65d808882630494143808f02fe039488b90470b2a02a47f98015228211c4354950507b2600498e885521e644fc08687ab042e1a9484f849f224a4a2c24d84a4824b03940548ff3002a45042388b6281cb04940728fa4824b411c00a914101523fcc092828713de1ffc46684710d52093c8a286ef042a1562092c0a91fe600548a0910501ca3e94127808f228a05fc377855d228503960548ff3208e00548a086a901a600348a240d3830e11c41bd40b397ce02d413440a981a60fbc00a91410136451407291490dde451c05980a9208e4414a2a872b1cda24da072d46901a7026c05980a916c502ce1438ed91d0d02a600a9141061645242349142813700548a080b3227e02a42288455013502a68a180b3227e411c054911701a6541442a88890b3600548a0830721e60ed40b1912481a72b5c00a80b30152452488b913f208e45047d294a510b623344509104815302cc89f9047002a034c070946901523e940198d77254e452410a87d081a7034ca34914881a702cc89f91470e52034c33089d31309034e059913f208e02a47d280331aee4a9c3e840a9976e270405680a9057102ce82380d30616452456b81251f4a00cc8a19147002a4504234911701665412069d143208e00548a0859901c20c2c8a4846915ae0f6c4de9117254e4fe2059c85f10060a8a04dcba9222d00560698015050e026c88b98210165026e072914904aa11f40698ff322860c1c87991050222075cc2190471fe6005414382550542451414d858b0af6026c5e640e584aa04c423d8131002a0a1c0698ff3208e27bc3fd87ad0ff21eac2ca914308ee0a847d2803104aa1094758815f224a610c8a280e506f65ac4aaf95db2bb21a1c34286ed2a1a1914160415f8262005412a82a10af6610c14d413181a63fcc8a18477002a0a1c5b140d381a6005412a82a105360c2c182857b229243cc34580e481a7411c913825508fe005414381a5052a138c84f849b095e04c200ac255030a1144069801502be05849138cd482c309540c2845101a600540af914905ba445a0afc4910862472427785e8802b09540c2845101a6005408f9567304104c68928ee1222d034e0c2815f01a633541508fa5228a411c12a959d10021d3400a83cb02c1034e0af818501373fcc8a290470b1609341508e871f4a44940288393006209542128eb12b3a0ba441587f910021fec114813103021eac3e087ad0f5221e4069809b0ec5057e021830b229206948a290470b160a847438255023e06142288fa5060a057c88290f30006567434587ff119a039425783731d021ad21b9c4510d5e1384967837281cb0a847d29145208e56743fd87ad10021f043fc87ab0b1600cc1268e8704aa1094758912501ca0ba41c995bb2bb657643fb88790dd21bb432485f10bea17aa0c2c38d05423a1c0c28ff3071a))))) (q (q (q (ReplayFast.packedGroup 6 0x5f407a8060854b194c01287a3067605f48464011801e005c2e38e1f0022041407087f508b60d3492382a50619004607a801125720186007800b08a65ed4189864a8023003c03080251c3e004410482b88023003c008827901be284ca1b833481eb009400782bd2efa1594b268e1f0ca62a7419d82e9060e0d2c07a806105be0824c01821d046a037a07ad77d057a159470f82e906965ed4b2684530626194c497833b0016003c01292b9248e081407789e313d2329c41a836706ca03d458942e9aefa0af42b28e1f2c9a194c00797b50cfa0d4c903820d2922491c15cc5b909220c32033c2e9060e041415c8423004a005c24884310b6e11442f18b9b03ae0bd45c791f7144e0e44033835a85eb50dc5eb42e9820a209a15cc52d106a2b4453a82b9256604446f7924f0b1e4142165c859092104162cf83ef05d2041424886970a460c1c18580e10c02616c2288a610cea0794298978105ea0be4165947b1636289c92342f98c02616c2288a611daa15bcbc081e50e6a4ef451380b9019213fcaa0857285eb4234a1b8ed50ae21cd2174c3ef000e0ba4082c30707de0c2c08242e98aca1a5c49c4105a2b6447c88690fb1ff613e46fa408193820fac04081048563285c50041e78b6e16720f2c5b50b39076e013800f2d15067638283fa822f05940c7814d06fe53d408b8dde83271b2457e4191803605b20bec599264d052600d8408828b08e40e080f5803607a204dd49d114a4ed200fc027033a064c1e2401b82b602e40a7801f023e006c0329253002e07940f3871f0a8a1b2ca6d809b065e0c8c03b85e90a9639d4303409b83ce07940a78043003e005c38f86cb060a026c19a8ac505f23c7c981409b80ca494c0f3801f023e005c0f28545029e010c18594db08921c7c365801b00e2026c32e81451906087459e83ed01a2463c8f1844f000603d204dc1e7003e047c00b81e50a8a1c7c365801b26063c5414d401f81860c2c00d806524a6053ca6d80b90292494c00b81e503ce053c021871f003e1514365809b167a2cb43ee82b107da5df4523409baf9a41d48c78fc723c6479c59d91df006639ba00dc1db03ce50d402181e703ca005c032814f060a006c0a4817d01360cd20bed34b02f62aec738877a8137053c032925329b60fbc185828715d5006e007814f002e07940f3809b004a076c1f7801b04be05f40c841db87c2026a058d2832785026e0f281e70086053c182801701721c7c3659435002e026c31486311531026e00b8ac5066a0256229832080cb0254032814f09c5025606180cd00f901960668065018601f2032c01703ca01940ed80b10b9e1c7a032c043002e0bd40a4958105fa03340a7806505d2000c185801703ca079c021821d125a504404a829b12ba0f4c04d42fda59e0c1400b81e503ce053c19a891f02f61b2c301871e85eb02e432e42e98086005c0f281e701721974418821c85bb35745a58da70a1636aa16dcc95193e0d7464b4275805a09d438b42c18e260cd4648908b05ea298c36f8b1104165bc201ac03500763dea15ccf7b1f3e3eac9278f74854b06944188592854711742e541838ba2060a150c4d7076d05be328816e852b009415241ff841607fa0edc20303b5008e1968e8e8027004c011421b8f2e086a134c03b0bc9095603b8a34805300a4353424d89aa22c2121c08f0b81051e25d81468107020c1a4421791261262004c62b0011085633487bc84230e042a841ff837a31da0edc2130f85074e00b82fc83975cfc6d1405788de32a200dcd0d00aa015c00d8ed50b7d072600b8b3d07ba236c0e48563075a0fc431e81cb0ee2500428180df2901072e1ee92113062083457a41c987ba3aec21d87c51d12375c1d7871507e2032cc1941c5838a07241ee84c50386236c3b88659086a221428441c9801e14e473c851d018631ea0e2c7110d9222b429c81c9004e0bfc26296db032e53746b78541038a40cc0618c7b252e0d94425884f0fbe22643f497770ece072c26685fd2a1a100421289628397009c27296a31d9a57941f283eb2d8a07620e4c711002e2cf4a4d843b1bae4e6c3e241c585fe1314a7c41978e2224ca0c8c6cb0e3d062645c88b70fbe1f940c481f303b50616b9e830c81d71c0c07541819d1e02220b1c36705910586051974a8047008c05189b4814316542c891ea813f027c050880c8233092408c4143967a002a098ce7528a227a2092c0170fb9048e6d3965d1ab904863678acd0b8e101208ecd8f1aa2304c2208d86821708bc06e410987da4902073c7930f1e32da072c4b10bc62d54395905110d2448206ec78d0ebe405a056cb271d1e022462240a98ed25dfa045c6a900e101de19786710486042c07380e9041a003c00592cf302a0c8c371886a80e74df42de841280a7014c637892918e9014e03780dc802b01cc2d1955300a6005462780a904a2002a00ac01500e61204aa9845100ee36e4339830703a501de1f78053015a0054474808b220901ce03b8073002a122402980ad07de4f8408e407780e601dc03fc1a100c901de00a807300a60684047807f091203940568c6500ed0396029880b032101ce1f78053015a01cc33d811c811719ec59e407380a602b41f7801503561c642d4808f08f63fac2288537240a01ca03bc00f00a602b41f78017020e0424370869d20fa5eecbbe8ce880a7) (q (ReplayFast.packedGroup 6 0x27a40e88295944e0fb447741d18c6a0402039d5130979017613e805d00e504c64dc83de81c30fb40e880e100ee04c20e8c55300ee07440a1863b002e0fb409881fd9e2a079c6b641d18556154c1f78ed5054a07f419882950946126454694db07da3d440058ff722aa434c8ac911b226a0d8c5458d8b1b1e17240e842ab80360a5672482948517010474a41fd981260cc03b801703fa0954197828a852b0a94c1980770aa618340a1832f06460f2460184328263154c1978295030204c214ac33105290a96070895c852b154c19783230e8a04c40a1805f01110a2e226813080c7119c031911c820b171c082427b8b22061c20f97c884cf0fac20641318262002a113c1650f6d088628f96de8033143c00c41e58f0e08840db84cf044d070e1158cb11d2106e6bf38fac82d3356c1b48c1c80f706e45a5807703722d2c6d38d5d138e369c0078dab1aba133c0bf812309da01ec6cc815d0a8610d40b441b99b4e133c0bf81c31aba0e246d581df0372048c60f815d00f5070e1978da7099e31d4037817f01ee02447d441b9801e2d2c6d384cf0f2210646c18651037236844bc88b911821f7c42892971aba0dac63a806f22de0c8c69341b99b4e003c5a584191b0619443c893ab07ba4d04683840d041a084c1d981b91aba0dac63a806f07c6099c9aa8d991a4e52146c741b99b4e133c0bf83812cba2b8c03d94291b3105ee6d384e52d463b344ac816916960b7420c8d8307ba0a2c9a04169801e070c73c415d82ba073c6ae8da7252e212c47f882f0fbe271c267845102fe1e440b48d2706fe05940a6818f259206e40da4169818613946ae8da715522d2c1c484191b56360c328833f02f6056c51380c908262d4c41c84af05ee04aa0aec1cf02fe369c2678d5d2cba01ec2289297109623fc41787df0f2205740b48d2706fe05340c781b9259105a61928c7501862d2c037984d03f238d20aecda72cba05fc72d8ddf080205946cc80c31a4e52145a5832500a501ee6c788d301862d2c6d68da71782357494b84cf1096213c44c88bd00f64e5c6d0407b8f222aa403d97291b56360c9a083dd01e203b446d8e3907660324b5c802d08863662085c33129ca042c6ae8d991b5a307c3c984bf036614544028ccb02ba36ac3f6884b113204bc1938d2682bb36b46ae8371004e2d2c11792911a0e3a4406b88470d3e0c9c0b48d268217539401384510a260574bab8e6906d230345a08d970d5e042a0aec15d180a307460a86af064e2fcc097853d02990576013815d26fe07944558d5b169221443c68369306d07969bf88a7113204bc451890b0d5e12a41938d1882bb354c6cb822506d21abc06e41299c9e54a4a9c9014824f0b3407d4119804a4df414a40f381522402077c4512ef20e6a050c16f01f60094050897b25724de4601833f055603bcbfe8017034a057427340ef81424ae40cc80fb004a4a0c9e9897b18063a3c0798453054a194c54e800f096a033409383270e1d028607d819908a600940b78653153a0b3c15e800f002e61840508501096e0464172924701de051cbee89e923ce41d47e390bb239e47942c68033216e1e9208cc19901f64a0c9e982a502de0094007985b2ba20b3416f8129003a617c18692e1064e0462094c0a130c2616c0cc80fb25064f4c01295d108a6194c54e84b7054a05bc0aa830d0036010c4ac8dfb22120cd40ab8a868143618407d819925064f4c22982a502de194c54e80250142616cae88129061a010c6fd89888253009400e8a39064e617a050c60130c203ec0cc928327a6114c01282a502de194c54e8155001e491c07780cd01961d440868a3902fe0694006830d150604a4ad3845103ca4a9c5bb80a083cb25644f48feb263a2b42050cfeb20b24a9c050955c833318e407d416f82aa0c1c2cd8653153a03ec007802530b62a24923830b041a08140779435078e1dfc5e9812b019630020aac0fb002e18da07dc00f0022038407a80fb02aa1e6c924864b0015055607d80610022038407a8025001e066481f91090352002c229864b13ba273c1658b0900520cfc9b9911102de43fc43481551fd506a604784a683330384007800b0c9649243d18b1a81f70044c3b40a78e765302008c0250c0203ec07a80a7001e3c8c7d7856500c2004433085931ef63dd401b8e012c9a3e5207dc01128f603940f2853103ce00940be806107da01d458d835f15ce4b3c38e8542814f029c072c635104d029e0d481990662018400880250aca029c07280f502fa079c1f68b1b00e903960308331001e20ec5f08199002206a42b280a7034a009430084bb0b8e0c9c97d80e509ae2c6c41a8c73106a2e0c61e40e58b8e10c400689c5105220f4651406180c21804a1b8003004a3b4ca0880e501ea29dc33a81e503ce167427f80fb066a13945a68a27174e05ec06480b9122103ee0d28a270c3d039603084bb286e003c2e380e5064e32845928cc90f0232ba072c02500c2002ca08800f0c961804a1b801109ce0cd42728f2302b605ec19f8f7b1eea4f0c1c8800d1f6221a47cf406180c22eb407080f5004a003c7918fa9068a2832030c01702d60c9c21682350c06004429980251382000c0a780e101ea50dc6078061060e0accc3f82db01f60394228886104f50396012843080c3000c5468dbf01ca3362008c653004a159400882e726f2) (ReplayFast.packedGroup 6 0x434649882f04be099407089e117be53d4130816280af017c0038025001e260402d83c68013001c31c80070c6a001c007805f01be019412f805706521e8c0044057800e003c02b806581be5e1c04f94c080af001c1f6805700be009429481bd16360fdc8858543276e234a02bc3ef02f900261b581592e85001e0058009000e2cf402f832500ae017c19983ed13da5e1a02bc05705360fb492095871731015e00b859907da07f2004c00900be01c40828e4928e6030c1ff83ef00ee05d41aa810080130fbc0138007012e0a12003c3ef0012017c9c387690eca091406193fd02ea03dc14380070af260cc4ae80b507da104402b80711c86114424b98290521015e03b8293020e190cb018357010e01d2004ce4900ae0024a2986c100be041414b80ed0535015e02f80090b3e005c14386412c8e60cc604832f060e17fc0e983ef00ca08ec06494cd1d12002c500823700ae5a6c66340658b3e017cc199647060e074c1978287010e2802004c3ef00be0cbc04e806528a6043c1ea951d2a3608041028007038e017c08e92030f3a066400b92f709c6066c0c084d326f2002414d80df2e85066e00380210c1a193a08ed51d07aa514c2c9410f80ca514c00380ec80cb027402f833307da066c92993bd00ca138c3b387652772043c6498b6d0729043e0cd805f000e60ccc2c83ed277a1d949dc80c9002e02e404e833324a6138c32e876700ca073c08e8c09050e0a6cc3484b90586043c3a5419b80be001c08e809d050e183458d864f0fc63b2472a94d10a3e1abc8d3411d800e60ccc2c811d277a1da402f83ed11860f1c92089810819047604e8e73000e3024087811c81db017c19980ec83330c9402f41818b3225740f38f150f3a20fa098cccb17c2145c661409d800e0274967805f050e04c40ad89f482fb4b3c58d8a4b00bd04c6003809d259e017c1438131081227d2098c49909aa39aa076d62b298102767248e3315fa1c340f194531c260f5403e821681230cbc02fc09d0c7e069c02f809d259e03b404881e3033218ac31d94530f3a005c1608101adc20302076c09d2a3a017a04ec0ed1c9204c40768c0900be027400588e9005e0b4cc3681010eca1364901881907d229a2098c05f013a03b460488e9104102760768e49013a167c07685e9034e024402f83ff2c8e0c1c1a892cf04860fbc11b80c1947e280204ec3ef034e05f4060813101da17a4048809d03022694752847318f106065768a0082fb4b3c02f413181da3922060c0ed1c92069c22880ed0bd2024402f92cf00160cd41f783ed0182135403e817d18e6074409883b3103905f6175833d061e26940448ea506360ea44cf885510461fbc3d3413198be2de40e18c6a81db18e402f94110f42069c076817d0a524d6c06f821881db017c3d092cf0eda0b4c31c94110c6a19840d380ed010e03ec51f81a9207e3e74886909730a2162c380828c81db017ca0b82030f420b4c96786310c52005c578833480bf002c1f6805e81c3279c690405f830206fc09881a701da27a4044892501c2017c65d81ba80bf02240d3809100be297c26f827903ed03860df81a701da27a404489250302400c318801703ba0cc43d180e100be066c18e8adb1cc507760ee81bf034e03b44f48089124a04c40c090030c6a32ec06f81bb18f209f452f854315225f3a0eec0ed034e278c0df89e9011204c432581810a5218d40ee95410122017c51f831b06ce0d641a98d4083bb18d40448cbb158e28fa076c1bf030218d409886511d1e23bca06808901da077400d8a2683bb069cba582b0830306fc0d38b3d1cea0fb40c041bf826203ec2f441318c66069c76a863907d22cf473a8e8f026202220d3c00f1c9201dc013808f02ea003c30694730016030c0cc81a70ee20d54b708a3f18e2317c61f8c59102a312c96093793029069e03b8027011e0fbc0cc84f9018603dc0d38f8930223e7481f97cb212d069e1c38077004e023c00781750332030c005947326fa21f40d3983325ee4ff4b708a3f3029069e0078077004e023c0cc80c300160e5c13f82450636605411e8a3e81833b540cc81a7037e030473a41bf81c2030c5f383ed018251cc61f8c5f17ae605463781dd091a1dc4ba341a790163b541ea983324a6066430683c9011232f49298ed501c20f540df40c18112038430683ed034e5f3c63c853b054a202c92983d50182037cc1992d905010a960448e8f124a113481994dd1b4635f401380c30f2e1914b9882e1059223c41478d0e834f023c5b78ca7034e2f9c65d83ed13da153c04489e9001506660cc85e8853f106c95842958cca1c8c33c421da96e34fa0e8cc671632106c63841bd8c7206ea02ecc0300b906ee31a80fb037a0cc40dd81bf963628fa0dec1bb06660744198802717ae317c63a844118da14145c989e915e631bc9a0965d09764f2a0ddc295066618e40e88017043a083497281bd037603242618027066218d41f781c10376083410586310c5215fc00b83270d1e104c0df883309ba1ccc8e49202837f0c9c0df8027066218d42bf817f08a229c4183800b14522b1c325421d83a205ae5138235002e05ac10e4295866207441998639053e0aac11a82a5052a16c2155c6310c5218d42bf860d25ca06fc0e08a9509760c7c044839f18be31d463787f318d90a962e1829f066615fc013800b0112))) (q (ReplayFast.packedGroup 6 0x5ee0378cc704565b8c42787e9109623fc44c87df10a20d9c390838115362a7c0bd8c1b121a08846c5824d1b2a017c6d4417b80de331c005822b2dc6212c47f88990fbe21441b38a9b153e494c6d484bb00be365426a8d8b2e121abc3aa86d10da61bdc56f86110c32521caee417786ea089a0b7d1612a06458a059c1b12716076409a8520810b0314005808504a2009c0478293257203a4180817700ee001c03489f72efa05ba042c0b3004e023c04280c302f60f2c405417b804e023c143817700ee27d20bbd3fd02ee02cc013808f050e1b24c0694db157105de05986c92a9905d68ae82a3229d05ce61697d482df11245c48caf199228346628ccb194208b4b2e8b9f0e5a0e0a0aecbe31c89056618980a082ab00ac0064131800e4a0a095c0070f424a0a093c5c702350476003867c8237001c33d410fa73615aa086c00707c10426111822f1809041623c89f124510406003874881db1adc66240eb9b46132c62e40e7a0a245948b082b71ff9036eae783071575033e2c2811b0c39011e0238483019a5de205bc7ab2ced027e2c88262813b06542c9407b82fe01ec6d384bb09ce59740ef815d02f6150a040c6fb0e861f145ee40738a9a033c2a740578dae019a015c02b30aa015a015c01300ae0c2c183817f00e6001c07a910922a643dc8ab904b1fee075c015407380ae166c0aa802508621594150985b00262a5c040830b060e009c003902d01c203ec83e816f057621fc2a18a75049e28f4039408180ae08d40aa830b004a005c009859b2a8247dc51380c925ca070441c82890862020453f873080cf1bcc77b8e9080c308a4a2d405780ce0274185806100261aa407d85e9050e0c94197809f0d9202dc5f089712e062e246648ca100ae039cb9140b780c607bc211409f813a03ec2f4832f050e019c18580611636108a033c09f013a166c14485b70026019c50689cd19c9019e5d68067013a027c05b806117c20c2c00998430d92454c06d918f03ae406206dd033113e04c205bc013001e00947919877141a376204fc59b00c2027414485b30aca001cbbe964d0aea058204ec59b30b6004c04e809f016e00943d083910406189205bc09f013a0af418583070b360a242d9856f175a616c0308007002617a414380cb016e353456e8a9d0e2e1dd4106810d02561e743ac957308a225647f5836d16ae2be42b6818704f6075482b40b78aca166c1448013000e41f42f48287059a027c04e82bd06160c1c5d68061057621fca208523016e210c698854e816f1144be28aad1386061c123409f813e019c0628142813f027401283350b36616c1c8820b00c2003c1248067060e0a242da800702de41f406586ac813b166c14485b3000e0cbc48085e880cf0c1c2cd985b000e019c04e92b901e6001c04e907d0b36616c0338025002e0e440658ac4813b03ec033c59b051216cc2db887d013a019c2f4832f0b36616c95c8565000e5934bbe8a0d148e1d4a04ec5e900ce0a1c2cd82890b6616dc2da800700260af483e80cb04ce4e14be240678b36004c6fe84d080c3166c00b985b00ce0094a1b8335072205dc0b980b700c1019e2cd82890b6616dc5d6830b0186289c064841303fe101c0a1401381da378c03380251ad204142cd84910aca3c54b8685b902020274a6783f100260f9c04f8709143a0bb204fc20d040a4b74283409d80ce0c940808067004a036c4ce84d50b363c541958109013a005c6b4809f1ce620fc3c28dad177e36a46828d9710de34946ad8d9f0c8e1b6c0758706813f019c0128109013e02742e38d811b522d249c68d5a81b71b240338101020a5104a298109013a03b46f182870616237c6138422813b040403380250b365c342b2849101da378c6b4810501b6027411d93bd0eca49cc2d581e881b704146f183f1014a04042b2810f07ce09c40338025013e002c087810902023c5425d859b0d52171c19580db2ece13da087c067020a009404f80171bc60fc41e7810902023c546b484bb0b361aa42e38e73107e1e7419580db0dee5d9c4818845180a35749da8d5482130cbc0334101801612442da80ed00ce00946b4809f0b365c3459e83b930aa1392076cde30b362f4c080869908fa019c0128d69020a005c08480bb059a18240768f18821304141f841078ada3f52080c47d0b362f4c0338105013e04048e482711e3104060018e1280cf378c300859b0b8e17a49938007061603d403340ed84e21e7441f83e681c3001c09340b9a8e61a0204fc01706160c1c0078d69176e009c2cd8491137a16d4b7a9473017e02d4bb8802d147204ac9fe8bd2813b122c0a788d50a4501961148064812f517c0f081f5025a4f04034952a80bf070cb3e805100bd02461188548810f017404440758e224b5a032c0d70495017e3c6837130ae5ae408a86d50b0e57642d686ab119e1eb43d587f7073a2344324867880af35245f0400981365e6c275940a800f002402f8007004a14a41f693b900ea0fb400380650ca2015c206407580be0ccc048800700be0094801852900ea0024a0880651b66000c0078319064a534c02b80b901924e145d2800b298e192c4f180e1046e257a03ad47b00cb04246d9805f0666001c0078025170e002c19783190ca619fc3c283ef2576002400d83250006073c00b82870c1a192c4f194c701923a4413a84f91096) (q (ReplayFast.packedGroup 6 0x2ee408b965d099e367a08bc0070a865ef4bb040b380ee001c0138bbb1aae0314061822b0e0e331460c82e1109e211c3f488370166366c22081b31b4e076409a97bd1b1102ce1f9800b01ee108444188af198a01dc06182e11832355c0138bbb045613a49d58d01275234f4a0d80b2821f03a4bd84011800e043c8b2950510b622bc466885f0fb2516415e93f9050e031c887855903ae1f1c292817f099e023c2ea8f93002217a2087d50510be1f649fc82870b2e516400383070056178c5f489b1021e0b143e48dee821f43bc7ce8111011e05fcb3f410b821a0062078c66b003103ae00d84f080cb01945a540818c0a0fc203dc00724910196117838b1096213c3ef88bd00ca36b40868c75045e020460f807b1b3203ac2828bc100de59f2075c00b000e003c4f0934107ba03c412995c129360f32040c00b000e003ca0889e12936492203dc00b1b5a043463a808100f62f043d098770bb601bc6c784bb026a062a040c00f0a0a369c4f089612682363c106857c80cb08bc08683810716213c42288bd1b5a005c0078da100ca369c03d80eb0246246c6a284bb132a27846c78171067e042c60f8ca702ae19440bc80072796020447783ad079e0ad421292e7092a1aa4090410b821636ea075cda100ca01ec6d3815d0a8603ac0a8810b821a003c00580c908162782075c0651b4e36b46cc89950daa049c36e4065a822002c3d0822f0716213c3e6884b113236b400392831a0e01940178a97097613646cc842705a2042a032c10d18ea01945e0407b870236b403d8bc081b7156c79f4097846208a40848d570afe2eaa03fd1210e56448a02fc4c126c5006604b810f0032017c5de8da900fe36ac04b94531836001c1388d9d1b16145409a975914a61dcc10e8cc6812f017c5de8da3045a00646c584cb00fe36ac0038da909ce293c04b8d5901d64a5c4d488a90a1a212c60d8d950e92367437a8e852806348c22180da812f006402f84e71b162ef46d184cb04aa0cbc63885e92f9d01fe02f8bbd0032362c03f8da3099608b4b678519117231743ef8077065e0c8c5a38da918e2348c037916e80ff36a402f8bbd00fe12ec08b8d5904561e341c5884911ca025c11d81911a7e0d7438280191b161df4289801b0812367208bc05f177a00646c58077065e0c8c6d48b4718e2348c3c386af045201bc5cf40978032362c60d9725021d01fe02f8bbd0032362c03f8d9d0a26025c08b810fa59e356204bc0191b1608ec0c88da90aa634fc357819d1ab101fe02f8bbd0032362c2a98d591b525ce40a48c1a80bf001c00c8d8b004e0cc41938b471ab236a4bac8d23045e3a44425884f113222f43f4807f183625846d1824100be36ac73f851f14d612ec25f80971b29017e12080191b1609c44db8d9d0976136402f407f804e2d1c1178e91109e22f400c8d8b0afe368c49e810e80bf04bc6ca40198032306c03f805f1b46001c19883232f7a36a45de8d2303ca36aa00cc019021f000c6d5401980be368c06180cd198e01fc0878d9d0a1e00640a784a31a7e0d84885401980be368c5de822d021e3674287870300fe08e45a3815b02da59b469f801906c222d4a5888370d52061203fc145021e24346d58d5900fe0d9c0668cc680ff017c6d1810f1b3a143c0bd81371ab208cc06e9317002a1aa425d80cd00fe12620bdc14500be368c0878d9d1b56143c6ac8017121a03346638367262e12ec570968a828b000c02f8da31ab21e640878d9d183633740d98805032904de6ac805f1b46043c0618cdd018a331c50d81db262d017e09b8dab0f3a4e1c5a3854d1b52017c60d92cf1ab204dc6d588950ede212c47f88990fbe211c5de8225021e36740d9975906e2114425d84d51b2a059c08a81c32cfa10a4c2b869f00d603644334137a59e356402f8c1b044a043c6ce8517022e0da4a4e8bbd01ba213c26d86a9108a5e6c0ab84250925017e02f80c3168d017e6d492cf1ab215fc5de94531b562a6c54f805f1b2a1354929405f84563a4442588ff11321f7c428967d00de017a087c10f02fa11447398d7f01b204dc0c08dab028a356473f878d02f600bc9ec4181821e1c440c9417b826e05146ac811717790516967810e826f05f408794531b5636a43c3857f177a39cc6bf80d9028a03346ac817b1c69043e0be80f7028604dc6d5801702fa368c08784152752306c9ef8d3e826f04dc0cb8d58826f005c0be8da3021e1e640c081991b560d741b38d3f198e4b0c09b8d02833306041c0801702fa368c0878da9138e2ef44098a1b032b35bc6634181802e05f46d1810f285a06040ca8dab07ba579421a81ca832b06040be8da304621e64906884f117a005c0879421082a306a0c0c17d1b4608c43cc920d109e1f34a888d7e821f03dc0878b3c82fb2d1c0ca8d59030236ac9fe817c832b0214a3992cb018636ac0ca8d7f183602149558d03018a02d46638621103e34fc38e8354832b0f7466884c483032d1c0138bbd0186045a0bec00b1b46076c96581c518b9043e07b843b07ba526c0e488db2bca1c443628435021d045e115878d0e420e0473f920d109e1fa445e8c1b0442362c0be8c1b08820e04390890d04561e3473f920d108e20dc42588ff105e22643ef885115362a7c228824d1b2a36a44a1805f2a1a131c0378425022e549417883471a7d05f66d181b71b51) (ReplayFast.packedGroup 6 0x1943d18553023a03d403d81490352303c4938ad10e5655dc828411d82aa046a03fc49902a1019608d81d300560034043817f026203940db802b000e2a0c2e380f5023a1e140b4807f00ca35720b4cf9d1bca40fa03fc123021a001c0b4807f2d0e2e3c247892728b212120dbc00b021a19440c8c149035206440db83691069074e098811b021a159419a81c70392028407084fb2b5904c608d810d0f422a5c31282010406159419a8c290236038409895ac83a306840cd419f850e093c0cf404f809a013ca79414f8036256a012c0070049025e117809681d703ac00fc14f003d072e00389008393001c22941c7800e5ed20ccc287033105e62f48178800b1174002419b807e066a07bc28f1055008e07b8023011206f614d815a810f0ccc19381bd30aa15fc0058143010e056a0e2c49f25d506f606680fb023506ee74f84b2812349640fa80908247048cc048c18829710ac04240b583763fea058ce650e362ff204ed7fd25f5025605a8003017100960d280250036010c04a84e72f7e1e8496780b1123d02560d2801b013a1594913814b012a4b3c48084e50ca241f41f883e71d9a56b407040958296071401281a5066a0c1478f81bd040602520a5c0250036027402181a50ca60cec19a814b186107162dc8025244e09fc08c831b07e232b407041bf978231d40378082816300946fb80b0837b505c27241bb9a5a002a083c58104d2041a09cc1392241003e00784f681d7003c0754065801e01920dbc00f05c506a600789e0834f003c145419d801e0742053c00f014d0276007809c815b003c0564143801e050a0cdc00f10a5058600781608333003c2264197801e0dba0cac00f09e1064e0078a468323003c4f14017802e17ea03ec00f00f9062e007968e8313003ca5c4185801e0f1a0c0c00f2e95054e00b815282fb003c339417b801e275a0a3c017028d05e6007824282e3003c649416d801e34320b1c00f1ca9057600b892c82b7003c73a4157801e384a0a8c00f1761052600789e881bf003c06f4145801e0e9209bc00f1be104be00b893a8247003c1844121801e5e1a08bc00f2da9043e007962a81ef003c59e40ed801e5302074c0171f19024e007809281c7005c33640c5802e1972016c0170059030e0078b14817f003c58b40bd801e2c1205cc00f160d02d60078b308167003c5a74085801e2cd2041c00f169501de0078b1880e3003c592405f801e2cba014c00f1639009e0078b1e8023001c828912100224572007c00f003200a4061805f0106307c03b8d5d0fda212c47f80272d4e02144058dad016601c443b8c750ba2031458d910c816712ec3548445029a31d4045c3251a4d020e062808300be01dc0138b1b016602d404580bd01721cdc5c440bd80ee001c6a8851f234902e60148245000e021407140b58166031403b805f1636020c0138c0518262f8460e96a70c2e1abc56f87551d5102ce0628083005209140038085004e038cb81408b818a020c02f80770c2e29ec39b8cae8107031404180b3016a5f1c4278845011633246cf80c30c2e0d9c0048c1c811702cc05a97c7109623fc4238371010600a424b87890016009c0458cc31712330438186d507ae615a05ac02701865a9a045c3670c2e00a440584bb0eb60d9cb09884b11fe214430b8371010600a440584bb092e1e24005866701161c0c57d86e90cf1022e042800f1b22160c04594e2816700a41228077000e021405940838052091403b8007010a031404180b381c632ba041c029018601dc02f80c51636020c739880b0976125c3c4802701ee5a9cb09884b109a1f7c44c88eb01662efc6c08cc91b2e059c9df864502c65ecc1fe81ed095902ce01480c5092e091400380850166038c66040b38052030c03b805f018a2c6cb09884b11fe202c25d8789048a001c042800f0daa538c37c86a900e2038c6a3408381860314014880b0976125c02f80770016009c3358617195e28946608cc92d4e5d4202fd3fd005301dc0058027001e00a4b6d94dd04561e5cbe3884f117a017c20b80831af213b4a7c40838016003c0598e790186304403b94dd010a009c4a78b5f2642020c9ce8435017102ce007800b00ee537401380c31822253cb63405f801e002c014805f018a40ca02fc0b3024e01dc00580290166030c170800f18f6537401396db04565f1c42787e910961f7c6c4813500be364cb6f81d90a2a07cc0d78d9b03f64e2434084bb07d602f403140b38052003c005807729ba009cb6d822b2f8e212440b82bd01da003c005807729ba39e41b38007058e0a74bbe4029802e03a4042962f01661e5403b8117180a031465780290a2204846aa4029825e01dc0628caf004e2eac6028b730a8e22e445a88b70312226445187e5025a04d49c58d511a5200a443e9773021e0bfc1e78d55276a048a014c077018a32bc05a80bf004e2eac1d981371aa619741e080291b8627542578a3a826f5ae46ad402980ee301476680291aaa283c6f5412f80ee009ca37411781664a5c42788bd0f2a002c062811717c204bcb2e89a912f232fc0e28cc2825f03140138a0c822f031405a80e9000e045c1ee876b2ef904862628655000e4ea46f4411781664a5c42788bd004e045c60b8b71272e304c090965d0a86049e00397bc8053001c1e0802d00521d9c7174121804e169208bc027091a)))) (q (q (ReplayFast.packedGroup 6 0x3ae01281ea81cf00941be40e5804a351a070c02502b50356012821081a700945be40cf804a04da062c02530a902ee0128bfe816f009467940b3804a02ca057c0251a2d02760128d1280ff00945f74065804a03c2011c025003a002c1f580650356069402c8ffb22c6456c23b802f004501660128059001501961f5800b000e031c03281a70139019600e8007018e002c04e83eb0e82019403f8925014f022463a407f803a0fac00380c700160274920898100cb0fac133840f103a1ddc1098d3a803b009400383eb001601fc032802d013a028400e8192813b078c049402d804a0004078816e803b02ec03f83eb008a007408f83db09060494016856707824c0a00ec3eb01425fe405d807f0036002c022809d014e049446d840f003a150c0b6814722a5029e012817b1ae206640de40a18a9e2cac2a6409d804a49046fc80c5037612d40bd808905361d9c2a6815a80ff01fc02283eb104a124c04e825906190276005800703c6031c049c02502c501fe01284f300160fac0038001075a0a9c6c5807d0a6a413c89c83f5221901f6003807b8cd60002034d12f0e5244a202cc00701e2000202ac02501e2002a023c0250bd100ee01281428023163c93083aa800b001c023800500220fac01d4005800e011c00281a50036066a023c30b008e2b5cb2a91632152015432f912280ab3b640d2848902e2053a023c00706162abc0008fb100ca00cc13188010ffa2174436804707d644f4063923c808f241c891403ba44e0004005806500763eac63c915b13b644da01dc02500021ca40058011244e00142c686a9007606e46c58cc71c320694023403b8066098cac187fb22721eb4147866b019d00460008011223a3e7c00290ff25021ffc46688a1223203ac08f81a516590046000858d002211cc2ab803504c6200442e89071f5500460329458800b1144244847f000a004477e807c802300042c68f9f223a446401987290d121aec47c880300ca027a002c47f09121144000858d0346023c14393f9223a446439486890d7623e4401807d057a0972000c011000a3ebc82880010346023c143803b08a21224057403ba0a200147d780110002068c047828700f625f40e84001802200147d7915700764484000912d034205f2000c0051f5e455c01d9121049e458402a91650dde00448ae84690002453c2418d8c8003455c24e80051f5e00ec890824f22c201548b286ef20a2081c008819f00ca000202ad1570076024c890403b8076459418580108077414401d80051f5e00442368055214e3b6456b828722c216bc137405588da414400880051f5e016401f93f9050e0232002c05500d23e4c82880110086027403f848907d6457489d81a50616006c032977922ca453c002910e813b01540348f93002202740328138813b455c008805522ba41440348f9322c2019493787ff0ff623343d6809322ca1bbc23480c7245d024ea34801080ab004403280551949019600d8043057a024cbbe4055802251a40064011806201548b0802b1ffa15dc008405580624484828803918824a62018c065007241440aa8f9322c23ff47d78031117e20043eb87c100aa455c464892108d6457202ac0551b82459202ac03920a205547c98ffd1f5e00c48b088bf10021f5c3fc888900ca03dc89680d322ae0274107914f0af6015204ecffd00723ebc018845108f604f4089914e80cb00e482881551f26081c8b08ffd1f5e00c40bf818722ae22fc3fc88010ff6002c3d588890fae1f043d688d7225a37048b2806508f605d2032cffd00723ebc018820f229e12bc2714055a0a23ebc85383f9040e00ac55740399ffa0194047803922ae01548b0809d02fa44b41438db920a2429c01b80a7014222fcb5884bf19bd029e0328ffd011e00e48ab8055050e0c1c07340a19ffa019482880371b72429c047803922ae01548b0809d02fa44b414390fd117e5ac422b80b70ff10276032808f050e01fa02ac287049e414494d912080730154127803880ab019404782871ffa458482880372b463ff48288065011e0a1c005805502fa062caa9916513de1fe43d58059225a429cb3183eb227501960328287013a44848288ffd014200ac043916510d20af405340a1850e057a032d051013a44847fe80652536455a032c09d224241442cb8ffd2ab60194400409d9ffa067c127916102fe06ac8ab809d22ca1bbc1998c72813b067c1279051040e5534a8b84510282453a03fd05100f74a64890406590ba015201cc05510be200c890860120a23ff401c91610e3222fa02ad1211ffa00e492f91650026458455a83a6807b03540814025821a0094047803d03562a5a01ec03d0056046a01ec025021a023c0d08b6f007a002c08d824f00fd00f6012810d007a023402a81c4804b046c015800d023601940128565005604340e381c901f603840ac95ad061a0becb66834b00f619440e583350c3e032c0ae407b823601942b281c70392056407095ad004a00ac07d96cd021a027400380f50016039406680a1066a4b3c273814903521144568945900f50286005810d066214140c8407f951a01fa032c0650256028408d406580ca043408d92fb06360464132800b0056039400380fb01e6031c0d48d830106357468387a1152e4d7c06c8109070a06fc07e407ba6a64142032c00b023600ac072810d000e) (q (ReplayFast.packedGroup 6 0x19c047807f003e3dec0468f7506160014006936f2ffd02367ce81d71f5501fe625807f01722dac0c18bf080cf0094967809d189634542e88331008e0ab2012c05f001e009468080131a0e312c046806f172e15fc5f5949d10a208bc00c879706e2011c68280890ba24df4a72800719fa000436a800b052a019a046c0251a02004c683800f045e00640438beb293a213c3e6829f19f239cc2208cfe810f007c0668c98804b00640078c4b004a33ec0438d04804b003c02f808d071200945f5408d801e017c20e82bf0a7200ec1c4891b0a22341c67f83dd1a0a4fecbaa408784661744264848f071226a404a40858c8a21d2041c6770f1501c6a4e884f108a1fa41b4851f0e06037480d846503e101b616b943305b2035c32380b280bb03d43a940058616001c000800526a6014e3a4807c807f021c00b4025804a007c06680fa804b009400f80cd00e10096043800f004a00fc20e84bb01fe003c48d853900d6000c029403f8a72021c00f80cd171900960438539003e03343a7400f801e0094005400f801600fc0238c5f001e0224193805c807f00fc62f808500de2eaa01fcd5b01ce011c00c8c5f003e028c3738083074200fc04b806d1ce627946a88105239255dc22c406d811e15fc602801300fa00643c780e70976136c26c8d511aa61abc28f86d50de2240c44e884500da026201fc0a3008e317c01f81cd0119028e07380471f5902667398d54812f021404b8d5b0f9e353a041cc5f033e039c023911e8103107467a8b9503060b54624832519d501860818b7918ce018403b406d8daa12fc1c7406b8382032407440658dd2188a028c22f0716212c47f88990fbe131c0b3967d30ae04540e1950d03f6014403685c907761f4c92d406381b219143cb822f06e2213c423884d0f9a21ec475829f080619bc03585ad0c26183cacd85d70dfe233c31187ab0db20ef200bc01f01e1004e00381e307e202941ea9453002e03b40094017aa3608141ea81e300c61e74bfc8d6f0d821b1c3a39443002e0204269862c80c71e7438880070e8d013e00f807b01f50116005807b223d008639480370ac2157c420401f800e007c01040239b82003200fc00b003e001c000802b00ca2fa200fc04f000e5df4051801f057a008c0228a8d010612643a483311446018a041c01f009e008c972816a808b01140c08235025d018e00f804f151a001c000950b00460ce40bf82bd21fe03045148a6112d208240e780de8047007c02780072efa028c19c800102fe0af407681cf00460bac546813b0faa216c1d586268047093c011404f809e001cbbe82bd0006065c009c749002600d2027c007009d007e15e801e809f013c000402180020084027c07d0c2e0062010c021000e000c15e804e8043000c15e80df0242040400182bd024e06540ab80070002008403188df0026573c3a6849b01060b1473e40218202000c15e8127032a001c00081090c2a0ce4010802b060e03044cf8ea51bea31e2010c007057a000c09381950672000408486151d4e026406082c503ae41047bd8bcf17b204240008be90cd6000c15e832f00425104603409980560402006c00d0045022e4d28d60810741341758fd320823dec827904308ea5d4c1d5404f82c25df201ec04f007901f60058007000236b40458d5d0106006418a884b11fe1e5c07b8da700fa2f04049866b005e2a4c6cc94e507820efc1998327018a0a0c053408b823601f604c8287010600640458d5d062a212c417807d045236b426380f91a4e059496494f504ca0474683826d257222346c1411d8106006418a88470f2e0dc432380d711ce0c4434f829d06821bf40d783551a8103e61928099803205fc63a81bf1b5a011c157408b80fa12ec07b85531b4d01f603e808b00320bbc041822900320cbc1918c751b5a349c2e8924c811701f404182290032357418a884b109e1f7c3e6818d03f2323a03ec17f037e01f41978d5c80fb01f4041806b15562a9c00c8797062a212c44c88ff1b5a022c07c8d99022a070c04c950d30ae1a245f2886681f3022c6c78dad003201f40418315108e212c47f882f0f2e035c1bb806d02fe06fc11480f71b4e09341928da11a4e05340b292c9031e06d434f8587036604fa045cdad003201f43238083062a211c40d890f109623fc41788e70f2e035c0bf81bf04522aac1928d27029a0594964826b06221ac40da83410bee14aa03ec17f037e020c683811d1aba01f404980f924820f746d0808300320c54423879706e208a407b8da7011606d434f812d035e06cc2038c1e80fb36b400c811d1aba03dc6d38e5f023e01f460f411f80321734041811d1aba0c5442588ff105e1f7c035817f037e01bc04589ab064a349c36b814d062e53d4b1a87b91d2d022e0b2808a823b05fc19781be82370cc45e040f78106006420e800a80fb000c6d692cf00063574005857f24a601f40478047006901f6001811b0032494c25d80f704560e2c42588ff064a349c03e818e823715fc0018bc08227001c0004035800e044c000800b003219ac88f904f006a4b1442f88031176443208ccfb11eea497c7cf41139b82008a012c0250295003e012800e821b00943ae4019804a0062084c0251b15040e012819c81fb009463840fb804a331a056c025015903de012821a81eb00940c940f3804a2fda078c02502f1) (ReplayFast.packedGroup 6 0x31cc1938c39000203ec0018023020e00a435480570182198c00d83108053006400e80090046007c07d80c30662003c18a884f0f9a212c4178001126e200442e822f18e60c9c61c817f0b22000c0148119009e00f452c4023803e008c1f5800b30da02b2012c01f003a006461f401d804a0c2c00e800d0032011c017c01f000609da012c01d004e0c340158089059a006401292cf0646484c443803b299e02a42094025803a009c001830d0056267c04482651f261aa4166829d003e0064007802f066e3534012937d069e00dc088809f0ff2208c179855f0d1a1a4463e87970f6900be00c800f00060074013830d005628fc04486a9059a0a74066907d134600bc0a280bb045e0c543cb88e71096213c426802511fe1f34475823f0106533c909832712ae034c32d8569134d00be00c800f003a009c001830d0056267c7c98591147e022435482cd053a033400f80130d8e1b0409180d5108e206c0178257066a484c0bf834f18f20444462402f84ca00949be82d700da0344209402d8032011a014c01f02e5007600c800920fa00a418581530092003400c800906162a0c0d2817f003e000c00e8a5926dd00a600c8009064e0cc4065907d01c6007c0138003061a00ac0178107025220043e08031035a087c1208019001e0334166800902fe03f400f800301aa4a644238f9f005a206c01480788063009c186802b006900be00c800902fe03f400f802316ca02d4bdd953910021f5c68f8535228500b68378019001e03f43cb8c7306e2000c09180d51096211c417802f1f3a3f147e1802d003601fa017cc8d06e200646398a592c1e012c026822f29e61a7c62681b117a1006e2f787271081006608980190086006c00c8005003e0c2c0178333000e0a1c077801c8033000c143802f020e5f24400885d1e2600c40158018806300bc02a911e803300c4143802f003e0062018cfed005f00bc185800c805f00fc0178055000605547d6402f800e00c41438155005e00e400f80271ff643ec8ad846b026500e60aa8039221900fe0038030805f007c143803304b61fec3d6802f001500d600180348073008c0aa902123ea0fd41f591d8805f0a1c33580db2bb9009e183800d004d00b600796f716ee01bc62d4027804e011c0138305060e480c00f800328b237740458ea51fda447c1bd817f0011009e0038307060a0a1c901801f0039006600c91228043007cabb401980424472001c00303420064028401da7f20004891898d16a9006600980030312016c0028027001201cc0058093000e0a64185802c8007009c0018333003e03f401f8007016a54e4400885d006e06ac5b280fd016a00e400580e1005e01ec96288e908e2447caa69162802b283402e4003804e007c00a80fb007e001c05a95390ff61eb4087818501da016c0018ccb0032010400f800b007203d492983cb00bd00560288013004e00241498045019a05f4197803f004600742a6854f0b46171410080150162256202fc0692ab205ba028c04500760fac0d34045800e00fc013801980324a64022403f804e031414c8008804f0a1c65d80470111002600492cf01c2002a004c0770012033401f400997ae00246398b79001e009cb9c8c68804f009c03e4009804e01f402f8c7316f2003c07e8707109623fc3cb8009271a615c6338c6b1ce613540288c6c801303f45bc800f0456017c6398707109e211400487cd0f2e198c0318c6d1ce60182031c84911ca211c1b8870300ca12a2004c00f06d2033c004843c80bf009c02f8c6f01fa01dc20e8b9280bf03340038027021a0002014c29d05524b3401240278006009c007801316f203f4639833500522f6c05e8b67071100a6007801f01fa017c26783890052030a02fc00f003e004c00380fd18861c1c6b7884b109e31fc3ef87e9026a26ac0f9805f19c2316c3a4830b1fd5017e009903128c5009e5bc8013022e001c03a97bd064625440798c7317ae017c0138c8b18fe31540d981350fc21de40bb82650d52035c70e879f0049017e079832301fa017c20e8c6926ae02fa02fcc7306460b54628805f017d00a66b789a900510096033802519dd017e28d81350121014604d83cf01410096028802518960ccc5cb405180a202140098d0680a305fc0358d0100a21104043405180c6023c02f879706e201c404687071096211c42688ff11d6025404086d5022a0144c2b82150cdd025600f8c9b019a2fb2038ccff00be023ca4e80631a0a212c47f884706d21e5c1b88e7301021b5408a9857042a225c67c4063811e017c115802519f6021ca4e973900e2213450f8a211a2223ac7398d090836018a043c08717d5023600f8c9d019a2fc2042c17f00d63402040c24d19f901ae040806a80c7018c0424081811a017c0338081016d0236046800703be5ef44a9408d80be0094625841d021501ae035807c80df08cc00386d701563aa2035c05f004a312c197802518960ccc29c809504e6254c25d808d19ea02bc037823100d63444287870307a2033464e4095811a33d41c480ae811b0094625810b00ce0254040841d012a01bc4e380cd011902560128333189501fe375807e811f00940858c4a811b007c5c2406f80de2faa03fc6630c4501be0128c4b0216019c9ee8cee80cf00941978c4a804b0a1c012833100ce2e5c625806f00bd019e0128331010e))) (q (ReplayFast.packedGroup 3 0x24001800d019a03ac0eb800a800b001c06380528007000c18597f9000601f4185801a80070074015801d02aa00840838007057a003c00280012406002c001801080430a6400e40119292157c008401d80b2006200dc007018d000e00193528033000c827400f80064102006c0031fa5002e001904c8013000c81f4005a0a6000e003801f004e000c0008009000a0c2c012800b02aa2f1c01090f11f3e448c87f803324fe1ffc46686832239002e185800d005d00260168009003e000c13b8009003a000400f80fb00060fac00580b518f2013c90283f52271002600c8009018a007400f801901860024198800f045e) (q (ReplayFast.packedGroup 1 0x40238001003e001400c400186660002001c003002d001600180e48003000c0038001003e00540098ccb00161cbc00440038006011c00c80050616) (ReplayFast.packedGroup 0 0x10662000419780028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37785 : (runProg 6 (evenMask 217) (s37785,get4 s37785 0) p37785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h88 h90 h92 h94 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7101,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4298,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,(R Z5136 u124 124),Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z5970,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z175,Z3691,(R Z7284 u82 82),Z175⟩,⟨Z966,Z4542,Z966,Z966⟩,⟨Z2170,Z5295,Z2170,Z2170⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6280 u110 110),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3861,(R (R (R Z7513 u24 24) u88 88) u94 94),(R (R Z377 u6 6) u24 24)⟩,⟨Z1273,Z4740,Z1273,Z1273⟩,⟨Z2339,(R (R Z5469 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u63 Z3126 63),Z6548,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z567,Z4110,(R Z7695 u94 94),Z567⟩,⟨Z1606,(R Z4935 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3262 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z7164,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4363 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5171,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2777 u38 38),Z6023,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3729,(R (R Z7315 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1026,(R (R Z4580 u36 36) u100 100),Z1026,Z1026⟩,⟨Z2198,(R (R Z5342 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u113 Z2955 113),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3954,(R (R Z7529 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1393,Z4781,Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R (R Z5613 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3177,(R Z6588 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4152 u36 36) u100 100),(R Z7726 u94 94),(R u92 Z605 92)⟩,⟨Z1712,(R (R Z4981 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),Z4458,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2121,Z5200,Z2121,Z2121⟩,⟨Z2801,Z6159,Z2801,Z2801⟩⟩,⟨⟨(R u70 Z287 70),Z3764,(R Z7392 u110 110),(R u70 Z287 70)⟩,⟨Z1083,Z4648,Z1083,Z1083⟩,⟨Z2246,(R (R Z5376 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u90 Z2998 90),(R (R Z6383 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4020,(R (R (R Z7547 u24 24) u88 88) u104 104),(R Z485 u26 26)⟩,⟨Z1464,(R (R Z4862 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2469,(R (R Z5671 u36 36) u100 100),Z2469,Z2469⟩,⟨(R Z3224 u110 110),(R (R Z6640 u104 104) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z648 79),Z4190,Z7761,(R u79 Z648 79)⟩,⟨Z1809,(R (R Z5020 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z5836,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,(R Z6844 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z7246 u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R Z888 u26 26),Z4498,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2144,Z5261,Z2144,Z2144⟩,⟨Z2859,(R Z6215 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R (R Z7440 u94 94) u110 110),(R u15 Z320 15)⟩,⟨Z1168,Z4696,Z1168,Z1168⟩,⟨(R Z2291 u124 124),Z5411,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u127 Z3061 127),Z6420,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4070,(R (R Z7564 u24 24) u88 88),Z512⟩,⟨Z1509,Z4900,Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z5728,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3245 63),Z6684,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4246 u124 124),(R Z7822 u104 104),(R Z696 u6 6)⟩,⟨(R u102 Z1905 102),(R (R Z5078 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z5865,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3437,(R (R Z7054 u24 24) u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7120 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4308 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2019,Z5144,Z2019,Z2019⟩,⟨(R u113 Z2745 113),Z5990,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z188,Z3697,(R (R Z7289 u82 82) u110 110),Z188⟩,⟨Z973,(R (R Z4560 u36 36) u100 100),Z973,Z973⟩,⟨Z2177,Z5302,Z2177,Z2177⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3868,(R (R (R Z7517 u24 24) u88 88) u94 94),(R u70 Z390 70)⟩,⟨(R u90 Z1324 90),Z4756,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2345 u110 110),(R Z5486 u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3139 63),Z6559,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4120,(R Z7709 u94 94),(R Z588 u28 28)⟩,⟨(R Z1630 u24 24),(R (R Z4942 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),(R (R Z5770 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4424,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z5177,Z2095,Z2095⟩,⟨(R u102 Z2782 102),(R (R Z6115 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z7319 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1051,(R (R Z4586 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2211,Z5355,Z2211,Z2211⟩,⟨Z2965,(R (R Z6366 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z452 65)⟩,⟨(R u92 Z1425 92),Z4792,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5653 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,(R Z6602 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u92 Z610 92),Z4164,(R Z7732 u94 94),(R u92 Z610 92)⟩,⟨(R Z1736 u36 36),Z5001,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R (R Z6801 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R (R Z7209 u24 24) u82 82) u88 88),Z88⟩,⟨Z810,Z4466,Z810,Z810⟩,⟨Z2131,Z5211,Z2131,Z2131⟩,⟨(R u63 Z2820 63),Z6168,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3771,(R (R Z7401 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4661,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2254,(R (R (R Z5380 u36 36) u100 100) u124 124),Z2254,Z2254⟩,⟨(R u90 Z3010 90),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4034,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u90 Z491 90)⟩,⟨Z1471,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1471,Z1471⟩,⟨Z2478,Z5704,Z2478,Z2478⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6652 u104 104),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4206,Z7766,(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),(R Z5049 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z5844,Z2652,Z2652⟩,⟨Z3394,(R (R Z6865 u104 104) u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7252 u82 82),Z141⟩,⟨Z934,(R Z4506 u124 124),Z934,Z934⟩,⟨Z2148,(R (R Z5270 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2870,(R Z6227 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3827,Z7478,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z4708,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R Z5415 u124 124),Z2295,Z2295⟩,⟨Z3073,(R Z6495 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),Z4078,(R Z7583 u94 94),(R u15 Z531 15)⟩,⟨Z1516,Z4905,Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z5736 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R Z6696 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4262,(R (R Z7827 u104 104) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u102 Z1956 102),Z5087,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z5874,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3456,(R (R Z7082 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7132,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4330 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R (R Z5149 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2762,Z5996,Z2762,Z2762⟩⟩,⟨⟨(R Z192 u100 100),Z3704,(R (R Z7293 u24 24) u88 88),(R Z192 u100 100)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4568 u36 36) u100 100),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2184 u110 110),(R Z5310 u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u49 Z2930 49),Z6314,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u1 Z414 1)⟩,⟨Z1355,Z4764,Z1355,Z1355⟩,⟨Z2352,(R Z5501 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z6568,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z593,Z4128,(R (R (R Z7714 u94 94) u104 104) u110 110),Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4950 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z5774 u36 36) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),(R Z6775 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,(R (R Z7184 u82 82) u110 110),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4432 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,Z5186,Z2107,Z2107⟩,⟨(R u102 Z2791 102),Z6131,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u70 Z275 70),Z3747,(R Z7350 u94 94),(R u70 Z275 70)⟩,⟨Z1063,Z4628,Z1063,Z1063⟩,⟨Z2236,Z5365,Z2236,Z2236⟩,⟨Z2979,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z463,Z3988,(R (R (R Z7539 u24 24) u88 88) u104 104),Z463⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4812,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3198,(R Z6615 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R Z7749 u104 104),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),Z5011,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2610 49),Z5820,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R (R Z6805 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4476 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2136,Z5240,Z2136,Z2136⟩,⟨(R u127 Z2840 127),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3794,(R (R Z7405 u24 24) u88 88),Z300⟩,⟨Z1141,Z4676,Z1141,Z1141⟩,⟨(R Z2263 u36 36),Z5396,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3019 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z498,(R Z4042 u124 124),(R (R Z7556 u24 24) u88 88),Z498⟩,⟨(R Z1495 u94 94),(R Z4881 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z5710 u36 36) u100 100),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3234 63),Z6663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,(R (R Z4216 u36 36) u100 100),(R Z7783 u110 110),Z677⟩,⟨Z1886,Z5060,Z1886,Z1886⟩,⟨Z2665,(R Z5848 u124 124),Z2665,Z2665⟩,⟨Z3412,Z6881,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z162,Z3665,(R Z7256 u82 82),Z162⟩,⟨Z943,(R (R Z4514 u36 36) u100 100),Z943,Z943⟩,⟨Z2152,(R (R Z5274 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2884 u24 24),Z6244,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R (R Z7491 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z4716 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2304,Z5457,Z2304,Z2304⟩,⟨Z3092,Z6534,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4084 u36 36) u100 100),(R Z7623 u110 110),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4911 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z5749,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6712,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4274 u36 36) u100 100),(R Z7839 u110 110),(R u15 Z730 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5100 u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u49 Z2706 49),Z5930,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R (R Z7087 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7153 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4348,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2039,(R (R Z5153 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2771,Z6012,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R (R Z7310 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R u92 Z1016 92),(R (R Z4576 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2188 u110 110),(R (R Z5317 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2946 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R (R Z7525 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1366 u28 28),(R (R Z4774 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2360,(R (R Z5598 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R Z6574 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u92 Z601 92),Z4142,(R Z7720 u94 94),(R u92 Z601 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4959,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6783,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7197 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z4450,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2113,Z5195,Z2113,Z2113⟩,⟨(R u102 Z2795 102),(R Z6144 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3760,Z7376,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1074,Z4636,Z1074,Z1074⟩,⟨Z2241,(R Z5371 u124 124),Z2241,Z2241⟩,⟨(R Z2989 u26 26),(R (R Z6378 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z481,Z4002,(R (R Z7543 u24 24) u88 88),Z481⟩,⟨Z1452,Z4855,Z1452,Z1452⟩,⟨Z2454,(R (R Z5665 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3202,(R Z6630 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z643,(R Z4182 u124 124),(R Z7755 u110 110),Z643⟩,⟨(R Z1787 u36 36),(R (R Z5016 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),Z5827,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3328,(R (R Z6835 u94 94) u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4490,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,(R (R Z5248 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u127 Z2849 127),(R Z6200 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R (R Z7409 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),(R Z4686 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2275,Z5402,Z2275,Z2275⟩,⟨(R u63 Z3030 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4052,(R (R Z7560 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1502,(R Z4887 u124 124),Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R Z6675 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4238,Z7809,(R Z692 u6 6)⟩,⟨(R Z1896 u38 38),Z5066,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2672 u36 36),Z5856,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3420,(R Z7047 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3684,(R (R Z7275 u82 82) u104 104),(R Z166 u36 36)⟩,⟨Z960,Z4527,Z960,Z960⟩,⟨Z2156,Z5288,Z2156,Z2156⟩,⟨(R Z2907 u88 88),Z6264,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z360,Z3849,(R (R (R Z7497 u24 24) u88 88) u110 110),Z360⟩,⟨(R u90 Z1265 90),(R Z4724 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2315,(R (R Z5465 u36 36) u100 100),Z2315,Z2315⟩,⟨(R Z3096 u28 28),Z6539,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z556 79),Z4100,(R Z7691 u94 94),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4927 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),(R Z6741 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4290,Z7847,(R u15 Z735 15)⟩,⟨Z1983,Z5130,Z1983,Z1983⟩,⟨(R u49 Z2719 49),Z5959,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7106,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4302,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,Z5137,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z178,Z3692,(R Z7286 u82 82),Z178⟩,⟨Z967,(R Z4546 u124 124),Z967,Z967⟩,⟨Z2171,(R Z5296 u124 124),Z2171,Z2171⟩,⟨Z2912,Z6283,Z2912,Z2912⟩⟩,⟨⟨(R Z378 u24 24),Z3863,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z378 u24 24)⟩,⟨Z1287,Z4747,Z1287,Z1287⟩,⟨(R Z2342 u110 110),(R (R Z5470 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z569,Z4112,(R Z7696 u94 94),Z569⟩,⟨(R (R Z1627 u24 24) u28 28),Z4936,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2541,(R (R Z5767 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u127 Z3263 127),(R Z6759 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7167 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4364 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5173,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6103 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1027,(R (R (R Z4582 u36 36) u100 100) u124 124),Z1027,Z1027⟩,⟨Z2203,Z5345,Z2203,Z2203⟩,⟨(R u113 Z2956 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3974,(R (R Z7530 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4788,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2372 u38 38),(R (R Z5614 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3182,Z6595,Z3182,Z3182⟩⟩,⟨⟨Z606,Z4158,(R (R Z7727 u94 94) u110 110),Z606⟩,⟨(R (R Z1733 u36 36) u38 38),Z4991,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u79 Z792 79),Z4460,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2122,Z5204,Z2122,Z2122⟩,⟨Z2806,Z6162,Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3765,(R Z7394 u110 110),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1085,Z4652,Z1085,Z1085⟩,⟨Z2248,(R (R Z5377 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u90 Z3001 90),(R (R Z6384 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z486,Z4024,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z486⟩,⟨Z1465,(R (R Z4863 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2475,Z5686,Z2475,Z2475⟩,⟨(R Z3225 u94 94),(R Z6646 u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4196,Z7762,(R u79 Z656 79)⟩,⟨Z1810,Z5039,Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z5839,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z7247 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),Z4500,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2145,Z5264,Z2145,Z2145⟩,⟨Z2860,(R Z6216 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3817,(R Z7442 u94 94),(R u79 Z328 79)⟩,⟨Z1171,Z4700,Z1171,Z1171⟩,⟨(R (R Z2292 u100 100) u124 124),Z5412,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u127 Z3062 127),Z6428,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R (R Z7565 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1510,(R Z4901 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z5729,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6688,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4248 u124 124),(R (R Z7823 u104 104) u110 110),(R Z697 u6 6)⟩,⟨(R u102 Z1906 102),Z5081,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2695 u124 124),(R Z5869 u124 124),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3445,(R (R Z7068 u24 24) u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R Z7122 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4310,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,Z5145,Z2022,Z2022⟩,⟨Z2750,Z5991,Z2750,Z2750⟩⟩,⟨⟨(R Z189 u100 100),Z3699,(R Z7290 u82 82),(R Z189 u100 100)⟩,⟨Z974,(R (R Z4561 u36 36) u100 100),Z974,Z974⟩,⟨Z2178,Z5303,Z2178,Z2178⟩,⟨(R u49 Z2921 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3873,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4757,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2347,(R Z5492 u124 124),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6563,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z589 u28 28),Z4122,(R Z7711 u94 94),(R Z589 u28 28)⟩,⟨(R (R Z1631 u24 24) u28 28),Z4945,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2545 49),(R (R Z5771 u36 36) u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3267 63),(R Z6768 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z7177 u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4426,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2096,Z5179,Z2096,Z2096⟩,⟨(R u102 Z2787 102),(R (R Z6116 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R (R Z7346 u94 94) u104 104),(R u65 Z237 65)⟩,⟨Z1052,(R (R Z4587 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2212,Z5356,Z2212,Z2212⟩,⟨Z2966,(R (R Z6367 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z455,Z3982,(R (R Z7536 u24 24) u88 88),Z455⟩,⟨(R u92 Z1426 92),Z4795,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5655,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,(R Z6604 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u92 Z611 92),Z4166,(R Z7737 u110 110),(R u92 Z611 92)⟩,⟨(R Z1737 u38 38),(R (R Z5002 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2596 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z811,Z4468,Z811,Z811⟩,⟨Z2133,(R (R Z5212 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u63 Z2826 63),(R Z6172 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3773,(R (R Z7402 u24 24) u88 88),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u70 Z1112 70),Z4664,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2255,(R (R Z5381 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u90 Z3011 90),(R (R Z6390 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4036,(R (R Z7552 u24 24) u88 88),(R u90 Z495 90)⟩,⟨Z1490,(R (R Z4867 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2479,Z5706,Z2479,Z2479⟩,⟨(R (R Z3229 u94 94) u110 110),Z6656,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4208,Z7767,(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),Z5051,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,(R Z5845 u124 124),Z2656,Z2656⟩,⟨Z3395,(R Z6866 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3651,(R (R Z7253 u82 82) u110 110),Z146⟩,⟨Z935,(R Z4508 u124 124),Z935,Z935⟩,⟨Z2149,(R (R Z5271 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2871,(R Z6232 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R Z7484 u110 110),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z4710,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,Z5432,Z2300,Z2300⟩,⟨Z3079,(R (R Z6507 u94 94) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4081 u36 36) u100 100),(R (R Z7584 u94 94) u110 110),(R u79 Z539 79)⟩,⟨Z1520,Z4906,Z1520,Z1520⟩,⟨(R u113 Z2529 113),Z5737,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R Z6697 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4264,(R Z7832 u104 104),(R u15 Z726 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z5092 u36 36) u100 100),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z5890,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3458,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7133 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4332 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R (R Z5150 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2764,Z5998,Z2764,Z2764⟩⟩,⟨⟨(R Z193 u100 100),Z3706,(R Z7296 u94 94),(R Z193 u100 100)⟩,⟨(R u92 Z1004 92),(R (R Z4570 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2185 u110 110),(R Z5312 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u49 Z2932 49),(R Z6335 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R (R Z7522 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1356,Z4767,Z1356,Z1356⟩,⟨Z2354,Z5503,Z2354,Z2354⟩,⟨(R u127 Z3154 127),Z6570,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4132,(R (R Z7715 u94 94) u104 104),(R u92 Z594 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4951,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6777,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7186 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4438,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,Z5189,Z2108,Z2108⟩,⟨Z2792,Z6132,Z2792,Z2792⟩⟩,⟨⟨(R u70 Z276 70),Z3756,(R Z7351 u94 94),(R u70 Z276 70)⟩,⟨Z1070,Z4630,Z1070,Z1070⟩,⟨Z2237,Z5366,Z2237,Z2237⟩,⟨Z2986,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z470,Z3992,(R (R Z7540 u24 24) u88 88),Z470⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z4828 u36 36) u100 100),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,(R Z6616 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),Z4174,(R (R Z7750 u104 104) u110 110),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5013 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z5821 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,(R Z6829 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4482,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2137,Z5241,Z2137,Z2137⟩,⟨(R u127 Z2841 127),(R Z6195 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3795,(R (R Z7406 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1142,Z4678,Z1142,Z1142⟩,⟨(R Z2264 u36 36),Z5399,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3023 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4044 u124 124),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u90 Z499 90)⟩,⟨(R Z1496 u94 94),Z4882,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2505 u104 104),(R (R Z5711 u36 36) u100 100),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3235 63),Z6667,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z678,Z4232,Z7786,Z678⟩,⟨(R Z1892 u38 38),Z5061,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2668 u36 36),Z5849,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3413,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3666,(R Z7267 u82 82),(R Z163 u36 36)⟩,⟨Z948,(R (R Z4516 u36 36) u100 100),Z948,Z948⟩,⟨Z2153,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2153,Z2153⟩,⟨Z2886,(R Z6252 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z4718,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,Z5461,Z2312,Z2312⟩,⟨(R Z3093 u28 28),Z6535,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R Z7629 u110 110),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4917,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z5751,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),(R Z6731 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4276 u36 36) u100 100),Z7842,(R u15 Z731 15)⟩,⟨Z1977,(R (R Z5117 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z5934,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7158,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4352,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,(R (R Z5154 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2774 u38 38),(R Z6015 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3721,(R (R Z7311 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4577 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2189,Z5322,Z2189,Z2189⟩,⟨(R u113 Z2947 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R (R Z7526 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u92 Z1369 92),Z4776,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2361,(R (R Z5609 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,Z4144,(R Z7722 u94 94),Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R (R Z7198 u82 82) u110 110),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),Z4452,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,Z5196,Z2115,Z2115⟩,⟨(R u102 Z2796 102),Z6148,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3761,(R Z7378 u104 104),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1075,Z4638,Z1075,Z1075⟩,⟨Z2242,Z5372,Z2242,Z2242⟩,⟨(R Z2990 u26 26),(R (R Z6379 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4006,(R (R Z7544 u24 24) u88 88),(R Z482 u26 26)⟩,⟨Z1453,Z4856,Z1453,Z1453⟩,⟨Z2465,(R (R Z5667 u36 36) u100 100),Z2465,Z2465⟩,⟨Z3203,(R Z6632 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),(R Z4184 u124 124),Z7758,(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),(R (R Z5017 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),(R Z5833 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z6836 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R (R Z7243 u82 82) u94 94),(R u65 Z118 65)⟩,⟨(R Z885 u26 26),Z4492,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2141,Z5254,Z2141,Z2141⟩,⟨(R u127 Z2850 127),(R Z6203 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3811,(R (R Z7410 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),(R Z4688 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2281,Z5404,Z2281,Z2281⟩,⟨(R u63 Z3037 63),(R (R Z6400 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4056,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u90 Z504 90)⟩,⟨Z1503,Z4894,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R Z6676 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4240,(R Z7814 u110 110),(R Z693 u6 6)⟩,⟨Z1897,Z5069,Z1897,Z1897⟩,⟨(R Z2673 u36 36),Z5857,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3432,(R Z7048 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3686,(R Z7278 u82 82),(R Z167 u36 36)⟩,⟨Z961,Z4530,Z961,Z961⟩,⟨Z2164,Z5289,Z2164,Z2164⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6268 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z371,Z3854,(R (R Z7498 u24 24) u88 88),Z371⟩,⟨(R u90 Z1267 90),(R Z4730 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,(R (R Z5466 u36 36) u100 100),Z2317,Z2317⟩,⟨(R Z3097 u28 28),Z6540,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4104,(R Z7692 u94 94),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4930,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4292,Z7848,(R u15 Z737 15)⟩,⟨Z1989,Z5131,Z1989,Z1989⟩,⟨(R u113 Z2727 113),Z5960,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R (R Z7092 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7118 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4304,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R (R Z5138 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z179,Z3694,(R (R Z7287 u82 82) u110 110),Z179⟩,⟨Z969,Z4550,Z969,Z969⟩,⟨Z2172,Z5297,Z2172,Z2172⟩,⟨(R u49 Z2914 49),Z6284,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3864,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R (R Z379 u6 6) u24 24)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4751,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2343 u110 110),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3128 63),Z6552,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,(R Z4114 u124 124),(R Z7702 u94 94),Z576⟩,⟨(R (R Z1628 u24 24) u28 28),Z4937,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2542 49),(R (R Z5768 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,(R (R Z6760 u82 82) u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7169 u110 110),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4368,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,Z5174,Z2083,Z2083⟩,⟨(R Z2779 u38 38),Z6108,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R (R Z7317 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1038,(R (R (R Z4584 u36 36) u100 100) u124 124),Z1038,Z1038⟩,⟨Z2204,Z5352,Z2204,Z2204⟩,⟨(R u113 Z2958 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3976,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z4789 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2374 u38 38),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3183,Z6596,Z3183,Z3183⟩⟩,⟨⟨(R u92 Z607 92),Z4160,(R (R Z7728 u94 94) u110 110),(R u92 Z607 92)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4992 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),(R (R (R Z5784 u36 36) u100 100) u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3300 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u79 Z793 79),(R Z4462 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2125,Z5205,Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z6163,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3767,Z7395,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1094,Z4656,Z1094,Z1094⟩,⟨Z2249,(R (R Z5378 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3008,(R (R (R Z6386 u24 24) u88 88) u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z488 90),Z4028,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u90 Z488 90)⟩,⟨Z1467,(R (R Z4864 u36 36) u100 100),Z1467,Z1467⟩,⟨Z2476,(R Z5691 u124 124),Z2476,Z2476⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6648 u104 104),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4202,(R Z7763 u110 110),(R u79 Z657 79)⟩,⟨(R Z1812 u100 100),(R Z5040 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,(R Z5841 u124 124),Z2645,Z2645⟩,⟨Z3392,Z6846,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R Z7248 u82 82),(R u65 Z130 65)⟩,⟨Z917,Z4502,Z917,Z917⟩,⟨Z2146,Z5267,Z2146,Z2146⟩,⟨Z2862,(R (R Z6219 u82 82) u110 110),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R Z7443 u94 94),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R Z4704 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5413 u124 124),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u127 Z3063 127),Z6432,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R (R Z7566 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1514,Z4902,Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z5731,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6691 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4250,(R Z7825 u104 104),(R u70 Z702 70)⟩,⟨Z1911,Z5083,Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z5870,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3452,(R Z7078 u110 110),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R (R Z7124 u94 94) u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4320,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),(R Z5146 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2753,Z5992,Z2753,Z2753⟩⟩,⟨⟨(R Z190 u100 100),Z3701,(R Z7291 u82 82),(R Z190 u100 100)⟩,⟨Z980,(R (R Z4562 u36 36) u100 100),Z980,Z980⟩,⟨Z2182,Z5307,Z2182,Z2182⟩,⟨(R u49 Z2927 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z3874,(R (R (R Z7519 u24 24) u88 88) u94 94),Z406⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z4758 u36 36) u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2349,Z5495,Z2349,Z2349⟩,⟨(R u127 Z3151 127),Z6564,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4124,(R (R Z7712 u94 94) u104 104),(R Z590 u28 28)⟩,⟨(R (R Z1656 u88 88) u94 94),Z4946,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2546 49),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),(R Z6772 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7181 u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4429 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2104,Z5182,Z2104,Z2104⟩,⟨(R u102 Z2789 102),Z6120,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R Z7348 u94 94),(R u65 Z238 65)⟩,⟨Z1053,(R (R Z4588 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2214,Z5362,Z2214,Z2214⟩,⟨Z2976,(R (R Z6368 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z459,Z3984,(R (R Z7537 u24 24) u88 88),Z459⟩,⟨(R u92 Z1428 92),Z4796,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5656,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,Z6608,Z3196,Z3196⟩⟩,⟨⟨Z613,Z4168,Z7740,Z613⟩,⟨(R u102 Z1755 102),Z5008,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2597 49),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R (R Z6803 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4470,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2134,Z5235,Z2134,Z2134⟩,⟨(R u127 Z2834 127),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3774,(R (R Z7403 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4668 u124 124),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2258,Z5393,Z2258,Z2258⟩,⟨(R Z3012 u124 124),(R (R Z6391 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z496,Z4038,(R (R (R Z7553 u24 24) u88 88) u110 110),Z496⟩,⟨Z1491,Z4876,Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5707 u124 124),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3232 63),(R Z6659 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4210,Z7768,Z669⟩,⟨Z1817,(R Z5052 u124 124),Z1817,Z1817⟩,⟨Z2658,Z5846,Z2658,Z2658⟩,⟨Z3397,Z6875,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3661,(R Z7254 u82 82),Z152⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨Z2150,(R (R Z5272 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2881 u24 24),(R (R Z6238 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R Z7485 u110 110),(R u79 Z341 79)⟩,⟨Z1181,Z4712,Z1181,Z1181⟩,⟨Z2301,(R (R Z5433 u36 36) u100 100),Z2301,Z2301⟩,⟨Z3082,(R Z6516 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4082 u36 36) u100 100),Z7596,(R u79 Z543 79)⟩,⟨(R Z1525 u26 26),Z4909,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2530 113),Z5747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z6700 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4266,(R Z7833 u110 110),(R u15 Z727 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5097,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2700,(R (R Z5899 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3460,(R (R Z7085 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z7134,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4340,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,(R (R Z5151 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2766,(R Z6002 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z194,Z3716,(R (R Z7307 u24 24) u88 88),Z194⟩,⟨(R u92 Z1005 92),(R (R Z4572 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2186,Z5315,Z2186,Z2186⟩,⟨(R u113 Z2940 113),Z6339,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R (R Z7523 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1357,Z4768,Z1357,Z1357⟩,⟨Z2355,(R Z5504 u124 124),Z2355,Z2355⟩,⟨(R u127 Z3162 127),Z6571,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z595,Z4138,(R (R Z7717 u94 94) u104 104),Z595⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4955,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4440,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2110,Z5191,Z2110,Z2110⟩,⟨(R u102 Z2793 102),Z6136,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3758,Z7357,(R u102 (R u70 Z277 70) 102)⟩,⟨Z1071,Z4632,Z1071,Z1071⟩,⟨Z2238,Z5369,Z2238,Z2238⟩,⟨(R Z2987 u26 26),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z472,Z3998,(R (R Z7541 u24 24) u88 88),Z472⟩,⟨(R (R u92 Z1445 92) u124 124),(R (R Z4849 u36 36) u100 100),(R (R u92 Z1445 92) u124 124),(R (R u92 Z1445 92) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5662,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,Z6619,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z633 15),Z4176,(R Z7753 u104 104),(R u15 Z633 15)⟩,⟨Z1783,(R (R Z5014 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z5825,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,(R (R Z6832 u94 94) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7216 u82 82) u94 94),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4484,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2138,Z5243,Z2138,Z2138⟩,⟨(R u127 Z2846 127),(R Z6196 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u15 Z305 15)⟩,⟨Z1145,Z4680,Z1145,Z1145⟩,⟨Z2269,Z5400,Z2269,Z2269⟩,⟨(R u63 Z3024 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z500,Z4048,(R (R Z7558 u24 24) u88 88),Z500⟩,⟨(R Z1497 u94 94),Z4885,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6668,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z684,Z4234,(R Z7793 u110 110),Z684⟩,⟨(R Z1893 u38 38),Z5062,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2670 u36 36),(R Z5850 u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3417,(R Z7043 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3668,(R (R Z7273 u82 82) u104 104),(R Z164 u36 36)⟩,⟨Z949,Z4522,Z949,Z949⟩,⟨Z2154,(R (R Z5276 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2896,Z6256,Z2896,Z2896⟩⟩,⟨⟨Z349,Z3847,(R (R Z7495 u24 24) u88 88),Z349⟩,⟨(R u90 Z1262 90),Z4720,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,(R Z5462 u124 124),Z2313,Z2313⟩,⟨(R Z3094 u28 28),Z6536,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z551 79),Z4096,(R Z7688 u94 94),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4919 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5752 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4282,(R Z7843 u110 110),(R u15 Z732 15)⟩,⟨Z1978,Z5127,Z1978,Z1978⟩,⟨(R u49 Z2717 49),(R Z5939 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,(R (R Z7089 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R Z7159 u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4356,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,(R (R (R Z5155 u36 36) u100 100) u124 124),Z2050,Z2050⟩,⟨Z2775,(R Z6016 u110 110),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z213 1),Z3722,(R (R Z7312 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1023,(R (R Z4578 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2191,(R Z5325 u124 124),Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u65 Z440 65)⟩,⟨(R u92 Z1375 92),Z4777,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2364,(R (R Z5610 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z6584,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4146,(R (R Z7723 u94 94) u110 110),(R u92 Z603 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u79 Z789 79),Z4454,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2116,Z5197,Z2116,Z2116⟩,⟨(R u102 Z2798 102),Z6152,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u70 Z284 70),Z3762,(R Z7380 u104 104),(R u70 Z284 70)⟩,⟨Z1076,Z4640,Z1076,Z1076⟩,⟨Z2243,(R (R Z5374 u36 36) u100 100),Z2243,Z2243⟩,⟨(R Z2991 u26 26),(R (R Z6380 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4012 u36 36) u100 100),(R (R Z7545 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1455,(R (R Z4860 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2466,(R (R Z5668 u36 36) u100 100),Z2466,Z2466⟩,⟨Z3208,(R Z6636 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R Z7759 u110 110),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R (R Z5018 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),Z5834,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z6837 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u65 Z126 65)⟩,⟨(R Z886 u26 26),Z4494,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2142,Z5257,Z2142,Z2142⟩,⟨(R u127 Z2852 127),(R (R Z6206 u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,(R Z7416 u104 104),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z4692,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5406 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u127 Z3056 127),Z6412,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4058,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u90 Z505 90)⟩,⟨Z1504,Z4897,Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6679,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,Z4242,Z7817,Z694⟩,⟨(R u102 Z1899 102),(R Z5071 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2680,Z5859,Z2680,Z2680⟩,⟨Z3433,(R (R Z7049 u82 82) u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z172,Z3689,(R (R Z7279 u82 82) u110 110),Z172⟩,⟨Z964,Z4534,Z964,Z964⟩,⟨Z2165,Z5292,Z2165,Z2165⟩,⟨(R (R Z2909 u88 88) u104 104),Z6272,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3858,(R (R Z7499 u24 24) u88 88),(R (R Z374 u6 6) u24 24)⟩,⟨(R u90 Z1268 90),(R Z4732 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,(R (R Z5467 u36 36) u100 100),Z2318,Z2318⟩,⟨Z3124,(R Z6542 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z562,Z4106,(R (R Z7693 u94 94) u110 110),Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4931,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4294,(R Z7850 u110 110),(R u15 Z739 15)⟩,⟨Z1990,Z5134,Z1990,Z1990⟩,⟨(R u113 Z2731 113),(R Z5963 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,(R (R Z7093 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7119 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R Z4306 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,Z5141,Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R Z5988 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z184,Z3696,(R (R Z7288 u82 82) u110 110),Z184⟩,⟨Z970,(R (R Z4558 u36 36) u100 100),Z970,Z970⟩,⟨Z2176,(R Z5301 u124 124),Z2176,Z2176⟩,⟨(R u49 Z2917 49),Z6288,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3866,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u70 Z380 70)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4753,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2344 u110 110),(R (R Z5472 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3137 63),(R Z6555 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z580,(R Z4116 u124 124),(R (R Z7708 u94 94) u110 110),Z580⟩,⟨(R Z1629 u28 28),Z4941,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2543 49),(R (R Z5769 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),(R Z6762 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,Z7171,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4422,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,(R Z5176 u124 124),Z2084,Z2084⟩,⟨Z2781,(R (R Z6114 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R Z7318 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1048,(R (R Z4585 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2210,(R (R Z5353 u36 36) u100 100),Z2210,Z2210⟩,⟨Z2961,(R (R Z6364 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R (R Z7534 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4791,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2401,(R (R Z5616 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3186,Z6600,Z3186,Z3186⟩⟩,⟨⟨(R u92 Z608 92),Z4162,(R (R Z7729 u94 94) u110 110),(R u92 Z608 92)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5000 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2594,(R (R Z5785 u36 36) u100 100),Z2594,Z2594⟩,⟨(R Z3316 u124 124),(R (R Z6800 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z794 79),(R Z4464 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2130,Z5207,Z2130,Z2130⟩,⟨(R u63 Z2815 63),Z6164,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z290 70),Z3769,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u70 Z290 70)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4660,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2252,(R (R Z5379 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u90 Z3009 90),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z489,Z4032,(R (R (R Z7550 u24 24) u88 88) u104 104),Z489⟩,⟨Z1470,(R (R Z4865 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2477,Z5694,Z2477,Z2477⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6650 u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4204,(R Z7765 u110 110),(R u79 Z658 79)⟩,⟨(R Z1813 u100 100),Z5046,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z5843,Z2647,Z2647⟩,⟨Z3393,(R Z6864 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3647,(R Z7251 u82 82),Z139⟩,⟨Z922,Z4504,Z922,Z922⟩,⟨Z2147,(R (R Z5269 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2865,(R Z6223 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z334 79),Z3826,Z7452,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z4706,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5414,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R Z3068 u124 124),Z6442,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4076,(R (R Z7581 u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1515,Z4904,Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z5735,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z6695 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4256,(R Z7826 u104 104),(R u70 Z708 70)⟩,⟨Z1923,Z5084,Z1923,Z1923⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z5872 u124 124),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3455,Z7081,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7131,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4324,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),Z5147,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2755,Z5994,Z2755,Z2755⟩⟩,⟨⟨(R Z191 u100 100),Z3703,(R Z7292 u82 82),(R Z191 u100 100)⟩,⟨Z986,(R (R Z4564 u36 36) u100 100),Z986,Z986⟩,⟨(R Z2183 u110 110),(R Z5308 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u49 Z2929 49),Z6312,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u1 Z408 1)⟩,⟨Z1341,Z4763,Z1341,Z1341⟩,⟨Z2351,(R Z5497 u124 124),Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6566,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4126,(R (R Z7713 u94 94) u104 104),(R Z591 u28 28)⟩,⟨Z1659,Z4948,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R (R Z5773 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6774,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7183 u82 82),Z35⟩,⟨(R u15 Z766 15),(R (R Z4431 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2105,Z5183,Z2105,Z2105⟩,⟨Z2790,(R Z6125 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R (R Z7349 u94 94) u110 110),(R u65 Z239 65)⟩,⟨Z1058,Z4624,Z1058,Z1058⟩,⟨Z2217,(R (R Z5363 u36 36) u100 100),Z2217,Z2217⟩,⟨Z2977,(R (R Z6371 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z460,Z3986,(R (R Z7538 u24 24) u88 88),Z460⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z4803 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5659,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,Z6612,Z3197,Z3197⟩⟩,⟨⟨Z618,Z4170,Z7747,Z618⟩,⟨(R u102 Z1756 102),(R Z5010 u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2598 49),Z5819,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R (R Z6804 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4474 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R (R Z5237 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 Z2837 127),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z294 70),Z3793,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u70 Z294 70)⟩,⟨Z1129,Z4672,Z1129,Z1129⟩,⟨Z2261,Z5394,Z2261,Z2261⟩,⟨Z3018,(R (R Z6392 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z497 90),Z4040,(R (R Z7555 u24 24) u88 88),(R u90 Z497 90)⟩,⟨(R Z1494 u94 94),Z4880,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z5709 u36 36) u100 100),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3233 63),(R Z6660 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R (R Z4214 u36 36) u100 100),(R Z7777 u104 104),Z671⟩,⟨Z1871,(R Z5054 u124 124),Z1871,Z1871⟩,⟨Z2662,Z5847,Z2662,Z2662⟩,⟨Z3399,(R Z6878 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3663,(R Z7255 u82 82),Z158⟩,⟨Z941,Z4512,Z941,Z941⟩,⟨Z2151,(R (R Z5273 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z2883 u24 24),(R (R Z6240 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u79 Z343 79)⟩,⟨Z1235,(R Z4714 u124 124),Z1235,Z1235⟩,⟨Z2303,(R (R Z5454 u36 36) u100 100),Z2303,Z2303⟩,⟨Z3085,(R Z6528 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4083 u36 36) u100 100),Z7622,(R u79 Z544 79)⟩,⟨Z1553,Z4910,Z1553,Z1553⟩,⟨(R u113 Z2531 113),(R Z5748 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6703,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4270,Z7836,(R u15 Z728 15)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5099,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2705 49),Z5918,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,(R (R Z7086 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7147,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z4344,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2038,(R (R Z5152 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2768,Z6008,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z207 1),Z3718,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z207 1)⟩,⟨Z1006,(R (R Z4574 u36 36) u100 100),Z1006,Z1006⟩,⟨(R Z2187 u110 110),Z5316,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R Z1364 u28 28),Z4771,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2358,(R Z5506 u124 124),Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z6572,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4140,(R (R Z7719 u94 94) u110 110),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4956 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),Z6780,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R (R Z7195 u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4444,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,(R Z5192 u124 124),Z2112,Z2112⟩,⟨Z2794,Z6140,Z2794,Z2794⟩⟩,⟨⟨(R u70 Z281 70),Z3759,Z7365,(R u70 Z281 70)⟩,⟨Z1072,Z4634,Z1072,Z1072⟩,⟨Z2240,Z5370,Z2240,Z2240⟩,⟨(R Z2988 u26 26),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),Z4000,(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z480 u26 26)⟩,⟨Z1447,Z4851,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5664 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,Z6628,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4178,Z7754,(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),(R (R Z5015 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),(R Z5826 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z6834 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R Z7238 u82 82) u94 94),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4486,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2139,Z5247,Z2139,Z2139⟩,⟨(R u127 Z2847 127),(R Z6199 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R (R Z7408 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z4684,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2272,(R Z5401 u124 124),Z2272,Z2272⟩,⟨(R u63 Z3025 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4050,(R (R Z7559 u24 24) u88 88),(R u90 Z501 90)⟩,⟨Z1499,Z4886,Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R (R Z5713 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6672,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4236,Z7807,Z690⟩,⟨(R Z1894 u38 38),(R (R Z5063 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2671 u36 36),Z5853,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3418,(R (R Z7046 u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3680,(R (R (R Z7274 u82 82) u104 104) u110 110),(R Z165 u36 36)⟩,⟨Z950,Z4526,Z950,Z950⟩,⟨Z2155,Z5285,Z2155,Z2155⟩,⟨(R Z2906 u104 104),Z6260,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z353,Z3848,(R (R Z7496 u24 24) u88 88),Z353⟩,⟨(R u90 Z1264 90),(R Z4722 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2314,Z5463,Z2314,Z2314⟩,⟨(R Z3095 u28 28),Z6538,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z555 79),Z4098,(R (R Z7690 u94 94) u104 104),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4920,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z6738,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4288,(R Z7845 u110 110),(R u15 Z734 15)⟩,⟨Z1980,(R (R Z5128 u36 36) u100 100),Z1980,Z1980⟩,⟨(R u49 Z2718 49),Z5943,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,(R (R Z7090 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7163 u110 110),(R u65 Z26 65)⟩,⟨Z758,(R Z4361 u124 124),Z758,Z758⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5156 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),Z6022,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3726,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1025,(R (R Z4579 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2197,Z5326,Z2197,Z2197⟩,⟨(R u113 Z2953 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3914,(R (R Z7528 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u92 Z1376 92),Z4780,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2367,(R (R Z5611 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3175,(R Z6587 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z604,(R (R Z4150 u36 36) u100 100),(R Z7724 u94 94),Z604⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4964 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z790 79),Z4456,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2119,(R (R Z5198 u36 36) u100 100),Z2119,Z2119⟩,⟨(R u102 Z2799 102),(R Z6155 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3763,Z7389,(R u102 (R u70 Z286 70) 102)⟩,⟨Z1081,Z4646,Z1081,Z1081⟩,⟨Z2245,(R (R Z5375 u36 36) u100 100),Z2245,Z2245⟩,⟨Z2997,(R (R Z6382 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z484 u26 26),Z4018,(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z484 u26 26)⟩,⟨Z1456,(R (R Z4861 u36 36) u100 100),Z1456,Z1456⟩,⟨Z2467,(R (R Z5669 u36 36) u100 100),Z2467,Z2467⟩,⟨Z3214,(R (R Z6638 u104 104) u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4188,Z7760,(R u79 Z647 79)⟩,⟨Z1808,(R (R (R Z5019 u36 36) u100 100) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z5835 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3355,Z6843,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7245 u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z887,Z4496,Z887,Z887⟩,⟨Z2143,(R (R Z5258 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2855,(R Z6211 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),Z3814,(R (R Z7437 u94 94) u104 104),(R u15 Z318 15)⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨(R Z2290 u100 100),Z5408,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3057 127),Z6416,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z507,Z4064,(R (R (R Z7563 u24 24) u88 88) u110 110),Z507⟩,⟨Z1508,(R Z4899 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z5726,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),Z6683,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4244,(R Z7818 u104 104),(R Z695 u6 6)⟩,⟨(R u102 Z1900 102),Z5072,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2686,Z5863,Z2686,Z2686⟩,⟨Z3434,(R Z7051 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z173,Z3690,(R (R Z7283 u82 82) u110 110),Z173⟩,⟨Z965,Z4538,Z965,Z965⟩,⟨Z2166,Z5294,Z2166,Z2166⟩,⟨(R (R Z2910 u88 88) u104 104),Z6276,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3860,(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R Z376 u6 6) u24 24)⟩,⟨(R u90 Z1271 90),Z4733,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,(R (R Z5468 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z6547,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z565,Z4108,(R Z7694 u94 94),Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4933,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3261 127),(R Z6754 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4296,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1996,Z5135,Z1996,Z1996⟩,⟨(R u113 Z2732 113),Z5968,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,(R (R Z7094 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37785 ok37785)
