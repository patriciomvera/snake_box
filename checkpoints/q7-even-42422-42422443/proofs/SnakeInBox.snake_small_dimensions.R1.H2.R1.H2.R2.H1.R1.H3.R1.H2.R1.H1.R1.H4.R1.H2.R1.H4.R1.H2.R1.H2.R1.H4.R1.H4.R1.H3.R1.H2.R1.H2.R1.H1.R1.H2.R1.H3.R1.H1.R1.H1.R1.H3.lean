import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15681 : Store4 := (node (node (node (node (node (node (lf 1161947396767301638) (lf 936857579513495560) (lf 1161947396767301638) (lf 1161947396767301638)) (lf 1581247) (lf 13872528070709319761976) (lf 136347495333912)) (node (node (lf 14698127515) (lf 801734195516145706) (lf 14698127515) (lf 14698127515)) (lf 5436465169) (lf 9445859000902036996286) (lf 1116998268757737516)) (node (lf 129205167055019) (lf 51133398294557) (lf 3375425) (lf 131953878499386)) (node (lf 1515577) (lf 7449731119) (lf 85771570872336) (lf 122608834904134))) (node (node (node (lf 11745239183) (lf 6979485708) (lf 11745239183) (lf 11745239183)) (lf 21744091220) (lf 16846250203) (lf 16643981336)) (node (node (lf 270359) (lf 1062952873400696880) (lf 270359) (lf 270359)) (lf 133055538446547) (lf 3260675) (lf 8855274920576303972398)) (node (lf 26941189349415) (lf 778319) (lf 3162451) (lf 119860995244116)) (node (lf 1531963) (lf 111225898279995991999184976) (lf 9150368766067990708240) (lf 1342275592))) (node (node (node (lf 10738606222) (lf 108858631045132) (lf 10738606222) (lf 10738606222)) (lf 860249) (lf 17249050845) (lf 100066027552796)) (node (node (lf 1269903) (lf 936849884542795832) (lf 1269903) (lf 1269903)) (lf 135804250415303) (lf 3490073) (lf 1080963973643681844)) (node (lf 35737416605713) (lf 16577781927) (lf 3482023) (lf 12818186248)) (node (lf 35738222026805) (lf 16577880275) (lf 113259361976336) (lf 114354578161672))) (node (node (node (lf 5838921751) (lf 6979715092) (lf 5838921751) (lf 5838921751)) (lf 14765654218) (lf 1007711) (lf 837765192095219756)) (node (node (lf 105563922071696) (lf 1062958370959196230) (lf 105563922071696) (lf 105563922071696)) (lf 8120901657) (lf 3506479) (lf 102266795671606)) (node (lf 33538661834773) (lf 15772246187) (lf 3359103) (lf 14966128660)) (node (lf 68723570810925) (lf 8121147447) (lf 1080949679992307736) (lf 6979715080)))) (node (node (node (node (lf 2885787659) (lf 1062958370958917640) (lf 2885787659) (lf 2885787659)) (lf 1581121) (lf 17249018041) (lf 1116992771199516696)) (node (node (lf 33537050976269) (lf 846770195413827626) (lf 33537050976269) (lf 33537050976269)) (lf 14027448465) (lf 8658067521) (lf 1117009263874179116)) (node (lf 15704998059) (lf 14832853205) (lf 3506497) (lf 117660629778496)) (node (lf 35737953558553) (lf 16175194287) (lf 79168327221264) (lf 111057654505546))) (node (node (node (lf 1187857) (lf 101158828245004) (lf 1187857) (lf 1187857)) (lf 126458200178887) (lf 2072701) (lf 864776894657429532)) (node (node (lf 221199) (lf 111057654333488) (lf 221199) (lf 221199)) (lf 6241853525) (lf 3326221) (lf 113261375242286)) (node (lf 131403384971431) (lf 876645) (lf 3490135) (lf 119861129461846)) (node (lf 103916399648939) (lf 111225898279994892218925104) (lf 1080943082922737680) (lf 103358119641096))) (node (node (node (lf 3422724115) (lf 120953259130892) (lf 3422724115) (lf 3422724115)) (lf 1486246157188972619) (lf 141304224522429) (lf 7822284264148849655836)) (node (node (lf 1564815) (lf 909830485801779260) (lf 1564815) (lf 1564815)) (lf 9076798002144061472918) (lf 3440925) (lf 954868679756480564)) (node (lf 11215908654132681342992) (lf 1925227) (lf 3424633) (lf 114355585286152)) (node (lf 33539064504365) (lf 16309182643) (lf 119856431841296) (lf 93461709930504))) (node (node (node (lf 48932092846101) (lf 1062950674377408532) (lf 48932092846101) (lf 48932092846101)) (lf 1695823) (lf 115457138689183988937637950) (lf 1135002771930857516)) (node (lf 1368103) (lf 16644776150) (lf 3391797) (lf 9150449851752004452406)) (node (lf 11363464596172608782356) (lf 13429734148749317144620) (lf 360483) (lf 860290894061338662)) (node (lf 139101174472891) (lf 16712130775) (lf 105557411594264) (lf 936849882931986440)))) (node (node (node (node (lf 1206988890464952330) (lf 118754235842568) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 96718788228421268288176160) (lf 8389615675) (lf 1080969471201902616)) (node (node (lf 85835946946058649289785356) (lf 1062947375842476080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12470512453668838203410) (lf 17249050873) (lf 16643981356)) (node (lf 59926672416811) (lf 14832853149) (lf 3227973) (lf 138551351017536)) (node (lf 66524816023605) (lf 16040911023) (lf 9664036880) (lf 122609640210514))) (node (node (node (lf 44531361882121) (lf 118753161773068) (lf 44531361882121) (lf 44531361882121)) (lf 663623) (lf 14020102025498287898684) (lf 7084333436405832597532)) (node (node (lf 778255) (lf 118754235842608) (lf 778255) (lf 778255)) (lf 14832804051) (lf 3490065) (lf 119858445107246)) (node (lf 1071961176664227982) (lf 1990891) (lf 3318163) (lf 131956025983066)) (node (lf 138001394393259) (lf 132507124990160) (lf 9297978747454954586128) (lf 120952453169160))) (node (node (node (lf 46731190542357) (lf 846770192460890132) (lf 46731190542357) (lf 46731190542357)) (lf 14698537163) (lf 139104127525053) (lf 113260167282716)) (node (node (lf 2214830097) (lf 945859282820808764) (lf 2214830097) (lf 2214830097)) (lf 66526426882133) (lf 3440927) (lf 13825065012)) (node (lf 92487031301390908245950482) (lf 16040960235) (lf 3539321) (lf 6980100108)) (node (lf 68723570860077) (lf 16980582613) (lf 138548129792016) (lf 93465468026888))) (node (node (node (lf 84628054252196339615170568) (lf 990895278289027092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 131405666967755) (lf 2105535) (lf 116553870114860)) (node (lf 15503646887) (lf 104576584825608357357961242) (lf 3424567) (lf 9150666024534118629430)) (node (lf 101717107957927) (lf 139104396091627) (lf 819734300642705424) (lf 105014769811498)) (node (lf 138551351550138) (lf 16577781975) (lf 136347495268376) (lf 891816085010481160)))) (node (node (node (node (lf 5301739535) (lf 101158828015628) (lf 5301739535) (lf 5301739535)) (lf 1153027620231151800) (lf 16980599003) (lf 14227767320)) (node (node (lf 990895282853224602) (lf 1062950674377408560) (lf 990895282853224602) (lf 990895282853224602)) (lf 133605361377491) (lf 17249018049) (lf 1080959575597154350)) (node (lf 59927477755949) (lf 16980353181) (lf 3342667) (lf 131955220676686)) (node (lf 136902151184567) (lf 62129722695761) (lf 7084333429808762830864) (lf 122610311299164))) (node (node (node (lf 82209907429028706310520840) (lf 972878680487821324) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7047012361) (lf 139105067180253) (lf 864776894657495068)) (node (node (lf 1319055) (lf 846774593460338738) (lf 1319055) (lf 1319055)) (lf 103366625961301253300994070) (lf 3375385) (lf 9150666020136072118318)) (node (lf 62125695688749) (lf 6912794663) (lf 3342701) (lf 138554572243056)) (node (lf 9224227824150620029082) (lf 2023667) (lf 7822284257551779889168) (lf 3221389320))) (node (node (node (lf 10182981059645284720658) (lf 103358119936020) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 14832771275) (lf 1056879) (lf 119857237147676)) (node (node (lf 4362346513) (lf 909835983359918150) (lf 4362346513) (lf 4362346513)) (lf 66526426882073) (lf 3309867) (lf 14630469684)) (node (lf 133053390700723) (lf 16040943819) (lf 3416479) (lf 103360468844564)) (node (lf 35738221912093) (lf 16913416404) (lf 85764859985944) (lf 108856349163528))) (node (node (node (lf 3959660571) (lf 990906273405468692) (lf 3959660571) (lf 3959660571)) (lf 8781650092566125265038) (lf 2023663) (lf 1116992771199516716)) (node (lf 1400875) (lf 9224371956933029675162) (lf 3391803) (lf 113262180548666)) (node (lf 9076653869361651925158) (lf 138554573168874) (lf 1116971880478343184) (lf 990895278490615868)) (node (lf 532543) (lf 13872528070710259417144) (lf 100059182432280) (lf 972880879511109640))))) (node (node (node (node (node (lf 2617319431) (lf 972886377069330440) (lf 2617319431) (lf 2617319431)) (lf 1564859) (lf 16712130777) (lf 864791188308672536)) (node (node (lf 14698373275) (lf 828755793683021866) (lf 14698373275) (lf 14698373275)) (lf 62127843434513) (lf 2105473) (lf 1135012667535654956)) (node (lf 12483674283) (lf 68725718605853) (lf 3408193) (lf 113262583201856)) (node (lf 35737953558581) (lf 16175194347) (lf 8855139796094808195088) (lf 1062958370959122502))) (node (node (node (lf 13892722831) (lf 891806189405683724) (lf 13892722831) (lf 13892722831)) (lf 1630279) (lf 16846250171) (lf 16912449560)) (node (node (lf 270351) (lf 936857579513495600) (lf 270351) (lf 270351)) (lf 1744981) (lf 3285391) (lf 7822284274044454305838)) (node (lf 91277957943850287122169870) (lf 1827035) (lf 3277139) (lf 131955623329876)) (node (lf 94902964506261946789871642) (lf 111225344864161882050265136) (lf 819734300642934800) (lf 93461307031560))) (node (node (node (lf 13959831694) (lf 990906273405468684) (lf 13959831694) (lf 13959831694)) (lf 729097) (lf 17249050813) (lf 7084387479601361141788)) (node (node (lf 1564827) (lf 972878681561825336) (lf 1564827) (lf 1564827)) (lf 135804116164807) (lf 3522841) (lf 1116992771199516724)) (node (lf 62126769446957) (lf 15503777959) (lf 3539313) (lf 105015977410568)) (node (lf 35738222026797) (lf 16577880243) (lf 116557896908816) (lf 118753161543688))) (node (node (node (lf 14429905047) (lf 846777889042399252) (lf 14429905047) (lf 14429905047)) (lf 15839396042) (lf 974959) (lf 864786790262095916)) (node (node (lf 319523) (lf 972891875701358672) (lf 319523) (lf 319523)) (lf 136903762043093) (lf 3178801) (lf 7822284278442500816950)) (node (lf 33538930286613) (lf 9224444023324234301610) (lf 3383707) (lf 129749620613140)) (node (lf 68723570810909) (lf 7986667575) (lf 95660598984728) (lf 129749620228104)))) (node (node (node (node (lf 5033271307) (lf 111057654333448) (lf 5033271307) (lf 5033271307)) (lf 35738222010417) (lf 16711884985) (lf 12482723864)) (node (node (lf 51129237020685) (lf 891806191687614506) (lf 51129237020685) (lf 51129237020685)) (lf 16174948497) (lf 8658034801) (lf 14362001452)) (node (lf 128655344124075) (lf 139103053766869) (lf 3522881) (lf 119859653066816)) (node (lf 66524816023607) (lf 16040943823) (lf 819734300642869264) (lf 122609103339594))) (node (node (node (lf 26939175854093) (lf 103358119936012) (lf 26939175854093) (lf 26939175854093)) (lf 14362984647) (lf 68726792364093) (lf 954848888547016732)) (node (node (lf 778267) (lf 972891874627551280) (lf 778267) (lf 778267)) (lf 5973385237) (lf 3375377) (lf 116559910174766)) (node (lf 855780147877691534) (lf 942187) (lf 3539287) (lf 131955757547606)) (node (lf 103916399648923) (lf 132507192107217) (lf 7084369458605781860368) (lf 108856348868616))) (node (node (node (lf 5570207763) (lf 129749620686860) (lf 5570207763) (lf 5570207763)) (lf 1486237360290619402) (lf 16980484317) (lf 105563585773596)) (node (node (lf 8191210140627507527822) (lf 8117504244514963456060) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9076798001593970114710) (lf 3490077) (lf 12885426228)) (node (lf 1466419) (lf 7315742795) (lf 3449251) (lf 12818645000)) (node (lf 33539064504349) (lf 16980582643) (lf 9150566924451595370512) (lf 828755793682972680))) (node (node (node (lf 84626873552489231146975240) (lf 909830483788398612) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 44535523139655) (lf 2105595) (lf 100059182432300)) (node (lf 10847144907794593103878) (lf 16644776148) (lf 3424565) (lf 116560447045686)) (node (lf 1387141674337476628) (lf 13429788193594314407980) (lf 79167790186512) (lf 105014501376038)) (node (lf 139100906021021) (lf 16712130743) (lf 116553870049304) (lf 972878680487821320)))) (node (node (node (node (lf 1206988891270258698) (lf 120953259130888) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 96718788228421268019740704) (lf 8255135803) (lf 1116998268757737496)) (node (node (lf 85837127663781805736280084) (lf 846777889042399280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120410953392339) (lf 17249050865) (lf 16912449580)) (node (lf 33538124898317) (lf 139103053766813) (lf 3260741) (lf 116562057658446)) (node (lf 66524279119897) (lf 16040714415) (lf 1080943082922672144) (lf 1062964968028889170))) (node (node (node (lf 44533509398541) (lf 120952453464076) (lf 44533509398541) (lf 44533509398541)) (lf 729159) (lf 16980599021) (lf 95667980976156)) (node (node (lf 86441664369572614215221262) (lf 120953259130928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 14832836821) (lf 3522833) (lf 131953073193006)) (node (lf 8781505959233624260750) (lf 16242262246) (lf 3514795) (lf 136354072559706)) (node (lf 138001260109995) (lf 140753663541456) (lf 7084387473004291375120) (lf 6979420168))) (node (node (node (lf 46732801155093) (lf 972870983906312212) (lf 46732801155093) (lf 46732801155093)) (lf 15772278987) (lf 9445872513899808129212) (lf 116558702215196)) (node (node (lf 4362346525) (lf 972880880585080892) (lf 4362346525) (lf 4362346525)) (lf 48934106603545) (lf 3490079) (lf 14227767348)) (node (lf 92487031319405306755432466) (lf 16846266603) (lf 3187075) (lf 14966128652)) (node (lf 35738221977645) (lf 138555110080724) (lf 9150666003643397701648) (lf 97859890708488))) (node (node (node (lf 84628054252200188107210760) (lf 103361072824340) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 131405666967751) (lf 2056439) (lf 426028)) (node (lf 126456052433063) (lf 138003407855819) (lf 3506487) (lf 105565599039546)) (node (lf 101717107957911) (lf 16175177963) (lf 864770297587499024) (lf 122606955855914)) (node (lf 1135012671898730652) (lf 16577781943) (lf 864786790262095896) (lf 909830483788398600)))) (node (node (node (node (lf 5301723147) (lf 103358119706636) (lf 5301723147) (lf 5301723147)) (lf 9445602264933595545760) (lf 16980598971) (lf 14362001432)) (node (node (lf 990895282853224602) (lf 936852081955274800) (lf 990895282853224602) (lf 990895282853224602)) (lf 1089990970954121427) (lf 17248952513) (lf 100067235512366)) (node (lf 59926672416781) (lf 1135028616763703452) (lf 3359055) (lf 136353267253326)) (node (lf 16711622839) (lf 62129722695729) (lf 7822203192758487072784) (lf 1062970465587028060))) (node (node (node (lf 82209907429036952849072140) (lf 101162049536012) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 729169) (lf 139105067180221) (lf 10469408796)) (node (node (lf 1564833) (lf 7969840217733447778360) (lf 1564833) (lf 1564833)) (lf 103367511432038939215151126) (lf 3408153) (lf 9298239972726016966702)) (node (lf 35737416622097) (lf 16040911047) (lf 3285391) (lf 6375440392)) (node (lf 9224227824150619963546) (lf 2056435) (lf 105562780467216) (lf 101158828015624))) (node (node (node (lf 10182981059645553156114) (lf 115454224236564) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 15906513099) (lf 1056863) (lf 131951865233436)) (node (node (lf 10805813393) (lf 936857581124190278) (lf 10805813393) (lf 10805813393)) (lf 8120901717) (lf 3359023) (lf 16107044916)) (node (lf 16241836211) (lf 16040943787) (lf 3473789) (lf 111057050353684)) (node (lf 68723839311917) (lf 16913465556) (lf 864776894657298456) (lf 114354578391048))) (node (node (node (lf 6107144219) (lf 114356189265940) (lf 6107144219) (lf 6107144219)) (lf 8781650092016033906830) (lf 2023615) (lf 12482723884)) (node (lf 32438747504683) (lf 9224371956933029609626) (lf 3440955) (lf 116560715481146)) (node (lf 9076653869361651925142) (lf 1957999) (lf 6420169578360718196752) (lf 105015977771068)) (node (lf 516155) (lf 13872528070710259286072) (lf 105557411659800) (lf 990895278289027080))))) (node (node (node (node (node (lf 4765048839) (lf 990900775847247880) (lf 4765048839) (lf 4765048839)) (lf 1564855) (lf 16712130745) (lf 12214255640)) (node (node (lf 1286173) (lf 93465468076074) (lf 1286173) (lf 1286173)) (lf 7583965201) (lf 8658067577) (lf 13825065004)) (node (lf 128655344124075) (lf 68725718556701) (lf 3440961) (lf 116561118134336)) (node (lf 31339772813337) (lf 16175194343) (lf 9297861653864642740240) (lf 945866978798223434))) (node (node (node (lf 13892968591) (lf 93465468026892) (lf 13892968591) (lf 13892968591)) (lf 5839118407) (lf 16846119099) (lf 1117024657037197336)) (node (node (lf 778273) (lf 972886377069330480) (lf 778273) (lf 778273)) (lf 6241820755) (lf 3178765) (lf 105564793733166)) (node (lf 91277957943850287122137102) (lf 1827031) (lf 3359063) (lf 136353669906516)) (node (lf 94905178124558541550665754) (lf 111225898279995991998988336) (lf 864770297587728400) (lf 3221323784))) (node (node (node (lf 114359947894926) (lf 114356189265932) (lf 114359947894926) (lf 114359947894926)) (lf 860169) (lf 141304224653533) (lf 102265050841116)) (node (node (lf 1826971) (lf 1062950674377801784) (lf 1826971) (lf 1826971)) (lf 9076798002144061571270) (lf 3375389) (lf 864793387331960884)) (node (lf 62125695672337) (lf 1108016365720617126) (lf 3252619) (lf 108864469516296)) (node (lf 35738222026781) (lf 16846315731) (lf 8855391997673941401616) (lf 120952453234696))) (node (node (node (lf 31337759285257) (lf 972878680487821332) (lf 31337759285257) (lf 31337759285257)) (lf 15839494346) (lf 974943) (lf 11677319212)) (node (node (lf 352291) (lf 1062968266563846232) (lf 352291) (lf 352291)) (lf 14564376788) (lf 3162419) (lf 105565330604086)) (node (lf 11363464596172608782356) (lf 1941613) (lf 3408255) (lf 105014500917286)) (node (lf 68723570745373) (lf 16712130803) (lf 3490021400) (lf 846777889042399240)))) (node (node (node (node (lf 5033517067) (lf 972891874627551240) (lf 5033517067) (lf 5033517067)) (lf 96716463925156082222497824) (lf 1153058410315055288) (lf 954868679756480536)) (node (node (lf 51131384569877) (lf 1062942977796407338) (lf 51131384569877) (lf 51131384569877)) (lf 131955422773392) (lf 8658034753) (lf 14630469676)) (node (lf 33538393350187) (lf 121510733455517) (lf 3547567) (lf 131954281152576)) (node (lf 66524279136281) (lf 16040943791) (lf 837748699420786704) (lf 114356189388880))) (node (node (node (lf 26939175854089) (lf 111055640854540) (lf 26939175854089) (lf 26939175854089)) (lf 15436726471) (lf 14020102025499227553852) (lf 10469343260)) (node (node (lf 188431) (lf 114356189265968) (lf 188431) (lf 188431)) (lf 6241820693) (lf 3440913) (lf 8855392014166615818286)) (node (lf 1071961176664260774) (lf 1925351) (lf 3359067) (lf 136353804124246)) (node (lf 138001394393267) (lf 141303419347153) (lf 100065222246416) (lf 114354578096136))) (node (node (node (lf 5570453523) (lf 846767993437601812) (lf 5570453523) (lf 5570453523)) (lf 1486246156383641610) (lf 16980484285) (lf 8855301932278463594524)) (node (node (lf 1318945) (lf 936852083566051388) (lf 1318945) (lf 1318945)) (lf 1777753) (lf 3522845) (lf 1080969471201902644)) (node (lf 32439284441139) (lf 7315742763) (lf 3473785) (lf 6980100104)) (node (lf 68723570860085) (lf 16712098005) (lf 131951059927056) (lf 846770192460890120))) (node (node (node (lf 84628054144109948558278664) (lf 936852081955274772) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 100949364644900102929432590) (lf 2105591) (lf 102258474123308)) (node (lf 12282355879) (lf 1794139) (lf 3359031) (lf 119858981978166)) (node (lf 93696104730989123407855638) (lf 13429788191944845590572) (lf 783705503086870544) (lf 1062954526560845862)) (node (lf 139101174472861) (lf 16577880279) (lf 360472) (lf 101162049536008)))) (node (node (node (node (lf 1206988891270283277) (lf 129749620686856) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 141300197728441) (lf 16980599027) (lf 1135012667535654936)) (node (node (lf 103364831715482) (lf 945857082320945200) (lf 103364831715482) (lf 103364831715482)) (lf 133605092925651) (lf 17249050817) (lf 819750793317351470)) (node (lf 59926403964941) (lf 16980353237) (lf 3342661) (lf 117661569302606)) (node (lf 66524816023577) (lf 8855513644349823500462) (lf 783705503489703952) (lf 122610042863704))) (node (node (node (lf 44533509398537) (lf 6979715084) (lf 44533509398537) (lf 44533509398537)) (lf 860231) (lf 16980599005) (lf 8855220867485170778140)) (node (node (lf 1319067) (lf 129749620686896) (lf 1319067) (lf 1319067)) (lf 120960776315090) (lf 3277077) (lf 136351119769646)) (node (lf 35737416622125) (lf 7315726437) (lf 3178861) (lf 138553095848026)) (node (lf 7010609527555859234970) (lf 140753663525072) (lf 102264245534736) (lf 129749619933192))) (node (node (node (lf 46732801187861) (lf 93465468026900) (lf 46732801187861) (lf 46732801187861)) (lf 15772377291) (lf 1056891) (lf 8855392004271011168284)) (node (node (lf 2214797329) (lf 990895279094595644) (lf 2214797329) (lf 2214797329)) (lf 8120901719) (lf 3162407) (lf 1080980466318344244)) (node (lf 133603213631667) (lf 15906726091) (lf 3375485) (lf 105014500835348)) (node (lf 35738221977629) (lf 16913465586) (lf 9298239956233342550032) (lf 101158828245000))) (node (node (node (lf 84628054252200188107194376) (lf 1062952873400696852) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 114912858267791) (lf 2056431) (lf 864791188308672556)) (node (lf 1515687) (lf 9224371956933029675210) (lf 3522871) (lf 8855301948771138011194)) (node (lf 135802102669491) (lf 16980484331) (lf 9663873040) (lf 12818645040)) (node (lf 138551150198940) (lf 16577650871) (lf 11677319192) (lf 936852081955274760)))) (node (node (node (node (lf 5301723143) (lf 114354578161676) (lf 5301723143) (lf 5301723143)) (lf 1153027620231151776) (lf 16846315739) (lf 14630469656)) (node (node (lf 120958896808090) (lf 972880879511109680) (lf 120958896808090) (lf 120958896808090)) (lf 133055269994707) (lf 1157563659344281792) (lf 7084387489496965791790)) (node (lf 59927477723149) (lf 778331) (lf 3440975) (lf 138552290541646)) (node (lf 16711688377) (lf 62129722499121) (lf 95667175669776) (lf 129749620686943))) (node (node (node (lf 82209907429036952849072136) (lf 936852081955274764) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 860241) (lf 139105067049149) (lf 1080949679992504348)) (node (node (lf 1826977) (lf 846777891995222072) (lf 1826977) (lf 1826977)) (lf 103367511432038939215052822) (lf 3424537) (lf 864791188308672564)) (node (lf 62126769446959) (lf 16040911015) (lf 3441009) (lf 105014500835336)) (node (lf 9224227823600260169882) (lf 1990867) (lf 8855301925681393827856) (lf 103358119706632))) (node (node (node (lf 3691192343) (lf 118753161773076) (lf 3691192343) (lf 3691192343)) (lf 15906611403) (lf 1007735) (lf 138548935098396)) (node (node (lf 12953329821) (lf 972886378143219782) (lf 12953329821) (lf 12953329821)) (lf 5973385241) (lf 3408175) (lf 16643981364)) (node (lf 16241868979) (lf 16846250187) (lf 3506557) (lf 120952655151124)) (node (lf 68723839311901) (lf 2023543) (lf 954848888546885656) (lf 118753161773064))) (node (node (node (lf 6107389979) (lf 129749620686868) (lf 6107389979) (lf 6107389979)) (lf 1712209) (lf 1958111) (lf 12885426220)) (node (lf 90068884478223274941366282) (lf 9224371956382669815962) (lf 3506491) (lf 117660227125306)) (node (lf 9076653869361651826838) (lf 7584211023) (lf 6862891436130552741904) (lf 909835982755938374)) (node (lf 516151) (lf 13872496543862660726840) (lf 426008) (lf 103361072824328))))) (node (node (node (node (node (lf 1677860873) (lf 108858631045128) (lf 1677860873) (lf 1677860873)) (lf 1564847) (lf 17249018073) (lf 1080963973643681816)) (node (node (lf 33537051025421) (lf 7969822195638356869162) (lf 33537051025421) (lf 33537051025421)) (lf 16174948559) (lf 8658067569) (lf 14227767340)) (node (lf 15704899755) (lf 1567303803656110108) (lf 3473729) (lf 8855392024062220468288)) (node (lf 66524279136309) (lf 16175194319) (lf 783705503087034384) (lf 972888576562495562))) (node (node (node (lf 113261375783055) (lf 97859890708492) (lf 113261375783055) (lf 113261375783055)) (lf 127008023109831) (lf 9298289549712696230074) (lf 85765396987932)) (node (node (lf 221207) (lf 108858631045168) (lf 221207) (lf 221207)) (lf 5704933397) (lf 3293453) (lf 8855301942174068244526)) (node (lf 96218744414351) (lf 1827023) (lf 3424599) (lf 138552693194836)) (node (lf 94905178124558541550600218) (lf 111225898279995991730552880) (lf 9664102416) (lf 101158827950088))) (node (node (node (lf 13959954577) (lf 118754235842572) (lf 13959954577) (lf 13959954577)) (lf 7047094281) (lf 141304224653501) (lf 9297996768450533867548)) (node (node (lf 1237135) (lf 891816087292264508) (lf 1237135) (lf 1237135)) (lf 9076798002144061571222) (lf 3391773) (lf 12482723892)) (node (lf 62126769446929) (lf 8121098345) (lf 3375481) (lf 122608834625544)) (node (lf 68723839311931) (lf 16846315699) (lf 117657408552976) (lf 6979485704))) (node (node (node (lf 48929945329673) (lf 101162049536020) (lf 48929945329673) (lf 48929945329673)) (lf 15839494352) (lf 909407) (lf 1080959575597105196)) (node (lf 417827) (lf 136354006221012) (lf 3375413) (lf 8855301946572114755638)) (node (lf 1387141674337476658) (lf 68727060930605) (lf 3539327) (lf 860285396503117862)) (node (lf 106115557187741) (lf 16712130791) (lf 100059182366744) (lf 891813885987192840)))) (node (node (node (node (lf 24740957921293) (lf 114356189265928) (lf 24740957921293) (lf 24740957921293)) (lf 96718788228421268288241696) (lf 8389615707) (lf 12885426200)) (node (node (lf 51131384569869) (lf 97863514603568) (lf 51131384569869) (lf 51131384569869)) (lf 50033618231379) (lf 8657969217) (lf 16107044908)) (node (lf 26941055131661) (lf 16980353243) (lf 3178821) (lf 136352327729216)) (node (lf 35737953542169) (lf 16040911055) (lf 864770297587662864) (lf 122609505992784))) (node (node (node (lf 26939175837705) (lf 115454224236556) (lf 26939175837705) (lf 26939175837705)) (lf 15436792007) (lf 14020102025499227422780) (lf 1134992876326191132)) (node (node (lf 778263) (lf 990907372917112880) (lf 778263) (lf 778263)) (lf 14564368595) (lf 3457297) (lf 117659421818926)) (node (lf 1071961176664260750) (lf 1990887) (lf 3178845) (lf 138552827412566)) (node (lf 103916399583387) (lf 140753663541484) (lf 9150404794865009737744) (lf 118753161478152))) (node (node (node (lf 29139004497941) (lf 828755793682972692) (lf 29139004497941) (lf 29139004497941)) (lf 1486246157188947978) (lf 16980353213) (lf 9298023790048298139676)) (node (node (lf 2214830105) (lf 8707800054874742849596) (lf 2214830105) (lf 2214830105)) (lf 5973401685) (lf 3359007) (lf 1116998268757737524)) (node (lf 30240126951443) (lf 7181262891) (lf 3506553) (lf 105014500835340)) (node (lf 33539064438813) (lf 16980533461) (lf 136349106503696) (lf 891806189405683720))) (node (node (node (lf 84628054252200188107210772) (lf 945859281344233492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 114912858300615) (lf 2105583) (lf 105557411659820)) (node (lf 15503581351) (lf 51133398278219) (lf 3408183) (lf 131953610063926)) (node (lf 93696104730989123407757334) (lf 13429788193594314358828) (lf 79168327057424) (lf 93464864096298)) (node (lf 105565801365660) (lf 16577880247) (lf 131948911886360) (lf 1062950674377408520)))) (node (node (node (node (lf 3154255887) (lf 3221389324) (lf 3154255887) (lf 3154255887)) (lf 869299194305118368) (lf 16980599019) (lf 13825064984)) (node (node (lf 120957017759898) (lf 101162049536048) (lf 120957017759898) (lf 120957017759898)) (lf 133605361361107) (lf 17249018097) (lf 11677368366)) (node (lf 33538393350157) (lf 14832803997) (lf 3162443) (lf 119860592590926)) (node (lf 12953526455) (lf 1974385) (lf 6862972500923845558288) (lf 1062968266563772504))) (node (node (node (lf 82209907356971112272592904) (lf 891813885987192844) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 581641) (lf 16980598973) (lf 837755296490618908)) (node (node (lf 1319063) (lf 6936804531906789441586) (lf 1319063) (lf 1319063)) (lf 48934106587207) (lf 3326229) (lf 138550143057966)) (node (lf 26941189365777) (lf 893029) (lf 3244397) (lf 136355548954736)) (node (lf 9224227824150620029098) (lf 7718199347) (lf 8855274904083629555728) (lf 93461307097096))) (node (node (node (lf 10182981046451145187346) (lf 101158828245012) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 128657491869899) (lf 1056887) (lf 117658213859356)) (node (node (lf 4362346521) (lf 1062952873401057340) (lf 4362346521) (lf 4362346521)) (lf 5973401625) (lf 3162411) (lf 14362001460)) (node (lf 12483739827) (lf 15906726059) (lf 3391869) (lf 6375735316)) (node (lf 68723839311925) (lf 16644980948) (lf 9298275985030361579536) (lf 103358119936008))) (node (node (node (lf 1269787) (lf 108858631045140) (lf 1269787) (lf 1269787)) (lf 8781650092566125297806) (lf 2056383) (lf 12214255660)) (node (lf 1507494) (lf 8191345281055680184474) (lf 3359035) (lf 9298023806540972556346)) (node (lf 135801968418983) (lf 16980517101) (lf 1080943082922508304) (lf 909830485197799484)) (node (lf 138551351550108) (lf 13872528070710259417176) (lf 1080959575597105176) (lf 945859281344233480)))) (node (node (node (node (lf 5301985295) (lf 118753161543692) (lf 5301985295) (lf 5301985295)) (lf 1153027620231119008) (lf 16846315707) (lf 16107044888)) (node (node (lf 120958896832669) (lf 103361072824368) (lf 120958896832669) (lf 120958896832669)) (lf 133055538430163) (lf 3162371) (lf 102266258800686)) (node (lf 1433647) (lf 778327) (lf 3490127) (lf 117661971955796)) (node (lf 136352328261814) (lf 62129454063665) (lf 8855220860888101011472) (lf 129757338239080))) (node (node (node (lf 82209907429036952849055752) (lf 103361072824332) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 663561) (lf 17249050861) (lf 1134992876326256668)) (node (node (lf 1269911) (lf 891813888269008952) (lf 1269911) (lf 1269911)) (lf 119311441748167) (lf 3473689) (lf 12214255668)) (node (lf 62125695688721) (lf 16577781959) (lf 3457393) (lf 105014769303560)) (node (lf 1548349) (lf 1990835) (lf 9298023783451228373008) (lf 108856348934152))) (node (node (node (lf 5838675991) (lf 120952453464084) (lf 5838675991) (lf 5838675991)) (lf 15906611409) (lf 1007727) (lf 95661001654316)) (node (node (lf 12953329809) (lf 990900776652734534) (lf 12953329809) (lf 12953329809)) (lf 66526426865689) (lf 3440943) (lf 16912449588)) (node (lf 31339638579221) (lf 16846250155) (lf 3539325) (lf 6980100116)) (node (lf 33538661785629) (lf 8121147479) (lf 10469212184) (lf 120952453464072))) (node (node (node (lf 12550643867) (lf 846767996390572070) (lf 12550643867) (lf 12550643867)) (lf 7583965263) (lf 1958079) (lf 1080969471201902636)) (node (lf 90068884532266470469812234) (lf 1810525) (lf 3350935) (lf 119859250413626)) (node (lf 9076653868811560468630) (lf 7584210991) (lf 7084252365015470014480) (lf 108864469794886)) (node (lf 516143) (lf 113643749955258445145505848) (lf 131948911951896) (lf 1062952873400696840))))))
set_option maxRecDepth 524288 in
private def p15681 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134a4bbc237114d25d624c88f892e70a2411640eb831a01741f080ea92e325c431082d50c3525c616b82e10e5925be34882e10bd925b603182ca92d70f7c1fd496981ae075c244818f041d259e101807f019524fe003893e92cb0c5c04b49638726009413c495380c2254a49ec357020d13161df83d681230364480848f098e14040b7406b882612b2016c0d1009e001c49e8074805701e40fd80d1005a0244015802f099e12f4035402d8992131425e84a1005a01aa4aac39312a92586063817e92bf001c039495d86be04224adc4c109e523d60a688f492b3018c164495782da11a627a846892ab009409844ad81f6240425681a692a70f8c0b64417882e0242498c9310a3925360cb88f909bb11b4237894c895b13e426e403780ea12b401b4951897a133a4a7c4cd085d252e076812d025611e44a5494d81da04c44a5c0c702f925261a1822e8aaf00942ab4947895214524a2c4bd0a0a05ba4a1c33107ad250618b83da927f017403948fd81be23f249ec4ad007924ee236847308a50db61b68939895214e21f6c3ed09010f0e1e18480926f126c10e492b9256099249ac357020924ce24d83b29263149c15e492f800e00f2496c12b02620e3408444ad897a12b247dc4c70955157e00f826c85fb109417e44cd899a157a3e5c08105f51ba612884598106109417d43a980a2024a1d1c3a908b20e8a2b3c48f0421142625885088acb00840974563811621822a1c50b0a85105e20b84ba8ac3130428442f1851e0bc2259c4b3007915661c4812e8aaf0e4c09744b38966150a2a5c7a50fc604543e44541906a22d408a88848a670e2409645318792057228fc3370fc5143610387ca86df06341b7412583fe04920fcc1f911f5136e1a784da842702ec374416f83f2084a091c1ff024503f607280fc81d707f40b740e381c603aa0a9c0e702a5083e0fc820e841b07e4106450b8a1a142a27ac50d09e9130e28684c28967143425940b38a6602ca265c533099513fe299851e896314cc25844c18a661302254c4ff0951129e29884a68a7f150429f44eb8a9613aa293c54b0a4d154e2ac855689f3156427c44e98ab213a2268c56309a112862b184a08a5b158c29645258ac6149228dc5630a3513de2b184f689db158c276449f8aa6127a290c5530a4111a62b3846889a7159423444d18ac211a2059c4d30165133e26880b28943133c05940018942000224fc49f000124ae12b826f04cd068e0fd81a2834b07ec0d241a783f6069a178c31d05e10aee18f82ba85730c7c15c42bd863e0af2136c32104d9248e101892286d70c8c1b5491b8402246a48ec203123923d60fd88f491ef0c8c47b43b5840e0ed2096c207025904ce103813284f70c9c13d42f586460bd213cc32704f105e6102817882fb08140be417f840a05fa0dec203037906de10181b6836b080c0da42cb864a0b2a164c32505910b1e19282c682f708140bd460984061822162c3250589086610082188437080410d42178402085a17ec32305f90be619182f885ef0c8c17b42fb86460bea47fc0dd11fd14ee192853a91db081447644bd8a9612f2494c32f07a914a6299852889e3152c278492787120eba492c0dd0439133628684cc9247106c0db42d185be0b4430d4921870a0e0c19945498a9615223e2c9210f631ec4046808f0f411ec63e280890f6124863de87a901161fea48fc361066506e610181b885370c8c192829a86830d0419e848082a3039c0a8491d883606e248dc4950435049600b81248137036c0f58319013506ee10181ba9233080c20d81ba813701fc04d491786c2042248ac485085d04c610381309227080406e821691bb00d407f47cb825a1b3e1c8838d066503fe072800901fd1b0e122823711b91af607a817b01e5180e12b827104cd00d626b84a4806300d43ea8031105100d601980350f4d18063e5884f00ce221a2fcc6030bf2180435e81950d8518060c4818d0d9d17e630186010bf2062c2fd491188e611ac206490f84060eec1df81bc921b080c1dd83bf036d242e19b8220921311341ea4907889e241615983da9207145425bc4ff096d24061bf81ff027e005c09148ff83da23f624a821c91f7122410744e5882a124424044db801a03f2023c55309c9010e02380b9008505b60fe816c898f158c26d44178ab2131a20ac417082a0cca10fc2010932066410f48f98402087a47bc41d052e0be247ac41300fa0692479c20308460e0c24048f18042037c020409f87720ccc1f383d6813b027405a809e91df106c240454587360da229bc34b06d1144628885450a6d23b61fa806302f5145e28b85530a1d14ee1fa8063058d12d629d84b491d7145c2a984a4802b022c00a48e987fe239e26085330a9d1ba605c80b7026211e40be43b5871204c21b7c1fd00ba0f840b783ff09da158c2a3436b88320be2194c36f06520daa1d8c3b108de0ed2097c207025d184e193839304f509de19382768a47154c28b44d78aa6135a251c4a30a4504ae103812a89ab154c26a44af8a8212ba10ec201043918260f380dd043908460fc82108c0718243098193030e180a309c6090dd2061430946098322060c0c78608914322840e981c10cf5228637981c90cf9200e1df815a8b2f08d4122824110050e7e0b8819e873b04f40a3859687330e7c1ce8399113d0e7e450839f11ad) (q (ReplayFast.packedGroup 6 0x1b0c2cb436f868e0b841b7458789b2161c2c986670cfd17de0ef864c8bc717a42f1813d0bdd17ce2fb8139028617ca2fbc611026a17da470c70f13521b92462c27f0e05128e06b804f03aa128c038483b84fe1a12411c8e700e519ae0c781890cd52056175829305d11ed633e86f1827a1992360c083053d1ae603988e707f5174e031817c84731e8c411823910490dbe245836e89971ed4122884a8993086447c80dd03e910c640a823711c10ce623a846f03d6114a002c33900090fe64e186908143121c26484cb0a92157448a843108ba0fe203ac4010a9e1304038c075014201c22ccc555085913c627888da87f30e6c1fc45718ae205142cc45af828604e435245798d7204dc2e945718af216bc2b781870ae116be0c681930b4515e62d786dd030a15e22c7c58f02361aee3d38245107518960a281390b39181e2bd856d009e16522ccc5990dba1b040c685fe8b3316640c981870c0d166637881850c49136626c8143028a04e42cc458f8b1e23122eac6bb026e1752474c3e111d20e2a280c48d01ae14022cbc59710212736041808103e91a662bb81370bed16a62d481370d3116f60d5815c8b3f173409b86b289b313642de81350b3d272e2e681410e1926762a483fa85a30b444ce87249393014c0b549c7851a1e024e2c48507f5270e16c868a8a231444485450181d6140410749c18316179a4d4c48b135126fe11282bc937b17a40a3856a937707a40ae49b9818e01024dbc0df11f11fbe1a386908b1f09143f745878b0e04fc09e858e8b0f198c0a385868047008c02049b581da05f2315c0530c5526ce20582ea93630f841ff49af847e23324d4c3e107420ffc29ec5490a7904ae010812a8ccf04ec33349a782520e52000c00b0001268e05a80c10081267e06d809492db09143da493f84e61e2a073c0db0081000607380008edb0b643b6460386b2180a1c5c0d5127d0b46168838a81c7080c071476583fe1d92048c1470121192624d88f889b70fd432440e581ca136a4acc1f112a307dc03f81bc928f0fd44ac48db87c205b2400c08105f11e6620e87988f3f02fc05b80968f33020414c831105f11e563ca8281050a1c623cac5c104fe17323c8c35904ad1e2e19d822c8f031e0411f8245046e236a3c0c781101e08d44004781847a08c44034773864e008c065472d81ae01ba324c96d00c60abc164460d8c921cb4364804f0c191cb602a80510bf519262ed863900a619221c5c62105a61cb21b4c38b06650c8e1b3848707490a0e00c828306fa09b2126c24d069609a419183688ec3050c0a3859085430ef415046a7877e0f52148c2ef05221a9a3a9c3d103ed134e0c7806f094715841074323872e0a3214dc95100d9000605e804d000103161ab8378817b0bbc289401d803a0a6c05e80c50646128c04b86588947128c159899e803b1d8414d801d0646013c36c429b8ea6128c15187810f2a0abc15987910f321d84177808b0f16134c14d87730f3e240e08a8989128e242a04cc3190131128e1928781120500062518000933f1e043ca45178a2e242a3c0c9a704661e023c7c32f02b5134e1918327093f0d8412b42b7877e057214dc25b0f1e08c44d4405780960a9c02b890a803b268c14d87950566007214dc2b70536267c15b89af051e186215bc9a3133e0ac43c882b7135100763b084d30c31006e00d801d093d26be191861c935b0d5c08449ab835207c24d4c781134f0c94193822a934b05fc0cf49a38f32268c3a987610116177a4d1c0bd018a025a4d0c3770519267e192861a92070b943ca48f586ee0eba02bc90300ad134e153829b85361e42209c41309a623d24cec2d505c2186a14dc3bd0535109621280830375255e1a58745866e1d12477c4970819038e24988ee800b0014071432b87c2255a148c32b0521266e005801093330bac1f482e4849b002c1a5824c81ff0d3408a80fe932f0fd44b64995891a083c4c9c22107f5264620589068a2701341db8290896b102c1eb42218a16154202dc05b096a144c110498f86620f4a3a1c743048a1dea3bfc34d06d11d16110851106d11a9e00582ef049d136609b81410d4d129e26c84a7131118de31b87550e8a18dc3aa8245046e1dfa14ec3bd053926360c681950ce926162c4865f027619ba3b6c05f12d61dae473806e8d47051c09f86a28e970cc41ea47458e9608d43a2476980120042085c36102150d3e1a7824c8ecf0b642e347658642007c0594755840a081c3a7c34301e51cf6006834f049d004e00580128d031a040c486788c7f080c1038934808b0a2c02246378eca18dc3b6847f019211c405d874f02361cf4020876b075e00bc1cd85928a8b0cd42a246378406080431b81f10c6e1d3c3aa82030176030c1008769012a022431f8203040a1d9a31bc755040608144c287690c6e1d9e0b0876702b30efc0ac46378e9e1d544c28769011202ec0618095040218dc31c4985840602ec06182010cdb11444c24637840602ec06187690cda025431b81c30c4d19b610181c503b219b24c5c939002526260048012930f102c0cf4985812e07ba31fc6390c6e071c31f44d183f61044268450189da14021e3c497075d0f0e1e383c293070f3c367498186fe0a1409f83a692ff11b423c83ae92fb020c21282f892f714240b7497981be13ee0ce897489f313c427d44d389f2) (ReplayFast.packedGroup 6 0x17b41728385070e0e0c2a882810cd619f2145c5ed0a3a06040cd82818cfa19cc343867701ae014c16e805d00de12f4282896905161a4a002c00502c20f8c28e8416844b0a0406a80070449154623c88ed00c61e2c00d82ca8a4f061433a451d870a0e1c1c1851d079b0f34199451d833a11bc23c840d09f602dc172833308f20ef411682ca85730efc1994225844a017c16e855f0a3a12f4293806d054e0ae21f1c3e30d1d133e1978331072913361e789208127024c266891487f301741f080a882c317b4348816107c60fe4145868e86170c2c47b428b851617aa1fcc4cf02c20f8c347867d091a1a4c33983f90cee0f844b7868087f31a4c33e867312d2140c2a985050a92075c4908195091a15441fc87608aa31a4c33e867312d2141427581d7032a272434344f182aa2482267c5ed099e1a421fcc2cd13b20fe2267c46f02c2037c10e89b703020f8c002868f0cca0e1c0ff86850642007c3da867700ba154447f81e90ce618b433d80cf00f2053427884ce8aa319940ff846f136e06041c38693090a19dc1f0805d06f619cc32a86090c5a033c02785508f6b11bc27181608ec324c41b289d48c4f189c16446898516010a0b0c00502c2105a340c195132625a20b0c1610d2119c60e5802a82c305842c885ed0ce219cc23788f901ba18b410c81bf016e0f8c34783870d0a0c8449080d508f2064c02786890cee01741f0802b0cf607a434984850eda02a434582cd0d011a261f1868f070e1a141908921070a0e0c23c817b0036055433d802b00be13fc3454671800a19940ff83e30d1e0e1c2f6846f06f6065c339868911fe18243384689832e19dc1f085ed00ba19cc0c083e30d1e0e1c342832112420014332801703fe0354316804f0d1206fc015867b03d21a4c24285508d1317b402e847508de11e410e80b5016e1a2425c806f059a1a041fc468989da12840b6807902962742340c295058d18a605a821c82c31a44237816101ba23e40c0860911fe0f8c002837b0d1e19942f686930ce60e1c0ff81970ca90586348816103fa17b4343862d00a219cc0c982eb10c905860fe86730d22065c0c0800508ea164433285ed0c5a19dc06a801703fe013c0b0805d08b612140378693097213b425088db00ee01e40a5867b03d206e22f5c37707610f8e2f6800507c61ed227fc22d132d0f8e27f897907c513fe00284ff0f6915de06d802289ff0f8c00284ff065e0e5c198839501be008a2b4c0cf009e02a227fc0050f6a13fc47f83d489ff1a4427f846f07c626dc3168673009e19dc1f0805d019e122c0c0855192de02a222bc35106f10586343862d0cee19cc22b816089ff00143da83e309eb11bc271c197136d0da61c78368898705540bd43e391ce001600283890d1d0a5e0f1862884270a5c40041fd83fa17c416e868883fb0b840fe416180ba0f84067816083fb0b6c2f5406180c226fa0b0c053015100161c68391072611e4002867d06661d8427185ed02c20b5c16e868b03fa1a1a0b0c4e3091e0e441c6833309fe1a2c02f80d707261a14109867703120f8c4df852b09ea142c2618953041e058439644ff891e0e441c9847909aa07f433b805d03121a1c06b802101ce18b4028806f097a141410781d50ce5138e4b785ed0d220e441c6833308f20a6c0ca80d7091e19dc02e84e30a9e151c2a884c109da142c39688db041e05860b0867284270084076819b042601020fec2e303f9138e1a389da89ab03b40cd85d2853700840768041016e24b40aa817e853303b40cd80f684db061433741fd852a053e11682c482932634340401b87920cca002c38d07220e4c1bd8479129a17b4342867706660c8413f81fd00ba00144bc84fb0b22033405b80dd000e0064116862d00361a2c16b857680370b2c164829505320b34343868d00a201ec14d40058bda19dc02e827f0ad2082408f896f0d2226a41a3848b06de26c42a78547098213fc276838b11b6052427184d50ce600140a7801b04d925360cb894d13bb03b410949db831626c216ac69105aa1a2a313c29505d5176631385e50bd601542ec445785be17b2200c3bd07ad0ff6200845707f9276614a853a882f105c2c8476b8ed6273a4ebc30f05f5275614583b08aef01842bb49d38a92154c4984577844a0f8c2bb49d1837219ea4e7c5bb138704d42ce47cb81020c4417d431386261f2a3b5c1370d49105e33e813b0cc902a63b583fa806f00dc0ef804f015202b420b46d58d36053434f403781aa003c02780368ce3064c3498655890a1a1433d8677064210440a6832b80ba0caa31ec06302fd18ae32a862b0c79195602780510da918ae02986548c4f19c431586268ce3013c028867093531a440c6867688d30f840fe846f06f6182447f87010e720534208848508d2236a2ccc46f06f6182447f85b50ba21044268859881430f8424581bf00f6104c2da81e90ba20c0c0508092882707f4209459f8b3e1a3a2cac139028a165225dc485097613042a9854f126310b422e83fa908b160c09b86348f5b1eb412288448b4304e40a285a091cf239c0a2813f0cc9239e2ce81390b210aee15d86108aef24c413642bb828215da147c28f0575238617087368d871b940c688e0857b0b8402f82bc8cff02fc0bf466780ba236a1efc5610e590af611283df0579165e02e806e882f033c20b806e8b27))) (q (q (ReplayFast.packedGroup 6 0x62430f44f1846e21021fec3fd0c8a070c31644ef80ce218a273c5430acd0ff60ec81c50cf50696083892281a7035c06985de814f236c05381a4844325a411083fc89a30b841c544cd8a62265a264c05f104625aa1d4c30507510e6e307839b0ae9130e00c80170d51024e0f1809288fb04fc35544698d461c1c09d86ac88ab16e42e2813d0b35104e09e857a81d7001c07543e3827e18c21cdc13b0be901861708060865714c415a430d862a0f5a16fc8f9016e05f2163c3170f3d0af6467839b119901de03b86ca85371234386428b8e1a140437741a38482090c3fe416191a609143fc40a18142192a0a7c80d048a238a09ac33b0451041605b89b881f725c42c940eb8bf6176c0f18614816711e414583688153183c067864a8143196c09e8632804711fc23a847d08de008a03cc23711bd01de36d813d0d2d00de1ad810680470d04079401b8046001400d80370bea04e430f406f8bbe00ae02a85fc8037008c002802b026a0584386802302c2006c39b406185ba1c92015c161006e1acc011c6890056008c00281370ae900ae01b85f5004700dc0028023005605043b5402b800a00dc4e78023806e006c35a801b000a04dc2e7401f809e033c24283f880370014237801b004623fc0548387005626dc47e8181037e07a400f863b0da21b1c06784e301f601e435f82e100ba1d9427e81a708aa028200fc037004600ac47e81e9020a11bc4db818101520e141c388ff0036001423c84f505c2007c32086510c8a0f840a689210cce13cc2948061029e195a00fc2e1009e007c07d804f099a02ca00fc0cf070e07fc37086f900ba2484190801f05c201bc25c84ed094203ac03b807b02421bfc18580b385d6214a015c0a9070e0e0c0118005003604dc01b85c10642007c2d388ff000a04dc2c080cf03fe064c02781df005607a408285b501f601e442781970b5a01740a680b309fa068a015c8ff0b02077c027847508de087405a802b020a16d407d88508153008c47f80050036058401b846f0b3e26dc47e8181037e07a432d86db0e02138c07d80790dde053433384f9034502861f087650a9e0fea011c02300361a240504093881e0c0c03d80928143001409b83870b820c8449085d1090a0014237837b0b4e064c0f080a10b5a0f8405486090b6a0534268816789ce059a054c5a7032612142c080cf01510286237819701421322011c161006e11bc2cf80df136e138c0c086ef0db60a6c163832100461c6214dc1610e72121432d80cf009e23841fc421381060c320fdc30912f902862378479032e055447c80b702f5006e0fd88ff02c200dc00286b30c661a5c1c183870326077c02786a90642006c34d805d0426167447e81e90daa236c05084ee842723fc3198697009e11d423786710d3e07a410e80b50057041c0dd401b806e0584359838703f61a5c0028385070611bc23c801b09c6167200dc6a9064223fc319804f03be064c0cb88f9043202dc0f4817b0d3e006c015805f09fe1aba0fdc03702c2084c14d86b3070e11bc4db818106f61adc31986a90d2e121430483210d3e07ec20882bd0d361b5419542bd89ea084a14dc46f042626dc27a80cf030200dc15e421382c200dc109818103260634237821911f2037405b80050b521a5423c817b09e207d2109c161006e11d4237837b07b60a6c16f86b3070e1adc31986a90d3624842428609124a0c841f082130d3e1a5c0df84130d610b7e14d80cf057b1adc34d8697090a02a61f0805d009e0b84054429b88de0b7c15e829b08de11e4490819711f2086405b84c303e90b7e06786b307060e1c1c286b70d2e1214027876d032e154435742bd8c6a0a6e06e819711f105b629e83fc82cb04444124161806e001409c81610d6904161ad810482c300dc00285af05c211bc47389b70302122c002813909c61a6c34b83e100ba0fec2a384ed02da1b5430485690c6500de1c481610c3e058401b80050286183a0b0c29b004205840b2803707120e441c9800508f21cdc38686cf029e065424680d70e321cac15e852b01ce142c32d81d9041d0a6e0b280370712272c002416182ca00dc1c480050e6e1ce4386848503b605040ca80d70b9a083c28283890d9e1cdc23c88e105360584377416587c6260c0028143006e1c3c38282df02ca0bac23483470236211a0b2c165000a050c01b86cf0e1e0e4c381837b08f20d94170834704fe0a6c36143e387c60594274c02101cd11a638782eb068e23921f1c005028600dc1c484570c961c440f283670c961b2c0fb804f10e905960028145028616ec01bc8f1006e0e2430f8037000a05142ba4037871200dc39b88f1000a051401b85ce814313a40b24037814200dc1c483930e320c84163894d0ddd0b1e23786db01ba23e40c0805d08d100de05083890db60e24050865b11c20e4c002819311e21e542e68007001e00da050c8f1000a05141c980a1129a0b1a050c94d000a05141c985ad0d9e063405042c788de24940df88ff091617042d685d106420f841b385988143122c002814508de0dec23c85c10b5a169c2c08321019e013c1fc82cd05be1d9c2e18295058e02fc05b821d01421724186c30911ed0a2e31382ca850306340ca86e6829f0ef41e782eb029d084e186821282c30f844ce400582c20f8c1c28383079a05841f1851d08de11e4002828b081a) (ReplayFast.packedGroup 6 0xf0a4a9c695066525463d4894f848a20fa477c3e511dd237646e87689083210436e46cd8282051436643c38786056a13fc27f0ca12516368827f0db510761ae825685f7107417d44fd86fe04fc27e493192a206da496c19701ed1d1e06d874691e7247c1ab82628a6306a429845a18e9e066c476401d803a168246dc01d11b5237e00e88de8fef00743fb42f3803a0bca21cc01d08711d3600e874c8d2b007434a4229803a08a2359c01d0d65038e00e80e2878700741e14747803a259a1a0c01d0681139600e84e4890300744794327803a1202065c01d01950c9600e8433087e0dd41a0833282a70edc0a9401d803a09141928327046a08ac3a340598092057c02c42918a46148414846e5830a1b92492c357122b11341bc48fb851a099a47bc6d3009e194a474c18f0bd904f609e859a874f0e9c08d83a08443064c11048e586e60cca471c31101021e321b0c361020d1e3606d80968c63113c1de86c11239118e23186a30b590f7e029818f05a6017c1ef820c8967035400384b309f9168619d86308af316842bc407381ae01ca27fc47507650a5614a84fe899b0e2426647498832275a333c0d90ccd1406358874885171ac43c6428185020a2a00fc187003d13fe19784fe89a30634268407d83121402035c07d00d523861be834e890f121c1b3842c91bf100c203848091b70eac1d68694919f0f9c1a2483d907a232c045886c918b08dc11a87fc9183125c49347e78fce08d43f648bf846e091445f48af84f60a32445c24511150fee1f5817c83170f840c583fa914f122c1a382fc900b201411a8812914b12544db48a38042133244dc9bb1235225e1f5817890eb126410c486f81ba13ea432c0dd12e907b606e81ed123518a624a81e90c522472431c8d1054a235242fc0250c25211e435887105de21ba10fc19907d605ec05b821e888b0cbc32f43c1850e1a8a179c48105e60f0221cc44508721202420c2e10bf9208e14486a287830f0414f40a78cf6029c33b440d892210341e882e4901b0adc0bf47f786a20d4c24047b387121eca3fac31704c11fa61de83d88b0b07642c245ff8d9e0ccc1ab812e8bc318ac2f080550bfd1f86248840c8c6b0d441ab85648b07160c09d86348fbb11e4237840c8fb70f2c1994759817204ba1ccc4990eb10af61cc82bc8fb3125c39c47d582620ed422b47b5818e04c23d9c49307651eae29888ec8f270084098477d86ee1d9e24989268c7b00141d744a787ea18f207fc4a701fd142613786a2899b03b409840398a1200e2231c4cd11d90fb619883d883f70c941f6404581b60112051c29303f500fe03183f501da05fa01cc039014600fa1ffc48b0a0a141c2a4853f08c60ffa09bc137002e00ea3b2c49b043107363518946814f07340534761802e0dfc09288fb00791d660cc83eb08190d561e48996841309841aa8266829308240a441698322075c0b4466d87d605ea32fc921075d142e01780108913198c33081c10cbd104610180bb0186080433681f08413082428541f981ae03642ba4167891206440fc850513a6140a053c187029a1044053816689db126c1d740a789da13dc053406d800e01b23a6c2070722120239cc92107651cbe3bc82ad0eb1110622089048e4b037c10b46f9854e1e4a358c23d0df113ce279870c87530c144a783a885fb0634358408381060bf220ec41d08420cca13bc38704ed1c6618e831f0e511c1e190831f04a21c5237cc23f0e991b9e15f877c8dab0c7c37e868b03a21cba125c321063a092a124c321063a0d2c124424b8016092a183c08b060d14be12585230a5d1b0e24a8218849f0d2c12746b787960da2359c20507d61202358c2e111d11ab61c485b88d470d0c11642c987e20b2234fc1b112b91a6e1c4810902590f061e283c109011a561dd83b909011a0620d81bc87cb0f9c1f28332815b05bc0568505097a195a33ac0d9031225141c5467181b225ec01e4667828e13d232bc0d512bd118e23183a688a3036c4cf8451012d19561f482c88947063c2514231846211a63ee824511611156234845484630904118435586aa095a114c229026a18c619f84808c4f252409883930269185606c859a82db0d1c0b684fc85430a8415a44fd891613f22fdc97b007517d646882450fed17ae19783d68bb7263c1bc440f881e10b22e9c32f0459174619683788b9f22bc153885e8b9b0d4c1bc45c58732226a2dcc497076516d632480b90769158e2b188348b3f0d6c2cf429b89160a6a26ac3eb09a916be0c686668627106418945ad87ea174a2b0c33b066501ce0398561041901060108040869f0d3c27a459f867a269a2cec33b04e60e5228ec3fd0a3905860d181608b370d3c2b34543912e09143ea43a58f5608d43d9434f8a860e92006c00d069d15ee2bd85998fb60914456457b847a08fc3f045698ad21f8411a87d88ad309144bb455f8fd209144604551847e1f1a29ec53d0ffa08f43fa453d848a26ba295c129006d0f261e4829e8a530a24267436d869a0454004836d0021147628e864a89f313e41208233114d08c612187e081a7034c11e8231114d034e4518235115902a606980a8829305242f4451d8de6073c33e450b829227042f843f9831a0fe227ec347074d13e6452823511610b6e462870c80c3018430c82db0c4113d6247816e874b123c1d244f38dde)) (q (ReplayFast.packedGroup 6 0x1842f0435386c20d7214cc03109b2083c102804300020a6421d8447127a0a2422c8166841f00c426c89a30086000413a83530202083c4d1804305120e4434083a583de0c643c643918f1e08b2107c00109b2010c4d1835306c2083c0f7820308360d761328289089211621a9c41108a207bc49e868106ba14a40ad42758062136400081f7053204044d1804301ce09d406d822d065e25941ec42bb848a17d214cc9a30086097c3c681f6842705dc0ba80f6828717cc30681430c55083e0f58102835f10f4308418b820e0cb407941678f9e043c075412f85de0c9a095c473035a05ea093c1f102aa24c2080c29901d70e9412284f0808b1244359403181d6011401885330ab202e407a8648808b03ac00080450202249c24981f082030114075800106ee07c2022c10101d600c429980ed07120f1c0cf804482331b2c372860e820303ac018853301da03bc2ac80c101c6108c0de40e386a6033620f833280fb07ec1f88332806303ac0008031071224cc276820700fa19242da80b901de236c2ff407d871224cc2768207033a236c484403181d61df4075800100620e2410383c7092e0d5c1f28327036207c2018c0eb000200c449381f10352040408c84dd008b17e42c7403181d6081c00081bf06ca0d5c07181f703e206a408c80f701d203bc07681270bfe011446d85f907120ecc24183db077a0c5c4b28213056a0334166855f006201f42dd820f0a0a140c2a485530256175c20785ca8257059c0c585b080fb169436e85a300fa15ba08cc0f5035e067a075c391023203ac274812b129a180443786ba8257046407584e9072204ac4a582ba825704642ab839101ea04b43c581118f9e044421840eb82320e4400080eb129a180407b80ef099613ec05a80b9025e1b3c095890f03e9132e35d856508de26da075c119072200040fb80eb129603dc077812b0aca0aee15d858e8847243c0ad412b80360e343ed40eb823203d409580ea8253108c1994119899603dc08c84cb129a0e4400080ef11e21a7c0948127040e163c2b88499064e1a541f283e9123e2524309828d11e51aee2b8858e899704640008207033a006c07a869f0f26255410a84ca8c6b208412287a0896b208408d887c86170abc25a4119823203aa14cc11b086106be14c82ef00361ed40bf41198042039c31a8391040e00040f7810100861b0c07b80e901de03b4094833312ce17e4279800103de06bc08c860d06161aea361c02101ea04c400d83cb0d9d1aee144849f0b0918d6010800101ce07da308c449064d161618a826489e7206408d88688723000427985730c020e4409780b911f2111c2c2460181ea067400d812c8b0b00042b9845706f204bc19880b909f60f522b9c0c503d226b2033c5730b0a1804033810f0f4d17d642a810f10411786429810f103d1616443810f107115ce40c810f109d13ce000820709e6155c2b9839101ee252c09786a3018202e43c0835d04be025a2b9c4f30aae03d4095812d0f16271a279c9250001132e4e38459803a08b21f7c3ef0f8e08dc43b43ef848a08d43df435d83de07dc22383c30d010bbe1f983ef06650a0624884050e9a1f6a11cc35d064d03ae4e5814301d5046600081bf02860462105c40508120c9a08cc61f05021cda08bc9ad025904361ab833281d705142dd40e3835e26b2001c62b0bc21862000c0010006046408b84ca8003000449e80e30d9a09143e840e3800224f408681170f45000600080e300071ffc3d440018002038c07b80ef00061fc429e82870459000e00080f701de038c1c887f1045a155c012835712d50006071820701ea255407583890a660ed44d685bf02c21fc429e822d0456096c19f83ad04be0afc22c83270bea06cc4a880010ff61f143f982ef0cb10006122887f11aa232445c886300060002075c0f512aa038c075828d0a79038e08b811901c6212c0718119022e25b2075c0210c6a1f52071c0e3022e043407b80eb0416155c351823884171aec1c4876501ee03b4077820706ae26b4199841f04160eb419383e50bf1082e07b86bb0eca03b435685f881d7038c07b80ef022e0e4407584f30c22161435d820b0afe077c2d244f381da03bc10380430c6a0a2427986a30bf22022075c6c30eb1038e08b81190996046408b80f51116081c3d683890a660ed44d680c1017216fc49b80e30ae6050445d825f01d61ec432548bb840e0e241da80c101c6255435687810f9b24a411640e389261f3407147ad8232045c07a888b12aa0a343ca87ac91171e4c010838d0faa132a41bc8ed05d12096351843090131e9c11b88368f471e8c12288248fa320fc0878888886310c4122823510111f3e3e8888b0f9d1f4611a82370fa11ffe3ff811b129d1ffe12288d68eb3085c06287588fe323143f847e59346267a3d4c7ff02361ea23e6c95d123916160a0858487230e444b846cd8f9a043c3d446118b7e25c409780c50bef0c6404e45bf818202e404a45ab89260ebc00d83cb124116160a285f70d9915ce2c285be89e7259c1bc42bb89e60aec0a181450b5606142d242bb8ae6050c15d45738ae6051430844ef8fca13bc45d497585c625222c2c1db0b0916fe2bf81e50b7d25c600d83510fb6115a3eac7d50262006c1c887da92d7081c2ff895f06f11fc646382450fe1259e1f284e492bf10fc34a495d82ea) (ReplayFast.packedGroup 6 0x94115457190f609143e0456f811a023c40e456d85de055433f891c8abf0ab42e7455986b20f5a286c9490a761d3a11dc5570d46174c286414f829e090411d8243101d0e561ca8326844f1fdc2ce832683b30da411381d8872b0d041ca4549811221221e2c46d0a9106d621283c9036e06d41e286c08a97096c457454988e611e403e454588e611e423d807c830f061c0c281930cf11446329800f0b850ca628883288a8322fc3f34529886e237a27fc36104c913f641a82450f49061e2f385f1030e1792279c34d0e8913c605c8096832313c427981910c1d13ce0c9818f0e1d062e1a2818a89e31b7436581950bf906460c8862081a303442ba44e9879e0cca243c0010461117e35185ad045508fe1c9845e829f053c11f823d1021117e0128132853702dc48d41e183c20c8c22f84868437037c24c821a82df13d40b7829b0e6d138e198837889b30c5413341ab82e606ac06540bf887e10cc0974095817e0252095c4790255134e1c083cc899f1fdc2198378883b10d420c841d04c90a96152885a89971e7c0bd44b59206220a1acc4cf0d2908e61ac823880e3013c0384483869a2372204c40b12090a6614c823b048222b214cc29911550b7e24c83eb05bd0e061af835b041508162048380825f0814097410b9196210c04488788147127c051810a8903227408e883084ff09fc32d445190ae0a9c44a43c389220f0a202c6cf02610e0620287f707990b7e0cc82de812b02dc04a42258702089215dc0010a810a5e15d829688930a1427e4447856218c2222c0010c790c8e0008322887b00042a2434181d20d021d4c0cf075110ee06b84d28543051c30a40ff822a03fa002c0010009095612a82a08127033c04941dd887610f40eb81dd0c7510f636581e30c9510ee32e871103aa1b7a14ac2e9052a0baa08cc119087617f40c18604887706240c786be884f06243754423933624e429b441f8bbe0b74329440f892611141d783830fb50fc61f487e087bf17b434881950cf901f603e83268723125c222429787220a5c34143c387ca10cc19343a583ee1d1c0f8439988ea114a1c8c1d703aa18ba1a0c63706810dae06b83de86c709143e4435d839e18e20ecc3f1068907462af823f047a1fb20e1c1d90386190c0e8864e81f70ba407d41cd839a129a1a9c2450fc5079644f82450fad070e0e181db0c8d07660ec81e5039e1bda173c001106a044c44242c7800220d408e88b48577074c0ef81e10c9d0a6611e88b084eb00042a542639106226408a8828843f183c170870e842703542c041e992c20ed20dec2ef02fd06c606e8648825306f420f8128835f22940fa418b84060c9c066c481019904ae239812a8287124c47a41398fee0de2095c36305dd046e0f4819e821f124c1d7410191b60f62018c12b0d65000600081390062125c22283af070e08b40804031821e00c40008139003613b408d4093809e024a0a0c8ed129104e600081410062050c0c5813901ed062e00080310282050c1bb81778756126c0b3c201033a05920a1c49b0e720ecc197801b033a062c1df821e828300c4087811a8273000401882870d4624f40b3411b8ed605044e1411184260f0a087c6890001019e23584fe8003050c018811b021e21bc13185790222065c00081390326163a000c0dd032e23e4236886f0af2000413188ff03ce03141bc8331027205740c9806711da05ec16382e6822300c40a1810f000223fc0f3817701ee09d408841778286043c437800111fe080400d821502c905163a58378821f00c408d8143040200040bb849503d206bc087819701ee03c40d884f304c604e40c98579056e087a09cc699028a04e42b642638b2a16a2107c7ab0a7506c60008375087625c4097410f8062050c000817703d206c408780f702231d3c0818110821f00c408d814302ee06c4087819d035e0a34080826f0b0a0bac03084b5048a1f0a087c031023606c40d7826306c2043a0d7c1af053106c6000844d02ef046c0a1800103ea083c0cb81b101ee0aec27d84990732087c05a81a902aa0f64159817706d223ea15dc11b006215e40a1820f032e06c42c786250b52064c34c42998b521a640278844841f00c40a1820f033a03dc3a7810104eb17440c5420f823600c42bc86250baa16a434c82e10cb6007c37741b18286115c1bc85cd0e96126435941af828a04e4303418b81e603da0b2c69507a9046e0a180310002046c0f3810300860a240b2892d0d46059a0b2c14312f2006c10080310002046c0f3810311fe010c14481670e9e08b407b832d065e0cfc10a832711c6109a08dc0430512046c0a181050002065c271892d08da1254351817b03ea06a40b3411b80860a240a182010062000408d849503d2040c0b3822d08b20cb421e8419087624aa08dc143134600c400081f5023626dc07b846b01e6062c197815b0379046e00081f500860a240a189790036268c1008031042a0f0c0d7810108b206c408d81650db6043c30f804f0cb5043e15d8635021e1eda0b2c139068e1ad208dc11b02ca212a08dc10f023622320d7c5730b9a06f20bbc20111f202dc095832702ee06f20a1c20f006213640218299020209d40a1882301ed050e26c89a3008600041d284d90512066c00d82050002106c1a9868102ea06bc132800103d608b4115832d04ae0dac05188150286)))) (q (q (q (ReplayFast.packedGroup 6 0x2740df80af08b61c4c189875d055210ec368431386421c4c30b80530da10bde18e83210e2e02042d8831306220bdc14987e88a031c1c38c428b851609142804549849623ac00945458ea2091439d451785121a12124c517049114be19085b105261c4a183c00b06420c742978306878708d43ce4307863a0c1a120c0d90bf508ce2c9824104650dc61b883c28767006c1d944b391ee18621a2c3450d5616a42598543136608c2259c04103022774213c4270c310d1635588f10e090cf6175885c82ab24ec1a28414825304bc1ca833d0b3e1b3c0aa8128802b00bc00a4099813212ca20ac099082914a604c856c858b026416244cf8132133a0d5c099035513c604c855889a702642694175813205d21cac0990729089e04c822689cb02642944139813204e21aec09906b90e0604c83808473026411c435981320d62102c0990409040604c8100878702641e1416581320592088c0990221116604c845884170264105401d81320072244c09911b511fe04c88de88f702643fb42f381320bca238c0990d2908a604c8228882302643b9432781321af216bc099064d032e04c80ca859f0b3c16e82d70e3d0b3e30d82cf0c310d560e581c486830354497415b82b6248a192c0990649033623980cc8617033c2cb420785c60d52101c34101ed08061de830a838f0efc1ea8921078d07163de824510e5032612f80c910b2000440d8591005e1ef2064c09910e22164000802900fa2144064825b103602744358769094a135c29180e50e7a04841768847109a0ef41928302819313c443640bb8b12026604c80bb048a1d0205dc203040e040c05d40c381d203da05dc0990176091439f40bb8c6e048405d80c90e8502ee0008203040e08042444099840611fc2388207040202643ba8771126a0ebc2f040998eea104431b82030176030c10382010002048423d86610cc607140e3862d013219a223dc4110ef511de19b811509ca1dfa208c775019311dc101847f019211c423d8201082207bc07383af0b6914de15f829c8993006c27644b387ae15841054247856612ca11ec001113d023611e808d011620fa11ec54911a9086e3fc80890f5d06be2b885510ae2091c11e416b82d606bc30586c702d61324000821b0de6063c449416b8d8e182c32289790de6033c0c086890e02000427a850509d606040b544c98c8a077c363416b809e07540b54415866610543fb845286030cdc29b407b860201ea099c025026501f6344807c822311e4088441d886610721f2c0b912c90d5e00284f8867f0afc2b9410d8a8a0f94174407d80fa24942f5407d80860a24062843f099210cc31f83570c02257c193807d021a0cfc07d46018b3e03da202c0210809132624883570866132408345f7892213222d0c83b0d1d08f611e87c689e308f44394343818213c2160c09d0c5907ee1a1822f058208b43aa84070fee0ccc1dd83bf03f60e4c2d045f588ea20043c8447d88fa1c8a2bfc64d07c615fa2f9c08d055a016a1e2c5370016262a162c3c505891736044862c8b1711340a245898b9a115c10581448ad716242b581850b1517ae01a893c8073051c01c86668adb17ac4a941338266217a272c939131112d644c84b51051131622f89968967102c262448d8936249a178c149000213e2056c147050a02b203dc07b05e110e6074863709c90e6602f82d70cad0ae600b837f027e12ca056c0d5000e0b842468195015a19c2140c6890bc105e615c817883731b6c0c7861e830f061c339410b88de0e6201ac0f5006a03144d68439050206cc2fb895502161e540008598836700142bd403581ea0ed405c89370b7e03041ab869b0712081c0dc83ad036600d40ee8165081605820dcc0670f661ab435381b8836706cc08883268873031407a84390503106c07a835711e215b4140819e88732554146410b92aa081c01a811108721e54085862c8b5f13444ad85ae8487129c35184da8467090c11988068be317f406b86ca8bcb268c06d89648bc70d7c083401f8c5a17b4348801f0ced1786000867d0de21a3a071c5d1018a038a0b8c17102b50bee3a485d105f5175e175814e8bab000434485e285770aec12282748adb24f41ab89ad0f2615b436745c5800a15a2182c3050d0d0af615e85c48ba71f841ec44cf803a08ba1aac35511d90c1634983050c5911ae3f7868e847f218412287b8834b24fc2b44135834a0312099c949026608fc09a442181d623743e7435d88e611ac26741ad835a0d720d7c1af03dd04264be89170212108417a43ff868e0ffa0fcc1f90ba603542dd40d1819e03422e9c1f90c1d138e27183d88b9703b44aa45b5800a161c1038326814f029c34845b3800226121f9c3f30e9916c618f83210e2913263ed83e50e990446236811089670a1425942d985b21322181c6930d1a0c0c31645a980021a1a2d2c37d0d5103f609f868e806b04c408b80c1123900260048989006a03f21fec00f0c7506b60ef83fd0392190a085c1ad0215168e2d181df03aa19f22d1c62d03a6192a0d2c357034a24d22cec5910b2b1a3c0a3867c8b1f16440a3868e86bb0ff4362835d0cdd15e609f85b28a8b11b42a240e381c606ea1d0c48b074105f6078817c8adf0d0407943e3828e0f8a0d6c56f107905d60ba81ad064d15d61f0805d0d71127610a849c847708ec3a745738c4e) (ReplayFast.packedGroup 6 0xed2097c49706e6249a095c497124e0e24080c095020216e2009c08b002504a643382450f75044621f82d6820f1a8c119409586e2103a011c111004606040d880830bf21d2c1ea86a702ca0ee41dd817b09ba02540838958822306040d88023010617e408884790d4e132a088c02301062502011c4970046044424481b308e1044608881810fb2008c12f879f025203c41fd4129830206c408c411191ca008a057c1830bcd008e24b83af124e0604057802301ed02be1c88181092e0ebc1c1897f0362020c0bc81c70cda025429580ae821b017c14740e1824a03a416f40dd80fa159200ac0010029033606c8994819711cc1f484ce8163009c35340af83e203344ac40138522129400940ad8792111a052c3e30825026604c83bf0836057204fc04f03aa071204cc0af004e0efc04f80a508a60c3401380af013e02942298247077e0f441c080990465029601388fd09220efc1cf8405015e0d84052409f813e02d401383bf015902be04f80b5004e0efc219807d0159027e01383bf013e10cc03e89a3015b06ec0ae409f813e200c0b989a30195027e0608027013e246415b409f877e027c1b08107070202961df858507ad027e0b88404804f009c22184371006029435940279006110c0568437025e0efc1eb80c9013e009c227844d065606a412a812a815b027c0138443086e0efc1b4822906ad029601380050461027e01383bf088610dc4a383f501920da422c4027804e1a24401844f0886113421b83bf04ce0a24132809f07d61acc205840d0d9e08e41ca85ac813f110c40183bf05d20bac1fa84db019208e42b04027877e11344dd844f04ca020c4018443086e027c32f80e1056e0efc2de8443086e0444064823902521b3c07b80270355027e1b48253025d020e041844b089a0272041c0b1015e02b404f8319014a1364041828d07a223fc04e858503d6110c21b80c904a609bc48b812f021a0bc40cf82628013002425040c9888610dc16b40b1815e02b404f83d1010623fc0fc83df016219f40b780970d220ffc34740b1813e0f444b740af91fe000433e80ad010600042c740ad814a043a04fc0a5021e0c640528083013a110c21b82d7013e09941338253051902ae44e88a10ce5029605280ab077e0da2055c0ad014a0e3c35b839308f223fc0558327134902b604a844f0f3d02ae0528393071e11e405580f7089e025419340a5814a0c64055c00508ea11bc23c88ff010a0ce43cf820301ee14ac15b817b064e0e342fb86cf0bf20ef422884b4814b11e447f8319067202941e8819f01ea1e7c40640a586320ce415b846f08f223fc07a879f04ca05fc11c85f5033e1f6c14e820106760b2204bc591050a1a3a047c26f0ad102262af82a50b9d020e18c89a30f1901fe002893280e706cc2dc403d8002142a015c14104750026015831d001219642a2828b06421c5c14485c9001e1a32015c28b0a8a1ac4230832101560294058845b00e60bfc12c825f06120c3c047808300fe00ac3898727012e1bec14482870112170c391842f0aba15542ad84b109ee14fc0d380f90aae1aac23e8981048a00f2015c0730516097c12c854500561d6c3b1824b0696148c29a875f087a1d5a015c07f00a200aa03fc08f00e60c3c184828b04be0964004854506421944329865d05520a1c32d836700fe15241538784812f1d6c1248762811f01cc1de830f06120f62039c0730d120024145854506420a1c32885c1001e1a12039c0090516025c03986e904a20a24132835d05f60bd406089ad077a0da413d801d011e0a4c16185db027212640e181f30159023e23080ab063e1bf436a85c70e5604cc25686ae803b10fc1ba801d066501ce04b800100120a2c2a283210ca2185c047825b00e60454057852f02121dba047c3210012194430b808f08c202ac22d8265015a0d7422682f50e3a0ea429740af800201443ab4097812e0a2c1908516812f0024145831f012e0a3412882650c5a1a2c1ae808f05ea02b41de8293089a0f4c1bc83e9093211ea056c28b0a8a1ddc064872f060e1de2047c5450112023c3ae409780121ac423383210d0a1a3c33e85910dd2094428e826506ca0a82039c5450ec6022c3cd400985160654143800904b6097c039808105f501ce004828b04be027422681bf06ca065414386b108ce118418e845b0e621cd4216855b0a7e0c8c3464009832a0a2c1438085063a0c7c004825906220c6418b87290e621cd4390807f05560a9c03980970f3a1be411a82bf0f05025e2a283670a921e243c282350dcd01ce2a2879700e61e1a03fc5450eb61d8c039c3670a910026145819505120a1c18e845b0f3e099413782510a021cc42e480090caa251c39986ed068e0bf430e4009863a0a2c0ca828904a2172414387310a0209bc138809d037e1e7c04285450d62119c23284610156116c166807300fe1bfc04b8733068e0fdc2a3854d09ee14fc0d383a108920e9c1a68008812f0fa420382e305e60b2a039c2cd063a0a2c0ca82890b920a1c398809d037e02bc22d809701ba18743858007015a051c33a80730e661bb40c0820685531d8c37c82ab0f2e14dc1e18782832b0bdc18e83210e2e02042d8828b08ca029412c809d012e06fc30b80dd0e060aa414982b5059a0b8c38d819513290aa6190831d0e2e020417b828b04b2025c06e87030c2e)) (q (ReplayFast.packedGroup 6 0x1b200fc86f0b86186406887230ca61b4c027819d0252061437585ad129a03a4355847d000e0a143b04003800604a200ec107003a007c03380350f96018c00f80c080c7018c01a8073003e041c0cf8081012a08ac3c04095839a14ec3fa83c88103018c039810701060f5414a819e80c701cc00f8063003900d6039801f003a041c1b980c1006a126c03f873905d21e6412b4035803a00d43448141003e030412e8209003a041c00f807304ba019c04082f9102a0a62039c01d00e6007e00e8107006a020c34483ad050e044c30480950d46007a04ac11301e2007414383ab075a0dcc04a817505de129c115818a812b00d400e8689075a041c08986090106067c4c38117012a08c208bc14108d1044e078801d020e020c1d583ad02ce03f2078c25f013a041a00fc569000205a42d9801f0d2500d601a825f003a0e2408380f5068604c201ac01d006a03d42994035803a1ab41c4893306e603d401a81170352044c0cf40c1803a0e1c2dc89330182172c0cf40c1803a0e1c2dc8933033e007449e83871266019c0838083018209dc12e809d024e23940788171029d030600e83870b72041c06083e50bad044e17780ed03d1041e00e8377020e044c0bb801c822700740ee81f701ea17ac29981e502920072083c10703ba07dc29e4107803a0674031c49b076615ea00ec063003a041c034857a80c7041c0ce819700c615ec00ec107003a0a3205dc1e509fa0b9c0898362803b041c00e80ba820f010c05d8375013210fc1ae828901a603d408281bd08b2261c11940f1865e03c40ec40e38a3a106c0ee40d181a2084a03fc0e3033a036c1bb849b00fe0eac0b2407f81b601fc14c401d815609cc00e40db81c6034c08340718002036c038410781c6065c031823081c7041c24d81730b16041c24a849b01ee031423780fb042e053c05a80b901c6152c11d820f129105ce24c810791f202e44db8107065a0cc41a8837308f6053c2ff854b01ee08bc161850c820f08640a78915050e041c07b40a58afe02942c1413b873a1a8409d85b682e3066c174413d86fe04f2086c0830c5901ee03d845d021905be08e85cc82931a240a040cb8292032a09cc43f027105a60a4839a815b0ac4056410d85a604320a5c207128d052602085d48283000420b411f822a120a080c1f512fa0c0a07ec1f1010607ba066c28d0199039e122888e819b1e542cc40c78282225a049c1a50af501d639181470e0901c6473868e80c7000407340318002150a010c35d0b16113422b847e803f007c0638193090a00c4000896f0b220354003857505b219dc34583f500c600843168071082e199406680fc80e300fc4da40218002007c2c88007018e064c242803112de078c02784a300e201d433e84bb08d60d94264401f818e064c2428031000225bc2148689023e18b4067804f01260084235801f0eda01d434680df01a603ec3458101139a205403184110989047e34480010d1e031c0c98031000225bc1a382210cfa034c07d81e70256029c174857708c5031e0638031885200c44378095000219f40c789690a0a12f40108591082e0e641c5868b09aa19da04ac001059a02542c880218d1200842f04095800200a42ca8095082d00c600084290c5a078c027803103ee0712018c005033a126443a84fb016e10a40fa8031000218b40278677030a04a2066c1970361031e0008690807f000434880db030201040028001023e067c07685cb099a04b406381490d2619cc2c885ed0cfa075c4b4850509d600fc0a589ab02d205bc027862c807f00fc0bf82d507ba03320b7c11f033e036c2df84cc8293036c020876713421eca08fc197030201040008591000219dc1f085ed0ce60b8426885af0982052c0a6854f0cf62714314869281b7010400080db033a065c073c68f0d22164433b88a70bd9036e0208068819700044de85ee80d300042ce4041800a1e4c07a8021114a00143c980ef1146000402081490a8225cc0e84041804200143c980ef00820fbc041800107a21762020c491019610e2010c021008200140b7879301d21a24000868f06de1a42020c0010bd9008600085ed01ce00143c980ef0aca134c02080db000218b405b89790042047c1d281dd038a13bc03480650435047e073897902de0004171857302e61502073c11f068a0014010800101ce18b4028817082e7062413641718f2605c435183ee82e30a240d7416f800a228c000867681f71c94069c0df033a010c082828901a6087447e846d12520f5411683bd059603ea069c043051223c4069819d0d1200a410a835909e20f5418a8429086e13fc22c87cf01d610c419b836c81a7067434480bb0b1623f205fc2ff01160b02059c3bf004e0f62055c0ab01a6113421f821d016e02e42a580050d6e02cc17484f88157034c12d885f089a020c1ba8587127a02fc1e583cf077a243417582c5015502fe1ba836906660c9405f88cf033e03da069c96302de034a055c2eb05a202ac0d6889c81a7161c069416f889a10fc10e80b904f20014069415d8a9609e209cc47106490446219811082671b4447086da825f1764094412b8fd6040612288c2803b0d7421f84710039025624b8389124e040424b8927012a0dcc4774095812a125c1028926812b0cb4477819d0712025409581dd03ee0582095c12f02560f3418b834301de) (ReplayFast.packedGroup 6 0x7c35980110066001c105808307a20112003c3d107962484003403387a21b4c21b83d1003e020c04e401f8066007a04ec7050ca6027c30c407f8086132203bc0430b5500861f3802080d7010c276402b80861112012c2ff0201007636d808d0d2e01ac36c4013804a0074009802b00ee03dc351804303f6031403f85570bc101de012802b0086115c1ae847f046100ae01280430289004e00980010ad1004e021868f003a004c2b480f701da02aa009c043004a174400e80f70056004c079402b80061e02012c01d01ee010c00e844d064a04e41df8005014a0e4c04e81350055004e1c98025002500f60858154805301dc014803c802700a400940678052019a038c02900e102e601480d0800f00a4003401f8052007a055c02911cd01a60148068814b00a4066409d805202aa04bc029012d026e014856a813300a40fc408d8052169a037c0290b21017e014858c80af00a42be405580521602020c0290b7500f6052845500be01541aa403780860f1a001c003051900ce0198043091a043c01b82ba8067010c2498445005a020c0878385070613a40fe85d9067900b6021840e8033192c3658703003200b200ac689007e0502009c04302b9004621386190dc60614364400d802622f400a88d5003a235c41f800d0ffa0964464800b047a00cc2548010802b071400988bd003a235c41f82ad1216145425480150ff9004e0098160802b005444f4013807a235400981c5055a023404e804100ae234415785dc8083071403287fc807b08f441f800d04b223240098033095220fc00682591192002c44f803d0ff900ce19b85190a720102009c0130346234a009c8d7038a003412f808d013a00cc44f800d0052010c14681c504be2354156883f04b623240c0800110ea086410b801305d211bc05c88d1057e0572019c8d70086003413e80290c96160432d80d9028e01ba008c03d113d003641f80bb1192227c466809b11ae0004021803300160984008844b094a03142918889001a09ac04c88c68177227c04d88d704ba20fc46a8001017e071204dc89f000201441b282bd0d1d026629184d700020394006812104d21a8c43f4095850e014203ec043118101e60008891104e0454440407587820142039c2b30882250c294406792aa0332028c3b10087010c00e806701d601442a0800104be008c316807301160fba039c80500db091403c406780861e02028c5690087010c00e86a301ed010e143801d00a21d941bb853d00860772028c38706ee0074143893303ee010e01181d08083000c12640298006010a010c19b02f9000e0338041005201b42a1802100a2010403386890052187c06b806d0d1e1b6c0e9820d0a0a12f414480210e460b74029836b0e5a1cac02e86ef0006066c17580990399000e34480030136118a022c0a9025100a6022807500fa0b940148073051200843448083012a02a4094811908be118c2d688ed0296167c0138424815300e42594095808a01d403e8021005201cc041899905ca124414482d709ca106c07181c508c605642ec8039023222dc0b586d3029a1baa03ec021005201cc1f882cf025604641f5840c80eb01144d9804104610116010804500a30f4414480210052067c04c824305d208ac119404580420104014827d00ea011402880a9006225bc031407587a20642033c68900521c34144870306fa183c02880670d96168c03a804104fa07143a981910e1e087c0b640758052183c38286cb00a6010411f405181060082022c3d100410106344802900821782010c029004201041404021805200843448045030201d4028809502321c34144845f00f90256014871080a3011404a818f0dbe025406b8075008a076c036828900a10256022802902320a2403a80450302117c010862300da01f61b3843080eb011403a80290cf901d6474867280db1a240dc405186ce01b2022c0450052150c1188051005206fc3f28296808b150c0228673005213f4118811d00a307940fb85e51365011601485f104fa1a2414481330d9500a607d80d301ee037c08289a308221a8c2b480d3020a037c4d1841101ee1a8c01084310002037c08289a30822034c07b86a3136e11b44bc80290a8203ac119818705d205ec23184c50a62068408f87ce8043007407b802105121a8c2a0402180fa1a24010801d00a22294392804501be17940fa81a10d120de41a485d113460414208822d00fa00a42104051803a03dc022868900a20f7c0408041019601d403b4081846225d42b44075831e19f2028c07d0d1200860008231004202ea022c045133201d434484e30d1212441e5843302221b3c11385c4808b007403a808101ba244407b801d00a21244022856e810300743ee407585d601d434480da80eb0074039c2eb00c20644095406f89ce0e8a036c27d091e01b4108859b0a0e0dec29f80dd06a60e8a036c13d0b4a166a026c04d02a5019e325804f0d95018e33e84f507fe1a4202fc13b0d3a15e409d86f480a30fb447784e2807301bc02880530c75004e0258012806b1adc06440078e46170c00f870500ea1a1c36986190b8603640e985670a0e14fc2818553050a063c00380390a22020c0f08726803f170c30c886f01a2007c30c87230ca61b4c027819d02520614375894d0d5611f41bf80e10da6194c30c804f09be12f438f805f059e))) (q (q (ReplayFast.packedGroup 5 0x5407b807f001a006c0a1805100221a9c41b85f8802b003400d804300e60992006c0f700ea08ca005c4b10681001e04a800b000e03dc35180ea8017001c07b86a300a208cc00a8397001a09642b480010032202c00583370602255c1e2853505460214291824f05da01dc18d401980020e5c00a802f00320cdc2114019846e2362006c00d00da204a006c0070a82008c2b48077000200541cb830505460ca4215800d055e009200ac0070086014407b82871049001e0218015003200141cb88b51152001c4ab4019808600541328001058e00344c88230800f0a8c0034015812a014412c8005116600541cb82310ad20064442849f06c20cfc0844019906a158c23b4015808622d4002c00500d600dc00a40118a121502007c1a902ae040c4a680fc800f00241ed8497000e00da004c4930286001e01580928007000c1f383e9080608bc1194003800e00d4226802d0012000c13340078026002400383d1079612442298419053e003c20580830836100c20a802d04ce099420e826f007a086404480ef0051003e00484910026114c1338265083a09bc11940098012113c0e28007010600e2004c00f000e00cc029801f002200640028009021a072401081850252102c42e40218796004449083690106113c3228641008a167c0204009801e0f2c008892106d2077c2d08011001e077c1e589210d1e0084008801f001e00cc00c81df039601540038053079624841b4844f027e002401d86770082167c022867a807706141854009802e07fc04180b900220dec22784b9097e131c2578123024a00ec07c80e9010e0114020800900ba1b8202ac3cb0d9e1992020c19905360fea00cc00f010600441bd83cb06d21b3c490801f0066008402081d50d4a1474381830f015a00640c0811900aa13143844055844a001a00cc6cf124217841b482db0031010605c827f0142192c31984c30cb607040c7848f01220d3c07f82408043003c041802100aa075402040218106003c01080570396015202bc05703be017a010c083001e0044227804506b61f6c02a81df07a2020c0ce812f1236026c05b8020808b10d422783cb02b606dc48c8199016a226a019c0830bbe003c0ef85ec801f17f4041863b011a0f2c00889210db60f2c008836912422514067800707a21b3c22786d10d2e19cc0e7800f0d8e04dc25584c70a3614942968901050603e41118425036a056c36c899700f61b5a00fc00705ba17f401981d5003e183c16e80068067020c1e8841e803f0b341e5801108f20f440ce85d28023113c21a820b0022124410c401181060f4421a849104161acc08c8044800f00cc248800707a2) (ReplayFast.packedGroup 4 0x740008009000e242c28a84b701620084032800e8043016407387d2801f00240008487000a147c3d28275001e1f4c0af804907b62414151802b0fbd002624382bb080e102c07b852b08fe11c41af80090bc50016002802100062102002c0210bfa020c0008005004602a442e4023804a00160168003055e008436e82a30052008c0008013000e20cc40b8835105e242c19a804b0a1e17cc02385211056009c413804d076e054405e85130342063441682ed1052245c002898301ea04b2016c029000220c2015c08b00b500a6010808307fa0232011c315089e008a012c00305d5008e0008013000e000c17580610901008600e80030046113c2218027086e113413280290056009401083608057113415d402984060094018815f00f1009648f8471077a042430140238026020c00e8001000e000427e816f03c9008648b83f302350076000823e800b001400e401f800a019a00dc0050d1d00660028068802b001404b4011800a1272006c00500e100260778332800f0d4c45a4005800a003403e803f00a20a1c2b480050efa01f43e64005801a00140038043072e002400884fd04620d4c20582eb05d20a8c00a80a306c5005608a84f28023023c0284009800a08c4021826500121024006c0f700a20f042b48005800a125c0154005800a)) (q (ReplayFast.packedGroup 3 0x29a004c0010bda00140008015027e002400b800a8027003c3488693002607b43164019803617b415c8690801f0064118800f0302000400e840b001f000400783df0a85003e07b80070a860004007801f010215a405980c6801f003c33580ae803f079411f81630a85004600f801080432534008401d8132006c4b7801500c5004e0278193025100460008664801f149c2f44009827e0dfc27080c30249001e0008672800b006c000c013001e00042a1800500120f541dc83bb0002001c04984fd05ae047400881e4801f004c007801d000213f200ec001000e04740f2400f8012121c0008907001e0a8c2008088801f) (ReplayFast.packedGroup 2 0x806f0002000c4b7800f000a000400581970006002400385ed0d261a4433b80d50106122c316804f07f1002e0018009000e000400985ec8007000400480030d250026004800d001603d4008400b801e0004004819d0031002600780070012008400780010bda19dc0c28129009e18b4432891303ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15681 : (runProg 6 (evenMask 217) (s15681,get4 s15681 0) p15681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h48 h76 h82 h86 h88 h90 h98 h100 h102 h112 h116 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s15681 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R Z6849 u68 68),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,(R u127 (R u79 Z1589 79) 127),(R Z3097 u58 58),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨(R u79 Z648 79),(R Z7398 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u36 Z2037 36),(R u127 Z3263 127),(R Z5371 u86 86)⟩,⟨Z1064,Z2355,Z3614,(R (R Z5702 u48 48) u112 112)⟩,⟨Z1394,(R u63 Z2826 63),(R (R Z4764 u48 48) u112 112),(R Z6592 u116 116)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z6898 u70 70) u74 74) u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R u127 Z3164 127),(R (R (R Z5052 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z727 15),(R Z7520 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R Z2135 u73 73) u97 97),Z3323,Z5451⟩,⟨Z1130,(R u63 (R u15 Z2421 15) 63),Z3697,(R (R Z5843 u48 48) u112 112)⟩,⟨Z1447,Z2880,Z4811,(R (R (R Z6713 u68 68) u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z7006 u70 70) u116 116),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R u36 (R u34 Z1832 34) 36),(R u122 Z3215 122),(R (R Z5123 u48 48) u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z7670 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2223,Z3437,(R Z5518 u90 90)⟩,⟨Z1196,(R u113 Z2635 113),Z3830,(R (R Z5974 u68 68) u88 88)⟩,⟨Z1501,(R u113 Z2952 113),(R (R Z4879 u48 48) u112 112),(R (R Z6741 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R (R Z7092 u74 74) u88 88) u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u102 (R (R Z1972 u70 70) u98 98) 102),(R u63 Z3239 63),(R Z5315 u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z7794 u116 116),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u36 Z2262 36),Z3542,(R (R Z5594 u48 48) u112 112)⟩,⟨Z1294,(R u113 Z2745 113),Z3880,(R (R Z6160 u74 74) u116 116)⟩,⟨Z1518,(R u63 Z3025 63),(R Z4918 u76 76),(R (R (R Z6803 u68 68) u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z6854 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1606,(R u122 Z3110 122),(R Z4989 u76 76)⟩,⟨⟨Z688,(R Z7441 u116 116),Z688,Z688⟩,(R u102 Z2060 102),(R u63 Z3268 63),(R Z5401 u86 86)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u102 Z2379 102),Z3618,(R (R Z5739 u48 48) u112 112)⟩,⟨Z1400,(R u127 Z2841 127),(R (R Z4785 u86 86) u90 90),(R Z6619 u116 116)⟩⟩,⟨⟨⟨Z353,(R (R Z6947 u70 70) u88 88),Z353,Z353⟩,(R (R Z1812 u97 97) u100 100),Z3177,(R Z5077 u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z7543 u88 88) u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u34 Z2147 34),Z3380,(R (R Z5484 u48 48) u112 112)⟩,⟨Z1168,(R u49 Z2510 49),Z3722,(R (R Z5853 u48 48) u112 112)⟩,⟨Z1478,Z2885,(R Z4823 u90 90),(R (R Z6720 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7031 u70 70) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1892 u33 33) u38 38),Z3219,Z5141⟩,⟨⟨(R u79 Z754 79),(R Z7709 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2240,Z3454,(R Z5535 u90 90)⟩,⟨(R Z1203 u20 20),Z2700,Z3860,(R Z6003 u68 68)⟩,⟨Z1505,(R u113 Z2958 113),(R (R Z4894 u48 48) u112 112),(R (R Z6779 u68 68) u88 88)⟩⟩,⟨⟨⟨Z581,(R Z7116 u74 74),Z581,Z581⟩,Z1977,(R u63 Z3247 63),(R Z5326 u86 86)⟩,⟨Z917,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3564,Z5606⟩,⟨(R Z1311 u58 58),(R Z2776 u38 38),(R (R (R Z4297 u48 48) u86 86) u112 112),Z6250⟩,⟨Z1530,(R u127 Z3050 127),(R (R Z4941 u76 76) u86 86),(R Z6822 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z6875 u68 68) u116 116),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z1630,(R u63 Z3128 63),(R Z5009 u76 76)⟩,⟨⟨Z692,(R Z7499 u88 88),Z692,Z692⟩,(R Z2108 u33 33),(R u127 Z3291 127),(R (R (R Z5413 u48 48) u86 86) u112 112)⟩,⟨Z1080,(R u102 Z2383 102),Z3635,(R (R Z5749 u48 48) u112 112)⟩,⟨Z1407,(R u127 Z2850 127),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z6664 u116 116)⟩⟩,⟨⟨⟨Z366,(R (R Z6954 u70 70) u88 88),Z366,Z366⟩,(R u36 (R u34 Z1819 34) 36),(R Z3203 u58 58),Z5091⟩,⟨⟨(R u15 Z739 15),(R (R Z7558 u88 88) u116 116),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u122 Z2168 122),Z3397,(R (R Z5499 u48 48) u112 112)⟩,⟨(R Z1180 u88 88),(R u113 Z2534 113),Z3756,(R (R Z5863 u48 48) u112 112)⟩,⟨Z1482,(R (R Z2908 u88 88) u116 116),Z4837,(R (R Z6727 u68 68) u70 70)⟩⟩,⟨⟨⟨Z472,(R Z7071 u74 74),Z472,Z472⟩,(R u102 Z1899 102),Z3223,(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u15 Z760 15),(R Z7720 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2245,Z3463,(R (R (R Z5562 u48 48) u90 90) u112 112)⟩,⟨Z1259,(R u113 Z2727 113),Z3864,(R (R Z6091 u70 70) u116 116)⟩,⟨Z1509,(R u122 Z3003 122),(R (R Z4900 u48 48) u112 112),(R (R Z6790 u68 68) u116 116)⟩⟩,⟨⟨⟨Z589,(R Z7124 u74 74),Z589,Z589⟩,Z2006,(R u127 Z3252 127),(R (R Z5333 u86 86) u90 90)⟩,⟨(R u84 Z952 84),Z2318,Z3575,Z5650⟩,⟨Z1369,Z2781,(R Z4738 u76 76),(R Z6338 u116 116)⟩,⟨(R (R Z1548 u86 86) u90 90),(R u127 Z3061 127),(R (R Z4950 u76 76) u86 86),(R Z6830 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z309 15),(R (R Z6889 u70 70) u74 74),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1654 u88 88),(R u127 Z3153 127),(R (R (R Z5038 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z720 u74 74),(R Z7510 u88 88),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2121,(R u127 Z3297 127),(R Z5428 u90 90)⟩,⟨Z1091,(R u102 Z2394 102),Z3670,(R (R Z5832 u48 48) u112 112)⟩,⟨Z1427,Z2871,Z4802,(R Z6692 u116 116)⟩⟩,⟨⟨⟨Z376,(R Z6977 u70 70),Z376,Z376⟩,(R u36 Z1828 36),Z3211,(R Z5104 u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z7585 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2211,Z3432,Z5506⟩,⟨Z1186,(R u49 Z2610 49),Z3817,(R (R Z5870 u48 48) u112 112)⟩,⟨Z1496,(R u122 (R u113 Z2940 113) 122),Z4852,(R (R (R Z6734 u68 68) u74 74) u88 88)⟩⟩,⟨⟨⟨(R Z483 u2 2),(R (R Z7084 u74 74) u88 88),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u102 Z1952 102),(R u63 Z3234 63),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u15 Z766 15),(R Z7773 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2252,Z3524,(R (R (R Z5577 u48 48) u90 90) u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u113 Z2738 113),Z3875,(R Z6127 u74 74)⟩,⟨Z1514,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R (R Z4905 u76 76) u86 86),(R (R Z6797 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u15 Z621 15),(R Z7154 u74 74),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2028,(R u127 Z3257 127),(R Z5350 u86 86)⟩,⟨Z1023,Z2344,Z3591,(R (R Z5683 u48 48) u112 112)⟩,⟨Z1389,(R (R Z2801 u86 86) u114 114),(R Z4749 u76 76),Z6519⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z3093 u58 58),(R (R Z4966 u76 76) u90 90),(R Z6834 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z6851 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u122 Z3100 122),(R Z4980 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z7399 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2040,Z3264,(R Z5372 u86 86)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2358,Z3615,(R (R Z5728 u48 48) u112 112)⟩,⟨Z1395,(R u127 Z2834 127),Z4765,Z6595⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z6937 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1765,(R u127 Z3165 127),(R (R (R Z5053 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z728 15),(R Z7532 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2136,Z3324,Z5457⟩,⟨Z1153,(R u127 (R u79 Z2443 79) 127),Z3703,(R (R Z5847 u48 48) u112 112)⟩,⟨Z1468,Z2882,(R Z4813 u90 90),(R (R Z6716 u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R Z7018 u70 70),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,(R u36 (R u34 Z1833 34) 36),(R u122 Z3216 122),Z5127⟩,⟨⟨(R u79 Z749 79),(R Z7679 u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2229,Z3439,(R Z5519 u90 90)⟩,⟨Z1197,(R u113 Z2636 113),Z3832,(R Z5986 u68 68)⟩,⟨Z1502,(R u113 Z2953 113),(R (R Z4885 u48 48) u112 112),(R (R Z6743 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z7107 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u102 (R (R Z1973 u70 70) u98 98) 102),(R u63 Z3241 63),(R Z5316 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7824 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2271,Z3545,Z5601⟩,⟨Z1300,Z2750,Z3881,(R Z6163 u74 74)⟩,⟨Z1519,(R u63 Z3037 63),(R (R Z4937 u76 76) u86 86),(R (R Z6804 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z6860 u68 68) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1617,(R u122 Z3113 122),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩,⟨⟨Z689,(R Z7458 u116 116),Z689,Z689⟩,(R u102 Z2072 102),(R u63 Z3269 63),(R (R (R Z5404 u48 48) u86 86) u112 112)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2380,Z3619,(R (R Z5743 u48 48) u112 112)⟩,⟨Z1401,(R u127 Z2846 127),(R Z4786 u86 86),(R Z6620 u116 116)⟩⟩,⟨⟨⟨Z356,(R (R Z6948 u70 70) u88 88),Z356,Z356⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3197,(R Z5081 u86 86)⟩,⟨⟨(R u15 Z734 15),(R Z7547 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u34 Z2151 34),Z3392,(R (R Z5490 u48 48) u112 112)⟩,⟨(R Z1176 u88 88),(R u49 Z2518 49),Z3724,(R (R Z5857 u48 48) u112 112)⟩,⟨Z1479,Z2888,Z4827,(R (R Z6722 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z7034 u70 70) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1893 u33 33) u38 38),(R u122 Z3220 122),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u79 Z757 79),Z7714,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2241,Z3456,(R (R (R Z5538 u48 48) u90 90) u112 112)⟩,⟨Z1235,(R u49 Z2706 49),Z3861,(R (R Z6018 u68 68) u116 116)⟩,⟨Z1506,(R u122 Z2992 122),Z4896,(R Z6781 u68 68)⟩⟩,⟨⟨⟨Z586,(R Z7120 u74 74),Z586,Z586⟩,Z1978,(R u127 Z3248 127),(R (R Z5327 u86 86) u90 90)⟩,⟨(R Z940 u20 20),(R (R (R Z2294 u76 76) u100 100) u112 112),Z3566,(R (R Z5634 u48 48) u112 112)⟩,⟨(R (R Z1314 u18 18) u58 58),(R Z2777 u38 38),(R (R Z4735 u76 76) u86 86),(R Z6282 u116 116)⟩,⟨Z1536,(R u127 Z3051 127),(R (R Z4945 u76 76) u86 86),(R Z6824 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z6878 u68 68) u116 116),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1631,(R u63 Z3140 63),(R Z5010 u76 76)⟩,⟨⟨Z694,(R Z7501 u88 88),Z694,Z694⟩,Z2110,(R u127 Z3292 127),(R (R (R Z5414 u48 48) u86 86) u112 112)⟩,⟨Z1084,Z2384,Z3637,(R (R Z5819 u48 48) u112 112)⟩,⟨Z1410,(R u127 Z2852 127),(R Z4796 u86 86),Z6667⟩⟩,⟨⟨⟨Z369,(R (R Z6955 u70 70) u88 88),Z369,Z369⟩,(R u36 (R u34 Z1820 34) 36),(R u122 Z3208 122),(R (R Z5098 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),(R (R Z7561 u88 88) u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u122 Z2174 122),Z3399,(R (R Z5503 u48 48) u112 112)⟩,⟨Z1181,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3763,(R (R Z5864 u48 48) u112 112)⟩,⟨Z1491,(R (R Z2910 u88 88) u116 116),Z4838,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩⟩,⟨⟨⟨Z475,(R Z7077 u74 74),Z475,Z475⟩,(R u102 Z1900 102),Z3227,(R (R Z5174 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z7724 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2246,Z3465,(R (R (R Z5568 u48 48) u90 90) u112 112)⟩,⟨Z1260,(R u113 Z2731 113),Z3866,(R (R Z6092 u70 70) u116 116)⟩,⟨Z1511,(R u122 (R Z3012 u114 114) 122),Z4901,(R (R Z6793 u68 68) u88 88)⟩⟩,⟨⟨⟨Z590,(R (R Z7125 u74 74) u116 116),Z590,Z590⟩,Z2009,(R u127 Z3253 127),(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112)⟩,⟨(R (R Z969 u67 67) u81 81),Z2338,Z3578,(R (R Z5659 u48 48) u112 112)⟩,⟨Z1370,(R u102 Z2782 102),(R Z4740 u76 76),(R Z6340 u116 116)⟩,⟨(R Z1550 u86 86),(R u127 Z3062 127),(R Z4955 u76 76),(R Z6831 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z315 15),(R (R Z6890 u70 70) u74 74),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1655,(R u127 Z3154 127),(R (R (R Z5043 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z721 u70 70),(R Z7515 u88 88),(R Z721 u70 70),(R Z721 u70 70)⟩,(R Z2130 u97 97),(R u127 Z3299 127),(R (R Z5439 u48 48) u112 112)⟩,⟨Z1092,(R Z2397 u112 112),Z3680,(R (R Z5833 u48 48) u112 112)⟩,⟨(R u84 Z1429 84),Z2872,Z4806,Z6695⟩⟩,⟨⟨⟨Z377,(R (R Z6979 u70 70) u116 116),Z377,Z377⟩,(R u36 (R u34 Z1829 34) 36),Z3212,(R (R (R Z5111 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z745 79),Z7638,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2212,Z3433,Z5507⟩,⟨Z1190,(R u113 Z2632 113),Z3823,(R (R Z5955 u68 68) u70 70)⟩,⟨Z1497,(R u122 (R u113 Z2943 113) 122),(R (R Z4855 u48 48) u112 112),(R (R Z6736 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R Z7089 u74 74) u88 88),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u102 Z1953 102),(R u63 Z3235 63),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z7779 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u36 Z2256 36),Z3536,(R (R (R Z5581 u48 48) u90 90) u112 112)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R u113 Z2739 113),Z3877,(R Z6139 u74 74)⟩,⟨Z1515,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R Z4910 u76 76),(R (R Z6799 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u15 Z622 15),(R (R Z7155 u74 74) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2029,(R u127 Z3259 127),(R (R (R Z5359 u48 48) u86 86) u112 112)⟩,⟨Z1025,Z2345,Z3593,(R (R Z5689 u48 48) u112 112)⟩,⟨Z1390,Z2806,Z4753,(R Z6522 u116 116)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z3094 u58 58),(R (R Z4968 u76 76) u90 90),(R Z6835 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z104 1),(R Z6852 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u122 Z3101 122),(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨Z671,(R (R Z7408 u88 88) u116 116),Z671,Z671⟩,(R u36 Z2049 36),(R u63 Z3265 63),(R (R (R Z5393 u48 48) u86 86) u112 112)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2367,Z3616,(R (R Z5734 u48 48) u112 112)⟩,⟨Z1397,(R u127 Z2837 127),Z4767,Z6607⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z6943 u70 70) u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u36 Z1770 36),(R u127 Z3166 127),(R Z5054 u76 76)⟩,⟨⟨(R u15 Z730 15),(R Z7534 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u34 Z2141 34),Z3372,(R (R Z5460 u48 48) u112 112)⟩,⟨Z1154,(R u127 (R u79 Z2446 79) 127),Z3716,(R (R Z5848 u48 48) u112 112)⟩,⟨Z1470,Z2883,(R Z4815 u90 90),(R (R (R Z6717 u68 68) u70 70) u88 88)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z7019 u70 70) u116 116),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R u36 (R u34 Z1834 34) 36),Z3217,(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z7685 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2236,Z3451,(R Z5521 u90 90)⟩,⟨Z1198,(R Z2645 u116 116),Z3854,(R Z5994 u68 68)⟩,⟨Z1503,(R u113 Z2955 113),Z4886,(R (R Z6744 u68 68) u74 74)⟩⟩,⟨⟨⟨Z579,(R Z7113 u74 74),Z579,Z579⟩,(R u102 (R (R Z1975 u70 70) u98 98) 102),(R u63 Z3242 63),(R (R (R Z5323 u48 48) u86 86) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7846 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3553,(R (R Z5604 u48 48) u112 112)⟩,⟨(R Z1309 u18 18),Z2753,Z3882,(R Z6238 u88 88)⟩,⟨Z1520,(R u127 Z3045 127),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z6818 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R Z6864 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1627,(R Z3122 u116 116),(R Z5005 u76 76)⟩,⟨⟨Z690,(R Z7486 u116 116),Z690,Z690⟩,(R (R Z2081 u100 100) u112 112),(R u63 Z3271 63),(R (R (R Z5408 u48 48) u86 86) u112 112)⟩,⟨Z1078,Z2381,Z3620,(R (R Z5747 u48 48) u112 112)⟩,⟨Z1404,(R u127 Z2847 127),(R Z4787 u86 86),(R Z6643 u116 116)⟩⟩,⟨⟨⟨Z359,(R (R Z6951 u70 70) u88 88),Z359,Z359⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z3199 u58 58),(R (R (R Z5084 u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z735 15),(R (R Z7549 u88 88) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u34 Z2154 34),Z3394,Z5491⟩,⟨(R Z1177 u88 88),(R u113 Z2530 113),Z3733,(R (R Z5858 u48 48) u112 112)⟩,⟨Z1480,Z2899,(R (R Z4834 u48 48) u112 112),(R (R Z6724 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z7057 u74 74),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1894 u33 33) u38 38),(R u122 Z3221 122),Z5145⟩,⟨⟨Z758,(R Z7715 u116 116),Z758,Z758⟩,Z2242,Z3458,(R Z5539 u90 90)⟩,⟨Z1236,(R u49 Z2707 49),Z3862,(R (R Z6019 u68 68) u116 116)⟩,⟨Z1507,(R u122 Z2994 122),(R (R Z4898 u48 48) u112 112),(R Z6782 u68 68)⟩⟩,⟨⟨⟨Z587,(R Z7121 u74 74),Z587,Z587⟩,Z2002,(R u127 Z3249 127),(R (R Z5328 u86 86) u90 90)⟩,⟨(R u84 Z948 84),Z2295,Z3572,(R (R Z5643 u48 48) u112 112)⟩,⟨Z1364,(R Z2778 u38 38),(R Z4736 u76 76),Z6286⟩,⟨Z1542,(R u127 Z3056 127),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R Z6826 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R Z6881 u68 68) u116 116),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,Z1645,(R u127 Z3151 127),(R Z5011 u76 76)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z7506 u88 88),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,Z2112,(R u127 Z3294 127),(R Z5418 u90 90)⟩,⟨Z1086,(R u102 Z2391 102),Z3641,(R (R Z5824 u48 48) u112 112)⟩,⟨Z1413,Z2855,(R Z4799 u90 90),(R Z6680 u116 116)⟩⟩,⟨⟨⟨Z372,(R (R (R Z6956 u70 70) u88 88) u116 116),Z372,Z372⟩,(R u36 (R u34 Z1821 34) 36),(R u122 Z3209 122),Z5099⟩,⟨⟨(R u79 Z742 79),(R (R Z7564 u88 88) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2184 u74 74) u98 98),Z3417,(R (R Z5504 u48 48) u112 112)⟩,⟨Z1184,(R u49 Z2542 49),Z3810,(R (R Z5865 u48 48) u112 112)⟩,⟨Z1494,(R (R Z2911 u88 88) u116 116),(R (R Z4845 u48 48) u112 112),(R (R Z6729 u68 68) u70 70)⟩⟩,⟨⟨⟨Z478,(R (R Z7079 u74 74) u116 116),Z478,Z478⟩,(R u102 Z1905 102),(R u63 Z3232 63),Z5175⟩,⟨⟨(R u15 Z763 15),(R Z7727 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u36 Z2250 36),Z3498,(R Z5569 u90 90)⟩,⟨Z1274,(R u113 Z2732 113),Z3873,(R Z6106 u74 74)⟩,⟨Z1512,(R u122 (R (R Z3013 u90 90) u114 114) 122),Z4902,(R (R Z6794 u68 68) u88 88)⟩⟩,⟨⟨⟨Z591,(R Z7126 u74 74),Z591,Z591⟩,Z2010,(R u127 Z3254 127),(R Z5341 u86 86)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2342,Z3579,Z5660⟩,⟨Z1371,(R u102 Z2787 102),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R Z6390 u88 88) u116 116)⟩,⟨(R (R Z1551 u86 86) u90 90),(R u127 Z3063 127),(R (R (R Z4962 u48 48) u76 76) u112 112),(R Z6832 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z318 15),(R (R Z6894 u70 70) u74 74),(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1656 u88 88),(R u127 Z3162 127),(R (R (R Z5047 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z7517 u88 88),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R (R Z2133 u73 73) u97 97),(R Z3316 u112 112),Z5443⟩,⟨Z1096,(R u63 (R u15 Z2417 15) 63),Z3683,(R (R Z5834 u48 48) u112 112)⟩,⟨(R u84 Z1438 84),Z2875,(R (R Z4809 u48 48) u112 112),(R Z6703 u116 116)⟩⟩,⟨⟨⟨Z378,(R Z6985 u70 70),Z378,Z378⟩,(R u36 (R u34 Z1830 34) 36),Z3213,(R Z5112 u90 90)⟩,⟨⟨(R u79 Z746 79),(R Z7640 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2214,Z3434,(R Z5510 u90 90)⟩,⟨Z1191,(R u113 Z2633 113),Z3828,(R Z5966 u68 68)⟩,⟨Z1499,(R u122 (R u113 Z2946 113) 122),Z4856,(R (R Z6737 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z7090 u74 74) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u102 Z1958 102),(R u63 Z3237 63),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u79 Z787 79),(R Z7788 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u36 Z2257 36),Z3538,(R (R (R Z5582 u48 48) u90 90) u112 112)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R u113 Z2743 113),Z3878,(R Z6155 u74 74)⟩,⟨Z1516,Z3018,(R Z4914 u76 76),(R (R Z6801 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u15 Z634 15),(R (R Z7170 u74 74) u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2030,(R u127 Z3260 127),(R (R (R Z5369 u48 48) u86 86) u112 112)⟩,⟨Z1046,Z2347,Z3595,(R (R Z5694 u48 48) u112 112)⟩,⟨Z1392,(R u63 Z2814 63),Z4756,Z6571⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z3095 u58 58),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R (R Z6836 u68 68) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u36 Z159 36),(R (R Z6853 u68 68) u116 116),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u127 (R u79 Z1599 79) 127),(R u122 Z3109 122),(R Z4988 u76 76)⟩,⟨⟨Z679,Z7429,Z679,Z679⟩,(R u102 Z2059 102),(R u63 Z3266 63),(R (R (R Z5399 u48 48) u86 86) u112 112)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z2370 u38 38) u48 48),Z3617,Z5735⟩,⟨Z1398,(R u127 Z2840 127),(R Z4784 u86 86),Z6611⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6946 u70 70) u88 88),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1808,Z3175,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨(R u15 Z731 15),(R (R Z7536 u88 88) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u34 Z2145 34),Z3378,Z5461⟩,⟨Z1167,(R u127 (R u79 Z2447 79) 127),Z3719,(R (R Z5849 u48 48) u112 112)⟩,⟨Z1471,Z2884,(R (R (R Z4822 u48 48) u90 90) u112 112),(R (R Z6719 u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z7028 u70 70) u116 116),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,(R u36 Z1837 36),Z3218,Z5137⟩,⟨⟨(R u79 Z751 79),(R Z7702 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2238,Z3452,(R (R (R Z5528 u48 48) u90 90) u112 112)⟩,⟨Z1202,(R u36 Z2664 36),Z3858,(R Z5996 u68 68)⟩,⟨Z1504,(R u113 Z2956 113),(R (R Z4890 u48 48) u112 112),(R (R (R Z6745 u68 68) u74 74) u116 116)⟩⟩,⟨⟨⟨Z580,(R (R Z7115 u74 74) u116 116),Z580,Z580⟩,(R u102 (R (R Z1976 u70 70) u98 98) 102),(R u63 Z3244 63),(R Z5324 u86 86)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z2291 u76 76) u112 112),Z3563,Z5605⟩,⟨(R (R Z1310 u18 18) u58 58),Z2768,Z3886,Z6242⟩,⟨Z1529,(R u127 Z3049 127),(R (R Z4939 u76 76) u86 86),(R Z6820 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z6866 u68 68) u116 116),Z261,Z261⟩,Z1629,(R u63 Z3127 63),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨Z691,(R (R Z7498 u88 88) u116 116),Z691,Z691⟩,Z2084,(R u63 Z3273 63),(R (R (R Z5412 u48 48) u86 86) u112 112)⟩,⟨Z1079,(R u102 Z2382 102),Z3632,(R (R Z5748 u48 48) u112 112)⟩,⟨Z1406,(R u127 Z2849 127),(R Z4788 u86 86),(R Z6644 u116 116)⟩⟩,⟨⟨⟨Z365,(R (R Z6953 u70 70) u88 88),Z365,Z365⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z3200 u58 58),(R Z5087 u86 86)⟩,⟨⟨(R u15 Z737 15),(R Z7553 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u122 Z2165 122),Z3395,(R (R Z5495 u48 48) u112 112)⟩,⟨(R Z1179 u88 88),(R u113 Z2531 113),Z3742,(R (R Z5859 u48 48) u112 112)⟩,⟨Z1481,(R (R Z2907 u88 88) u116 116),Z4836,(R (R Z6726 u68 68) u70 70)⟩⟩,⟨⟨⟨Z471,(R Z7070 u74 74),Z471,Z471⟩,(R (R Z1896 u33 33) u38 38),(R u122 Z3222 122),Z5147⟩,⟨⟨(R u15 Z759 15),Z7716,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u36 Z2244 36),Z3460,(R Z5540 u90 90)⟩,⟨Z1238,(R u49 Z2719 49),Z3863,(R Z6038 u70 70)⟩,⟨Z1508,(R u122 Z2997 122),(R (R Z4899 u48 48) u112 112),(R Z6784 u68 68)⟩⟩,⟨⟨⟨Z588,(R Z7122 u74 74),Z588,Z588⟩,Z2004,(R u127 Z3250 127),(R (R Z5329 u86 86) u90 90)⟩,⟨(R u84 Z950 84),Z2300,Z3574,(R (R Z5647 u48 48) u112 112)⟩,⟨Z1366,(R Z2779 u38 38),(R (R Z4737 u76 76) u90 90),(R Z6295 u88 88)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u127 Z3057 127),(R (R Z4949 u76 76) u86 86),(R Z6827 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z308 15),(R (R (R Z6887 u70 70) u74 74) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1653 u88 88),(R u127 Z3152 127),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7509 u88 88) u116 116),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,Z2115,(R u127 Z3295 127),(R (R (R Z5427 u48 48) u90 90) u112 112)⟩,⟨Z1090,(R u102 Z2392 102),Z3661,(R (R Z5828 u48 48) u112 112)⟩,⟨(R u84 Z1425 84),Z2859,Z4801,Z6683⟩⟩,⟨⟨⟨Z375,(R Z6973 u70 70),Z375,Z375⟩,(R u36 (R u34 Z1822 34) 36),(R u122 Z3210 122),(R Z5103 u90 90)⟩,⟨⟨(R u79 Z743 79),Z7567,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2191,Z3420,(R (R Z5505 u48 48) u112 112)⟩,⟨Z1185,(R u49 (R u34 Z2547 34) 49),Z3813,(R (R Z5869 u48 48) u112 112)⟩,⟨Z1495,(R u49 Z2932 49),Z4846,(R (R Z6733 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R Z7083 u74 74) u88 88),(R Z481 u2 2),(R Z481 u2 2)⟩,(R (R Z1923 u69 69) u97 97),(R u63 Z3233 63),(R (R Z5179 u48 48) u112 112)⟩,⟨⟨(R u15 Z764 15),(R Z7730 u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u36 Z2251 36),Z3517,(R (R (R Z5573 u48 48) u90 90) u112 112)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u113 Z2733 113),Z3874,(R (R Z6115 u74 74) u88 88)⟩,⟨Z1513,(R u122 (R (R Z3015 u90 90) u114 114) 122),Z4903,(R (R Z6795 u68 68) u88 88)⟩⟩,⟨⟨⟨Z618,(R (R Z7142 u74 74) u116 116),Z618,Z618⟩,Z2027,(R u127 Z3256 127),(R (R (R Z5348 u48 48) u86 86) u112 112)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),Z2343,Z3589,Z5662⟩,⟨Z1382,(R u102 Z2793 102),(R Z4748 u76 76),Z6503⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z3092 u58 58),(R Z4963 u76 76),(R Z6833 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z320 15),(R (R Z6896 u70 70) u74 74),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1657 u88 88),(R u127 Z3163 127),(R (R (R Z5051 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z7519 u88 88) u116 116),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R (R Z2134 u73 73) u97 97),Z3317,(R (R Z5450 u48 48) u112 112)⟩,⟨Z1129,(R u63 (R u15 Z2420 15) 63),Z3686,(R (R Z5839 u48 48) u112 112)⟩,⟨(R (R Z1443 u76 76) u90 90),Z2878,Z4810,(R Z6704 u116 116)⟩⟩,⟨⟨⟨Z379,(R (R Z6989 u70 70) u116 116),Z379,Z379⟩,(R u36 (R u34 Z1831 34) 36),(R u122 Z3214 122),(R Z5114 u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z7657 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2217,Z3436,(R (R (R Z5517 u48 48) u90 90) u112 112)⟩,⟨Z1192,(R u113 Z2634 113),Z3829,(R Z5970 u68 68)⟩,⟨Z1500,(R u122 (R u113 Z2947 113) 122),Z4858,(R (R Z6739 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7091 u74 74) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u102 Z1964 102),(R u63 Z3238 63),(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u79 Z792 79),(R Z7791 u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2258,Z3539,(R (R (R Z5583 u48 48) u90 90) u112 112)⟩,⟨Z1291,(R u113 Z2744 113),Z3879,(R (R Z6159 u74 74) u116 116)⟩,⟨Z1517,(R u63 Z3024 63),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z6802 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z647 79),(R Z7350 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u36 Z2036 36),(R u127 Z3261 127),(R Z5370 u86 86)⟩,⟨Z1048,Z2348,Z3613,(R (R Z5698 u48 48) u112 112)⟩,⟨Z1393,(R u63 Z2815 63),Z4757,(R Z6590 u116 116)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3096,(R (R Z4976 u76 76) u90 90),(R Z6837 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15681 ok15681)
