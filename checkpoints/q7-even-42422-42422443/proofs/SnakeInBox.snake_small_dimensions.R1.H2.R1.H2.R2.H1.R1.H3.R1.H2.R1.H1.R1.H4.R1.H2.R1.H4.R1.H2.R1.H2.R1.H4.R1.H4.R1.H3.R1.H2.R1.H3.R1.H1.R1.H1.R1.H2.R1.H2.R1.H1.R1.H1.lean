import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 1099008059235991656) (lf 57349)) (node (lf 125355399856260) (lf 131956428636184) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523155985) (lf 963875879145537600) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 122610311299164) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 123156242333724) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 9298140883638609985564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 1135024762163740748) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 891802895568650252) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1008905282241593360) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 13422395464) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 141302345474209) (lf 1004384089891045384) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034801) (lf 1062930883168501780) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 98959536521240) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 1117002666804314156) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 14966620240) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 1098997067341004888) (lf 3408175) (lf 3408175)))) (node (node (node (lf 729663413244969092) (lf 3309923) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 1080987068757049408) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 8707529810309797806088) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000833945388945089052676) (lf 123158725419080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154611) (lf 98967723868206) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 7969822179145682452492) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85771907383428) (lf 7896134284241535614992) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953542837) (lf 13825114190) (lf 12953542837) (lf 12953542837)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 93469495066666) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 864791188308672536) (lf 270351) (lf 270351)) (node (lf 57730333810761) (lf 1117024657037197356) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091627) (lf 1004421475568648234) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 909828285167910968) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7084369465202851627036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 9298086864632337252424) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 828737105206640648) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 79169937670160) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 119858847760436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 123159932780628) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980549869) (lf 765702106538917908) (lf 16980549869) (lf 16980549869))) (node (node (lf 31337759285257) (lf 1117015862554853392) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 136353804124246) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1062972117002059788) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 101166076461112) (lf 3440913) (lf 3440913))) (node (node (lf 1269903) (lf 109956263641112) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 123157382529076) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 972886377069412422) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12886327440) (lf 963856087936237596) (lf 12886327440) (lf 12886327440)) (node (lf 135804250415303) (lf 963883575726948428) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 972852293282758664) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035389081661512728588) (lf 109960827043856) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 9298239994716249522262) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 7748461254658811691028) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 360472) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 963870381587218476) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1004423673115541524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 1062960573740580938) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 981897974504865816) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 7896107283534492270646) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952557) (lf 134155384815696) (lf 17248952557) (lf 17248952557)) (node (lf 3162451) (lf 990910671452045392) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 1135043453861691416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418185) (lf 1008919579114192960) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528305913909) (lf 134155384815720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 12214255660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426767385) (lf 1135026961187029068) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980598971) (lf 972867688861466636) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 15034024008) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 891787499385962504) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 891803996690890790) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 113254932512792) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 15033008172) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712141) (lf 118758262431832) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277107) (lf 129753378816104) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 138548935098396) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 109956800544840) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980596) (lf 828752500516913160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86321394720901) (lf 1080977167783411747) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187381) (lf 11677630510) (lf 16443187381) (lf 16443187381)) (node (lf 121510733439179) (lf 8855419053356566134862) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 9002839847275296391180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703364) (lf 9150512881256066826256) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980074677) (lf 131955220676686) (lf 16980074677) (lf 16980074677)) (node (lf 1990819) (lf 122606553497612) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 891810593760657458) (lf 3293443) (lf 3293443))) (node (node (lf 516123) (lf 123157516566552) (lf 516123) (lf 516123)) (node (lf 14564270279) (lf 1008906384169156660) (lf 14564270279) (lf 14564270279)) (node (lf 131957302051044) (lf 1062947375842844722) (lf 131957302051044) (lf 131957302051044)) (node (lf 3473729) (lf 101162049732664) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 7896071240443822080028) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 1080973869248577608) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 7969885227341442498568) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 123154966183952) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 136354475212884) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 909817294615035924) (lf 1056891) (lf 1056891))) (node (node (lf 84628054144109948558278664) (lf 10469212184) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 136354072559706) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 108862657658950) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 123158724673560) (lf 1564823) (lf 1564823)) (node (lf 128656686538890) (lf 123157382594612) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040911023) (lf 1004421477716131914) (lf 16040911023) (lf 16040911023)) (node (lf 3490125) (lf 972886378143219782) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110510650499207) (lf 3473789) (lf 110510650499207) (lf 110510650499207)) (node (lf 131954281660560) (lf 8043708243428550230044) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164759) (lf 1117005965339246668) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641107641) (lf 738671712144621580) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956873) (lf 117657408552976) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 1135030266030424154) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 945837291111841812) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 12482723864) (lf 14698111115) (lf 14698111115)) (node (lf 1867976) (lf 900825483422728236) (lf 1867976) (lf 1867976)) (node (lf 13282196226605860028488) (lf 1062972117538930708) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 120957285662800) (lf 3490079) (lf 3490079))) (node (node (lf 15100813457) (lf 1135020364117164056) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 1117015865104990262) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 1004423677276291154) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 120953259130960) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540220488) (lf 1116998268757901376) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 112434676543674628493180980) (lf 6789032397843495747592) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624500363) (lf 1835043) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 622636) (lf 64324987412501) (lf 64324987412501)) (node (lf 136904298930391) (lf 1117024657037197388) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250171) (lf 1098968478428069900) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 1008916277358034960) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 13825065036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 1004418174752014344) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 1062940782531280934) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832378013) (lf 136347495268376) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575462789254) (lf 117653516222508) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930605) (lf 11006705759) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522869) (lf 9002839861568947552294) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (node (lf 1053937981793255562) (lf 1008901984511967260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133055269986450) (lf 1080973869248512072) (lf 133055269986450) (lf 133055269986450)) (node (lf 8121147447) (lf 945846090828759048) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798154) (lf 131956429054064) (lf 85771571798154) (lf 85771571798154)) (node (lf 12148056213) (lf 100067638165556) (lf 12148056213) (lf 12148056213)) (node (lf 138003407855819) (lf 1117015866715603022) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 945832893065330700) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 1080943082922999824) (lf 5838921751) (lf 5838921751)) (node (lf 16980123805) (lf 14630469716) (lf 16980123805) (lf 16980123805)) (node (lf 7852597349) (lf 122604942393356) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1062947379601047602) (lf 3178761) (lf 3178761))) (node (node (lf 516111) (lf 123157785034776) (lf 516111) (lf 516111)) (node (lf 118760746303624) (lf 864790089602433076) (lf 118760746303624) (lf 118760746303624)) (node (lf 1957999) (lf 1062950674377728056) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 972878681561825336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 7600959364060951412764) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1008926176720928840) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 9002920909869565952008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 6641530507245635469328) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 15033876534) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 1135043453861691476) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 990882087907852308) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107194376) (lf 864776894657298456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1441187619047669792) (lf 136355548954736) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781959) (lf 909808494965243924) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 108862657855558) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 5637767192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928820162635) (lf 1008923976355463220) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722695761) (lf 1062960569982378058) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440975) (lf 972888576092667978) (lf 3440975) (lf 3440975)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 123155771981852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 15033073740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 666609716033650700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 720655664502898824) (lf 138548129792016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 113262583201856) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 1135043460572610680) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1062930883168305172) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 13825064984) (lf 18143888187405) (lf 18143888187405)) (node (lf 1867908) (lf 1080969471201902636) (lf 1867908) (lf 1867908)) (node (lf 7181262891) (lf 122607493218354) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 972892979239518290) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 136347495596056) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 123157785247802) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1099000918718709842) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 1099008059235991632) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 10469605404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226405969936) (lf 9150548936441364922432) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104933028069) (lf 9002641686692668473352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 24740957921293) (lf 98961684070435) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622771) (lf 1835052) (lf 12416622771) (lf 12416622771)) (node (lf 136354476007638) (lf 123159127425102) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732084845) (lf 801717704855011340) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801187861) (lf 1080943082922934288) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758555) (lf 1835084) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 1004423672310235144) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 909820594223661098) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345229) (lf 98961684070424) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 123159932780588) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 129757338697836) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 8707854088174666743850) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 164933992292394) (lf 810733700471226396) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327403610195) (lf 7896134315027861192776) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 1062939681140604936) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 79167790186512) (lf 3154255887) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 12080218164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 123159664312404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 1062926485121794060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 1008923973939544080) (lf 14429642887) (lf 14429642887)) (node (lf 138551351525532) (lf 16912449620) (lf 138551351525532) (lf 138551351525532)) (node (lf 15906676901) (lf 1004421473555382284) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 101166076264504) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 105558753935384) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 9150449850652492824628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 972886377539240006) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 1062950674377801784) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 12953444497) (lf 8855337961075482624028) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215052822) (lf 9150666034429723279432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 74773770665992) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18143082815497) (lf 9664036880) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121517887267174711324) (lf 1080987070233444438) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 115457138689183988937637950) (lf 6789149498030877360148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 963856087935844376) (lf 6107389979) (lf 6107389979)) (node (lf 1581241) (lf 900818886352863276) (lf 1581241) (lf 1581241)) (node (lf 66528037642343) (lf 1004418175557320724) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 945866983428735050) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 131948912148504) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 7600923349557583544374) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242064) (lf 122610042732624) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244369) (lf 990907372917112912) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2885787659) (lf 123156242235408) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 1008923974744850460) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882133) (lf 981902372551442508) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 747687707492532236) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1116971880478507024) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297269) (lf 15033958464) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 115461539487826) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 945837292588253204) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875818004) (lf 1835032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848834) (lf 109956800512044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726059) (lf 122608835395654) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 1098993768806121554) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 1080981565829988376) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 9150666026733141884986) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 122610042863704) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 9003074072938827055186) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 136354475212824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434569) (lf 123158187835456) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867093) (lf 1062970465587028060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 1335340) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 1080987066341130268) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426865737) (lf 123159932780620) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980599027) (lf 909817294078165004) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 7084369458605781860368) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 113263120072776) (lf 136351858475188) (lf 136351858475188)) (node (lf 1153045214564942040) (lf 105014367420424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034753) (lf 9003074038853966594068) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 100059182366744) (lf 10537361557) (lf 10537361557)) (node (lf 113812943986823) (lf 1135017065582231596) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 115459727548498) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 120957285761116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 15033663516) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020456222141603906) (lf 1117015865776078912) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513076) (lf 747687707224096776) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81000834017446539126980612) (lf 1135017068199903304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 1008923978100293710) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553884) (lf 8117396131735627300876) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 98966516703378) (lf 8043708236831480463376) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953542813) (lf 117661569302606) (lf 12953542813) (lf 12953542813)) (node (lf 1892515) (lf 666609717040283660) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1062942981554536490) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 900819985864507416) (lf 778273) (lf 778273)) (node (lf 48933703852041) (lf 1135043453861691436) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091621) (lf 122606955855914) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 8707773031077955321912) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7896026204447548293148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 963880277192114248) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 9002839845076273135624) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 927820693310210064) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 15033860148) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 1117012562409111636) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 801730903557947412) (lf 16980549853) (lf 16980549853))) (node (node (lf 48929945329673) (lf 1135030261064368144) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 138552827412566) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1099000914021089292) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 1062950678135930936) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 927851479636181016) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 927840484922605620) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 122609103142986) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 1062958370958999622) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16107700398) (lf 123155771916316) (lf 16107700398) (lf 16107700398)) (node (lf 119311441649815) (lf 981897974504865868) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 8707854069482969071624) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10035389081661512728584) (lf 9664299024) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 119859250413626) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295962) (lf 9298276023513268551766) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105535) (lf 8117396136133673811988) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 11677319192) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1116992771199516716) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 81370840555540) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522845) (lf 1098989370759610442) (lf 3522845) (lf 3522845))) (node (node (lf 12953329821) (lf 123159127375896) (lf 12953329821) (lf 12953329821)) (node (lf 100344827939109294114947084) (lf 1116992771199696950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663541484) (lf 972892974609006674) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195219) (lf 118754235842640) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 10469343260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388905489) (lf 9150512907644345892928) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 1099008066416705644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624270987) (lf 1335372) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 12482723884) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495457864) (lf 131956428636236) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846315739) (lf 990882087370981388) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 900799095412162576) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 131954818023496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214564909216) (lf 909801897895477256) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 909818395200405542) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345243) (lf 5637505048) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865450695) (lf 136347495530540) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129722712109) (lf 122610043355224) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309875) (lf 134151425392744) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 129204361715851) (lf 810733698323677212) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 963880277192048712) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748852) (lf 891802895300214792) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 702640716170477700) (lf 117658683621460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716973625493) (lf 15033810990) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139091) (lf 9150566958536455831630) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 7969903243938975268876) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237015) (lf 963849490866536464) (lf 1237015) (lf 1237015)) (node (lf 16980074653) (lf 136353267253326) (lf 16980074653) (lf 16980074653)) (node (lf 1089999768121016482) (lf 1004403881369075724) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3318163) (lf 909824992270172210) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 1080963973643681816) (lf 778267) (lf 778267)) (node (lf 13490512009) (lf 8855256909476329340980) (lf 13490512009) (lf 13490512009)) (node (lf 138554573168874) (lf 972882535221231672) (lf 138554573168874) (lf 138554573168874)) (node (lf 3506497) (lf 1062950674377605176) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 1008911880116764700) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 1135017065582329928) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440393833) (lf 8707754990291166740488) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 1080943082922508304) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 138553498501204) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 90169886244884) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107210772) (lf 85764859985944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 16107962480) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004403881905946644) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 945864784405479494) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 1117002666804314136) (lf 1826967) (lf 1826967)) (node (lf 128657491845258) (lf 1080962874132299828) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040714415) (lf 990902975072010314) (lf 16040714415) (lf 16040714415)) (node (lf 3539277) (lf 8707836089169320017990) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107700368) (lf 1008919576698273820) (lf 16107700368) (lf 16107700368)) (node (lf 135804116066455) (lf 1135020364117164108) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 6272559594774731063308) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731940489) (lf 15033565200) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295900) (lf 9150666044325327929434) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056383) (lf 972858889278717972) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 12885426200) (lf 14698373275) (lf 14698373275)) (node (lf 1638532) (lf 105558217064492) (lf 1638532) (lf 1638532)) (node (lf 1925227) (lf 1099000914557960212) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 11006705744) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 117653516222488) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465358) (lf 9150666024534118629430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 115455701016658) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 1098999263142838352) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 102265050841116) (lf 127005338427527) (lf 127005338427527)) (node (lf 12396576851988690042896) (lf 8043744292016778559552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104933028083) (lf 630578719991365640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 1835171) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 13825065004) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043081) (lf 1135039055815114828) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 7969741114352389636108) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 9150485859658302554128) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824107) (lf 688204) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 972852292678778888) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 801734203166572586) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312397) (lf 819754091852234776) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575865442438) (lf 15033073708) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129722466349) (lf 14966620264) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408183) (lf 891803991053746214) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 7084360458003596869660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133055538421906) (lf 1117002666804346952) (lf 133055538421906) (lf 133055538421906)) (node (lf 7986667575) (lf 972867688593031176) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 136354475565176) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443154597) (lf 102266661453876) (lf 16443154597) (lf 16443154597)) (node (lf 138003407855771) (lf 9150666037728258162766) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 972854491232206860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 1116971880478834704) (lf 12282159251) (lf 12282159251)) (node (lf 16980025501) (lf 1835092) (lf 16980025501) (lf 16980025501)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 1098976176620077106) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 1116994970222805016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 7600923348458071916596) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1099000916973879352) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 8707836081472738623544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 900805693018800156) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 9298140907827865796680) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 945830694042075144) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7600842263877932630150) (lf 702640712344371216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 136351656640566) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718491165) (lf 1008926177660452950) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 90169886441492) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 900805692213133336) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320504) (lf 138554572243056) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1062958374717325382) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 117653516156952) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1008926175378751540) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926084153425) (lf 1062972121162809418) (lf 70926084153425) (lf 70926084153425)) (node (lf 3490127) (lf 1062960569982255178) (lf 3490127) (lf 3490127)))) (node (node (node (lf 109960827576454) (lf 3408255) (lf 109960827576454) (lf 109960827576454)) (node (lf 92487031319405306755432466) (lf 1080949679992766492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 131948912214092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 7969660049559096819724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 864770297587662864) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 12885590080) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 1098959680724140052) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 688152) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1116998268757737516) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 105015709827128) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 990907377749033042) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 138546787287064) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 1116994970223018042) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 990910671653404760) (lf 16443662547) (lf 16443662547)) (node (lf 3490133) (lf 8117540285406610391122) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 113260167282716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 9298122889031309770816) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 738671711876186120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 42333143965709) (lf 963875884313002048) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740181) (lf 16107044908) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006221000) (lf 1080977167783460942) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 7305739392490930634764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840614172431630340) (lf 1116971880478769168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16845856939) (lf 16107044940) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 74773770788872) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 93469494870058) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8117288054694580748428) (lf 123157382332440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 131956428636204) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630434348) (lf 134151425392735) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391803) (lf 1062947375842721842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 1351139264859291660) (lf 7896017197248293535772) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972369429) (lf 8043708267617806041160) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 1098968478159634440) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 810727101253746704) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 113261777895476) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1080981565829988436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 1098955282677628940) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429905047) (lf 9298122862643030704144) (lf 14429905047) (lf 14429905047)) (node (lf 138550948823196) (lf 119861129461846) (lf 138550948823196) (lf 138550948823196)) (node (lf 2007269) (lf 990868890211549196) (lf 2007269) (lf 2007269)) (node (lf 3326221) (lf 945857087824085048) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 123158187737112) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 900818886621462580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1004421477447696454) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 1098979471933636664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 16174817455) (lf 9298059818845317169180) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748167) (lf 9298239987019668127816) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 1062924286098538504) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361882121) (lf 98965710602256) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 12482871354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1117015867252473942) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 6789167512429386874900) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 123155771523096) (lf 10537361555) (lf 10537361555)) (node (lf 1581217) (lf 98961684070444) (lf 1581217) (lf 1581217)) (node (lf 66528037642341) (lf 972858889748545556) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 972888581193007178) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 136347495530520) (lf 2214797329) (lf 2214797329)) (node (lf 59929625501773) (lf 1008911881861595190) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323209296) (lf 122610311200848) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3260753) (lf 115455700910160) (lf 3260753) (lf 3260753)))) (node (node (node (lf 5033271307) (lf 1335320) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 8855401011470265925660) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603545) (lf 123159664312396) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615707) (lf 765702106002046988) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 7084360451406527102992) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 131954281152576) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 630578720997998600) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 8707809040083765051412) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875817996) (lf 16107044888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217785703672605851654) (lf 963880277192015916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 111061681037386) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 990910676283916376) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 1117010363385823256) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 900825483691229248) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1062968266563772504) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 8707854113463434182744) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 138553498501144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523123217) (lf 1116998268757835840) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 1062972122370768988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 11677319212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972287513) (lf 1080983764853276748) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599019) (lf 90169349373964) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 9150404794865009737744) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 13422461000) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764448) (lf 90169081061384) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657969217) (lf 765703207124287526) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 109955994976280) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 5637767212) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 122609640702034) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 1062970469345230940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 131951865233436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 9150666030031676768320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863540) (lf 765702105733611528) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 81000834017453136196747268) (lf 5637767203) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622757) (lf 11677564974) (lf 12416622757) (lf 12416622757)) (node (lf 104576584825608357357961242) (lf 8855401038958056620110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347548) (lf 828739304229896204) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966046916740) (lf 1008919575892967440) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123835) (lf 119860592590926) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 1004384090159480844) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 1098971778573565994) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 100060658843672) (lf 221207) (lf 221207)) (node (lf 57729796874249) (lf 1008911881324724270) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063399416036) (lf 972875382422962226) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408193) (lf 972878680488017976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 9150404801462079504412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076821) (lf 981894675970031688) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 891787498379329544) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 79170474541072) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 131953475846196) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 1135026961187029076) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 828752501322219540) (lf 16980484317) (lf 16980484317))) (node (node (lf 48932092846101) (lf 9150666003643397701648) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 15034171482) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 90169886367764) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 1098979475154960440) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 109956800512024) (lf 1826971) (lf 1826971)) (node (lf 128657491869899) (lf 1008919578308886580) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943791) (lf 1004418179181199434) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 1098987168514834502) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143287027277830) (lf 3416479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16107552912) (lf 1080949679992700956) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 123159127375948) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 1062924286098735112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035389081661512712200) (lf 113259361976336) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813337) (lf 15033909306) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135155868) (lf 1080987070501879898) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056439) (lf 891794095449096212) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 12080021528) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 102259682132012) (lf 680003) (lf 680003)) (node (lf 13282196222757368004680) (lf 122605479460884) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408159) (lf 115459727442000) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 1080977167783411736) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285802504204) (lf 9150512902146787754038) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1990771) (lf 1004421478253002834) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 1062968266563715152) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 95667980976156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418129) (lf 963875879145603136) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582389300) (lf 5460866824533992112136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476885643) (lf 688163) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 12885426220) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900403601495359512) (lf 136354475212876) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16846315707) (lf 90169349570572) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 900799095949033488) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909034) (lf 136352864600136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843877) (lf 1004413776705437704) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 91270471614502) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813397) (lf 117653515894808) (lf 10805813397) (lf 10805813397)) (node (lf 963883583378350214) (lf 123159127375916) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129722662957) (lf 120957285687388) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326259) (lf 1099008062457282668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 85767544471580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133055538446547) (lf 981894675969966152) (lf 133055538446547) (lf 133055538446547)) (node (lf 2023543) (lf 909817293809729544) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 123159664943190) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733439131) (lf 9298140911126400680014) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 909804097522712588) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 981863889644453904) (lf 3691192343) (lf 3691192343)) (node (lf 12953493661) (lf 138552290541646) (lf 12953493661) (lf 12953493661)) (node (lf 1876069) (lf 909804096918732812) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 97867541381170) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 1116992771199516696) (lf 188431) (lf 188431)) (node (lf 119310502125705) (lf 9150404814656219037748) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371817700) (lf 1004421476508172344) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522881) (lf 1098979471933440056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 9150449837458353291292) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632852) (lf 1008923977697640520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295481) (lf 9002902895471056437256) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222791) (lf 1116971880478343184) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556749) (lf 1117024657037197396) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056879) (lf 945846091634065428) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252196339615170568) (lf 810733698323546136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564847) (lf 16644833400) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 891794096455729172) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 972886382169751622) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 1135017065582231576) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212746) (lf 1135006070466052148) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855513644349823500462) (lf 1004423676739420234) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359055) (lf 1062958370959196230) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 8855364982673246896156) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 117653516222540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 6789068428839538032652) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805715085) (lf 131951059927056) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1117024664016584816) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 990873288056635412) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 13422362648) (lf 1286173) (lf 1286173)) (node (lf 15302459524) (lf 927847081589604396) (lf 15302459524) (lf 15302459524)) (node (lf 7315742795) (lf 105014501867558) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 129753378816080) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453062800) (lf 119852807913496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644900102929432590) (lf 1008911882130030650) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 122609640210514) (lf 7718199347) (lf 7718199347)) (node (lf 3375445) (lf 129749620686928) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 105563585773596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901283135817486237712) (lf 1008923977160769600) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641320629) (lf 7969624018563054534664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1155085) (lf 1835075) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530132) (lf 688172) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136904298930377) (lf 963883575726997582) (lf 136904298930377) (lf 136904298930377)) (node (lf 9298289549712696230074) (lf 8707610877302113878028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29138736029701) (lf 79170474967056) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550824091) (lf 14362001484) (lf 12550824091) (lf 12550824091)) (node (lf 106994141370981130044981282) (lf 1004421473286946824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 828755800930844714) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 864790088797028376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 123159664312364) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 129753378816063) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 8707755006783841157158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 7379508363183486566428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113170) (lf 1135017065582264392) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130803) (lf 990882087102545928) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771571798148) (lf 702640708586242064) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443154581) (lf 105565196386356) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675210) (lf 9298239990318203011150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 990868890010124300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 1134986279256752144) (lf 14429642899) (lf 14429642899)) (node (lf 105565599989916) (lf 16107044948) (lf 105565599989916) (lf 105565599989916)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 891813892295540792) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 105558217064472) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 1008911881727377460) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3227975) (lf 8707854095871248138296) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 8043681221830785957916) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 1080987069293920328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66527500640313) (lf 972852292208951304) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 7895909104260166680592) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 138550679928886) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043788) (lf 9150566962934502342742) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 974959) (lf 1062939681945911316) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 85767007469592) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 138555109113976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 122605479264276) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 1098987171736354886) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 119852807847960) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 1080987067951743028) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 1099000918181838922) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178833) (lf 8707836091368343273546) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 3441023) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816619602099) (lf 1134992876326518812) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 136347495596108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 8117234002149041668108) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812111379) (lf 79170474704912) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023577) (lf 117660629778496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 105015306608690) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 7969939277134040809492) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 14362001432) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834058006599) (lf 109956263641132) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 122607895871544) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 115459727622226) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 981902372551442456) (lf 1351843) (lf 1351843)) (node (lf 1071978770998051014) (lf 9150548933142830039098) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1004423677678944344) (lf 16443662515) (lf 16443662515)) (node (lf 3539285) (lf 9002984000946279481426) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 10469670940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 1008926176184057920) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 6789068426640514777096) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42334217707533) (lf 109956263641123) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170917) (lf 16643981356) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454570696) (lf 1117005965339295822) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 114852675792889672658419804) (lf 7453313345080875483148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371454885892) (lf 1134986279256686608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 16643981388) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 122604674154504) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 972870989006962730) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 1080962874132037656) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 136354475212844) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824868412175078228012) (lf 134155385208948) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473723) (lf 891813886658396216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 164933992292364) (lf 1008905283046899740) (lf 164933992292364) (lf 164933992292364)) (node (lf 64327672045651) (lf 1008919579651063880) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 828737103596027912) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 819734300642705424) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 12080283700) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1117010363385823316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 8707836057283482812428) (lf 17249050845) (lf 17249050845))) (node (node (lf 963870385950048390) (lf 1008926172962832400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551351476380) (lf 15034138710) (lf 138551351476380) (lf 138551351476380)) (node (lf 16443547813) (lf 122604942589964) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 972878685588357176) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 1080969471201902616) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 1008916279773954100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 108858631249990) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 9003074058645175894072) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (node (lf 16174669969) (lf 927827290380402716) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415315) (lf 9298276015816687157320) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 1098953083654373384) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10035172900632860393480) (lf 102264245534736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1135030265761988694) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 7453313349478921994260) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 1080949679992307736) (lf 10537361547) (lf 10537361547)) (node (lf 2105537) (lf 123157382332460) (lf 2105537) (lf 2105537)) (node (lf 66528037642313) (lf 1004421474092253204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 990902979702521930) (lf 3440925) (lf 3440925))) (node (node (lf 4362346521) (lf 113255335444504) (lf 4362346521) (lf 4362346521)) (node (lf 51132727140365) (lf 8855301946572114755638) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132188991568) (lf 14966128720) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3293521) (lf 1062964968028782672) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2885804043) (lf 15033720856) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 9150548916650155622428) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 1080981565829988428) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 801730903021076492) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 7379508356586416799760) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 136352327729216) (lf 136902151184565) (lf 136902151184565)) (node (lf 141302345474265) (lf 1004379691844468744) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067569) (lf 8117540251321749930004) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164980977407000588) (lf 16643981336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821732469624815622) (lf 123158724673580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 122609103831114) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 118758262505560) (lf 3457325) (lf 3457325))) (node (node (lf 98967120789636) (lf 1135024762163740696) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535523156041) (lf 7600959383852160712768) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 1062972122102333528) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 9003002018643323879512) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1117024657037197336) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 8043708263219759530048) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306044981) (lf 129757338239080) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 12080021548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426865689) (lf 1117012562409111628) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599003) (lf 945846091097194508) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 864770298930003984) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 119860189937736) (lf 136352328261812) (lf 136352328261812)) (node (lf 9445746397716005191840) (lf 122606553464840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050873) (lf 828753601907589158) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361549) (lf 5100634136) (lf 10537361549) (lf 10537361549)) (node (lf 127008023109831) (lf 117653516156972) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 118760074936408) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 1098999266364260444) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 136349911810076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 927851479636213832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498612) (lf 801730902752641032) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 86321394720907) (lf 15033720908) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622741) (lf 113261375242286) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824900700) (lf 8707691942095406694412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 810733704834072708) (lf 8855364976076177129488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840477) (lf 15034073166) (lf 12550840477) (lf 12550840477)) (node (lf 1925283) (lf 90169349496844) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 828760198977355826) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 927841584031383576) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 7084369478396991160372) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135039063399416036) (lf 122607492726834) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440961) (lf 990893079265935416) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 7896044218846057807900) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610133) (lf 123158724771912) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 7748524298456525225992) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 963849490866044944) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 136351522422836) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 131956428636244) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131228) (lf 891802896105521172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 9298239956233342550032) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 131956025983066) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 122606553563156) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 909835987386449990) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 963880277192015896) (lf 1237135) (lf 1237135)) (node (lf 119860593516682) (lf 981883680853753908) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911055) (lf 972888576562495562) (lf 16040911055) (lf 16040911055)) (node (lf 3391821) (lf 945864780378947654) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205143287027277828) (lf 3441021) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131954281660560) (lf 7896134290838605381660) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 1080977167783411788) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 1098953083654569992) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956877) (lf 9664364560) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520860) (lf 1117015867520909402) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 8707754996888236507156) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 12214255640) (lf 12550627467) (lf 12550627467)) (node (lf 15369576581) (lf 123157785034796) (lf 15369576581) (lf 15369576581)) (node (lf 13282196226605860044872) (lf 1062930883168428052) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 118758262374480) (lf 3473695) (lf 3473695))) (node (node (lf 12953329809) (lf 1117005965339246616) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 9298122883533751631926) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 990907373118521426) (lf 7986913395) (lf 7986913395)) (node (lf 3277139) (lf 1098997064119550032) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 123158187900992) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434528969722038816768052) (lf 738667313829609480) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624369291) (lf 688195) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 13422362668) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709622509769) (lf 138553498501196) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846250203) (lf 1062939681409040396) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 8043681215233716191248) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 138551887888456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 945830694914506760) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 91270471811110) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813389) (lf 15032746008) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177416278150) (lf 1117005965339246636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 68727060930637) (lf 122610311790684) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 8707691956389057855526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064422562) (lf 123155771654172) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119861130453138) (lf 123158724706376) (lf 119861130453138) (lf 119861130453138)) (node (lf 8121147479) (lf 90169080938504) (lf 8121147479) (lf 8121147479))) (node (node (lf 79174300680324) (lf 1135024764781297750) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025301) (lf 136351119769646) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139083) (lf 1080987069696573518) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 9002920912068589207564) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838675991) (lf 123154966675472) (lf 5838675991) (lf 5838675991)) (node (lf 16980123829) (lf 14362001492) (lf 16980123829) (lf 16980123829)) (node (lf 7315726437) (lf 1004413776973873164) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 97867541577778) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 102260219002904) (lf 778263) (lf 778263)) (node (lf 14564270217) (lf 7379562419573154644020) (lf 14564270217) (lf 14564270217)) (node (lf 138554573168868) (lf 122607895380024) (lf 138554573168868) (lf 138554573168868)) (node (lf 3547567) (lf 8117513249515194957880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 900805692481929244) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230484) (lf 9298122893429356281928) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528306077785) (lf 7748542312855034740744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706439) (lf 85771570872336) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 12214435894) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995575837) (lf 1135039055815114836) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 972867689398337556) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210760) (lf 819740897712504856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 16913268860) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 990900780679266374) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 113254932774936) (lf 1826959) (lf 1826959)) (node (lf 51132727140427) (lf 8043744285419708792884) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974385) (lf 122609103339594) (lf 1974385) (lf 1974385)) (node (lf 3408207) (lf 1098987168515031110) (lf 3408207) (lf 3408207)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284441139) (lf 981870486714220572) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 119852807913548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284664) (lf 7453151215494289850380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 136349106503696) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542169) (lf 12885524544) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 1135039062526099568) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 81370840432660) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 622616) (lf 15944730714125) (lf 15944730714125)) (node (lf 15302459524) (lf 123158187737132) (lf 15302459524) (lf 15302459524)) (node (lf 7315742763) (lf 122606687911974) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 134151425392720) (lf 3260711) (lf 3260711))) (node (node (lf 319523) (lf 15033073688) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 123157785182266) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 1062964968028889170) (lf 16577896691) (lf 16577896691)) (node (lf 3391829) (lf 134148204068944) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652258) (lf 109961632350236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396716465226540187664) (lf 8855401031261475225664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104664576181) (lf 8117197971152999383048) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42333143932939) (lf 16644333688) (lf 42333143932939) (lf 42333143932939)) (node (lf 1387172460663054356) (lf 14362001452) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 123159866687688) (lf 981897974504915022) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 7453286323483111211020) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 123154966609936) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856947) (lf 14630469708) (lf 16845856947) (lf 16845856947)) (node (lf 1892581) (lf 990866691188293640) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 891806195714146346) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832345237) (lf 98961147199512) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874311) (lf 1117010363385823276) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824881924623630630988) (lf 129753378816095) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473719) (lf 8707836071577133973542) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 810733699934355484) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076883) (lf 927851480038883400) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 90169081135112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 9663873040) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191345281055680184474) (lf 981902372551442516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050869) (lf 76972793921548) (lf 17249050869) (lf 17249050869))) (node (node (lf 12282159239) (lf 8043744265628499492880) (lf 12282159239) (lf 12282159239)) (node (lf 138551351525556) (lf 16643981396) (lf 138551351525556) (lf 138551351525556)) (node (lf 1941733) (lf 972854491702034444) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 909828290805055544) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 927847081589604376) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 8855301945472603127860) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 9003002001051137835064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1008916278163341340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 1117015866312949832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 990866690986868744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 8043483056850111528976) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788972978204) (lf 9298140915524447191126) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 974943) (lf 1098968478964940820) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 927827290380009496) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 123156979630124) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1108016365720617126) (lf 945837291984273428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522841) (lf 111061680914506) (lf 3522841) (lf 3522841))) (node (node (lf 2214830097) (lf 15033008152) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 864791189114060854) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992464) (lf 122609640030288) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3211601) (lf 9003074068540780544074) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 89619862028304) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 8043744272225569259548) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 138546787287116) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 8707529812508821061644) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3422724115) (lf 123154966347792) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 119859653066816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827035) (lf 105015709261880) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8117513229723985657876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 14630469656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47833655336967) (lf 927851479636181036) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726091) (lf 108862657781830) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 1062964971787092050) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 123159664312344) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 9150566947541339553850) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 118754235899992) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 9003002015344788996178) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 50033483997203) (lf 9150566950839874437184) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104664461493) (lf 666607517010395144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42334217805837) (lf 109956800512035) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170901) (lf 16912449580) (lf 12148170901) (lf 12148170901)) (node (lf 136354476007624) (lf 1135020364117213262) (lf 136354476007624) (lf 136354476007624)) (node (lf 14020102025499227619436) (lf 828739302619283468) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 810733704834072708) (lf 927820693713305616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 16912449612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 990885387516477482) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 1116991671687872536) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 138553498501164) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623227781164) (lf 972870984376451114) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506491) (lf 8707755016679445807160) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 9150512912042392404040) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 7969822176946659196936) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 864770297587499024) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1135024762163740756) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 747687708029403156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 1080987065535823888) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 131955757547606) (lf 532543) (lf 532543)) (node (lf 1876133) (lf 1062926485121916940) (lf 1876133) (lf 1876133)) (node (lf 3408145) (lf 990893084097871928) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 1116998268757737496) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 98961684267060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 122608834904134) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 945864778902536262) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174817425) (lf 85767544733724) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748119) (lf 113255335444556) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 945830695518486536) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035389073414974177288) (lf 105562780467216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 12482936890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 9150666042126304673878) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 828743700665794580) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 1116978477548142616) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 864791188308672556) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820872) (lf 990873288258060308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 111061681111114) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 963883575726948376) (lf 4362346513) (lf 4362346513)) (node (lf 59928820162573) (lf 9150449851752004452406) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194349) (lf 129757338239056) (lf 16175194349) (lf 16175194349)) (node (lf 3342673) (lf 1098993765584617552) (lf 3342673) (lf 3342673)))) (node (node (node (lf 5033517067) (lf 963859940924637212) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 9298122869240100470812) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106505241) (lf 1117010363385823308) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255266907) (lf 828752500785348620) (lf 8255266907) (lf 8255266907))) (node (node (lf 10403094675) (lf 810727103401459728) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 138551351017536) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890961569) (lf 666607518017028104) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067521) (lf 8707854076080038838292) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875768844) (lf 16912449560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393167559) (lf 1080973869248479276) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 11006632016) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 1062968270321975384) (lf 3359023) (lf 3359023))) (node (node (lf 125356406513826) (lf 123159932780568) (lf 125356406513826) (lf 125356406513826)) (node (lf 62127843434573) (lf 900825484228100160) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 1099000919121363032) (lf 16309182643) (lf 16309182643)) (node (lf 3539287) (lf 9003074078436385194076) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p30696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3e1a0830e86230d0418844a589de129222bc4f108ad1156278845488b313c422c43ed89e60fb2805c40920150ee61b183b8877b0d8c1de43b786c60eda213c365084d423e27b90d0824713dc091450b89ea142a837c1f7213507f62aa906e83eb07d40fe42138ae2423a066c0cd042541ce2ff9072a0970d848255035806e40d25efc4df17bd0aae01c82aa84af0d3412b41ff83ea07fa116c1f9045908c60fc8230845f07e411744b589ee12d21fbc4fb07ed0fd627d83f487f713ec1fd42d986960b6216ec34b05b90b7e1a582de863f0d2418f421b83ee086a10bc1f7042d08760fb821c846707e411950138112404a140c1fb05010a160fd8284842b07dc10a447589f211d2239c4f908e511c627c847085af0d2c16b42db86960b6a144c1fb05110a0e0fd8282850f07ec143423583f208d2236c4f908d911be27c846e8a0f13d428344bd89ee12f225cc4f7097112de27b84b6897713dc25d450589ea1412281c4f50a05142627a8508a1bf14e482c4ba783f22e9a15bc53d056d080e0fa8202a06713e4819504f83f6413a81cc34b2071437601d901ea1b7065c03a475390ae1d4a10cc55504311d963b281b28ffb205c3fe479590ae1e52808d01104e143663a5884ea1af154c33750d58a6e0dc2869c5a10b4614aa868c1690245433e02c85550725433606680c90041432e85c85e2a1932bb44b682e91599431e0fa802f2136145c80e50c583b205540bc50c382d203040e850c182aa13c485f841d1012202c43888650eb21fe40bc819f08ad1d8e3d78762a17f0564340841d094942f6018836ea177121c23c89f6a17316f42dd852a90ab215c42a50b7a16e25ac1758966a16f0bd41768acaa16b00b403650b3848e08ba858c53f211142be36e86e50d8d42ae2ff90aaa14f429c4be50ad89f219041c28472a157043421850a98e12414c84b852a8ef31e843bc50a795fa0ba456950a5820610ca851d0972135428600b806ca13f10ec1d78d8aa13b13e427a8498a137013410d509989ee13e421650978aa6153c37b427183e609c284ac1030861414e3849052a127151c02185651ce7018c5dcc82d0e6720543994bad85ba04dc0384ba78b06024411949a18b921714295422783e201e4113450b8e2a142a4cfc489189911fe240847f18ad26564ca8147028639b24cacea1028239ca3bac7750e6d264e4d08993132a2e9c17a8bac932b0ba41768bb8932726844cf899305d62652848c6e50db619d2847c1f100fe089a102c1f50409080e29f803d0405423629e86228e9720543a541fd806a07f2102c0350409422e36186248e9b1e843a65089807a4072843c51f0a421a524dfc555137d1bae08c817884271bac373821304ad0fe627a80c707f1421638c8508a10716dc2c885d8a0f31bfc1aa42b783ea0adc83c508180f2028a83fd0670e0e1bda83ec4fb09f20e4a83bc71920ed41ee0a1844702351e1642e8784973f2e7c2c88593191d2e7e5c4858f173d41e601c8202a0ef13d40f5850aa0eb031c0785073821a10d215fc343057d41c602980d1072508660fb8059049e0862837c2c3137d41b604383c6a0d713e409c802102b607423bfc8710efd41a60dd81cd01e11d6e432875aa0cf1a14832c6830a5502d62bd85cc816302c400780b4a0c707dc10c5061810e0f224dfc1f7137d417e0d380e0a0bb055c25347bd89f603443de505b810e0f2a82cc0352039415e0199023004141561a4869120a716ec37b505189ee0d2434986f6a09f17fc0868284a09b17bc29586370c4d412628a90490b39412e2a5804706f919de075806c8ce719dc36e86728fef0664059474f8fee21c43a740a3804a0f7c06d80a2a09320c442e8818a08f1a6c2248610a08b0eac1b5503b805640ea821c56f046e1662820c31903a120d64298834a07f08fc06a85cf04c940f629f8f3ca07703ac05750398c8a04ec16d5037895210ca81ac51b06e1047622080f9023940ce322813b08e1167e01b836c82531d5440b885882471a1c25c407582520044091407380ea0034039459b89ea142a001c3d10005143e2cf850f0b3540c6811811ea05f160c04883c8a04703fc07e81d0a0231e1442e884a8ed740bc3b547bd8b960fe2151c057004100160fd82a32021000e002800320451dce27d83f88e5f1cbc3b947b9902a1ee23d8c85d0f791c7e38f87b0a05f2174412502d8ade15b478c477590ba1dd2815c2a7204940a63d987bea04b0d6418347e783ea4092393c7270fcd409e00280010a8e0dea413c5650e471c8c4135025856207f2100c1f504011e2639387888f671c8c3d942018a7e0802811c56d07750aae0fa82ab03f9408639587768edb217c3b6501f8a760dc23e1c1f503f9049e08081268e571cac3e1501d83ea080280dc53f1d19406642e876aa02f07d410247438a9215922d7c8450e8504e609a8139004116ae2d785190b55405609b813300412f7e3438161097126fe02c821a836306c40d3867d06221a8c4d6c79910e221821abc33f06ad18ae04c80dc8c4b18ac28d8624934326b44df82f305ce26824dfc9ad17be0b944df49ad85e20b8c17789aca02707dc128822ca02304042fa8284a01f05740b083caa01b19540a389daa017100c632500988160ff4492500788120ffc61e5005806e0dc2801d003200a009473450059c36400e01380291c1d) (ReplayFast.packedGroup 6 0x77c89c45f98bfa17e28ecc67d0d45475e04d81d702f5475629d859ea3a71c5487751d18dba11ca8e7c1e90a1547360df84bca3971dcc1fd912587824492151c1d1020e0a8a8e4c16b0d2612e28e3c0c10186008287ed0fd06a947160aa867d061d20560f588148a0f079428351c383d2166a8e0c22122b946fe097862f08ad46f680a802104ee0b6a82bc08503f2415a7dccfb9173e2e6a7dccb9f19de1654645499f933e3ee43299000933f193c32a8fbc88ff11fc50189c908fa27da23fc47f133e336a8ddc55d16a946e62c886a6a36f04ec23a51b58c5e19625b0c12d025e2d82083c10b020e07428d9c5930b1e2e8a3f6c949013e25823abc1dd0dfe0bbc1aa444d889a1fb43fa88090eae12940d28148a3631bfc33d84c722a945ce1a4815f03a1316606785bf22e5244e48991b118b2101c61f51b1880a103c6594913928a24a42018912a2f708c42e1917a928333b44a08407196146be2e580d107f544a61109128a35b063481151ab807604928d4c311234f1e6c3d250f9a1f208ea8d2c5790461468e34081590f320c42893c681224d1bae0ab84c50dd5417e0eb87450ec2417a8b3d16701c1468601580aaa1a343440ba5195a32a0594140519f8a6a188a8cec0410415466e02f814ea32b413c8ca8282a333160411951978cf61a8a899d13302fd46562fe84b88f231e44436514d827611ca886c22122191f468a687d0a32705940e84bf78cfa19ec5fb5191a25605ea3cfc7610f3d44b60aa867d225a05ea8c7c67b077e443c351518da2561a828c5c723103546263948776a30f07948ad5185806e43528c1d02302494606854806ca2ff00c41b5517d8ea61e9c1aa517b8b061dca8bcc551072145de28c85250c4d45d629e81fea2e70e0c1fd4177822605da253c7a1094d45c61ab817b22df1d843d550ed8e1643b28b6c3b30f7941ae054906a82b7056c0ae80208e8f1d1c3e5516b8be642528b4c1d1059e095a8b3c5af0e591f3e40587ce907314ec313473b8e7620e23e6c7cd07d5459631e86f68bf317e437b51638b7209028b0c039202d457e3768256a2bb055433e8310a2b71c5428451598a760dba8abc6ff22ab0d5c351915390461e928a8c1df013a44e28a7c221062145363fd8458a297017c07151498e4620ca8a3c03706d544de3829136a28b1d4c3a05143834e44e28a0c681076a129a89fc35521d6053a89ed01505b944ee34984bca2730d5c87e80e0a26f441c89ac8490bb144ce3ae8753029544c64048758a25f1d6c3b2512d8d4644ae3b1886ca25305643408310a187430c070512782b2129a892c3810a55448e0269062a0bf417c0bd51218a6e0da288fc12f029d447637f8356a23714e40ff511982c212ea88bc5b507d544562aa8390a227070407851118cf6129a887c7a110d5217e33e885f0b6e0884873c83d0efe1e648738240a21b19f435181b110c21dfc120510b82d61a4c25d5109822605e2407c37f07f61bb423945dd82921d5c40745d78bba1b342eb50a7a14e1a8a883c1d9220b1c141ab510389ba1422880c6a30da2176287fc5c10bc543f63a287aaa1db138487650fb86ae08f487cc77d0f5143de41d85daa1eb05540bd50f3810e02ca878c687097521263d68848a1df07a428450ed83ca1422875c7550f5543a60cc8508a1cf069c18850e5883a1292871c359067943862dc8242a1a30394861c5af0ebd430633d84a4a17f07942cd50b78ef21da2859c08901221dca854c04900960742853c4bf0a11428e3948766a1271df411e508581c217643a38848a10716fc1fd5081802a01b283dc5bf0bc541e61bf8472a0bb00bc3e150539c36110471d5047821a17fc1434bad90461a9a43ac1f7215121ce26290c090e30d2c5d6486f873e424a432c1f72145218e013907a90bf1bf4841485d8a66411a315c1d70c55215e27b90c290a713bc85f48458d0a414a421c1f72165205e85b90a6902b13d4842480d867e41e23d7c23721010efe277905c84830d14120422583e208921bec363077d0de61b0837886870d841be42c186860b02105c1ef041508260f78208841b07bc1064243868a090a1ddc36307750c361a0830c848b0d14122427383e609ca1aac33f06a90d4e19f835286a30cfc1a8442586ca10921bdc36106f5108e1b2842288530d9421444a789de129a1f5c4f307d51eb63d787ac8f231ebc3c847578f5e1d5a3a3c7af0e8d06ce40b81b28fe7205c3f94761902e1d823e4c8170f911f4e40b87d28f43205c4064745902e1d123aac8170ea9002e3d0800a8e771e8439d47358f421cd23c6c7a10f191ca640a87288fbb20543ee4739902a1ce23f4c8150fd120ee42288428f0721143c1477d908a1df23f8c8570fe11e3e42b878e8ff7215c3fd482390ca218a405c86510151fbe43287ee8f8f21943e3479b90ca1e6a3bdc8650ef5207e438881e901321c440447cd90e21f323ccc8710f31204e41d8812900f20ec403481190a620423ecc8530fb11f0642987c09007217c40147d790be1f5a40cc85d10311c7642e871c8fc321743f046d990e61b62410c8750db1207e43786d88a2b207c28a481d903a145240dc81b0a29206640c85148ed3208c28a4767904214520d9c76903651cb63b381b280171cb400547298e52002a392c72500151c86390800a8e3b1c74005509b80760dc2185c3410615)) (q (ReplayFast.packedGroup 6 0x4fc763839108a23b2c214800901450e762968ecb07be0e942e8850f0c0615a21bbc4e302c213aa1a1c4e309d6058425e41b1893e18e424b41719daa3b5c2f481710f621cac41883d90ada0d940d887670a923afc16080971d950b0611b8ec1044f091c11841b1913a0e94765417187b215b403d836500ba0ef41f3841d083e0e3c7638547073e010c1a1889d2439025e2b685d1246501161ce80451c36025c734416f8a9201041044097812e3b5205ec313050d025e8c48eca80bb01ec2b6901a808b146c28c852d0a2e008c008800f001a03e470c85e9008a38e4707805d0fd61f843a687791096025c14582911c4e0a1c1848313044e389204bce390bd20474308920310ba05b434b8e331c6a13ac27e8e2f07be17446148c73072e178c71585bf071d01761b28425084e11442508391079638ac716854700f615b41ec8c29114a0ddc8514045a50e01742f480f90a3214b428b8365008a46240b781f3052202f43a587e9023a21441cf80431852025c394416fa3123cb209fc547073e010c1bd40bd909e17a4901860f0c9202f43a487e1252502f642785e90c1e192c3288649008a184434c9203231203e41b2811d023605bc09f81710e4e3cb43c581f304e202f41394171884a109c428845109420dcc94840bda3120c243b880bd0a9201041048515047e15bc11a8f1a817b1ddc16087930f2e1e6c3c183110ade08dc03c8515044a1c942a180bd048501162f480f906ca365c6ca8f310522162413882730ed2213c30892030c1e1bec33e86490c964a4c3f5874d023a046c0b8816f02e604fc351886710d61e540d981b1008a194416047698bd203e43dc87e9084a109c22884a107220f2c7a98f611eda1cbe2a3839f204d16262f480f90f161e143a587e91096218c30786492525017628b852d0bd203e428d851906ca01741458293050a0a1c39787bb0fd620bc212842708a212841c883cb1132151c1cf804306f6158c44f8c29076a1da42c48f6091330c2479a8f531e8e0b0c18983d91e123c5c4528549046e42da397c30905761de4397919d11320b0c7a1822706263c5244cc3091e22089c1898f04844f15bc11b822690a3109422883911e91017628b85e901f20d9494a884b109e21443f0874b084a047408d8451160a05041c8839f00ba3cd414c8898a52b145c29685e901f214641b292030c1e192432892930fd61d3408e811b160a0e9402e889905323ce244ccbbf1132025c00552938bd203e4212842708a212841c892918796126c7bf8f5b1e9a0f64947c39f185146762a4919ca5131cbc3b45287960a0e947424e19a50e4a2470c528d8a8e0e7c2b2528b874a17442b15289960a0e9475d52879f1a38ec7b7918987be0e94614501b87b20eea1cec51b0a2e008c008800d1da60e747c58f7d004600440068f890a3614b428b901b01f20d9471b928705160a441498f2f1e820a1414382c306120c4c7878f2103de01042b7823700f2462411352879c6e17a407c9289084a1fac3f0874d10960474308885d02da1a5c7c184eb09fe3dac1ef80db250e24547a89075071d4a2622883911ea23dac943c3df073230a21cec47708360e741c8845120664a1c7c580f90bd210943f5874d02360a2c14882851e5d0e767a89289073a38da944c9c5250f050c71b51b78c8a46da942c01b0165478e1a483470552478a941c66925030aa4312527f855219a4845527d83b245c293dc0fb0bda109a93cc5350c5149de0a18062a4eb15dc2d652738f5a216a938c2730f1a1da2937c70324db196442d87ad06a901f63818354808b07bc03e8045001549ae019926982060482933c6c324c5499628c85250c41498e15a8624a4c3128c213525f88b60e4292ec011003602ba92dc015015d4966008801b0159495e36285aca4ab146c29285aca4a7128c1de50278086409a928c5470ba20e5c2b1524f80c240a65dc8562a04f0fa41bd400387d2000c8149026a49b151c2b1524b8be610c2924c2b50249491e2f9852aa16f15c485b821296bf0bb417a8b5ea48b147c2d65217845e485c11652438a3e1692920c5350c4214942d2523f8a2e147c2d441298252052a91ec5350d7e18828f0d1e1156148ee2928622a473003400b8124a46f1b04314523586920d3490cc583012208d26b6cd6d06960d3490c8517042d48ce1e88598a463462c2b2522f8ade2062912d22518f548b6006836ca4570d2c1a38816a45315c41dd5223a4462f8a913c01106e14896646848113ad488e17482ed180948860068370a43348646b6521b8a620a4490d521f8e4e1eda90ec7b30e4122f645e82eb117d486e2f59202a4330d2c1a68371001a085261ed009187a100448852178a3e005410e52158aee416a909c3ab2179484600a80aca41f192424f43798a8e0de2906c4a920b5482e0278390a41301fc2b883bc9adb42c46b652078a7648160188370a407193c223860ea40314ec80251ff8be618828fec5770b4947ee61282ed17b947e629e901ca3ef0d241a691ee96c72dcc1748b62a3eb046c86c860ea3e717d414140a580f202928f8c77307250c063348300a3df021411651ed873e151c0218342a3d717b407d8424a3d3040c09251e78a7647961d790bca3c71b0419b51e192ca0ba455a5017805e14f480b51df86960d348eec04d042946fe24091bea3b70d0433e881ea273) (ReplayFast.packedGroup 6 0x73c27a81bd09ee10dc6ae893d0a7647940784d3d894613d427b8b989a3b128c93d477788a60fa427a84f909f6328a102c7770a7621146f683651c1238041028d6500760ad41b7812500ea0e5407981010326369c69e81f31b5e347401291711bf20ea46ee8dbf01b6010c03087310e3a01ec03c8da2a2e338247008daf1a3a08146b28777056a01d40c98d3d108a37b40e784f5037a10dc6ee80f122ab036c49750f789ea13e465c4daf8eee21146f684f509f2479c8138df91b7e10dc87b42058eee21146f6820509ea13e421f8daf1bf2050c68e90271b7e43de2298cb89c131ddc6e7c4f509ee1b0c2714daf8eee081427a84f923ce126468e8669028236ba6d1cda31b9d381e023854b06f51dde6ee8e0921ee34f41e983df1b9e1ddc70350f79c1213dc27d906d1b9e0f448c28e069c13455485b8e0121ee382437486e109ea461470386c70d36332a8aad0f7040a1b8427a86ef22aa45c46fc866d23121204664518989ea13e463d517189ea13e48b1c3af092d455668e8d3d21ee073c0de8ddd01e2036c27a892ea28713e427b842f2132005c290907ca1ef382427c84f721ee35942208ded222b4264889c42f0a36489a87bce09039e13d427c81bd0fd237b421e84391c0237e424b90b707520ebc69e8ddd01e236fc68e80db12460fa44528dce924713e427b84fb124210744914da39a06368a86cc519046542de27a84f703321392813c4f909f6409a829c5172489409e02783ab0719406e06d83e912453afe04a81bd038a13dc08781730336128c21f8a6e9c4f14dc84d4d93802210ba681c4f709f627de0488583079927562fa828691331b0c273486381b60fa4461420590c61a5c10284f509ee138a431c899040a218c27a84f909ee139427189f713aa274420e8ded213242ac3f485f31b4e359470482910666265a4fbc4f509ee139470388a51b9e0f640cc8d3c914b13dc27d83c7078a003c28c83709133081436284f5140908161028e0109ea13dc68189fe8f2f454c34f453d86260cda102c4f5140a226437486e11b26081429c86c6840b364c3cb8d6513ee380427a81bd038a14f41028d3d033622923cbc9f70dd21b846c98797056e1b1a70cc101235527de44c82a51b25046e08d90d90c21227e15486c6913338044fb8899066613d427b895b13fe13144f74899913e27dc7048daf09ea266c14988991ac927de70084f51c3213d427b89fe913f380427a84f7113e27dc7138ebf12b627fc2658a049d7f13d427c861b0c2e426424c8ded1bf210dc4f74e27913e27dc70084f509ee0ccc4ff84f51c332814681c4c313dd27de27a899a913f364c70089f7051614f4681889e9b2b17d43144d03851614f48b049f7851613d44ad8d930a7a081469e817322c23592452c17312b5227e0de81c5033608146c9489d817e458a44cc6e90dc2180436387971b25217642e835490c713d427c89f690bb43dc3d44851a2a61a823f4c4f909ee1fa2422c5f321311fa6081842e8f8b1b140cb84e68a7314e415281fe8f73192484e47978a7245823c9c5390ef30ac48b0477789ee13ec3b7c57707891db627a84f70d8a138a3b4c4d3081a026c0eb86fd228645c23a6c62f025e1c0c17a83550f4e1d4c3fd8855029e11641cf865a8e971bfc33d91548e73016488a46998e1e19d22c4c1b5222515862989202884b01ec1eb925281470fa448f4097812e028a1f3c70f0cda047637685e2814700f4018803b1c35025e04b80a30e7200f40188023008a0da42b085891c5a01ec22085e901f2003436285431c4a15c434c84e909c6064471783d3023a1f143f583bb084a0f9c1f484511c560ea41c9850b248504762208c770e9a04743028c750b561d2624a850a8d3300f40188e2d00f611042f480f909421a6239cc03d006201142b085891c5a01ec22085e901f205b4362854309d2389425085710d33109c3f287c1077a0f4c71745998c9e122a2c4c57724ad1586018803d1a0e1104022800f083638d40b985890b321a641e58bdf0ac2297a34cce35083638b425183d718de1a1c25a45999c6a106c2ba85771c5a12d425183d718dd162671a841b0ac216b42ba85771c5a12d42518c6e8ac30f7471745438af216b2287c579065208ca20fc5790b510e762bb83c8812f03e4018803d0146110471c839d0fca20d404b83df1c5d025e01e80311c7238dc04b85d11c5d025e018803d001e31cc71b85311c7238bc04b85e30e2a31c204bc5bf0b8216ec1e48e2d012e08dc1188e24873b00f40188e391c6e17a4007800d084a109c22884a11c5e0f7c2e88c73073a143c2f185bf083e0f1c716450f8d7a1c54271441f8b7e16f41c98c5f07d238aa1cec4a11c72340c6838e350d36128c63b8e2d215e21141e542c18462147c83142098b060f2a051c031007a38ea022c037006200f401d853b0a6e0d9c02280a320a506c61ef85d10b31028e006800f0046028c0d884411d2106c6006800f0046028c2208f8b1f1a3dbc1ef83a51601028e0518ed282e3127c0d8870f0ded028e70d85190a5a145c73481711daa3b5c28c852d06ca17a476483cb07921284051823705823b0475f8233046207bc2a4804106120c4c11f8ec3041203ec3b790190eda1e24412881b04e6162c304856081470f9c2f48517083e0e7441880a3106d107e1f38825105a028e38f87e10e72))) (q (q (ReplayFast.packedGroup 6 0x13dc5ef4f938a8e15247c9501b866e405e19e815f063d404601b90f2844b01e42b78224a01312a41e54fc78c8a453215fc631057d3afe26e91869cbf058425c4e4783ca141271dc2931c75382670483a5072e391a704cfc70732397a703c057071938160df81b703350f362bd83cc9c0315341c74df980a607426fad009122e1014632493f9bea24fc20489169beb103c2058c8a9be3078406181d09bdb17e41434de989f6031c0e84ddd83ba052a26cc4d9102320443f24cdb89e2336a14aca0308f6336a137c26f0529376e2e1852a9baf164437e85d89bab17d43104dcd810a08ca6e2c7070cd934d627b9192894f131c33d9197236221ac0ce84a69a4b076487a4d1985d60ba45014d1183b2026405d90c321e933f61e883e918cd243e2f582708eef0a446b8443789f213dc88a442f837a071467e9201086e34e4210810f085e373c0cd84211bea05cc27a8a70886f211421b87771b9e37a23bbc90f240234440878421114a34bc3bb8d309a23243c22984f9199a10bc5974437921e344421b845321ed344625f9201108a13d40de81c51a6a10840b9810f085e066c5384d0d81f24982311c5f50c4533f66928cfd0a76479c6e68d81085e243c0e781bd200a03c468683e9114a37146974d0d89ea13ec64c4cfd8a76479c6868421200a33f2686c84523ce344429d8371006e33f46e788a51a323afc6864dcd855610bc27a8b329b8b036c4734dc1855240926aac01106dd348607b85eb2022486a491c3ff164d10be217851b0a7614fc84c8d9d08823612217c42f23ca42f4858909f1b16361422388451b3910be48784f909ee35546e090051246489c2174923924634442208dcf1a41248e45281cf037a34a46be8d8501e2248c6c04dc19b82363c21f8d849b8321146c784491b3935566aa8dbf8566080a6aac03d06de243c1b983b11ad23552493c0db07d21744493490fa16213e427d890e9b670ea46df4daf8566405a6d3c6c10b4d00be017901c9b4700ac075806e9adf00c46da4c85a16232126b5c2f9093135a61528202855b0ab41014d61832a01d26acc4f909f60ea41c54d558dc213d427c86ef0cde12626a9c35905fd353e80c873085370a6c70c4c8589f213ec6424d43810a08c26a0c535246d34060c98d009a57064c03a47bb8e6a1eea692d0dd199919de026802b0ced33ae29b859e999b0aac6a348d789ee13ec83646e9806a352a155c2ab216e1ba23f4c6e90556065446b42b78abe15b48c542ab884234941558d2b1c4e350410286e10dde0adc33787e90ba234c23f4c2b71a8608143288e270de61b842f187e91a6a13e427b8ceb19be10746664d4983e214bc91746e980721ba269ec2ef0f2745f40a546e99ac21e4c6b48d3d1ad61a6c37486e10d8e108469280351a92352e15287c29a9335ac10286e109ea1bbc6a5866f0ca233c269ec4211a4a00d48fc479388421e4c86f8d24994b006c00781208843229421048d789ea13dc27248a987d2381a44cc02d214204923f3c1970f8b0a9c03a476785b6205a210c7c5084242c46cc472b832e13d427b88988843235c21080391af9108646b842100723602390c53f22c100e601c87e688430f642b687c50e42235c3f482050de61b842f18421040a174429784f509f213dc27d90b11af2065c867902709ce35bc68386970a920e942cb91490ac510862e8856d06c614bc27c84f709f6151c1f4805d194a22a4654872b0ece10848588d8480070e5c00147c591ae1f143904d0186b20a9c19e47c589ea13dc3e24c858a92151c487cd6f219e35e246bcd53121e235a492c35904d5243e6aa83d307d213d427d8c6491af354c04a81cf09ea06f46a790271a02355407880db07a6245a3dcd22d07191c8646b87b91ac2354c6b582050dc213d437787211aba19b43278dae8e431c846ac84a3012a073c0de84f71aaa24946428d4f204e340407883a5121d321627b84fb072e0fa461d49259aaa02540e781bd09ee13ec1d483af1a9e3404078901a8e4301ec1b184f909ee41cc6a49099085e07cc290851b01e6005c8f2907d1a02353c6aa802507d2010c39087b3027d1ee646b8095039e13d40de84fb190a1fa469e87b91b4e36fc1d483af01e2249446b8c851a7a1ee46d38dbf1b4610f46d94dbf89ea13e424b4db39bc202540e781bd07520ebc6e080f11a42248e1f480db1245368e46b8c851b4634f26d3c7e90dc21bbc27b866d1b4e36cc2518437198536ce27a8df11b5f110c6644da789ee37fc6f2843d1b4d1ee664288d71a7a1fa43dc8dae921f036c4874daf89ea13dc6d98dff1be210dc6d74db3840a193c6f2843d1b4535966b286510c9e36b26b2cdff0caa36ca69ec7e91aca1fa46e28dd5087a1ba43708dc307ba34f429b86c71ba61a6c63b4d3d9b8602540e784f5037a479469e4827904e21326dbc02d1b6b01340384daf894633026d3c4a3198532166e68e270fd237a410286f30dc213e427b8e0507b2376c2f185d1190a31f420e8c7291af437446b4da3894613dc5984d65812a073c27a84f9037a37146e48dcd1b8610dc65c84531b6a409c69ec0f122aa3432492cdd71a2236dc06d83e91249235e4228095039e06f40e284f71ac2354c0cd8d59094634f46b28a6f086e35748f38d011aaa03c406d88d69acb354c6b088451ab2128c04a84f509ee026466088451ab2) (ReplayFast.packedGroup 6 0x2fa284fc6ff213e443c8ec5365897a138a9b1c4e90a11411e82391b6a6c3011c105510989a24422954c58f23b105fe088817e998b134c26484cf19893f9e7d4864f1f593f8e7d28fe70ca23f8a484c4bd09c907b60c781ec920b043421948cd89b61b1a45fc905119a242417988be919b0bbc17888cc920b2b1c47d82f51175240e954859a917b241445e82f505da240a482c909119a0ba4482535f836a1422664ccc90912121c6234eeb802600740564e559caa3bac7d2535d8936473a122c0bf0489253e4a882eb129d1e5637a86f30dda0b7c0e8879526b71bd43798105255d4d66382835499db33b4500848119b14d5e2a68392a6ab17d41425251818e0fda8fdc3ff14d53f264d582eb13792fae5f591fa9f831c0c9284e499f823f241d283971c913f2673083991f913f0672a8fc1073e3f8a11ac57d04693bae0a08eeaa65715341c54be1825e04b45f0516f93760754525417fa65645bc0bf5353984230241ff8c02a62715ec1e4530b83b24c2a318c63126254d46041808103a14d3e01b80aaa0831bd4379933525ee41029a6c00d001e034a9a5c109062a0a0295cc053071d0dd63178375257211629a4c57d04614d1e04681d083030604059534592b604644cd5343801a00540594cc99992121462b530982764c2416f5341865208ba99fc0330166006c090427b84f64a2a094c2ed02514cf6243870305ea4cca99dc4e123a54ce64d691d89d7302c475c5337802a0e3a99ac57d045d4cce08984cf25491ff63fe87aaa663044c26292a4a65f044c26791329fa70ffc1da8fd282531bec0944a378b262efc0898a368253075424381130c0604a2996c11315790afe0968631057d4cae0ec8354a653148429285cca62713cc84f868126254a960ea92a506a94c9e08981dd09a22034952c7a70f561d4c3b092a4825304b43188128a64b0bbc563532385b60b6409b9062a6431b9c376827f263b4c7416f5301973a4c045c9531f892a470a98ec1bf063d4c6e0898128a63315cc2d3531783ee07ec16c53158afa350a952d2a502954c4e40586d8a62315cc2d44ddb8b8e376a987c6fb0c061962986c6f50de6408c090479385de1e4a985c4cf0e02180c2c786a722a60d527ebc3b51fad1e4e0ee81110f252d8e019812096bf2d7c5b1530983f617fc2955307831202ca982c27905b5054608b81509457157454d41518c1205424a5ca2b1302262c08c894aa60704e42395301890e263a97fc5f30c4d4bf604f8d24a5f719f430186a0a5f318243028b38a58711cc961846ca5ef022411852f5886212f2979c11714394bc6589811715714bae09892ea87db02fc09883eca5cb44ac0bc4bad8df607745d692e4a5df04bc89f52ed8c162b1a975c3fd07d94ba6302860315794b9e3cd8764a5cb0bd440647f3899a045c30586a5089e1fcc43552b5813e4ad21f6c3750c660fb2971cb7d171a0ff45c452b18df6180c95852e1813e044c96a52df899a0f9296ec12f02914b6e089817ca5b3137c88c41298252196296bc313045d4b562ca84d302fa44ac35352d38036005c06952d1891e142a967c13b05bd4b1e098845694e71b1440a4a3fa58e29cc51f52c78222044c5e54a73822e29ca5adc631022621ca516c6df0dda4b1a515cb5b145a28aa5adc11102262d6a966c2fb0cdd3cbe7698f2f1f154b2e7b78ecb05223cb2964c04323da1eee3dd80609e5f0a4479747d1864a0cbc14343ed8fa20fb25f5c2f505d22faa963c4950cd94b162478fc6a58704d421952c1897612d40b28430a57f43ac6ee52bd8c5e116295dc4db09754ae60d683eca56f20348a99196a56b04440be517d808645f492652b3a04604f218ec31d03a14ac626686a6a55f04240e84463818e118a5d6cbad0f494ab62018b8c88c7020c0438de908c60fda955c13b05b93f0e24886749cb7396c7f6839f1f854aa60db8472a54f06dc2cd5227a44e2e7242cc1090f291d566a7816e8cbb041c219419f86260ae20bec17d033a05fa0a8c65d10b21d540a6c151033e0532952c1a502f14a8e94380590b963802950c19906794a7e381913ea53b0c9c05940bd854202f294dc451027944fe0ee913ea43b020c90e5299a08e0b7a94bcab712da044450b5295854a4172949cc730b2231da948c5910b2630d2945c16b063d4a1e02c9062a437015490d52618b22164c58f52579c660e947be4507a312141c05852538a9205bc3b5c76b0ac549460ee835524e6196a231c05708c60e423cac315050d0afe3a9879510aa0afc0a582910cb139de04f8e76a48b08c491bc00f002a01c2919c04d00960b7a908c00d242148be1798a86a44f12045ca521d830e02aa90dc2c90435480e041818701652e065c082f516d1260e1758982a3432a4c8d08a8ea3730c6411951a186ea2a5a8c9c2ed1511462e5448a9d05da25828c4c199016145f65dc8060a2e318147de513383aa44ca516c1171459094e12985cca2c302140575155820a0a128a6cd4f00c1452654d8b1b0b2a2d4a88ac04f071d243e07b890ea207005411844a78dfe129a87bc52f25151d3623e874c836314bc0d850e98dfa46e285dc1e521d121968ef8864852b42ec14a50df81d646826d3c5351b4d343621f8d0c9a430a4469050c38a5e494284fc1592281089611b8224a1330794881507d83b244723f4c10f0fd141b6063908297bf)) (q (ReplayFast.packedGroup 6 0x81c10c884f018637c415380f103a607a48b7841b0fe2090a518cc0f16de26ec5d28bed0226088476047f18fe226c66078b6f180626ec5d28bed013e044c1108e6a8fe30d443d387ab0fe21d84518844b022626c44eb4a3197e22e4a4d8c98f25fa26c2121ca4b06a229ac51887a3017e090a233c6ed08cd30465118c1f16662be41a88b4d12f230443d5533d969a2c6499e897887db287c50b8a0d14360fb45084a5994a229641ff8a4ea75307a483a53a792de04bc58a53a582ae055457153a196422c9456e88531645153e2a78216909321249ac539d95da2c3417a896ca73711ec59e536b8e0a4dfa8b7c305236e1262129c54f04a50896858820d065e4e6c1124d199e2a08dc73f422595320cbc13185cb044a2c249c693a3041a4e7c9ce8d1905fa08349cd8d1905fa4dac10693a3153245bc5a5536b865e089410682630b96031407881e903c216c49b54225a16208929bfc1132549269658e89a515dd1846546896105ea2a72112d3a10c220cbc10686ed26da098c9d1823f018a03c40f4937f15323e549cf8f15044a39fa9d0d0b127414e8e1258262a74318449ced34126da3d0c376820d065e4dfe9bb937e8c231bb4308939c9f2b3e547074f1d9e3a08dc744539f9d0a08dc78d4f95846e38923d7c3df07a23aaa3bac3ff19611846106936d0dda1dd424a86108e5f1cbc7b04775841a4db49a080d51a320bf4131824b1f2908963d7877504494cbe1ef932e9f2b0a9454c8b4b22de0a941539003047e0e5471c83a91f2a018439890191f1205bc7884611a6de0cbc3084fb19f4a38fc1d28fb0a6d74dac584539da6e23462424c84926f14e6e0f4826327270314078537fa6de4e4a882d37f22094e665a88afb05ea25ea9cad377093d4dae9c6936a8e9b07743a6537f90924dfa914c5370b510a5614a8b329fef01fc9144445887611147fb4ef7888e110c21c8ef6a11f423c1ce536b94462d2c89b8af8a6cf04ec24c514d808245329a0c53726214a2602390a29e1f3dcc76884411f0d2fc65f88c7125fa29c268cd36b041a4db49b786ed04b21846182846785320b7a106c20d1a32039c076825f240242c494486f50de600dc37386df0d8e480c0e8861126ee04ac1999285268612fc1949011228e16fc2e78395012a035423383b108ee0dc481a933f0a5a4d9c2188f0f1c524e644844f0f9e1e4e54484c96f163a0bd457744678b7e1b9c1d49357239e119c484461182560ccc9429343228e1bb49a086111b894d0637386df054e0b8419980370d8e4a149a184bf20224a2485891470b7e173c1ca809501aa1bb49c39357076211dc1b890350a5a10c49ca9341273338bc71c939787a238b29cad3411e1f4e5c7878ed51d960f447644f0f804e3c3c0308bb927294e5e02080431e114e569ca8f49249a3daa9cac3d11ebe430c7a34f0f9eda3d4c7878f6107d22c829a0ca1916264d044b75289806e17044278015066602ca68cc5df041b0834802484f8a9e418a3b8c54f049e418a106c61f0a32451c37a86e70de61b7c29b832f06661b1c07380ed26da098c11f85cb20c200dc9a1920303a208348e183b109ca4d5c23384bc841b00dc8a390b107520ccc05980770dea1bcc90181d1250a4d0c8a3930d041a4ddc308c49305f204f2106c61f06664a1428c906106523734197851b0a5a1a5c1458c2526ce0aec218820d1c6e38ac71c8e2d1a3238ba106c61125124e541068ed31d8e3b2c68c8ec8841b0d9402081ef004e4e5c07c87290ee2213c106528983de3e247bb8f611e463e342a4816f06ca15c42f49288a72f009c02081ef1e1e4e541b280f908821ca47c5877102dd4e567a58f651eea34647ac4f0f9eee11047c646119e1a3c247878f111a323c2a106c611041930961828c248c23144c2a586111ea94d9e376938705724aac9b3539385ba205a942c01125094e4616f8304a71f2c0458583ff16054e368058b4aa717187c9c548758dea1b9c37986ed10e94e2e30b90b894af295c6175389914e10244585387860a0a6496746318e060d1431853858b86416c928538388062c429c0c97909122d329b8c61b1b894db6127936b865e098a9a0c1132265269e17589a6a2df45bc11b8f1b0ba23c828b7ce8d0ba23a12852c57d2681401e76781411e793e5602180411f2924168528905200d17fe2ff8904a00f1b0c15c4d198ba233f2612d3670571307e9b5916e913f1b9c36f889e94db2ddc1ff8b7494cb2994204840314b9299653283fd14d92f660aa927c96bf1c142c993710bb126461768bd893072d7c4c1899098333eac522cea707a63e8a4a7c94f14893046089936c8f3b1e743c1889c96e730146058c251822307c5b98c1907fe10747ee494f85ea253a623c013003a02ca4e4c9c918ad295e8038c549393311c52b8c2f267a27225b9cc05184a164c5b94be99a322fa417a89a897032e044c24cc983ba07644a94a03999227244f784831405269617582f513494dfe38285d8a6fb1f1c41f537b83ba0522121c77f048505de0ea8176a6f31c142ea53778dbe1bb49bac61b0cdd4dce38285d526e32124882536d8e064db417a92a4a6df06dc0e380f0a6db1d844d890c512b54dae0ee81d912b54da6263909ea6b719f40aa86a2a5cb1b9c0b1935b063d1a8e97286a2948b2914174895ea6cf4d6c144510f83ba07644af4be99a32) (q (ReplayFast.packedGroup 6 0x178a9eac5370a32003c02290091bdd49c601883ab24e14f4e29f8d90a7a3123c72353cf832e0a7c03a53cd801e01b29e5d3c71852123c63853c9810e02ba9e3c4f118d94f1601992590241204636285aa877313cc27783b8884713bc27885e90845135627784f10bd210f426a881108451356277869b087a13526d1c04f1b454f0e3f08800a78315dc80453bf8102021c3b943b789e613bc2b683b68fbf018439a87de86f313cc2788378877301ec1dc53bd872a45fa6cdd0b11b354eee38a8502a77330c46138c2f276f1c5483d53b58bda09c29d9c56d07794ec60128060a16716fc85991a4987b30f46175219a66a48643b953af89b620529d6c6130c32376a9d5c34b0c761bda104c09104114e8602c93a0a74f18e433753a58e2a16fc28481b907f54e8e46d805f12c94e862aa838ea73f19042395199863646629cac5f9050545760aa915d0f3e475a976c60325d926b62fd85f70ded0c464d68310a71717c42f786f6a6ef075c04c817aa1c31a2418f4dad817e43826d5cdad1b5607423a7c11308f6052c3a78456a6db18dc31a852aa3370d540d687a70ea6466a9b5c5b5080e1762071c1df01c54cf631784810cb54c7e31c90fd86fe41e40e383fa81c743f40714ddd825e18bc38183550f4e1d4c3fd88551bba46fc2208658a57b04bc24092bca61b123c984c37f07614a6606885cb25321ef28cdc1db23351a0e34386830dca124c6e2861925860e1483353058e0e1b1a97ec37f235d176e36a85daa5d7184c6e240678e12178a032c63908e50006033800100c94b6638884950a0549ae9358b04a5770e2c99592b98aa21bda955d2f9255511f629f836e86eb11f41ba52ab958e2cdc3058b54a5471574562529f83ee095a94ccba704ad457e8af82dea50f145c1b7405380a60e32420c1df06ad0dd62da87010aba176c42088470ff61f4c1ba4fdb8b6a3f6a921c517248501be0378049009e0fea938c04f00dd49ae59b855d1669489e01d836a90a31bfc4288756a2df15d42d351698dce1b6c2f1513582763f1c8198a2f25314296388859a9fb71c1489a835287d7069c1f54f1d968a2d3c2658a2284a715f41294e6b832a49aa68cc6872575309631f930484f71a3413d4c118e224c7a5cec68725b12e0632292aa945f155494349b183e649c2233c34d22d1074e2e585bf04c506ce0d981d322fd086636082b883a706cc1d586df08ce470c5ce81d326ee0cbc85882191362205c1948fc71702170499a8a2e970342c49d18a2f852a18c454c49b1843206cc0e986df08ce470c5ce806b00d20cbc07480ef0ee242c41d59377145e2e044d84bf187be0f4474e4b818b7a16ec7e38b81052a40f2517d0b107564ddc13193a3145e26c64d8837097db489c4c749b18a36187c199832913623092517c5c90b8a1b9c36f8fc71702187c1998a2f0d8d2e962a6852a973b177c9a04b818dda4c5c16c82790a55227e008801700e1074e0d9917f113e119c8e78b810b82429415281b3120a097c170805b0dda08649b881d3270e04ac14a8631173a2dbc94f898e9703177c44fc89f22fe06ca5b0d39f1ed92d6e14a8630913f1bb423381b326e24db436f91c32682227c15282e106660cbc9c380eb274628be3769371097e0a543188a2e94cb15ec1e24a2f931e2e6c5178b6f26d62e4a52cd3092065292e0278e00946307744244a1188122d2a4e4c03121a926c6016930c924714dc85e414f829e43ac1a84905809a213a3f8c6e70dda11d40df84b88fdb299452c4467875e06ca112cb4b12462c6210cc0eb036508365118b33098a2d120d9c1b3041a08949b7821904be473c37693710bbe17042de85bb08ce1fb416e88172162280c79e47ed8dda4dc40fb92a30a9e3f1c1949305264611fc99a852b053a392481e8b810c633c747bf4467844a08340d990b10b7a17041d8928726de086412f91cf0dda4dc42ef83330dda0b7440b85c1065228c499a9301048734647a14219844a097c37681b3041a08949b8830504320a9c2e090a505c2473c2df85bd0dea1bcc2d8936f0b12074c19482072546213c7e38df108fe392460f8243139226c210cc6ed0366083411293710b8216f49b783b104be4a1c0e9c467060906ce10682250b7e16f437681d303664ddc10c81e923a6136c078936f2572126c23a90b106d2146c48242198366074c9ca41b383a6083411285df0b8216fc10c81e926764dbc078832904be02dc061884f03650fb67048fdb1f7e0e7c72941b3913e136c25f82e108ee16c4233830509220fb40d98acb15e22bbc57692eb15e90fb61f68a1b14320ff450b421986660cbc60f82e1044a177c44f832914462be425f821883a70ccc11286ed041a074c9bb825f26de11dc2e085bf0b621fc40f491d325a2136c0788329097e02dc061884f05ba18c440b81b315962bf44b58ad715e62bd45ad8af683674e9419f81d906a21eac3b087a102f64e8427981b3274e027c5b087ec8c6328845138a0d142a286c5088a130c622862518ca31097e0ca49bb8817182128c637386df0d8e224c9c547f1a6ee288c57c933d1665074e112825f0bbe170436f82e1113e0a9485284bf0652074c182931f06660a9c5118c1f146208661a887ab0ec22a6458c92fd15c9074e10682250b1217042ef90a50652227c25f82e104be1bd4379936f08ee16fc2d882f908ce) (ReplayFast.packedGroup 6 0xfc425e492188de11b40e386ed07f521360f090749057044c04d8d22900f41dc27884ef182642fc53b88070eb61e9483e480789de13c44fa81ab0346442465b4805813649f2401c33309c920062778b448fc7071c23a47db80260dba3ecc16b22751ed638587b48faf31fc640860318d91ed626d935f1a311a3e28884bc8d17321c3018c888a231a2c347852a89ab16fc3b9448d89e213cc6518711092a43bc61c840b1241122e06383fa888700ec1b744399886102c49544238dda0fbc23a44138026007c0904379a7122282056c0ad216236421b3c247145d02b61bc80ad06ce0ea41b4441187b60f7c1b880371a750de6056836706f20e5c1d291e51a110de61bc90b11aed0de620985d106ce13cc1bc87b50fb210441ef90051a0902b61b380ad082f0dc41b483b780620ec2056cd9b0826174427984f10fb602b428883db09aa378c1d0864f08861044402848a815b1f6c1b380ad074a0e8463440ad882617441b38d9b09e60edc21c8de31b8e426c6ad844108461f8c3eb8411082e0f7c06a8d37033200dc04380ac88730d9c6cd848d088e10e484d8d56891b366c32784130ba214c42468801100e200c3f0882b109a108c2af85130c1e0a2c1018d828a2337cc6f383a1087214423edcd9b082617442798c01074233fc20887db100e123422190b11b1a366c20985d118020e842798cff08220edc3ed880721621234221858706ce35ec27784f109524ee463c909b18c933fe20983df19fe34168588d2699ff0d9c8024c69a426344a600c36721123622209ccdb082642c48c28d2688273004858841298030d9c902441399b6389c20948058fb22012351c5750aee12d2288cdf31bce12349e184228827144466d84131a1e346c04a83671b360dc4890800f18020f4c3518c6901b63412634c4f118d20dfc65c93a9125531a62798c99123e0e746088dc70c9e3272351c3d3001e31a406d86a3073a371c2238d508d4734cc04a84f106fe2cf427784f1275224dc27884dd09b6235449d86d30356068c36784f1118e044c3514c699a26111c67f4c019b361b4c27781a309e2319463d8c6d18f241dc6998c0109b6455c6404c6589e613bc1bf8c6518be318c69984db18d6180c634871118cd34ce6af84471be5346e6cd84f309e20f748908d1b18e231b49868c5e9a37110c2248d5a9a2f15dc2954d0f88260d9c1d8836888270d9c6cd8d0f06e242c489091851c4e479401183a91a4e345c220844922420ea41b38371001e47948c290b109e6346c6828d7701b60de42098d2d8fb21ed268bc4f119fe353406d92c89a1f0d9c6cd8d0f06e2003c01b803d279644841d48d170846346e6938d831b1a0f4c9e08d7a9a2f1f8c3d983791aed343e1b38371006e00f49e583dd1a4d342e1ee8d3e99b742c46cb4c578bbe1bda1bec4f309de01fc2b8837c945b16ac2ccc70b238514461b3839506d10d9e1b385110b3237dc1d193bd1a351f5638585028b3314441ca851b0b3237ac022836a8b330e541b5917f0022346c218839908b636f2288c3a1074a0e5c1ca85170a220dac8bf800d1a12344c92f8d0e8a2301141ca836a86cf14fc2968d9b27a60d9c69685d10b320edc2888d7b03324042288c5111b190ede27983d1076e10443dfc7d70f7d14462e884f307b61a6c20887d70fba20cc41685970a2243da2cccd9b27a616643ea847706ce28b4283c715239e141a516cd9b27a616643ea864f08ee14dc66d8c8b145a315a66dc4f309e2328c66d8cdf8b7e32be38785e2945b366c9e985990faa193c23b8d2d06ce14dc28c84f3145a0eac6458cb10b7e420c2f181c723a1322e3878c678c7219b2516c4f307620dfc8308c6507a2342a3ead3d31b36193c23b8d2d0ba20d9c28b84f309e21f545168c5519b24c246574a2d806e451c1d88c67145a304485287110372079433680ad242218e404391f098cf13cc2788cb3261a337a3ead3d31b36193c23b8d2d0ba214dc27984f10faa4ee463e8c6719163244516931e8fab366c9e983671a5a0f6c1e887b71b9603ac8c447b7810e40ea2ccc5190a6e0d9c69685d10b321edc68980eb0faa0f6c8c48df28fab13cc20893b90faa0eac38f83791b711ede69683670a3a146401b87b7075e0daa037c5bf00dd1ede2e880370f6e0de468483a906d51ede01b84f309de13c43db87b50e4e1f6420883db07a2345c685836b010e41849068c591a1e00842f480f3085116662e8803709e635141bc87b50fb2104420b8d3307b603542cc91891a2d35166a285991a120ea48a34d459a2636e41d591469a6713cc208841707b60f4406a8df31b8e021c82d920d015a378c26e8195198e11046ad4d2d8a7e14dc6cb4813802e04822ccc0eb09af0ebc039448d89e216621b3c5370a7e0d9c2e88d9686cf0d9c29b853f1a5a34cc27984110faa1c7c1bc87db1026201c0b684d709e235dc1d583a91a0a3624327848d0286065c6a24d339b2e0f7c6934d2d8a6e4ee46e8851907be0f6c1e88d3b1a5a0dac0078045201234ca6e8c5371a7e0f741e98e031ba24f541b544d789de365c6c6869b09ad0d9e29b853f09e6365c69385d107be10443ea87db0e3e1ec44038379077235dc6bd8367277214fc27883ab075234146c4864f091a122c0a184391a8a49a46c153b989e64ee21b3c5370a2e00341b3838f186230bc1f793d78e2a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5427e81ae8cb31c5c3f88c148b4b0fd46008772887313c466c8cdd197217cc28d852518f616942c78658835f0d5405686b50e2a1c4438c84290a4a146c2d284dd015a17cc30086d309de06ac0d181af0d9e13c421c87e50cb21e344fc8c1718fa29ec24382f5265d1e3605685d10be643746b18df7087637aa32ccdfb1bde437421d8d66887318942788cbf197a32ec6068c6d13d6163c17a82a91b6110a61aa80ad0be61b7c36e8d1906df1f8c1fd435586aa0dbc599441382222f221c3c5350b490dbe1b7835509e22cba1b7c9210b3606dc0dc880f082642fc83b838706de12fc1aa8a5317fe20146144413815a0e5468b438786aa02b427784ed1242166c8e181b7037206ec496853b10ed0dbe1b789210a050dbe1aa84ef09e232dc8778355070e0dbc9e3438789e224aa1b7c50906aa43bc0dd81b9015a13b4278840d115632ec21c85bf274a0e1c9c591250ee50d5605684ef09e20dbc2098801085243b432c8a7710da136c9d790ef149223544ac840d05ea29ec2df838706a919661b78413100210a43c680ad0c02196437387eb0a1220540da885b097217cc218801f1a35216e36b84ef034606bc36784f107e64c6c4fa47eb88521b0c0564659885202b4361836f0826200432485030a1206e41fd83a909350fce27784f118260bd44fa4355885220041b780ad09de13b427883551826226c26d87b507e60f0428485ef0a5606e42a883fa86ab1b5c20986cf015a18041b7880108521e3432c885b0f5a068c1aa478d89de13c423b84870a06136c4fa4429882619241b780ad09da13c43128d050c4217c42f784290f1a1bdc1a3834b18362f9c175887e8f1b13c4214836f100213bc66b909914fe320468284130c9202b431285bf263227f408982b5105510a605684130c92341431085ef0be617c42f28dd50c4a0a2c400836f0c021b5c36984ef0d9e13c443c909910fa21b426688a10b7e4c6453d858f081a1a746f78da911aa219c07d91c310aa10a423b89590cb21fac176878d2769228684c86d709da1b3c27886f720a20d1c1a581bb148e2924521859b25f60bac23b888190ce2154987487d815a104c3248d050c4217bc2f985f10bca3754312828b09de13b4278887d0dee35b467c8cf501f610a43f5878d04e20af443fc2a919ed21f643e85bf1a0a4c64056836f0c021b4c0d581a30d9e0fbc27889f90b1e336a43ec36f015a180436981ab03461b3c27883ef13a521e61b784ef09e22cea436c4f114c121462f885f31cbd20ae0568d6707be480469148079a16380a3f8c7f110da1eb41ab4413882620061b784f116791fc635084cd18f5104e1b780ad0c021b4c27781ab03461b3c2788d090826166c83b8503217e470c0dc81bb097e1f943f8880713ea304c53b893719ae186c63c8bcf013605fe177817e8fe312fc1b780ad0c021b4c0d586cf09e2136c41587f113a62564463918d23ad1fc61b780ad0c021b4c0d581a30d9e13c43f8887f14c2292446a840d10a229ec51d85bf21061854400482b815a13b42788c81115e24ec2068ce10b7e420c9c588018ee60e0468985e28fe318041f747e599aa27ec53e84db07de338a209c4ef09e2125466a89fb213231fc53e84cf0226104c26d85091abe06d48b58122882713c453e89fb0c021b3c67192e1172d0fce34384db0dee06ec284437d8c72124c83c436f86fa0dbc40043878a6a178a1b7c36f03720e1c056437d86de06e4056837d070f1f942cd437d86de0df41c3841308ba0fcc1fa84a90782190431c81cd09da02b49c587f10a7633fa3f8c5c30fe220aa32bc35524e6195a415c0ad0a7631923f8c8b3090e21f22e1c0ad1be60f749008d3688270df41b7838707e60fd41e086410c72073427680ad2716031c68286210a562f7c453887910fa22042098eeb1055108e6178911081a31521f9c6e508ca30021c3c0c7039a071c27686f708460e1c1bf83f31a0a1442211c47509620fd21f9c8a71142102c43c43b98a7618821bec6ed06de071c1f98475015a17cc23985c30b8e031c1be848f07710df658c85bf1a0a376c458840d10f10dbe1b7837d092634221bec7f1174a0df41b7849f06fe0fdc1fd84231a1f004c28e8370884702b468784230be6346e29d8dda9a1f1a1c05681bf08be1b0c25c47f1974a0df41b780ad1a12124c1bf8625235e0fdc84183fb23ce14ec80286210be61fc421184eb26de0cb413345298a3a14a43104c4391d610345a54ba586de248605687e5891e345a3edc2a120710fbe268918d22110ee629d87da86fb0dbc277837d1a1106160c2812086fb123c5a2436f815a13bc2788c431a1e1bb42e185bf0b960dbc2f285f50be62484238837f07de06dc2cd8c5119ca27fc20484851b8e378c6d280fb08521f943e0837d0772367c6a18d3686df1bb42e180ad25860dfc29d836f00262e9268cc37f1a2f14ec1b44d138a6a345a621cc431a1f0fec1bf8d099a0a0da267fc5f3095214ac28188a6988702b429d80ad188617cc2e185c719fe14aa682c53b0159310e3768c43124133fe009837090ef21dc2918cff0dda376c215847099ff144437b87730c7a0f04295480583561b3c4024c878dbe1b7487e45238a42148c1c38c64876f0edc1b8416582ca0082632cddb07ea0fec1e081c7273e14aa621c6e707de30e68e684708fb71f6c2954c018382) (ReplayFast.packedGroup 6 0x1b3c3d78fd107b23aca367cfe51d7a0f4c7ea430d81d21a8436781d1061a0b8418383270da61b5c3a48479090e27f23a4ccbf090227ca36bc6d7165e12044dc89af13da4da44ee46eb876a129a36bc479090e180c4fa8fd713bd1b4e35086cf16e61b4c36b86eb23b2454c1a946eb99c611ec504430d84c61a843678c19133e205c5b990150126087c123822905b209b436986d716aa2fdc18646d797ea11ec4d9430da6720c32369cc9d19a2330c84f8bf28d9f1b4c36786d7172212044c546d78b26165466746d3a3662e842ca8cf28d9f11e424389fd0b2a2632350c6a10d9e31fc23d89da8d9f11e424389d28d432744636848118e91a2e3eb841d0d15196612b82628caf07e494f462ba06626fa2e1cfc7145e2e022cec34b02664abc291c63b05b5141613b82d6857b0af455845018a92158a138c34f1305082e2b7859c800f152415e8565104a40643c2820b000e09c2279d0b11b1d13b60f880790e3911f601e847c89c307bc94444a5880e2e32246c015279911b62f48426889b14dc8fe41af947e25ea0d5c4c50dd644c442941a3836e068c57786ff0e0613cc58c8b1f163a2c0458981ab092212920d5c1b703462bbc58c87050a162c6a0d1cb131632068c58f844d035e2c743808b1b08da2c040d5848c835f2c640d18b1f035e2c4c248849516021296252844da1da28620d1c6fd1636097c47181a303b625ba0d1c6fd16362c642368b011626238c2708b15094a28641968b131572182c37e8b1b08da2c040d58b190d9206dc0d184bf09ba2c5c4b7841d25e2017c22644e18df62c7458c8491035d11b658c84ed162a06dc2798aef0e922c7440a8b130df611b458f84e1143113ce382870316362c643a48b1c89db06dc9688b1888db06dc2368b1716321d2458e93af0df62c7a252cb15035611b458b86f9036e142426d8b1f0dfa1bfc58d8aef091b096c4b78aa502260754095825f11c6017c05c8a9102924514315446d8df206dc09584c502ae104423b859b163110a631c846c88231b2c364841d08ae12941f7c80b0ff106be37c92a6835712144b741a38df214220b4c34d0b921bda056c4f3015a06bc2778b24815b10a42468411035e02b40b481e521da42640b088510c4a1b6c25d86210a32418415a819a82d310a42088169015a068c38586870a1206d425c85f30a760dc468b8011091e10c20d1c41102d206bc05686010da613cc0d581a30d9e13c41f7448d82d210440d784f309e212442468c60885305a420881af015a180436984f30356068c36784f109ba136c1f7cd17091e148a0b4c411015a0fbc0b483f38d4214ec2828503036a1c448ff842882d310441f786b5035e13cc27881690cb2299a0b4c0ad0a7610441f78371001e06bc1f9859b02d21b7436d85250be60f2461c43f3815a14ec20883ef06e200c4009800f1a2e480425f90dd0d6a1a840d786010da613cc27681ab03461b3c0da81b7037607a428090ad0cae1b5c1f985c28daf14441ce84bd0be648f429586390ae61bda32bc957118627a44e7809b06a90fbe056853b035e13cc27786572402318c1b890dd00620fbc35f83f313c10fbe056853b0d9e068c0d584ef09e61b4c0d7841109e232841b8803121ba345c63192010c0232b41f790a525a2278492083f287df27840f28a6907de325a32bc4f3035e13bc2089077180e02b430086d303461b3c28189e10e221c543858cab1952195c656465988221a840d780ad0c021b4c27981ab03461b3c27886588d6b137472345c38b862972350c70b09b6140a32ccc95194e0fbc4ef45c398d6273c1f78c5e8a47325465389df07de299a214c4b90db6140a0b4c59b0a0a429435a862082cb05a40b24411835e13cc59343f390560fcc1ef8cfb028634da1f9cdfb0286347a1bcc4110bc50d568c886a0835f02b429d83f306aa196464385c3085206bc36f85230dae0de429583c10ee6031c211c93f08451b5e1aa81af082202b232ccd0509e2170c4568429035e0d5436f80ad18f6104466c840d081224e462680c72395104638787090c410fce2e18b19015a0d5433281af08221ad41f9441186aa06bc056853b200a104431086b3100d195e17a86570f2e01f22e1c3550e161c442e1442989de10a45a24657815a180436b81a30d9e174432b442986aa1c2c21486490b8706bc1f980ac88530d542e1835508521b7c05684ef19ce1994387931f19ca31442048c828b8713bc3888b48885313bc2788cd30e2233521f9cd050c410dbe0f48504835f0d541b787190e2206bc21483f288731a848a9807c87e713c42778cd5182627d41f984f109de10e42438cb6887302b430086d703461b3c936436f835e02b42f9851b06aa1b7c36e84ef09e2334c1b7837f18a210e423889ff0b8613bc660848518d1170e277805b00be24f4802936e887306bc27783550dba1b7c05685f309e2334c3c6836e835f02b42f983550db61b7427881af0972397c0df86590fc610e423885c3197229e42678de7087643746af443986aa1b6c36f80ad0be606bc25c81c108720fea3f1c65906aa1b6c36f80ad0be606bc25c81bf03820fec36e84f118f611c43c6c37f0cca127a32cc3550db61b7c05685f3035e12e40da81c107f6141421cc3a91a2d06be1aa80ad0d6a1b4c0d186cf09e210a40d786590872199424c465999ba32e43008658835f)) (q (ReplayFast.packedGroup 6 0x412a236c4f709f21ddc8398d8480134ecc004846c9a0b15bc8244cff8aba289a67dcdab1a2a05046ae4cdb99b6326267cc12f13dd33de05d85b50b22421265dc00f00360492602c1dd19750f5e1eb84f5163126d6973914e8faf1f5c60289b505e62ec2647cc83191e130c63847779a8e1ddc6ce4cf38a4a146c2d44ce58d8216aa1ebccf3114a33941eb83cf230a34c2672cce51b860f748c28d2e99eb003492d4cf3914a339667283db07aa370a672cdd3079e377a3e9c7d30bc5338e1b58369001a145c1c7465d8b9613ec1a6865c99c3136c87747db85521f6a552c86b0f42219c3fd8aa499bb0ffc7ed4c578bc2315a66dc407198d335e015918099ab187430a852a99a725e45a684871665334612f8816998728bc7e3446385260504231479fa3821e7c87a4cbf9e2608dc7984cbd846e3e3265dc12f1a7932de24092ee8f3b08843ce91c0995b015c6fc4cab8136417a654c09922711f360ad819a8e7b02ec0ef809d22a20ed4366c0e10d9a1f3439e4b5f8b6a2d7a653c043214532860678020993b1bfc2ca92b6992f101c4754c95a0c2146480242458efe16e41224181810606021f5c4c70b6a0faa645c6fd0b1e465a640c2b327422e0263fc6ed0dbe19ba2ecc11705de11ec09792bf06a115a62c983e526fa17622b3c03b23d114362b4850d0acd18ce01392768a9b153495c43ef87de18ca00fc01f0026049263ec9d7195d31ee36e91c298f339e411b8f0498eb03dc2f589b0829f07740a74c6d92220c12634c63909261a62530c1c314c1319624c83b082a3121c0a8442f9ada10ba61ecdf5187920161258c3884fb058c13e45058bf62012099c1330a09318e31a92ea98c302b46bf4c559a1e43323f9c4850fe50afe17382be82a30bcc0a84c51813e4b5252bd38d14ad31369c2848a929f0d3c4a7417f83ba05fa61cc57d208130be17a8fc098370e7c9644445888e111260cc0c70ee50c4633e86ff23b20c448ab4c1783b2455a609c9110931303676a828d1e61301e06a826a9803438419a4bff9e5a3ce41468eca97ef06cc19a48538e2214221f7c3ef10a50efe1da83be97eb1bf42c8869e8f9f1bf43e745c58b8a095a353ca770ce618ec17f46a58d4e1b243524bf3844216dc87385d484fb09f418f4be788b61ce25eec70f21952f3e1238262976f197c33286f697571bb436f866c8a9718dc2ab44e18a9613825d2c4bd096e1a1c2754ba1990e41ea42ec70510b9230e20683ff118529de387866c8c6718cc53b4b978d7e16b25c8d3a7092e19ca5b9c3e91ebd2cee3839374964b3e5471c4acb8c760b7255ac0b9225e4dda552c41d08ae06948604a7f813e05ea440c8812561171e0ab84c90b8d0c460ce8310896b12d40da8a7d8db6142253dc1dd26b129e638182f526fd29de20e92c694d316448ab47d38b0e455a1f5c7d30f420ffc1da83eb2221299e8d391c494c3071437b4a5d8c760b6252cc54b26c1292e2c98fd294930b2c10d47cf8b2247621dfd1170f9e0efa523c1b904ad290e2df83f48d73124c64544b18dee12c445946ad8d721ab437b4a3b8c3a19ca504c275060d281e357905293ff154431c920a93fb16fc52549fb83d242924fcc2ef05ca2b2a4c5c385248e262a4fac5730aea1bda4f9c2f3156927b620683ff11c927ae3228a5893d317cc314431d859e0c724aeca3f12ba04644ce49df8e0e19d2315c7bd0c55277628c923a93b72444086903293671c4485f499f933e26cc17482e5176d275e37686df0ce9274e30986190a5526f67be86511f010bee38982fa93732d441798ac49367267417189bc935f3fc46908f9a93574bc44b7499f975626ac1778bdc931b154431c8392931718e4238498388022c9a4acc0c701820f22139c5eb04e5255e7a0864f1e8924f674681731da524ee4df82569273304403649378b7e4d5a022c36b008a0da226ac0c709a924b638884912385001e2f5828f000d248654788d900be2582488c645259d2356348831e8c5718ac86748c78afe12bc1e545838122160c11848b3935a10ca458c53b0c5122be14592aa8567411c81c41cd845a032c90c41c98a32149431441bb8376080c6c341bb9b0e07240e686e30376070c1a586f1068e0acc1528dab0ce2205a217c42f271522b627c9164915717e414445c7813e49f2231c5e901f247d21fcc24d20c506860f4808707f21b7c37a85c708c6470a072cbeb140d037e06f81a101c9176e38087a70f52215441d85db0cb5229e50089d707fe278a450c6ff02ae132c93e489b8c7e0b7416f8279060d21fe8838155235121f624a907690f312fc40a48778dfa4aa211ec09f0b2a08f2436c5170a4218a242dc217042a147c881465d81a226b432e482b845a02249a348078c3619ca17dc2fb0c7619d2402c4ab085920063f2830c8fe34ba456447eb95720bcc58e47e5875e45fa3f1c19710291f5e3eb932513b51f5e17882f5132d1ebe2bb83ca8f1b07746ee4749936a2f5c1728bb08daf4acc0e8468b8a4e14742d6430d8d6a07942cd86dd00621a2c186427184e22a32369cb1d0aba2c6a345d17f06e20eac28d92c2861b473c87685ab22fe0eac8bf803103ca166c37186df0dba1be47239077239e1ad485290ed09ea122c03484bf076e42c429d85190a3614740ad83c5085a03ac18686cf1efe1b4c7c0868b1ee11b4e9498b848d9f) (ReplayFast.packedGroup 6 0x303c4dd847b1829018e6a780629a732a948cb4bdb97b634e46114d838a6e150a6c0c5c11a1e0d342d18d029aff274c63f46918d2214aa6bec34d0a9a41c24cac9951c1a051470a4d7b8eda35e608384309aef1af42104d75932a38425f1cea10c9e3a925ebcbe305da2f5a6b8c54d071d359e71e8fa9073e3e726b2cee31f6e11047d74d638c8618fc2954d6182ca12ea6afc7071a1e19840b489d29abb4974057813d0ee915fe2bf84209ab7407c3394d598cc2199c2104d578c8e10826a8c5790a55353600d813c9a8f3a240a28e68829b121c08b814c9a0f1b840c681831a0d351618c81d09a7f1abc35d84209a7b198c33584209a77350c28c90588bfb17f434a4d3985da26ea235c05708d534de04480d29a6741942d640078ca214c400346ad904e1ab42d64b3b8dca2cea055c083015529262a98a488bf3081c6b685f905a2209c2954d31a77e433a697c083260d34a622f8d289a5b191409d8775237934a65d284e49a4f086c0ad901503a1348e37286db0cdd144e289856297d72fac7654d1f87d2346609f8d159a5a105248dc91b122a180c48e4d07827a07425cbc535172d340e9b684f499fb00dc0574cfb8dee14aa66bc3971ea533360208549249d32b63ba80ae93d33a343288e9091a303b407381d0917714ec4f448b5995a234445d811911692346089811711a132b646288ff0222234a646ce8f0a5e3a32642d0670d8d302e082813c97d70a4c7b740e597d63f240724be598160ba45f24a618e2a1272237c13908dd20762fc82848f832ef45e2840317a912ce2598a608e4f17a468640098a6615b41b184a30bd2207428a87c10e4e0022633cf6902e63a1262dce811ea608dc78b4c579e3e3a2c11b8f8497cf059c0b1802088d711ac8bc4be385d20bd45f14bb783c219c25c1c3a917cd2dfe30184d10d492dd662a825693eb091c2c1405580aa01440e847438a621d0a238c291121d04d62388135024927c6016843a93b7034484149ad811a07424ccc63b2599249e4938b7f16ea163c5c14927a52230c42ca8c5a91af0f241e3857f0971072629a9279039217bc2f888630b4d22ce31c84930ce922ae322813b226a276c01091c702ce0742452c8a51156051c0a18ec4915738a40a28e1a914b401c71940a3814632b2432c0a319ad1536051854c90c7028c62b484581462eda415c0a32729209e05189f48963028c2584803814622ca356c0a30d590c76051831c8daf028c36b47e98146460a3efc0a310551ee605188aa82d3028c0b4459d814616723bbc0a31bd91dd605193508edb028c4d646f781464e2a379c0a325751bbe05193aa8dd3028c6f84171814605c22fcc0a30bf10a8e05182a28dc3028c8d64671814645ca307c0a320ad041e051810688cf028c23344fb814642a227cc0a3212d13de051886489eb028c83f44f38146415221dc0a3206110de05190228843028c37b41d1814607421aac1550cfa0d521ebc97927362cca155c39907d2010c3ef8414840b028c656838e839f14c4413860e837b1c442488c668363174482140bd8bea02f2051c1bd006243543708cfb0dde073c33680a3040a06c41558de10c9e2b1c1eb84f309ea13dc40184e2855706c43708cfb0dde073c336820509ea13ec15585d11c16193c3ba8c8c855706c43708cfb0dde073c33686f30bc613d427c8cec8363073c0de8205190a1bcc37085e3204e33ec27b84fb086e37fc6dd8de51bfa37641b085e90ba233f46e48d0311ae0f146d08d390ad608dc0d841cf8fca06f20e2c02b01d6420405741b19a9220c40d841bd85560b840e286e109ea13e437781bd0ce2362a0dec1c51a0e0aac1eb84f3039e06f427d8421028236cc85b88a51af234a40788d7d10c63602210c1c51a8e07141eb84f3021e108485b8d288557071437981cf0dc206f427d82ab0876341c6948db3114a08146bc8d7d0dd236646c080f10bc6249a374c3d70eda13ca155c2ab038a362a21dc3d7216e13ca155c2ab038a341a155c6e905561dda157c35906090aae3dc82ab0dc21bbc21d8ccd055e19b221dc43b028625ca21dc2ab038a367442282af1b0a10ec66647b98dc21bbc300866c8557071437086ef0cda21146c282ab028610ec05189988dd307146ba46718cea0a520e2ccfb0ce213d427c86e90fd2126414a8d5d038a37fc68a8027040a14c46b2886f13e236ec22091431bc91ba667d86710dc21bbc33746718dd214e437981cf0dc206f42f180f1124900f601e90d488db148431341f580ee08c2051c0a30516446c051867105161bcc0e786e1037a178c49281f5252a03c2051c28b07ae13cc86d8d1919f611b43dc8d9d1a8e08140518d8108820e5c27d88a5186e0fa46be40a388820f5c27981cf037a13ec85b83af114a34a46838d8101e2028c6be47b99a3213e427d8d791ab20ea428b87b89a33362c67d86e10dde19b43bb4cfb87ae373c279472b93ba369a155c3d709e60aac66684211ac234a2338c6710e5635d2229c43b0736114a051c0db014519c6338872b8516080a338c67107ae13cc39586c3051633341468d710bea22c2395cd9d0526351a338c2e10dde1b84395866f213a0b84377872b0dc2362c338877789ea13e414a472b87ae1cac279445388a61ddc90f91ea83970b945ed41c5839e072c0de81c519f5342e006821a9a130cc4135477788a6))) (q (q (ReplayFast.packedGroup 6 0x3a047a88e2b1e8e14bc01283630ada01ec6a78f2903e63334784830505760c1c6e0828b054e37cc7aa8ec7067217ac48780f706121e2c4d887290a8200fc83141f58b064dbc66b80d5060a07d47418e0f1d0a3a34155c3d11a3d07d615d83610b061b8c06a82ab17e2353c02180250a5e151c1838dc105160a9c6f9833906123a741ef805d1e563b247b181f3121e03dc63a878b0ad607d43944e9d8b063d5c2b68d4f1e5a0c1c6e0828b054e37cc7b78ecb06720c2463a4e9785563f445f8cf6b1fee3d7a155ce2d1fee38ba011c23126de42c412e825f0dba1b8c384870f19ae173c06a802305563e2462d8b2517e20b6c747802522fa14b42988dd51f192fc68588e96855742c47a1936f0555008e118936f2162097412f86dd0dc61c243878cd70b9e03545f88c5b164a3a5c16d8e99191a3a348be80232006040414f81249d3308dc0128fcd1e413a5e3878ebc940f0a7c5034bf1a6de42c406a858317e20aae6a787668007000c1e882aa9a9f0c4c6a787de97e338a479c8bf11c163a7474d8ea5191a000c8be4e0ba00e3cd2118d0b104ba097c3878cd700623a6470582310b063e2474983af1d7a0c1c31882bb1a43370415382991daa3e346908f308463382c74c825d04be1b8c387871519ae173c74b89af060a08c41d78eeb1f9526be07480ef01aa0c1c1828231075e3f1c1d782bb216235146e082a705320b244d782951faa1b3c4548f96935f3fb47b389af1de1382e74c803101d203bc858825d04be1b8c38787152046382c62d8f9f102e3e8c6a283af02760a547e54e0b9d3200c4858825d04be41b436e870f0e2a335c2e78e0b16c2090c40b93171d5a0ebc7e38eae9d5b1c3c36e825f1b69382e07480ef21621b8c06a8d45037e382c1d78ead02763f5c757c2951faa3ecc1f4897116560bd45784ead902e36cc7d58a451f1d382e37180311c153a6607480ef0e2a1c3c371906d04be09742e790291d2e160c74c8eab806242c46a2804b060a01c409d83af052a3d3274bc25d0e1e1c5401890b119ae3a5a74cc0d50b9e097412f86e30e1e1c548368cd701de03a48148f19006242c418382a705320aa47378d451d2f3a4c1d790271d793a4e38786dd04be222475e8db59b6a3e6a738cbe7067139be01890b100960c1403882bb059204ec1d78e711d260f443678e971d5e3ab46908e6e9d270a5475588a91d2539c675b8e711d323aec6908f669e3342c411b8f5b1a8a2d847fb8f189eb700c4858804b060a01c409d83af1eb540a685886dd19ae408c7ed8c5b1e6a205c01880ef21623e8c1d78eeb1e99408e01890b10b06090c40b9023075e409e7758630a0471b746da88709fb742c406a8fdb1e72291473f900780ba3cda7fbc3df00b93f6e40b80311fb621c494391229fb7205c85880d5075e3f1c7ad8fd7052a3aac1f48b269eb73f5c1ef805d052a3d6a7ebc2951ecd3e8e3718e0a9f1f3eac7d188a91f1d3f460128fcd8a5e45f272dc5170a42188266bce5b21623e2466b8f6c9cb7396c7e4d0b11ccb39947e48f51074a38aa7e4c397073238da732cf491c5e0e7c7b54e5ba162388e7118b6118b60e5c7084e4b9cb639947e683a51c9539961cb83991cc93f067118b611f120e5c62d4e23872a08c691b82310a3242f23dfc0d51c5e38ac71688a91c45118e0138462882b0fa420a87bf1fed3ede1e888a89f5f40541824e2381d6388a454c8a907d234527cec33d06720a646e84f9ba46e40546c84f1785d22212775cfc705293af612f8ea199a20c141214e158bd63dba02ec3e900ba1efc20a4a4597e22912708ce8d046e3c82706c22d1a9a1f7a705c071246e13ec18c822c9b8718c42e1847e9b7b36f41a5831b0632370a6dec34b045e1f7c2c08dbc9c0725944b582f112f937fe564897f05e62d526fec517245937ee10780209bf308bc116851f266d37de2d085a320ce36926fac6af0aea16b2678c70f0d5e168c69e8de099cf40a40004c2399e232c46738c230b2a1baa5ebcbd7244537ce0f083270fbd35d66b182da932b26546ba4df1811a46e26f7c8cf00be285a6f6c8ef00be2c326f5c511097a11942104ddf867a377c19c4d4f83c20ce2279cd4f09e60b1c18f489b85be226c37290d3140d379e572867d169d1a466f1833c8cb71c0432d468d863e1a343484de58b2244b20c0c0330301378e13a8338915b021494e91ee89e70d2421084f3115935166a287de9bc34db43364ddf85320c7a6ecd0d70cde18ec10e49ff93fe0fea6e9c0a720d50c6e2c0831a9ba31a4c9454dcf8bd639f26aec18f1ab9372e015921d10c91dd63ba80b29b93058c0e88105063d371e16282849a9b00546a64dc383a236f616684209b77028c1c9431b863608ba6b8c76d0861281e18f8338871f35c4503838e88d711ac1f881d093331c4c4cc4db981460e426d9c055042936c60f0819a9aef1ac46bb4daba58210b26d4c5a10e12369e2d186af1b4b358c2104da18dca0c5c16d4d9f866e09fc80b4bf797ee0ce26cec96f1432366e0888ab89b333d1479382911d89365e3e181ff001e43626bec34d084219146be4d9185ba0b7c14c83069b1f2eac4eb8cd505fd363638386ee9b171704687834d0e1e4db42104d8989f2086a6c3c1d711d53616165842093770b240e841cb976a072c4dd4d4f8aea22b6346852a8c8322b4320852a982b) (ReplayFast.packedGroup 6 0xfe78682ab1e1500a698a8e6501aa38dc7b590610ece3d7a011d0b100523d4c01180291c9616249b780030bc61bd4373825f04ba173c06a803f0a9e213c00a86e926922c947c48e8f004a2fdc18f827504fe0cf443a852d22f900fe1b08e4b1f1200fc59280431d1e3c4479180252762333460d87310a62114480c84ed1f1a4674079924b05763ddc07d80f91e62001476a403f9c96160c7b6855f1d1d00a601180030bc609742e780d51f9242c401f8c5b269200544278f511d0214bc71580291e1100fe2e7825d04be000c2f1802321623f242c4936f0dea1b9c06a803f0a9e213c00680150dd24d245928e1117ee0c7c13a812720063f3201fc3610b9e097401190b11f92035401f8583164a2d8470885471f9a430c74c8e792006209473d871f203235248f6919d0bca114415d90951d0e17a42f68e91000a39f201fce971cf23a147db8e82805300946664023804642c47a9825d0006178c2dd80230a8242c448285bd20da097c2e780a116c200a474786ed082a00c485880ef0dea03542af803f03660aa433683af246e01c41e684fb02c23e7201fc6ed082a03a407786e71aa600fc19b8d9f202e0b143ca403f8dda10546a990b101d203bc3978c11075e1e2a014c023216202847c4825d0006178c2a089050b9e00a464682b68053097400185e3120a008c85880a11f120d8437386ed04be3c4479181ef008e01e401f8307051606cc15482a705320dec7c68ed51e6217ac01480f70e4a13843c4822304e500fe01890b104be090c01f8817075e2e048e78b5a8abf157c1e98f608143097400185e300621bb49a480a1246e0ebc80f866c8abf3c444548f608143097400185e300461504050825d0006178c9a485830dea008c2a0825f0b9e26bc91b83af239d028612e85bb21623db42c185bd0dda097c2af80a11489157e48285cf01aa24247c74541a1623f0215bce95249a209480c8a5905763af2011c25d0006178c48285bd0b761bb42e780232162388c62d81f90b064d242a08649246e0ebc53b853b0a5617947a88f091e8e14bc0f7854906c60ada2a0c0e90006178c37a80ef004642c462d825d26923d242dd8e230b7a1bb412f85cf0a8248dc1d791cf1d5515062a080a11d3515062c180d507be382c050d2d72646205a011c541004500fe1218871102d008e01f825d0006178c48280e901de1bd437386ed04be173c01186492162105471180a11c2214bc2a3855f104a1c7c2b0856f066e405c19e92e5062a39e433884fb20960b1494d456f8a8e0d8415482991cf635246e78e908ac31bb420a86f50dce08dc782904b08a2158419b9017067a4b9418a867109f60b1409e4561882a0aa48b1866c814300c412e86ed269248dc1d7901f14ed008e01f836104ba000c2f1890501d203bc2dd86ed20da097c2e780d519ae42c43df8023060e0a9c14582a9053238442978547014239ec0f8856f1cf23a4473e8e690bd6352440d884b0f661584825863108a21262050d0b116c20d8448286f5046e3c641ef8f051e263b040f7804701ee00a498983c500ee3e7438e816d0e6e0282011c0312162008a3dfc0e901de1bd437680d50b064d247ed808d060e3c640e88305058a0aa41538e6e807f00fc2a0c7e5239d00fe12e80030bc616ec0d9905d1c46241407480ef0b7a1bb4836825f0b9e00fc20a85410e5e0ebc17f878b8c623f1c1eb472f8dda1054018888913a619b403882ff23ca012c28d87948a831bb401881f92692274c00a8071075e19b220ac66f23ce19d201fc1b320ba388c48286ed060e00c47ed85830047090c40b8b8110e20ebc5ad4003a0da173c01180eb000600fc0fad0b11ea500fe01f90b11c9610542a38f6d03ea158c4128c950e3e1cba20ad0b11f1107d62969004807f42c471c4003804603ac38a870f0e121b8c36e825f0b9e000c8588fc901aa38ac01b8f510a5e00fc6808ec7004e333478487bf0a8100fe79a81f5007e23420facb090f160ec2001c5cf04ba097c83686dd0db61b8c384870f0e2a008c07580031f9203540fa90b11a0226c420a8bf10ece3d7c5b18ec897e303546808f6b1d962d8e297802722f910568588e2f1c4a105471649b1806e480c83088d10a4e243a20ac3d10829243e0df8ddf014e22160548fae8f7f0b2418241f580063f2407680e701aa07d485887290f7e23443b38187202200fc79b476787a210541f48d191e4100fe01f87668f7f035407380ed21622c241d8878b1e8214bc8be80270c463b123c5d367102d1ca67b58f390a5e151c67381411d96188e0c9831d886e2d8a0fac037216238a4717831d03ea150690188d0863b221c44b931705d622120fac817202a24240439396807f061c18a833880073f2407680e7000602140fc80ed01ce00dc7d78d448007350c28f8d3b23de021401b803f102e3cd469d91ef1a86147c0fa858301aa08c479c8f3700063d02118ce2d1c5e0f443df41f5842e0c74991403f83f24c8c18e913c80471c3c38486db04be09742e780d519ae42c41188023007e07d47c48c5b164a3a3c012917d06f714b42988f8d0552188c80d41f59ea6160c06a8f891d1e3db471c8f610a8e010c1e983e91a2a0dea01fc023046242c412e825f0e121c3c66b85cf01aa00fc62d8b2503ea3234746917d20060a9c18341f581aa3a6201fd36f0dc6335c06a858303ea)) (q (ReplayFast.packedGroup 6 0x161c16391d3239e07a412e8715097e1b1423b868b20a649542f685371b0637d42d690b90d5a097c8c290d5247a15dc316864527524dbc2c4801125ea188c27986eb8d221bac38e871e8dd72bbc4b781dd0de9188e16b86230d221bac38fcafd15ea2bdc57986fb1a711bae375871d04ea4ba47a28bad1c051c7637a81dd12ee25c49b489688deb1f4c3a5867d15c51bae59586eb16911a465aa897f15fe2ce45a182f50f19188e4848b1f163a2c4c3018f448bdb418c006854f00a90b1e2b086230ac20d2c00185371bea114437a88630c8a09741638a2f18c90b1e00185370b5a15dc26a8d830d160d2c6fa88630c8a190c12f871d07261a4416385ec8e3b000c1a585371bea218c3228c648deb000c29b8df50ac20d2c228836d001a218c3218645093a11fc1c886b99c922c222f6c34b0006003409b85ec8d23000c829868b04ba28bc5c086b90d220e4c06384d50dea078442680a701520ada37ac33d067209d46e882d7242a4dba348c34b001a04dc2a782d70dd21a4235cd0b3234a00541c946238006224c0144079867a0ce46d080788bdb153c374889a8adf1bdc310456184be000c2b0925520a611442ef85e10ade474c0f4912125a2191c2f2819920d214dc35645e586724144274456f88a20c1400185610bc2177c668856f0a6e16b42bb84d51ae614dc6fa84210bca461482992550c8e14dc2d685771bea0c142c484bb0c4217b422e8e27169e2ccc58c84cd1ac917b61828f411e8a3cf43278c231631179682992550a6e37d421086470b5a15dc3459185084216242f2845d26c917961d88deb09c515be89080028ac3097c00186c523a6224c1828cd11ae6000c35786c523a60c142ef87090b46168466888630c82157e14a84991e79153e90185888a833b646668e1c89c300c482244518006088c1bdc06b21a90ade1a580290042405413981d08557221c43d82f5112d09ce0ad8163067108c6049815b02ce0ce2111c923000500a61a585e10bbe16846d3402386920742001c02304ba00a438785e3262a16f42dd907b00ae00fc001825f04e6088c0c38230844703b4102822307520aac19b423184be000c12e802300ae00a4387907b0bc616ec2de931504610aae33682a913ad09ce01b86e70462066480f9304846300dc5fb920304471b9c07688d10146081418f8393075207ec09d8d8e823b064c503833c80af1b8c37a85e28053097c08e8307060a00a4011803f04ba000c51793871b22015c49b85e30db61c2438a8893121d07d62a4876b23390476858803f04ba000c517825f023a3d0c40b8b8105ba015c49b85e30e2a0a5424c8f7e823b09740018a2f007e097c08e881717020b7448480570b2a24dc2f1870915fe2d5417a897e823b000c08e83a9239e07d208ed147004500a601180ed01ce097400191f70052015c6a2402984ba008c8fb81f9010a350c28f80e722f6000c1c9802901da3512014c0370271008e00180230e1e41ec2f1811d00461c3c2f1907b0c9200a412e8003145e173c06a936f044642c45b08f89164a0e94286882d0e6608c40208f1084634ec474742238b7607e49a4801526ae380424982230d7104762de85bb0e1e0974517825f01de013c4fe935700d60eb445986b9023a14744f581278552354a08ec6f519aa22ac6c740f3854a0c1a023c29d20b9008e8588029007e09740018a2f04be008c1828307057603cc023811d1f12013c69089370c62178c1d68a60808f097c0118305007e09740018a2f008e04769b78d9081e7097c0118307007e09740018a2f270d008e01f825d000628bc0798b8105ba4dbc02b89370bc61c54011811d075a2d6a08ec49d1b85008e01f825d000628bc07982dd00464dba079c02919a23d0a01fc6dd023900a6858825d000628bc01486ed0dbe1bd42dd85bd0b7e03cc01f8f951c2208c40938c11075218c44eb866d0a760aa46a989eb07ad049e9b786ed024d08c65b083a50b12000c10281e9161100fe079936f005216fc2dd86df0dda000c12e81f9269200547009357007e124c33682238a76262a01fc0f304ba00a42dd92f701e207a42df800326920054700933526de1bb4517825f007e0c1466883a903e903ce0148003075627f2014c5e30dba1c3c079936f0052049e12e8003145e097c6c88ea0805303cc9b785e30e1e1c2437186dd04ba000c517825f024e097400185e30dba1c3c38a802901e62c241d4936f145e0b7466881f599a63cf2093cd4f272103ee28f839281e700a42f18003008e0eac0188e9281430ce419e807984ea0c7a023c00300470eac01140298052011c7ca8b61074a3842023d36f072a178c38a870f0dc61b6c36e825d000628bc12f858309aa37e401f8cd1060a4e040b88f3c807f0b7450482de80530e54001804f006201c2011c00304ba160c26a91150a3e4912001c02903ea42c401180eb0052392c00185e30b7641b42e790611c723e242a38f6d1ec20fa409f871f240220947c685310ac500a685880030bc6097401180ed0dea00fc00185e3004600a47a8852f01d638ac73280ed01ce1bd42e780d51e12333401386231d8d00a62e7825d20da000c2f185bb004603ac01486f501da00fe4278055001a480a014ce6501da039c37a80d5005214bc8308231007e33349268027104a40648ce82bb008e0aac3118ec8808f1ca476582a71aa5) (q (ReplayFast.packedGroup 6 0x3bb21cbc6410841023e04783c686a7015483142eb814e02a401042bf867a2edc19b425f8e061bfc5d1425d872e393208ac04d0a9500a601b8d2e8007000c1758a8704be2a3401485cf01aa25840ee82ef06a21e9c3d1877f04ba10d454e870307ce0afc08a8352886b000c12f8a8d05d62a1c4b082ef03ba0d443d1877f04ba00a41f38435025604b45658a88886b2a1c17781dd06a21e9c3a984f902950976001825d086a2a1208ac70305de07741a887a710aa1fec3a68c05236a4af499e8cb7022a181c8be44f9822e2a521f3c00308ee0f9a26acc01067910d61038a2f1b5a41b45494353952e2e0454442eb800625841a982eb086a000c12f8029153a13545488a8f151a0bd427c8a9889ab000c441825f0062248c01f8db4886b0d4c0018a99239e07a49688003153a097c546847712c20bd425742eb80520d4c21a87e504be000c26a8a8d153a2a3c5448a9915220bac27cd14727522a4c67183fd1acd13561a98cd1086a11dc12f800310e207a496884af951a2a744b08a970f1a2a5223fc15b1ce110d600183e7a39e2a621a9c02910e2304400188830e1e0adc89085e2856f16ec2de8cd518fd015e6b684f880530d4c001825f08fe0c1c0148491153100a602b870904be0d4c001888308fe354c01483e7066a1a2418386ef0b7a41ec257838b092e338426a87e506d60da402280110a3610d415b44d5930a2da45ac8b7b0bb22de2257c00304be3044444447f84be015c3848003110606cc257847f060912be02b81b306a61c2400188830bc612bc3f2918520d112be2ef85a10d8233c21a9c25f00ae1c24001888306a60c1c18281b308ff00a42f143538006220c1a98d5303661c249b88c630bc618dc86943e780ae000c99d8a9886a718ec6e28c630d56186485c8d8c856f38243754245830e2342102c54d1b71015e102825f00ae0c141a5830706a6091412e82b707ce474c0f48715093619149c385ed0b7a17921f3c24506a6015c102849f056f097c182830705320a9412e8003239e153c23f83e704be097426a906d0b0628bc7ce882d20b64d0c28f8390840b097c02b830705320a941828353048a081415b8645270e09740f0834b0bda16f482984af0bc5081612e91cf0a9e11fc8e78003040a0f9e9718f66840b07841a580031106097406384d520da21345178561030e11ac394405786a61ba402b824504be000c38785e31532474c0f4914709d24dbc4028f9c80af1ba41a982450e1e000c2f1907b00ae345c1f38a99092242641b58369008a004428d84332176000c0f085bd0b1208143758e09151d1bae8d08fbe8dd3091489044af8e2a127a1c9c18b0f6607421a9c24522fd0ade9ae849c84e712bc271424584be21d4182834b060e0a6415b827305c2000c12e8393075245a4836824503c21ba448892c5040e17b45b784f90df20d4c3d1877f16ae36b45c6424587260ea483682b722d2097c43a830506960c1c14c827305c2000c441825d048a03b401b88ad121e1dd2122c25f067245a401f825d000616249b7831f1b22087c103824503d21c5461c85e2848b307c5b783510f462d5c1228b8c8dd345a412f830506960c1c001888304ba078437480e70152061c456890f03a11ba601f834b04be09742c4936f0dd2364442793d709310e4e43a825f060e0a64182825d0726153e6618910872721d415b82730006220c12f825d007e45a440d83b0856f14dc2d6857709aa150c6fa925520a617842ef858704e621d412f8307060a0a641a584210c5a191415b83930762461424c83710b12474c008831f097e4bd437543938a9e0e4a15bc00308ee473c5f6427390ea0b84001888304be097402d80ef01d603a4034806b060a13841d7834b1f8e473c5f682b7007e2dbc44d83390f2a09cc2de89bb0aad09ce0b382728f2b016c17091230f2a364244dc15b03a21e560958794856f177c2f08537056e36f493a823091132dbc4c78b9516ba2e4c2ecc1dd0bb1153e00685610a9e07846ef4875982221c60018a988f6704ac3d9482d860a16249b7884d1b221b946ef481b945e0c146c881c726de04dc4878d43010a147c8bd83928f7f261c5c3812f0f7d1f4e04780208f7f261c0a78b6a8f672dbc3cac14f131d1e2e37f869f22a61d5a001d0b100051dae0f480f08ecf059425b4737837e024c80a4729814e02a434a47259596126237ac2f516991a561a590150042074408482de8a8314d42b74451895e1a52001c25f00050b1e2c48db0844714d48f1872480071bd400182230a6e16b42bb84d5058e1c3c22885df1bea1bbc829825d042e173c83484210e5215048904733850a406a2a0c6390b1241a429b85ad0aee37d492a80d5072a304439983b1108a389c1b8801125ea10cc271872f20063d147a08b330a6215042248d648e6748844c64729858e1c3c00185371bea11442ef9069084218e42c4822320a6360c6ef8d3d03c21ca41d891208e5f25e457c82e915a11ca62c4906920ea36ea392cdf51ab109ce13980208e3f053c4f7471d886e0482111c2230deb4614001422380061b148e986af0b461684163870f0446177c834842111264db2111c0030d8a474c2d182c70b421b04387822311260ebc6f0468b990631c42628a628c472c6459984cf14451586006854f014513ce5a284c9144509fe13f8336858f15841a584510006) (ReplayFast.packedGroup 6 0xac33b8b748323178c83d9312811b023c162803f03220c14046848d1a1e00c40369015009a3642162c08d011e09842ef8923091a00c429b806d18aa013412b857904660ca42d642bf809a00c40364191811e1c3c04684e1192a31d2047c26b011b138400180e901de01a40358c97011a064418382ff1822224c15f8263235e023c0e882c9058a095c2e283930dce299419b833509be4c121c9cdd104fa0f14373848a857f02445e7869484fb0c7c13e87d283230234035806901de03a42708191060a0afc7e3848f02762edc44981d1020e1f4a15fc3af192e02340c884e10006098c8d782bf00d601a407582e107260ca45d38631095d0e4e00182631a1e0c14153829901de03a407582e100b61a1419387cd061a2e9c3188392857f000c1318d0f060a01ac03480ef01d211dc817808f03a20b2412b86df17e10646153808d00d601a407780e901d6000c27082f904c646bc6878191092618e42148065260606fc0488c9d086a0afc25487cc886b18e40d987070d06108215fc9eb1bbd06460018263235e0be4035806901de03a4687902f011e32740e88d4d0791053e1ff8c98811f0594047408d80d603a40758003011a0c1c17f8c111126098c0a7863b1755053e15f833718c61cda046c4e1192e0a640c8808d0666053c21a46bd875e0c3221ac0eb075e0c343678b18829f03a40778305086a11dc1868294811b0644182829900d601a407780e90006138404682630d0a053c1d78f66829f11dc7e38599052902360c88305053203a4035806901de000c1318685075e06cc0c88305053203a427083f7192e01ac034800305c2016c7e38795179e166414a808d097e42bc9a988a705be04ac0a7408d992e03a427083f703220c147e38599052a01a403581b30f2a0a9c07782e1011a07441668d771ef502367e382951a1e016c0468021020e1af4607871f19f232e23cac00304c6343c18280ef01d203ac170805b0e6e095c0e88a4918720dbc3ca86310d9e1efa342cd0f191a0ce423f82291f5e074221ac06900063f1c247864502762edc488871b03a21dc421a4659890e25d20c8c0e909c20fdc64b80031822064419982251f723db2303cb6115310646035800309c219640fc82630322124c31c93030452371419c41918cb2000c131824b043e304460f82f901d213841fb8c9700d601a407780eb05c2181c0e88d4d233234f458c86cf13fa305454c83510f4a1dec0c84607843e07e460f82e102a60c646f8816508fe1a1498284bf0c0e29ac6108b6f183a292c6044a6b86a21eac3d287610f421dec5b3819114fe2a0a0c8c593120a06445354b6797322e348a08b668c0f300c1a886070f451af67b88ecf08823e0232cc659037e03a464b80690d7a0ebc4f593051bbd1af6608800309d61af40d986b104c62a2412b465981de03a40e8806b00d219640fb8a4908fe2eae1d78dc48cb30ebc00180e9175619625e2c3ff178932c67ab83d91ed9328e70a8f2c895312a41e24c9d8a3e41bc2e24c9789c232561d78c82991b343c19c847f063e074437382c904ad322e00185aa990714dc1db44f58a9613d24aac119022e255263ac26121fe09aa632c00304c5318e1149014987335dc23f4c2384121ef260dc1d326ad064604f823a831706440c581d09803059425e47958f2a48925f8d1c305291a5631d869497df144425c4beb8c3a0eda5f4c18f030e0742315c62b145d1e5667688a707fe1e546584ab1958e2ac4176896497b713a440a4bd18042179608285e4976f40cc1d691b68dc71bc437186748cdb18ec33647eb8fd625ba171c96705c625aa5d6c6b709ed2ea655b82f312d92e8e29a88270d52169a4fec9fd198d152e108854a85233b247b182911e5512ce8048525206d10d6259843482134d542fa802382120414011828296f72b1c9518ab68da71b4c5804b7991660f5a5b4c57b07952b4e1728ad296c72a74917896096bf1c1c33748bb917612e22bfd3290ded15ee2bd857e96b3376c2454b57a7062c6a55dcac507fe2aea571cb111636101c4714ab58ea64b724f9ce0313e60bd499249f393e62bf2552cd8d05fd2a263778d88950b11ec5e84a79a4660bfa53bc5810afa3562504ca090b050ff620483fd16512986368915694b30d2c6d24a09a35e40ba503cde3057127f6500847b19b127ae37286db0cd90456687806d022a14aa4ddccff144926c65a58c97164d26be6ed83fa93531b9c1fd498b83aa044c268935a930b421c02b463f85b218fc310492380224282487c1b31a7d06c629781b088c71104231473d88021cf2482c3ff16bd22b62638c9c9157130c552481b83ba206a3a7c1d50e9d22a62d08d80829b0bcc0a6489b898e322a1bac40306e92226269915c90eb1c2c6704871895214641e5801b0a3610ca02bc20700ad20b60eb8ab4903711e46ee474f825e1d3a3d9c48714f11e5e98b91bc8f2b1204651478d97d63ce23bfcab912de0b94567474d95f22b0c17789788e530b6c98b90148dff35d40fb82d68df3147c00a90628dd72cdc57982f512e51ba657c8b4d05ea25e221cc6fb0871190698b913c8c0f320c8d18bee8bdb2fa45ed41cb83960ba6174899b05c626a2174c2e905de2ea22f2c10903a1158626784d31995153e5a7897916662be49938a2289f31bfc3cb880c886b041c40143e784da47121e3ce570282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224a258c45d096126565688ac305ca25e24c1c6ab1089259e3878d0f0c261864865494f816202bc00a8d5c8b4b169450c809911c50ade68782b7195d24ee4a78a4112a20bb452648f3881623aa39bc1c70e6d22e647988f905ea22e249bc2d91a991be64bf89691292258c37c88b68cef19dc58c45639ce6158a469cb2f12e6120459b48c186e2004440148bb8eda10b2173c2e715612296006839085c70b8c8f047f79fca3acc1f08fe08cef260c475460f810a1fda2cfca9b153e163c548450787b23e820ddce3d02863b7a0cfc9d900f3230420389ce806b00d404f809d11a500d652f8099122900ce0cf803320ee00d4130811d04d64eec28381bb0d8a1c542cd81b5217e06dc03c85df0372095c29b836d20a6342a0ddc2c50066177c28581bb148d141e019819f1b061c2c36285028907141c242848312f9141e33b8972825304a4586435380ae0d4a234c4691af1067e01a803320ee098427c818184d604760f49392806b00cc01a90770a0e28b41354035806641dc13084f904d6470c2cc836f0db64a840cc8339023a0a7401a92030166021418f411d806641dc13084f904d60dbc0cc91c30db6166407381e9058a4d0c0cf81810c1e04720cfc03320ee098427c826b06de06649a1859906724a848e186df01ce22942cf91d50a2e281c0cf821b04ad22960199077114a09ac8c493ba914b00cc83b82612386039c2cc836f07621b7c9508199216200dc90080b3194a0214503893a8f17065405846b9a7421ae233bc489166d1506162854089f31c5487f422b8e2e41ea107c20f04c107b61ae831b084106ee2f081ec82d708ac12b4033953200cc0b58673056a19dc4bc403389f242c40b58f3d006606ec2d5832f0dd11ae65c0838b1c0e154416e46a5883e4c4412b45a5813e027446741bba16213e479e86e90b4a13e43528631037605ac12c81e706424dbc3ef45a589f21a940b58631006609941358321174e1692352c4f900663cf435293991efe164c48446a582d60cbc19684f9006606ec3528b4b1efe1644452897e8b4b1ef44d88f6689e7172c4444033806619cc68b84f92162343c019869902d628ec339861b0c7218dc31a9091056e1c3c1b8800d0022492c2f18d1317d626343de85a504c2138c1968b1909e63dea019d0b10065199e58e82ed159d00ce27c816b0cce08bc01986310376177c2f081ed126e2c221c2c0db11c107b668783b10a6e15544df8a2f070a37dc86792750f7900ce33388bb0d7209841268ceb000613e40b58f3d273a205c0f6820f0b8206ec87f8e490e121ce401987db02761e2a35cc8bb0cce13e412d8a2f0d7122ee333816b12ce098412680031a1e13e40dd8f3d102e07b41078037243a34b40e888bb2029259e12d8a2f076124de92b8f669113034412b466789f23cf4374816b065a24dc4448e2712f226543338b18926f13e40b58f3d000600dc49b8261102e17040998c5504ae021467e4937800605ac19680b0911313e4318816b04b60cb4190822d12f2003c00d812111491be61108888845f091c1308321045e1be411648bb802a0ec449b8d30870b0ec41c289bf0bf240e227cccd309f21a6431c83d690b7091c42d48b1884215343234813801a204a019c1f7053e00cc21b90391a620082449cd6305b11f4e130826b018a095a3dfce91197a3c923cad1af04c91e2e5f48a068e9b078c13546e386ba0d6c18d9217266a404c21082d51a891a9e2f282888d4b00cc9e2812101ce03b421b4683810a02ca33bd0b1114913e666984f902d619cc1eb86390cea1c4c3ed872e8ccf027c51144f982d619cc300861b07ae18e433a8713169625e45998b4f15f216440ee93590f4a13e44118de70d4a13441938a2289eb2f8c75443a185e62b0a0b5c16b158507fe1928ab282d705ac27a83a1207a07fc79e43a182d6334a173c3a112fa0b9c4b343a185e62b4a0b5cac32122275c0b586671b1a0b8c1a783a08ccf05ac3a686730dc6275c38986f711610e8633b897882d705ac33991751e7905ae5618a99074205ac63483d682d70e84353816b0d06199c4bc46a78e0e2de20b5c9790d4e19cc848816a8e3f164459c416b8c022d2c57c8b4f0b2207749ac878b0f4a379c33d8823168a43a40b584bf11751a9e1d086838e262de2171c9f905c515e6125934889bf376c60c43a389be2ada1d0c3a10af22c241d08a031f610e8658486831f621a0c1d083a707463ea21d0ce41074238f2162c34705891a163428dd68baf16442eb467785ca19dc57c46858da22fd2341cac312f20b94333867785f62b42333c2ef15f119865d48b0c8af32b0c27ac97905e62d32257c713095d137e4b682e5159912be387826a895317941434429a4c245221e2cddb07e90d3694a808c84d346bc134408d811a0b161a6826198ca098208ac63b0229098e5d387bc811b02348bf4115934213d2047c6891b19023604684e1022a000c130808f1b8104560468dc104c60234270853b0cce1984687811514ee092c5e7855719f5045604686690a7609ac68780e9022a171412b86e70b9226846c793211abe335419b4115811a198433384e10a7609ac6878069040e1dc4217811505fe13d4314411585520232047c661006214ec036808f0c2a17d453c408f80da01344918c551a1e26846ac82570b020452046c08d060e023c1d786a68057) (ReplayFast.packedGroup 6 0xebc339454b90f60984035806901de03a439786950a96221c1708a5d058a18742548b75075e275a443c52b1342032208ac63b16be277c3098619075a0452397c06b00d224e4397487b85c207dc0fd887b110e297478b4cfd90da27549914385874a0e1267dc00311b602745434cf99a9a26b210bc6e50dba015c10b4b978cc6126a2eec12f03aa131460581130bb91afe84889d7151115ce35f8b9724aa414c2b9923d19ef14d4678884486070c141978302948329041b84cf18aea34ca5bac01b001e08a45ba4cef80060892676c3ff12e11cae29a916f263235643954ceba1623cca674c5772451339e29b91e499c7326415c4cc38c762d7a07dc0db01f5113669f844c872f0e5c66142b3970228bc1594ce1860e27cc14a84992079337602f88e2914b0da41b585171149321628f851922ee321239dcdcd1be2066a35cc9a303a1082e35c91b6814b029439d820a91eb23d45c2446988d207424abc1d701324342329c9570caa194c7c5466d860e19b417f4903a09e47248ca437f92060dfa611c40f01c5302e0ab90e4975736bc0194a67832a0c72503c00300e520860ee84810c5e0bd4937480b881e39621bfc48f06fe321c5d583fa8bb70bd42ed40e383b6017c244870305ea466c07141a98c5e19ec20e91bf0ff21fec405882103524302481c37f0dbe1bb4247890290972d2c3808b4c8f13470c5f64787a332308a3c2caef12de0bbc55c460d8572281c605453394ce41f228ac5330f0e1e243c288350a2a212c2cb85590c19292e5258b32936b0d0405c89b499b701cc0194cd9836a12ea527ca5b1806293a10bc2cb042d167e2659156885310a42cf4cd7893e3982604c06117724a32601c4d3098e2952537c4c7198a29ba26fc5a90aee137a5f0cc11228d2dce5b98f5084bb2f841d2825c97c33f3c1cc8e66938f39747f7839f1f8925666018c0881f7174466640c38186031c07d89589347117c6bc413197c2271c09889a299ab2f2c5e6858f177d3346198826099970cb41304cc38a9a0e42660c20d1ed128465088b18997b4be43018ac899730e346fe838a937726ec50b4cb796f20ae265ac6510f7d098e1318a64996740445f244438a76110a558c6bb0d5e34fc1278ab088db145c2364ca1849e3612535ca6b08e92a0e8fd8a82862b1ce412b84f32655058e19a831902c6059c18a8dfb22bd32766468b25073e316a64cc35904c12f565e28f890a663e2a5e2c5310a5e3e325e0cbc1178a2f523bac2c50ee9325e5938cdd16952f4e5e98bc0942328445844c9581e203141304a2b953a28ac5474c8d9c223e225f1c537083d1d563aa800097a728f42648bd281bb06b406e481d97c62072644cccb098e3302635c8d7096d047e0c1811e98cb0b141cb4c6386b20d324dbc41d169122c63b688b082d3190c0b449a7934e26da469c47911a5292e5258b4e843b015c10e4be587520fda5b3c6dd16cd1a7637d869c948f396c8ff868e93230b3c0e8447b88f62b1a128c2511a6d19d638884950ce923de1c089ae870f49041c386650cbe209a40dc4c1099a33a21a5c34b132100261ea80088de323dc5f245c98dfa1bc20c2c0ff0309152e2e4854a83630f7c0d8457d85ea206a0b5c711148d0326064816a84ab15f412a4c5583f23542118c0150461310e0fb8d268ad310242b44c39837e34a2416c345105926463848df6801310f400445f983f617e2378c40719ed11ae378846a925f336c49748f785ea26421c1c38317d512965cd84a511ed308e2bc842098431cdc16d476f969a2b441768978841308243b748f5813623d25e4c09b1521244661184f2828b05140a38e1e9113003c8d2482b8bfe10b42198911049a041a12ac25525ed1ebe4158bc88edf1dbc3d785cb1112005410d4a6b8dba29aa60ecfe314673f9c32986551fdd24ee4d8878c8cb322f404d893a88f728cc17a894c88f311e45a0847b12f911e623c8658936712544d94c159c26025c7294c1383ae103404d908497330fd41fb86df1731230e461840d080232d25ded071219e095a461cc93080e31aa03cc8c300f105760ae8092920324045de4c039806112421e8ee8819f1ef451780ce923f24c4201891e925324a42068401196524a64a283ff1251303e7658f6508823dba604cc031fb211047764c039de63f7c21f8fea97e31314644463d9dfa3ff42208ff2826b18f409a446f820611ba5f5c0cb07f524065ea840f12012f8e1a48280975706e42cd4ba98e1643ba5ccc1b90a11033e1fb83f5019e213a4f1c08b0739232646489e3080e28025c6cc431631250e4a1840d19dd2ac655884208197032c6504b798bca1ee25b3c6df0aad2b4e847876e959b12441834ab180ae173251cca39177e13245e345db8bb629ea4c2c98520c51ff63fe92bc950b46ec5a94a81950213442678b1e950328a42668a1882532b345878a17025225b253fc4cd099e13045404a79899a133c52d482b90562f0253bcc13060920ae2608bd285070a0c994882a811b0bf40464a6b8dca1bb437883968047008c1424a65a35e26fc27942f785ee0d3252fcbc9150a266a3f8c8af0fe22b1a2b1c0410a92158a525c4d1144523ce4798b18935b02244d6410182021dda523c6391f85118e328853108c529060088d7093f30c5416b46678cce25ba4eccaef16022c744b7848f162a206c58949cf84f2)) (q (ReplayFast.packedGroup 6 0x24c1798ac3075e41da0ecc32f03fd059e04981ab05e607640b3832f0662283a13cc47720ee09fa0b3c1d903560bcc049825900060aac33e86fb02ce2d8c4dc8aa10b2216dc42f8bf3015a0b620b3c6fb02ce09e450542d98c9a0672155cdff065a28a213cc09304b2000c13c8815097e0cb451281cf141909e61968a2283b306ac0498259000605b40ec832f04f2212c5258a9916962aac0e78b4e84ff0b8423b82950b861dba13cc09304b2016c0019077102a11dc24784bf04f2044c54a8b3516722aa438081ce84f305540ea81790eba1d4c0a4812f167e2d0c54b87010b224d6a0ecc16d061206ac179809303b241dc55e8477091e0cec0898abf275e18bc4398ac083b30e840d5c09303b205b40ea8279061209fc56382ab1bfe2d3483b93af166e123c5a481ab16810aae34b833a84ff09e40ec809300060cbc5a88a9d16aa164437e898b166d09e6049800304fe09e44dc427f83b205b4049834701de03a4035827f16c62b1c21d8ae905560c946ff42ab822203ac00186970b222c742d58e7684ff024c13ec32115d109e61908bf883b3024c0ec8ae90646289a0ecc0eb012609641a380ef01d201a40358003112e2d445578a9d144e0cc45aa86fd039e12fc3e6832d0fd1073e2db85912219059e196809282bb09e442b882a8193215c2ff409380d601a407480ef01d6024c0648167055627cc0019399102e48ac17081cf12d605744ba8645207204ec3cb826d03a2215c0a9815b12ee25243409107234e0c3a0aec00301264e640e7897d0e0225ac035806901d203bc07580c902ce0aac40b922b09e218bc1308247042218440ae8021202a310c69a827d129105764b5897d03b225240ae83b304ea25fc2c8819d0b6a25c41e18977094e242213ac33313e507664be870112d6076413a89710f7a0f0c13ec9770b8e242213ac96b120a24220e7c0930c22024c4848093039e2bf440b827d02762bd431784f10192000c5e782ab00d603ac39b901500d203a407781672732016c2c9827515ee0f0c5788af90b6a21d40ce8afe84eb2bf42408275142a1ba457e862f21da2bfc37588ab113509d63408afd090209d213ec093055601a403580ef01d248ac0e8816513e6205c1708c2504c209f44158bb684fb01ac03480e901de03ac04980c902ce073c155922b03a2059457b868102b6285402d8af511a609d62ee86ea839f01ac03480e901de03ac04980c902ce0d0415580032732205c17082f50e0a073c0a981bf02ca056c5a48a2709de1a0488387a70f461fec3cc830f04da40e416d8b410c5a190c097881f224616d459591af06e6234c22c41cf85ea024c0019399039e18442c98b1c839f024c03580690192184440b80ef01d248ac0e882cf05aa0aac0ee800327321c1417a80eb02ce0b845e7835718421eac1d987a1039e2d5413a84bf17521ba213ac2f5224e2d2443a86f4839f000c9cc870503ba0d5c3d288230f4e1d4c40b80ef01d248ac0e8813b0256016c33e915717ea09fc375416782ce2ba456b82f512d1059e15589f300064e6440b922b05c209d45f381d106520b543088bcf1ba2308418f83b30cf20c9c0e7827d15fa2bfc57b8167142909f617a910f16aa2d2451385910b3d073e4b5897f12ee25242c884cb182d059e38085910996463a099c4cd10ed0326049881713e601ac170813300d20aac010827d01920e540b38b55039e2ba213ec2d904c1073e4be8afd03ba0b8440b8b81168213c4097800327321bf44f9828b00b619f41ab87a70f461e943a987fb104618442c88bf50f9e09fc18881cf26e616c42da87d304fa2caa0e7c6fd039e16cc2a291da86232d044be812f0bd217ac2f384570a6611dc14a830d144d09fe23c844926f5059e03582e10126205c4f9813300d20aac01080c902ce2bfc170881717022bd431784f113e6000c9cc82610c22164413f82d9033a2b5a16ccb75045209d437686e7263909fe00185b10b6a1f4c578827d812230620cec67d0e02476c41e88610baa194434f41678006024c9cc870100d60b8440b89f3026601a4155802101922e0417a897f12ea18bc13086110b22059c3e98b75043e25a4188867d097e21fc4a483af1c8e1ba20b3cb8112ea13c419f86ed0b620b64136827512d219f48ed86d90f461e6c88e819d061d032604989f3000606cc06481f90fa5032604989f3102e0b8406485250a36273a064c09313e606cc00187d304c2024c4f981b300d60b8440b813300d2008491580ef01d2032485881671126187c15c83330e39059e077806b05c2024c40b89f3026601a4010922b135a0b4c07581b317020ebc2cc829502ce09f42104167812627cc0d9806b05c2205c09980690042024407584e10aae059c833427d85c2205c5c080910e1612642708b67110e059e29b86cf1211024e43d82e101de03a4034806b0e5e024c2ce8020812709fc43d826100d20b1407580ef0ee21a54397821100062f3c03582e101d2152c0b38467012609f4346853b1a451a5643d82e10e0e04545448b3b05c5152e43d801b00d601a449c80eb01de1a542a584bf149649243e6469585c218722a5c00315322be44bc8b4b169e379c0ee8a6884ff21ec13082c500d601a417080ef01d21cbc2ce8a5d0d2a2e0408a89df0a9609e413f49df84c201a41d68c1b0ce62dd44eac2a113a9152e170854b0c3b) (ReplayFast.packedGroup 6 0x32e4388371001e0044259408b8116032c1e440f781ee17ac08d401d803a221a07fc1c101fd0c2e2628c0a84db0d246e44019803209b212ac70b04a90ab61568baa85b301441fc425180a20942155c8d30d210a762588d7083db0d1c0f6427f83c2374a13cc48f187109b6006838284bf0354479425d8e2207a49b142558d0e233211cc5a514162f2446c414f829e331a118c25d138d085678782151dae10fc7bc4215887a1124766420781260982100c70b091e355a0fcc53709bd073e37e81ce83b34ab45cd4167808e2c248058166839314dc93a41c3888a18f20d8d0b1057106ae8588ed680cb1244032419d927a3e0a0b2c1c10372066a029c73909e6014c18a415d826e0b5a095c97f15aa0bb45aa411f84d609842e08256820f0fd412a83f681ff06fc0e18d44819303fc08f409386b200ca035c00316322be43748c9680d3000c26f405d95762ae2023cc6306f6024c02390b11e85011e27083af008e032404980eb01de03a4034806b072a01748588f2680bb05740b281632162035479a805d1e82174409581b080bb3c1c06a8f411ae63cf478a805d03f202440108437020e3b142298f3a82cb0f7c0b1d0b11e7105768588e7e825720dc3ee8418808f138404980eb01de03a4034806b000604ac0b1804717c60452023c12b012601a4035839502ba05940238f4082cb05940238f3882cb03a4077816301d60354023805c82c707ec91a809117a10576095815b80062f8a095c37b012603ac035800302560ebc8588f431e720f7c75285d1203e19cc27a8b508257011c04980eb04862a4208aca451f56141c74f40c9822a01ac09580c902ba056c12c91230a2e0dc20adc06b01d203bc8ef87e901d601a43b881f7000609845e7821102b606fc167873705aa13543e68d77066e23543468ce1061a0eb41c9415b83a2056c0b1415d8256477c0fb80ef01d201a4035821504b205740e8815b17ce0cd20aec09310b604ac82e80eb0006477c034821514ca086c0d5824301de03a42908023019204542a9825900d61fa43b881f7037e13543e68d7720361b6c0ce83af1e7903260958069019240e410d851700d60dc2064d1df03ee03bc074806900d6179401080c90436148401140c981de04ec0648bb6825704548ef81f701de03a4034806b02ca0984095832906661c740e481d9040217940108207027605745db4207843614843534201857240e43558bac83b30a7481c90c6839304ac08a8093075e13842cc8295207a105a095c06b203e01ac10080ef01d2477c0358069022a05940fb847f03a209841178771012604ac10d846702760ae438e86bd0abd04ae07780e923be01ac034811502ca07dc23f81d102560984117809301d6016c00185210422490c12181c9064e1a9c15c8d0703b22dbc980825f227e263a0ecc48f061907262aa806b00d204540b282610422145c07780e923be07dc23f81d100060ce438e82b90c1a0c5c27b871b091e0eda0b2d1df03ee03bc074825906ba0cbc190832d23ba448c4c2871d0a2e396c0b2901d1322338a08ac11523ba18ec13087130829045685880e923be03ac035806903ee045449c8093048e000c28b81c911ee06ac1218a988357154c28f8ab12485045612380ef01d609640d5806b00d224e43b891df03ee024c0748003043618ec2ce8115004208c41b8844d04862d741d78a3a839301ac03480ef0ee2477c0fb80e90a42149428d91230436340c12c824708fe119c34683370c2a187202ecf431cfe3cd479b85d100b906ae0e4824701de0a2c0d580690ee2477c074806b040e2a240ec87070a42367c10d4207800601ac03480e901de03ac049828b03560724123905d1272477c37286db1a461aac5d188b30fd20cdc121831717fe3d0c7a08b95131e2e4c2e885d916e107660fb8a890e0e11fc80d8467004507261458261035701a43b891df040e096438991231bb21afc2178517130618a2056c713068e31fc4cc8cb6812702b40358069127206ac0498a98835702b403580691272059e0018b4a81270b8404980ad04b203bc074816706620cb419181ab133218ec2ce8cfc835701ac03480ad12720b8404987131166059c1eb80eb065a4174191833104b20d1c0778e0d075e19cc0e4863082cf059c17080ad01261c4c459806b00d224e402d81ab169e1bf42c88b3d025e288c0ea83d71666292c089898b02922b943a8832110462b0c30590e88357059c0358069015a24e417080930e2622cc59e812f1446075412c8aab068e03bc074805b065e0c9482e843b15862b941eb81cd044205540a481ab0ea107360e692f3141d0736088932c82cf02b40358069127225e2056c0eb012609641a380ef01d201ac0018167015a0cbc198905d16c610ec192896312f625944a4896902aa08840d58781113a25c40e6896f013e39ea0d5c2e10ef61e6c185826d051a2ffc11c85d11da5067623b8788815b059c04982590006258c4be897b12c225fc0d5896910be02b40ce41ab92fe25f412c8963000625ec4b08701035625943028591068e03bc074806b0646252421d89730c4a04642d58f02833b164438085b70cfa06743268bf283570c844b481cf097e20544bc41678126096402d800303560bcc13c816703b209fc196832114262b9c5458aeb03aa1644572907715be123c0898b7f15c22ad4433427f8356))) (q (q (ReplayFast.packedGroup 6 0x2e9c30341cb8c361aac174818d030648e4383849d0dde0cac30c81cb003f18e400f853f26da071c2c282490a65072e876833106561aac3b88743093a0ba430c8779031a060c383861b007e1bbc2f38ba704d2028c22183b1008e12940e582428147028c4c642698306063431c826907e2028c2f54269891609a2174c61b0e0e1aac37785e70e861dc4361833121da1ddc22387f705d23e92223c4470c361aac24e803f0bce1d0c3b886c3066243b43c08033008e09aa3c0c9010f820b1c06389fe8eef111c30d849d0c7243b452f44478ee21aac2f387070c36127401f832b0dde47cc31c833121da111c4fe81cb0eee36fc5ff47779b7e1dce7a085d11e85111e19583311b7e111c7be8f7f0ba2267c79e47438ee21aac19886130c3233443a485e70e8609ac07580328ee31aac30986190aa61db666887499a1e2682174c2e90e911d9612593348e3f42e413341a98e3e06a23a8c71f13691cb638f882c8db31c7c8b346b98e3e1d92356c71f0e59187638f86d88b471c7c40f449d8d6e1aac210439780aa086a1b6c6b9060908262ef86c50d5e168c2bb80031a1e1874632936d04120db41cb91af274a326424e436d8412168c68785770c3a4db43578c650d8a0db41cb93a50931127624e8cda872f168c68785770d5e319436283c915a6006c326436d8412168c1db42098b46000c68785770d5e1a542a6839704120f2c64c800f002a01b41b643978d8a1abc2d180031a1e15dc30e936d18ca1a543568ad32392098c64c927106db343c01983a906da00341cb4743a30a259a39bc3a922b1066e26e816103ca066a395c4ad09611c7e8588c608dab43b42d5442da22610b233fc6550485196e1f68d9306d50fb602283ec8b8f2c845988b1311ce2bcc39e8a948ab71b9c4638772871b0e341c584f502be421a1c6c0a307191566876862489e308fc0a544278daa196a209c9ef082629c20a5cb330ea225cc0ee8003166a1c1454a81e902962c1421387a50f52208c41d84f1167215642048b128ab316442eb8dd724d61b4438890a689e3000c59a870521da2c4c50e85c710ea2cc2213d11d220e2ce48768a1c82971d444b981dd00062cd43828aa9152a0cfc1a78c11166e1bac9ac87a70f461ea43a987fb10aa20ec0a5933d165e1cdc39785b50e161c7c9bc414b98221bac59b839512e6000c59a888d111e03542ac855b0e862cbc39588d309e204bc95e91bf0c5e17a488f814b008603e40138061027e1cc42da87e11032207c33f84268e87011c08e8c1103d20314247874306de0c14014813b03a1170e6bf85c28ea32bcc12c8aa88e87011c24780328e6f2cbc1bf8b20827f04fc02187ba8e5f123c8e1472b965e25cc4108af28c7b093c13341c38c7a070c77b81aa8e3b39a411b8ec08def1bdc70740cd802a466406646f782e638d2109cedb1dc63b8473682131db9101e1ca8407123d18f60e1863d035610f477a45419ed63dbc3288f38858b1b042a04201858a0802140c2c505011a9e16286a68deb0b1438e46f3858a33e2378c2c514cd1ba61628a4088d30b142344397858a0e5a2b9c2c50ae51b8e1628cf68d7f0b1435f46e1858a1b8a36bc2c50f0d1b3e16288c0863b0b1418e46bd858a268a35cc2c519411ab616288b08d2b0b146d44691858a253a1c3c2c5070d1a361628b78853b0b1414e4101858a0402340c2c5130519e616288ba8ca70b146564353858a0d4a326c2c51ae112a616284a88c670b145b445e5858a17920c5c2c5031510d6162843484ff0b1413f461f858a2fa22bdc2c50af515fe162857e8c3b0b1469f4617858a243a2b7c2c50add08161628204848b0b14122460d858a35da302c2c51b9517ae1628d06871f0b141c745e7858a35622eec2c51a7917561628db28b870b146814055858a01522d9c2c50d5916961628c428b3f0b14468459d858a27c2051c2c5014515c616288648a9b0b142a6455f858a218a2a9c2c51089152e16288268a8b0b14401453f858a1b5a299c2c50fbd149616287b88a0f0b143bb44fb858a1db227bc2c50ded13d616286f289df0b146f44171858a05c2151c2c50545137e16286e0898b0b1427d4437858a10da210c2c50841074616281d089670b146bd44b1858a1ae2253ca9715362a4c1ba8a9c88ff076c8a54479849e09820a2c1451ca9114e52b80031879113630b861f0a55111e3c691f317fd11160b68d9b13a225544cb414d8eae43ac0a6443b858a1caa217d1af04c1041e8d78583020d109602d8032805f14fc0174419858a091c18d826106b60d7407f835287cf47649ad8861021e1e641f382b8880f101c64d840f186d101e2038405189103760eb817d0eba1d7c3a985af01ba052220aca2501322a6a1fec1bf13f100d601a88f514150fe649a89310b1e24521dfc4c9077d0fde32989bd1e79053e0a78c7086230c449c7411992e6252408c896487eb1bc44d389e6878701346db804721690eb6328928c8743124c1d843938e1e43fa109c57104264084212438380820e4c327838287270e9c319438397721d0a1bdc00312f503de2238143004e03da1a4ca85161d070e0e18445089210fc7fa4347808e01b219bc39f0086302218aca5721da1fb2188c3fd16ad0c3e76580271c5d0c3699a81ec85072ca45568a2516a61e74573428180060a049a58283020a37a208dd0b11d19) (ReplayFast.packedGroup 6 0x27cc183847912ba36741ff82d480bb000c16682d300ba36643f58291033e0f440e68ed487cf39441f48e4c86bf45842788d42867724d46678c770802290c64f4087977e2f0c5e58cd51fa62f1a040c0810332021a164c67714862e32141c35f0e3509e663889430b1e331a043c0b1006e02046978081216200dc80f900502424a1407680e70a3a40d48a3859f09620a0c02a8021010e2e943ec827910ea04f416482cf05720cea141c08101da40d407384b10b3e000c01b8683200a14748c2901f216212fc8a390f3268632cc5d28c010fb221d43738257067632642148f6d030a0a0c2958a1915b62c7c4b781a303aa0f9a295c3ff165a2b740e78aa6830b2a4c54d83ff152104860908185278a03f42cf4525963202be5a784cd166502062928161006e0e4480291850a361474295849d015e33d43b39119010245a43a684b08a57058407380ed014e12c472f89a918d5149601b8c47016202cc9a1901101ce03b40418d610ece17ec258421b935e31aa013ce35004e3b420f8cbd31ed106c69658dc70f1901fe001832f0fa6086c90d82cf0361009e0138f731f0e3e0c7ae8f1f205a3d3c1b280f90bd2151c03f81f1194d14461cf83991ddd142e122818f0ca5116e22d8a4f0996132461a445b985a300c6294391875244841d4845b0722142c23e8f768a170ea4022445b8752116c4524391875211f4285804506d2145c1b5800d0722116c7b2450b875211f48a3836906d601143f28517001a0e4422d850b1d0e38c47ba83df01b6174461880031215142e1d4836b001a0da428b839108b611f43f280451c620e947ba44ad81761b6224fcaa5060d0d2e4e4849f0a6e0ec483b84ad2776142c38a85df037216cc13080598aa2177c29b8d0f00660d2c2a1811f00b229221a5c34b11520c12256c8110a061c2c2d5449f800628b20cfcced12f501e60cf807913ca1004465449d806e4f22228c31708a1125e32d83ed06d60da443884ad0022146c97a447f8d66108223cd0b11d8911ae67481c9088f178410443818d8a072218cc28b0c4a22bc03a81aa861349548cf43019c5238ec70d41d983b22df217ac55500b21692061c037010e01642aa81f7202202bc13480ed01861692178c401171e262417a8b6c85c714c4437415982b21d4213ac27505c2007c661833106660b8a13ac33104e9083e0068015041e19020b4c5c10e12019c0b4834a8123337c13089db0f7a0e0445481c880a71ef402980910dae2e9c18c846a85ab2c845788b2b12e215f459142c38972048c436851084db09b405380a9064e19c480a8732850f265c4c08593133904660e68118850b0d6414c8c6c83f71514326845d03f508ee15c83270a49084e3f08726841710f421f81aa840f0b540e841fb8a221082086c7650a0e006c25285e4816b43b456481fb158a2a1c2ca810d11b6096c55080b919f625940f591870a1612fc26e8abd158207fc55b887d016a2b1a0ffc40b08fe1d1c96f41fba1da2b2408688db081a163c543809d03f61cfc3e392df157907ee8768ac90b1e043446d840d0b9e259404e85ab01be017c55b887d158e189455e8cbd1fe104360018ac5021a43b45648a8708521bf412c8aa1102a16dc25f910d06462aca086c1fb04b2043455041fb90ea2b0412c8aa100062b14507815709922a1c04f859312ca07540bd875f0efa08ec11081fe821b000c56285b7150e283c56484d300062b1437e8965013e2af40e6856918a22adc43e92ec820b1d6c35c40b588ee19ec34b848f157e2af465e862f11561a7200eca8314c5001605a80050bea0a8435b86c10d5614ec00e810505860a12082c2a1008e17d431381fb0dde268410340b58d56084c05a86b70dde00142fa861903f6268417d8260816b084c30c85f50542355414240058d861adc17890ef020a127c2fa82f10d6e1b0c8778105060207ec00286ab092e191424e89a11bb604ec00182a10cd22b2c1058c8100ae043405a8432820b0bc400285f50542216435b86ab03f60a1c2cf80e7059e04143e880bd04c205a42e289d310710a1e2fa82a106120a1a1e6c25906690c261788325008e4dbc35b80050d56084c377866908f22b2a05ac0b522150c0630c849e85e31b0400e4005800a084e15085f51071001615091f3064a0c042fa8285002247e417886c10626111c121801b06560c243618903209e0014355855312960f341094447854247cc19282e285e317d4150915510b21b042cf8446803b0a842fa801d050f0b0c14342e992be2544178894c803b0074161c011203d00762fa82a1050a00741508325062614ec2fa88590d861adc35581fb05860ba4133816909e61d2429586ef0b0a4bfc46b42e98a760a8436186b70d5617d40fd90b90dde321452c42c3864a0b0a00ec3250a760074161c2c305a20b3c174401d864a14ec35b86ab0bea07ec00e85e70a9a190c38f85568bcf07ec2fa853b0a561aac35b801d05420c94361826721721bbc642401d82d20072223c447064a1adc63a44478bea0a842239259050d14fe02b9062879b17d40fd8d1b07991296124822c888f17d4199801f10710ba62fa81fb093a0b7485c863c84ff1f4c1b6826084d3039c13f401f8d82184c30c876d003d072e68790b88307407c008924a803f127438386ab0dde186c3a1832b0c3243b41748779031a060c91c81cb003e)) (q (ReplayFast.packedGroup 6 0x4c46158c2908ae1fe43f7844b0226045c50c823b17750b8e16d849106d600441b4851b0862345c022917f08fa489c1c88f4b1eea38c410a928e85b7345c33942d597162e1c5c282db16d50b161c89271006502462ef855f0aae33c2046c4db2749015e16a8057000644842f085df0a6e0a1c858808d0122339c1c88e27058a0b8c1ac82c905c20e544ec42e39486000c33b8b11163a2c4c247896f162a15f45778a73163e180c0d58f4502820f9a048c53705ee448402b82d5000614dc1438c990f7a0d2c33b408da162015c89082d5000614dc6fa855f050e177c31a86370c72315417182eb05ee0d6464c808d01222ef41d842f7a40a00ca171c0570006448429b82d5050e0b8c175c391092a0b22171c0570a6e37d42af863b0c6a354c6a0867285ab015c68785df0a6e0b8c16a85a11bea326434a8d8b06050b5617180572242177c29b85ad0aea0b542ee82e106b20e544ec8b1885ab448402b85e10a6e16b42a585750392177c16a8057224242c417185370b5a0d2c2ba854303920bac17b911906b23e7217bc5e10a6e177c36742eb8a6e16b43518c8f1ed10b8e02b8d0f0bc2177c29b8e2706e2004458982e30b4237d436286c118ca19344ac42e380ae4484858853706e200c401980111c4e343c2f085df039216b4829857503f60b8c2a982c485c72c4c4ac8343092a150458e42db8afa261a16ac53706e200c41a583b10686119437441f98a223b9202bc0570b56222c67981f9004e2c6c5778b1112de16d40ee85870d8a44145d4822480af222c29b923f19e233a42d590b104ca09ac3de80570d4a070457186c5066229cc25d868b1ed10b4e27083b6810b02149a742cf81d602c2166c4d1099631ba159c95f05de2932148c28f1cf904063728da105b60a7c08042898e3207ac86d8508850f15dc2d684470b510a06278826084db18ec320424184b60c8c159406f88a601bc211408d811a0bdc323406f800601ba105c03100e106ee15085f5000a18a20b3c3a7070505163568783048101c61a3807081d339540a281ba804f0d640f38a73065e0cc4360911b004e03a40b3859d0f1a2b0a013c359065e446c192833114e6079c12c80570e1a082c01342318a4e14742d4420b86b202860508032804f00cc36086c50b1203c49b789e321e2082c1408075004d082e5c0872480af1c34105825903ce0cc435780570a7e0d4c89193430b11082e1ac86c1065e446c7138a7312762b0a102c6a908fd07c604d809d141507160a082e28363055c0828176833f14dc034418f80ea11e20b8c55b0409053e2128e3f006240f41b840fb804a14bc1d280fa827b077c05d86cd227104de5808cdd12dd048638e8ed4823703ac2b8410b87be046a032c7e507220e5468b836b07da0da489082310022146428d8e4b086210cc22f810b00ca45a42df93b702e1019649f806504aa048409b8603027a102c2048944827b246c2078c90826f0fe4207840b18e50486090891b081e324a090c40b0812251a085c0110862117c219800f072a114c1e4806504aa03b420389130c06230c4a38409123903b6008843322d213e49a680ed09fe1caa076ccd922b502ce25a84b681031b7c2844023814e405430f401d8166008c01b901f0722064c285819906b2451c040801d0006029c6268261047e343c09c8faf085a4b640a5822512b1007605981c5228e00dc011850b038e06640c790b1203e0e44802801d0a361af40769187124903b60e2835901da1a441d0830481db46dc6b540a18046028405380370a16071c0c781932162407c802801d0a36147419382b9202a1a9a050c0370046142c0c990b1203e458492e9005003a146c19382b901420a22059d0b1004600dc0c9818f0a16071c80287e5203e146428d851d003a0c9c15c8dcd0bca0a2409b82eb0143071c19682b9059e047a043ceed1f4e3f6472b8fe908c63faa011d0b1004501fe21083170a0d009e11292cb03e1008e01b8683016203b4011914700ba123c40a850917521b6c9019343250a1dd4050813c804701740408cc101020e4462680ed01ce000c01b805d203e01fc18e8215029d007600e8193003a0204802851920b6147428d852d230a01748a380370722061c0c7850b038e12c45f28023010e02cc7c2821506be009a059c187031e142c0e384b120b602cc10a83db0a16071c82d835f18de317c08584a307d23d2a085c18f05222dcc7b184a9062e174434d832b064609b419d40b381663ddc7b084a3079e31ba059c20b0165021e8028519042a021a059cff908923bea043d05b177e2f1c5e18087076a3d72011c50b20b62564011925d03623da4043cbc7177e1ebc26390ed1799008e28581c7031e000c053814b202a08fc01192cb19a2021a00ed0050a3601740408037072201fc03a920301624a142cf8c4d003a25640d88a391ed1007600180b3175208345e088a7003a044476840b380060cf440a822480ff401428d842d0866117c92c810b0b3d017604080372162407c8029185206a0664272812109d213fc02e80b1006e000c03f8775250a06c47658f6d12960a1c51b8a3e80ff145c01b86830eea4d0c03f405d8102066427284ff228e125424784e9006e048434190050a32416c28b9185203e42c41c89189189a1dd405993431a9a017403fc1b300fd0176001805d0c1a173411f82590296) (q (ReplayFast.packedGroup 6 0x2c3420580b112fa01cc6f68e12811b2c7405b8b0d153a2d3404690ed12fa2d542ca80bf16a2000c12d88ef155e027405c81ff166d02fe54e8b1d169a43b45aa8595016e2c3404685cf081216ac83b8fed029223bc40083911c9502de58e8a9d169a023405b8aaf04b62d4405f8b550b22096447781eb0e32027420685ab01be289c4be8b3703b6172459580d10b960dfc2599099168226dc7ee40df817e023405b8aaf04b616ac12c88ef16a2103454e809d16aa16440b68eb8817f2d3404693af169a023458e80b7155e096c5a8825911de103487680b1153a164c513809f166e07ac38c8b49017e2cac32e837f01c23ac205fc40d0b6a02ec1df86c9182502de54e8b4d011a1c641a2813311de2054023872f12fa12fc59b8b4111a604bc0a38b5521da4ebc5138b1d1692027c0ea8157083a037c0bb80b7017e1d743b58b2b0ff631341b98454828f2c7454e8b4d011a04cc4778815097e000c5a881cf15d21bf434b8b3712fa051c26e8a270226314419092ec828f0c8c5ed4133868a2a745a6808d03d602e481f8b5125a22d0459b897d163a205409781db013a12fc06f8b550266289c75f8b490cf60c8c0ac8ae882672a744be8b37011a05b4089872d0632055413e8ac681bf02345a68815097e43b49d78a2703622d22046c08d01be2bf45a88b3702662d544be81dd163a163c2668a61220904ce57e808d16a22d348768a27220e1eac3b08b1d099e25f496d809f1539037e0468b5101be06a458640df8266289c59b897d0226037c0468133031625f45138b3702262bf45a891070f561d841948ae9163a133c862413395fa02345a88705169a43b44be8b55166e07741ab87a51046051c1938ae902662c720a3cb4d166e25f457e8ac713e60c1c08b85d908f22d0486d93d0827b3bec2e88ef881c310745a0408d969a023451390ed16aa2c7457e800311de077c54e859523623afc5a4408d811a2a7206fc9f3060e063a046c16d000623bc57e8b4d0132068c5aa8b1d01622cdc26781a512fa4b6c3ae87590eb61fec40487a510821b2436580df08022cac1bf8b4111a604bc185845916920dcc04640df83be133c04c92db0eb61e941a888410ebe16bc5a6813d1d6a038406f8b2b09b6069c0d6814706fe2d242088b40834b2bf40b68b1d166e133c00180b103462d544778099169a2c342058eb504c21b1427c413d81322d3439e813d1a222d241d98ae909b6442a0d1c00311de2c740ef911d0f4a1dec11e418b96aa2bf45138b5103462c344be818b034a06a62048b1c834b41f43d4883b0bae2a720d1cb55144e06945a68b5515fa289c83e87ab0ec225f402381e916aa289c59b84d1034506965a88afd11de1da458e41a3a5b6025464a418b944e2bf45aa8b51161a0774369840909a6163c53091368293301c207818b00be15740d1873f0e8a208c4238149065a0cc45bd8a9d069222bc34241498316157402f840f03461d043a981db137649ac2418113029206944ab8a9c8347037c54e809d0da5062e4bd897d0aba25b2098d3a3156d03b653f8a6f14e903a650c82cd17e231da05ec4c500e1022e50c8075047501be1168533001e0054038936e80db2c644b7800d163a2c4c243806d20ee01ba036cb1321622c64045896f00da003458e871500ae007424785e3007e43fc58a85bb0afa2bbc0f58a9116c2106440286d725ae24da045c08b001a2c7458c871500da02f4001805716020dac1b48d1707da003c9db851b183a0644076408b963202f40068057007e1f94074406d800601b404585bf0ced022e02b85e30e2e02f4217806d000619da036c06d00060194580806d00ae1c542f185bb0b7a13e49db9169007e11dc6878003001a123c09881c10372071c9a692d305b2456c1b8808b05ba12fc28d92f5163a25bc5898b15162e2b3c317857d07de1074176874f15de2b6c1918a18826301b424780570e2a178c2d8800d026243b48c38ebf097e062c58e896f163e2c4c58a8b17034606a2098c06d00ae13e401f87e5216200740068a1904c204c41ad81b6826304c43f58321061a2a4416d896e826304c423c41b780761bd2098c44506420c34121898702262e12036c057007e02f4001800d11c603a4036825f160103a638a90770b3624240db814f08e61a82036c06d017b000c162406d800601b41d8406f9212053a036c03100de00c45c6867718b201b2006c0bd026203a424a92d90cea1c440b590a5136619cc84889d71476201c20b84e91a1e4db437481b5203e12f400683c1131903a605e80e914760bda16dcb250486050409040e9872203a405e805711160b6c63f8caf171a122c11242db8a7618545ee8b8d16b20892074c13101d2125458c40e9826202f43398a3b082e43741d580e88587147c2bd868e817b42c409880bd05b600741c883af09261254171858919de122c928884d0dda1b7c63f853b203e060c00780130c664eb427582c285c70b8c09882db092a02f402b8cdf0ced0b8e09882db092a2e3405e42db826219cc29d82d385a600ca11dc44508f102f609880bd075e00c46ad40bd85b6007402b823b05c6266486e901f00222a4455c8b61017a2ffa171c77f1e710b6e33990dd01d303a44b7423b8f0a3ce2098cb1905b6345c913839108ee11f4248871122fe01141b5866f18fe348c008862d0c760b8c25f84971382) (ReplayFast.packedGroup 6 0x444196815082b3134404c92da829b04445a9814d02a328940398b4a829b05346844111829a09aa039cb3502a202340b6814d11da10540eb807316a61bec268860306aa2b9c4bd815106420442039cb3502a205b40a688ed082a2a6c58d801f20ee11dc0398b0b091e25ec59f8113025e44cc19789b880e7007c0a6807311d905460a688ed15362c6c59a801f10fa2c2c039c97b022612140394111958a04440b68318829b053457d8a9b04b22ab41bd8159144a07540a88b531636007c04f815b06421e7c573415b803e05445a98159144a0dec56292b50ebe1df411e4159829a2bec1918ae71536054412c8aad044205640cc85ab23de2c6c214801f1f3105660a68afb06462b9c54d8259155a08840a8832d03ce01bc2d5842904063c8a0a8cb4b029a2bec1978ac515360dec8768815144a2c6c12c93af097e2ab45a392b50eb20c943cc912915cd053659a837b069e2d2c0a8808d273205648768b5302b62b141838117029a11e402d8193046d056e0ac815b064e2b9a0adcb4b02a202340ac90ed16a6180c1bd834f2732077433e8439003e2c6a0acc37b1696054404684870e060d3c9cc8a2526662c6a0a8cc1122fe07a41a78be1192901f60ee87fd00f9052654d84031525021e5c0876e80d719cc046406994224ea41884027804e000c6724027800608c42d5813b0d8a2ea467980270e0e4e9c691806b0a3215dc03492c11b5605241068e2702761b145d48047000608940434149800616ac3628047230a389c163406b8276000c2d58231004e48fc29b85c2804f000c67985ab0d8a2ea40cf8587004e01aa09dc35919161abc35d815b000605440d9827f000633cc64581510c2e06cc0a487c50d8a1abc09d85dd0c7214dc2d485771b56070c140415199161abc24f800326810526645813b0006052419986bb0d5e0c1c33693410bb905261988c8a81db3314076413b8d82000c154843a826f0cbc17341038272167a071c4d3195503761ad826681a736640ac814881a307ac38c805380a646ba057d0b120ee02bc05cc00309ad02be0578815032e000c19690ed017226cc2ac808d0fe206ac4d580b501a225cc4b088b704be25fa068c2f31e8902e60578815032e0cb40018d17017204dc1808ab8817302bc19680b5102a065c0f5800323121c64191878d0602248405c810d01a2448405f40d181a239a41498e9081a302741c288b702823b4a05cc00301720e1479740af83d61c6428480030162034419286c5065e01d40718067015e1d9408c812081a307ac12d871901a2000c07180dd194a204c0db8e2720f6034a071c0030471037600180b100da383c73f8e6902821be44b040d1800602c419080750472046473440af929639a2039c09900be037200fc073015e0cc403980af21da2ccc03980af21da12fc2608af9168a1a1c0b08bdf003e000c0f08b4b12f22a64130859303ba03140e8817d01a21c1c21085b103a6089488240d192f22be40468cd30afa2cf422f813b041d007e5ce8bdf21da007c13a80d112460d3413582610e121704326829d18d2334c0a740d1a1da25e413a8b9d17be1a1c13582610e1217041998ac3093e045c23c803302060a7200fc68721da2c244758af912f2038c046801f22424c12057c15100e602bc06884bf0315038e20580e28317461c135415190f202ba091c2f3011903462928073097e2054068812302a213341404151902a000c1a48e47091e0aaa068c4bf00e6078406888530119048e03981e1097e214a068c4bf102a000c32480d1099a052c59a897315e61bac2db858f1461034625f8815000601cc59c8b5312fe2bfc0688b4302464f445874123890e10242ed40d1890218bc617407380e62a0450e84d3167101ce03984cf166601cc26784c901a202ac59840d18992133c25f8b3110ea25cc68786870e161f5423b848f092a2cbc046812f02a22c8440a87b50a122bcc1e081b503721c0c3c9812303162af420d844d237e03443ff8b350f5a441a0a8c7d5092a239c9d7840101760234579870319522a52039c4bf144628742608a2100e64b640554073943a288c38584bf011a01cc50b85031292123c50f88150afa2852039ca23143a13045108073129102ae68b912104a901ce50e839510ea233c6f7840b0156289411c80b100e502ae046870119fe308c0a88a15065e283a039c003072a017c0398e12810b00dc04280ab063d097e04e85952562424c43441a586964482014c029034a377a11dc047046f07a464a420f902e0c140a74201849a28ba0ffc01b08dd077e32a808c83b7307404640b7816e1efc1478cbe839f208c30e40fb9f22390c7de8fbb01f63eb20d8c20f0f2d06b60758032804f000c01341a98a620eb20d3c2470dc1062e28b818a834b00dc30740898112129207fc53b25fd00660da80fe802f005c00c40ad85fa02b20d1c4950401029611b80a4831f14a4523418b8a4223da075c0eb0c0905f62fb8468826717842ef84fb086604cc326407f903a0b4403f4159851e0a4c7614149835633ac1468d98828f343c29a90530b5a1b8c93241338956038622e855e81bf23cc58440d18e12082436340bf86b2090a05cc359016f39fc1488e90811b2cdc4be8b1d153a02e45a88593016e2c34204808d144e027c26783e502261f2c3b1817c81732a740468a27000623bc58e809f016e))))) (q (q (q (ReplayFast.packedGroup 6 0x42c401e8f6c840b0e447b341f983f200f401f87e50d3202349038c1c83f332640d2d0b1007a096c0fc84f90b82019c1028f39153202347b586511ede2d84123853b034a17b2102c5c1007a019c27c81f9011a2d3c59992810c063dba0fcc03d0725068e01e84f8828f42c47424145807a16aa09ac345028900f6099803d0a6a177c0d18147082d00f64e48135034600f41d84135826a085a04dc09b040906e600381f91c3d068e0dc8135034506e61d481a380b2138401941338a6e0164360803d05ed047e09985ab023e108a0a6c92f1282121c464413382661e541d4853702661e54909814c826716ac4d8811f9a1e14dc539870b22420d2c9888cf30b5248fc20f8e27216200f42b98575034604cc28485f90372047a099c02700b204cc01e82c51905085e001805919b504ce6728d0f0a6e177c10b814700b208642d08132842f345c29b805905a502ce05983f323fe12449254211813628d205ec0310179083e7428f6d07c23da2100c34d275107ce03a847903e6104a0ffc2290dad07ee589896f022628620e2c651011906a637986d6832f12144bc4195864a0ca424f418d8aba023209acd17007904965289333186d046663c8f1081fb32345928c5b196a0cda064c23b007700742cc402d8076426c0ca851909d613a43c591c3005a39ac40986db20c23002003c007244d02966f88b60800f001c06490dd054e01d40c987e7078635a47b7816d1ad201647178e85004a2f547b68f690d360f8405284191e35032609280c921ba00f2064c007024a437406482b11ede032414f82b1023243741d483af072a2f5479c8ca31e923dac7178f6d0ca206a41b08547246220946a4856b1e36089c42183271949032686e83a9019200ec70c856700ea46ac65d923921b6063407e84df026a126440a90ed0a121b7439489930fe23eb209ad1b708ea1b74372824d0439032601d8e1900ea46ac064818d01fa148c84d8517072d049600381c51b7e3d9c0cb864908ee00ec09282b524ce189441c91e90faa04d414a4125824a28cc0cbc1fb024b00ec153847703ee1f14092819709be080423b81ff07ad07ee0fd808c832f065c72341fba1ba11dc33940098a5e3db2003c007007243747b740078076001c6a582a70ace0164300803b053604643f38075024a05b40c984df1e5a328c7b58f0d1d0a3d947b68bd51ed215241f08365087a1a6c0048f57041e12840fd8b611a0a3c6a0fdc1fb13ed083e26c927a83f70fc40834007800e0a7c70c40078076001c3e18f2d00761f0c79c803b0f863dac147803b0ca22b1c52e81fb0f863c320fdc28f0579001e1588f391ed63c347968007072a489a07bcecb01ee3cb20c5c7170315076e1538d2a838b19cc0ed40e181c20f7c1ee8fb481c33a9c1ed8ea2812f3d747c283d91d15015e6068f42807b007467381c521aa00f40708c151c1e015c23583d3012e393a0e2d0b100b200741c88e2719ce015c10881c5041e03840fd41c5a0063a347408e691d2227a40e2420f803a015c1088e2707a611ac7af80e1041d084602c8e7f1e720f741e98f3f07023cda0fdcf6b1ede3d9479c84631d95038629b83710022004c0fd821124aa414c2188cf101c108460fd853706e2004c00887090b42177c367864d0d0e31920fdc53706e2004c00885ab247e4d0435d81fa841f3d8c7ac84631d9108262c78a00812301d4048420588f60ba417982b2802b0054007807083e74d140898117147907265358498837b07040dc8a7d097106966ea863e82d30fac423936a805b031c0f486f10dea00b49d44167891e0dba0a6c059006504ce8268204823307cc79640cd9ece38bc7658f6f1ed6059c78640a38cd60a0a02cc059041d02463f88119035501661ac80590e2a098404887bd04120722048c13300b2177c0a68d0f02d2028c0d280cd0a6e2e5c04840cd80b2177c0a681330e2a05a405181a5071e0e2c06684f4834b06f41428acc814705a402c87150bbe028c29b8df482d3069402c413b8e962952099c35900b2083c0b4813b0266456a09dc1b900b20d2c24a8305041e1c540b485370276343c2ef8261023e084467880a282d314dc20f8059069612540b483070a6e0dc42a1800f0a1d05a612d888921a904ce02c834b02764354008800f00ae14dc24a83050e2a0ea423b848f1a1e0b842c385df04c204cc2d991af0c5a1b941658643073a05a408f81c10d1e023415588810b8d016602c820e814710842ee821704b60db200fc01f1631016602c85390146015c00f8f688147177c05140cd819a3262051c2230d8a17840e48537014616cc2ba86390441088e36285e1055e072429b80a30b6615d432282218dd20d0a051c5370b59016664c813b01be01641d491af0ced01661078c6306b2037c1d885e10b8214dc09d82871bea1ef42108059038206e46be80a30609083e1ac813b04d5083600186d481bf037c0018a1083af01d445a8478836700741d8419fa5fa098202fc8e700be25ca0c5c5790bc505f620c863082b70bcc0a741518542422a0a6c2a90d82088c18440b5816a2ae2039cb3512f605340888ac500e62bec177860b022e1d5c3d3878f052d01ce5a5815110fa05345a58073144a0c8c573867d02222b1434b897b166a2c2c58d84290fe505460a68b3502222b14305897b022e1a5c4dc862503561c841ac8f448223) (ReplayFast.packedGroup 6 0x29203cc135003a345c03c84950cd202cc07d895a80f3020480f8013001e04d4858801d0a760e448ff92651cb6025c1e58bef037e03b468b92d925020e440e081b50a121b7c1fd915b003a14ec8f28589037e020468b92d91baa499440a81350166038437f80790cb2051a052c1352162007429d91e50722345c86e82c702ca38140dd80c903ca20544d981d124ca403c37f8b99022a032c0528270819314ec86e801d1c0a05948f282c7203e004c00783911a2e03b432f86650926060c09c90b10c6604dc1648f68816704d480f8013001e007429d91e50722345c86e80c90102059470280b301da124c0c1813702730584428821a826f206c64440ed8a7647fc93281c8816714ec86e801d23ca04d40648081037638140b2901f001e42c468b81e5102a26cc0cd81d124ca0f2c6f886ff022a0b6c1384081a03e004c008800f0722345c29d8a4b01da4b6405991ff24ca396c1e481bd17de0fec0da8080826b00f41c340c9819203841e383df1dfe0504731411f89d6437450c8b132162292c0898ed081f7047c85880fa823f158400640fb801a13ac7c28f6907be3a2a070c0e11f4d03e6387819081ef077c64640ef859e00ca066c03d00cd032673a8ea30282385a047c4d125b501c61d491ae80d3263c0898b9280c30004023800300d1009607d8ea8801333bc000c00106b2009402390b1000200240ed830e801342c4130823f004a00247868061008e38bc7b5802d874e0862004c047216238bc01686490002016406a8f6b00120cdc7a489bf05f2023a030c0471c5e03540208060804b011c64a81e1008e42c40a380250b1238bc01686490002016406a8261019219a47b58f6700120cdc1d38f4900e23c3412389bf03fa0be426a40c984c2000402c90b11eda07840f48607048e092c023802d01f2001c76580cd0cc62e7c511860d18cd01c602390b11c5e010411f8147004a0354030c0610e6240640b78f6a805b00040168359019100b6000835901f2000402c8f6d00e200b42c98aee819303cc0004071869e000407980c9069e000402c80f91eda01c401640c9869e000402c80f9008e03cc0468305060e00b47178f6d05760a2c2c985910b161634064889511220aa481582991ede3b2c7968ca301ee11c428a85da8193000402c834f01e63db407c802d0b26000c06486d31ed503261a7800100b203cc7b68003019210a2047c0e703ee00041ac8c991aa6008c812824f067a023c19a409f813e43ea038c59312dd000602380332162001c0b180a100023b2c1c88071028239944b64071808e38ba000c047061e0e5401383a91d9601c407c80d5028225840008f6b16c21cd40048419105e3db478680ef0b221d5408f864912fe08fc15d813704c1028602380a081df3e4c2b2402d8c22000c54d808d15322a344b0802d03d207742ed885d08ee122424085b50b362a3c54b8c87152500b601680031456098411f808d153225840778167152e15f40a540ef84c2011c08e80270006017406484291fc900b60018a2b004e2a6c0c6888304c2011c23b8071153225841b7811d0b32050c214802d1de102f61398552808f011c8bf40718272011c63180ef006200bc00a889f1ade01c405e8f39026a09b40ae83fd011a27542a04139a16238ba09aca8f01f20e8c864825906420cbc5518ad910be2c3a08fd14d233903e60018072804702a401140eb8ba23fda05cc03d023d013e069855313b900ae05c804f01f200ac4f9803d005600fc02780b9216203e406b80030e2e078c2468b6305ce1b5c075824116b500ae05c90b101f2035c01e8003029e00ac12d81e306461234075822d017e4c02015c0d7000602e40a7804f216203e401e9301158609842e08923113200ac03386250a7a034a07cc03d18f900ae0158242809f013c1968135034a2e040c58816809f013c50383af029d013e0018d0f034a11dc246803d006201c409c804f01f10696503818b026a0cb406b803d0006126414a814f001600fc2f682dd038e19dc1d59082831700f415b413580060afa096c14f04862fb207cc03f08e503d601e803e81b30c4c08640d78e2a02bc02140cb87ea100445e407b8e2a00f483d4025804a38ba005d0b100163daa03bc7090087000c01e8c74801742c403b81f91c5e002c1028e64801742c40038ecb00ee051c0fc8e2f004a069401e80090b9e002c1078cb10426032c4128f6506ca03e42c18f1b09da010c020818a801742c40038ecb00ee051c0fc8e2f004a069410b803d0012173c1098825105e20a43d8883520863c6c20c85831e1a3d5c0f78041199a07d4929856306c601ec2b683bb0016036406b812d0b7203d409a4213a49a14040c5cf49145e3c3203bd0b100ee001c765407780ee000c8c44077a1623da4109803d0a7601dc2f981cb06f101de8588f69042e000c24e8f5707aa15b41098037044200f400485cf1eca10fc11185970d2e01dc412924d0a023d2478687370c5501de25190b1007a1ec43f09209077a347478d80771e5a062c150853c844720c441987e10e46144c68642138442085c01e90b10012000c2e78f6f0d3612747ab856d07aa088c2cb8f65042620c2111c69b0ada0f542cb88330e464934280850d1e923c343278b831ecd08868588221044638bc102c3a70409088e11083951b4508868588f490736086600e8f66842f)) (q (ReplayFast.packedGroup 6 0x254c98589ca811f0184584802506b2023c8a38200811f2c2402e86b500020ffc028802505c2000c61f87ed261630da040c02505c24d643d587610006455c36888491376023c935406180ba0144584802506b20b844b78a7b0f561d8404b8201012a01841b786b5097e286496d8b1280c32c24028805d0102009461982e112de29ec3d3885503ba11dc0308427109101860408060812f2c24028805d010225bc0ee802505c2000c61385b50da62122040c96f004a0b8438889fb213211dc58993271431018600186d280bb0144382833f004e2c240f4802505c2000402e806f00c202044b78c2d184e077453d867b0b6a1e8c3d288490b46208c5368a6917ea12fc325885318650206000802700ba01bc028802505c20ffc4e18c3b03ba22b45bb406f98820ffc61a4061804e000c493405d804e000c030892700b90186584802700de00941ac8201189a0dcc04a805105c2228c4e68c5318ba29ec03e87ab189e1d841c4826908b6296c0ab817718950176030805d185a130c589406f804a0d641008c4d0342031c0f48711125a214c12e818902e1018602e84c7099a311202ecb09004a0d641008c4d03420254063805103d2017403080a905ea24441304061999204ea02ec8a1160d0146012835915d9009e584802506b21664013801d0401009e58488750b3211dc012835905c200040018315004e0ffc4b78bfb162630b43829330804f2c24876859908ee00941ac82e1184e270c5fe87050249009602380250002000c050936f0b12009c0f384ef0449009e0128979004e288c0ea8a99000601cc57c87051632164c04f4027804e00940008003018e0892013c1e1008e00cc00e80f0804b42c4012402381ce008a012c02503d2011c001802701424ea43b5811d26de162464a805101820b6451785d5102a1c6442782c10a7e145c28f85210dfe054408086b11b4217f42d384512006066c02e80610002000c646818480c30004023800301aa2f1407e818480bb04540fd8478804f009401382d9008e2f843b54027925a0094001852103ee304439c851716b20c44000402580c2011c050936f05ba1b7487782d7023a4ea404080271822009402e81e90002000c64a808d02a24f3c04b832100de061465a8c8c812f02340238b6301b21efc16d860912c900960308b8100ba011c0408c11004e02849b782d705ba42ac36e90ef279e054423c802508823cea040c061008e02048a3936e81032e0456582dd093631ea030c081008e0284030805d03d2000c0398c95102a025c7a080270d8a08340c68128812f1dcc0004081808e028408e93a900c2000400182e700e6462c40b8815065e0c8425f852b0ccd01e6000804718b60e64592406198222f84030405d80f2011c0198097014a07a4023805d003a325202ec00300e600040238815160a01742018080814b000c0398c11011a052c4b98a950dd61c0417985b7102a2af425f832f06422ce48868ade812f000c0398097182202344b98a950dd60bcc2c88abd065e2ce204bc01d00c102069d48b2080f301e44b9810f029608fc00180730002098440a87e3051212fc50e832f06423d040ea8b3915be17442e9935a80f311e400180730002011c03c93a916420ffc5894079812a2a544b9814b047e000c0398261102a1c6485d84bf143a07340ea832f06422ce456f86fd1bc9004e68b8079002613ac24a926509d20e4429d8081141237c40c7408180f249fc29d8d17002613ac24a84fd0ade188431284e9010200748f2827b067202bc04b82590b96044411c89ed028d025e057857f27520992009c08100f2407c00781352162007429d91e51a2e43740598013092a066c27e862524ca0c9c1e5856f012e000c27c800b276e08d493f832d022a0b6c17888b8812f01e400984fd0a76345c24a801d23ca18942b78621065a0294133884d0afd004e04080791a2e407c009800f026a42c400e853b0722138c1bb80970cbe1994249866903060b0c0708615056e03241e282250195038668b80970926060c334866500f20ddc27180b30102407c009800f026a007429d91e521ba18a46ca886d09ee1a3c98980f9109a2b0c8588bff00ae0f7c13c81171cd102ce0408079203e004c00781352162007429d91e51a2e4374059866509261254334818309c60ddc07086291b2a21b427b868f262603e4426899b17fe250c104805681c3197c332853b1a2e124c0c18079092a0ddc80f801309c60b0c3348081001e04d4858801d0722185415b80c9078a229c065ccb1028d03261e48ddb017902ce03c801d0a764794312809709fa15bc1968261014b17040c0409780f2189429d86210be249948ff901f001e0e441a183c9235e332a040c96f0a76003403c862501020c9c932901f001e04d4858801d23ca345c86e8097065a08cc16d82d5091e2e22040c53b001a189458984bf203e003c09a801d23ca11dc3008a1909d613a427e896f0226113c3fa87632502075458981130a7618842f790b121ba1b5c0bc82db04f605545b24079a03e004c858853b21ba01e4589800d23fe49946ea8e5b01022864052896f023e044c40a8479134a1bfc0df8bef01d23b42052c079012f4a04006c6690019020629d90dd003a06ec702901f0026003c09a90b1072247fc312926525020c9c1968a6b0dfe0b54119896f17ae090a03cc0792506) (ReplayFast.packedGroup 6 0x540108295101e049200ac0d701ea0052018c095011d00562708031002a030414a40958062407c035408fa16238a203ec211012d01de0538bb5013e01dc5d7800b080a01ec5d94077813e00345d9800b08022ec2036c58f098e0f8a033c0a903e2051a013c027065e01da021d20700ce00cc1ac804280cf019c34040438086029a033c6130c321d240e580a4802f1c1c00b40438c2618640e580cc807b00f4408403f872a0fb201bc39f027d00ae05780a4804f0cbc0534021a0ee029a00dc145003600f401080e7028d008601e80a70662040200dc0a9066200f405340178086029a009c35902210036009800d007a2e8411593b7007e16fc0338cdf2162005c018802b07560cf40789285020e006c09681b116b609c200bc013001a00ca009c00d007a08ac1a683b119be03cc17093b7174216fc00b800b060e0c140098373052a0234744802101b638ca010c023011e01f404a4013807a00fc2df93bf006e0084058827705be030c067400d807a08ac9db8cdf033e1262001d0b100261b0c80f8011003a02e486e80031d1639a47478e8d07b617440068b13087e3a1c07f924b05521f6c197806d01ca39fa001c13100261b0c29d91e5003a43741ef800d1626000c06d8e351c361bdc21f8a19025238c2001c3df00261adc361901f001e01941c880b9004e3e0c7a785d11fee000c0c88f5c804f0f7c589800d00261adc361901f001e01941c8801d01724374013819100061744769819d087e28640948f74804f0f7c0138a1902e6067476480eb1d8d009e87680268263004c05c86c302623e141ee8b12826302e486e8ed500261b0c7c283dd02e610fc0068a191eee04a619980fe824f04f47744085a1da02a2000c001010902e600080b8824b00040a6411f9a1e2fba08ec0010261017e000805e822300040eb410f8002342206ec00101b9042e000849c80cb00040324103800212ba01ac00100690406000823881fb000466d40fb8002094207cc001125103c66878bea81db000433b40e980022b8a073c001171903860008d8681ab000445a40cb800227b2064c0011241031e000925c818b000445f40c19a1e4c0a059c001124902c668790148153000405840a7800209aa052c00104c9028e00088c48143000447f409f800223ea04bc00111f900866878020812b0004474408f8002237a040c00111f101e600088dc80df0004472406980022432030c00111c1014600088e6808f0004499403b8002241a014c0011255009e0008916804b00044754023800222da004c00111e1000e48c80018002014400140018002078401280470076008c0548193014e06640c3824501ce098411f8d0f0296405409381b3054600740e140038012000c014800121da07840238711182224b44299099004e0e3424b850507d900a601d80290047008c00040298076343c07380010c3e029c44280248047078403040098012000e445802506b200040f0804720ea0094130802305fe0c9c13140018052188c01d8069000601cc000809500522be44bc8a23169e1c140bf8bd915860ca4572406980521a5c525802506b200a460f8069043e000c0398001012a0094170869715f22a645cf90f9101901a6034803b84b200ea034c69700020254014802505c2307c57c8a23101a1eac3b08d2502f62b940a98157168a1a4c6ef4001804a0d6400082a900de0cf2000c02500f20a9404082a706b201bc01480590006326419c80010146198c0ff8f9d1e3a139c62b8a0b00d23b42000c001004e00940378359193208fc01482e10296065c2a74001804a326401480010006023c3de8224811f011c012808106b201bc2c489eb1bbe40bc023808100de4dbc1be8029004a0164001852509d610a41eb8ffa810301e40408419004a0a941ac806f005201647ce8a991e3a139c62b4081805200040018a11008e009403c8359053200a40408a77076102060128079050a0d6401482e106e6023459e8af900fa25e203cc02521c601be0408079004a32645d387bd00dd01e60128c9901020f3415482a7018a08fc1ac8bf72162095c03c8305059618340a5802500b2023c62b812108921efa047c029153101e60128c99018a02041ac8bf704ae0f3415482a70cae08fc85880290e0e0be413189bf00f210d404786630bba1834343814b0cf20852047c047076101e601280590002000c013807903b102060128689064a09840ca85cb00df0024014c0470052047401dcc99004900a601d802506b200a2013c003004d00a60f4802900c1009e013807280c3011c64a4029805200741b74051800601cc0008409004d00a6028801d0052014202ec5d10215014611d8047228e08da014c02523861b6c0144027804e000c028892700c1014602e8051004e2c24012835905c2000461a89cd00de29ec10081a10f561d840408c5d18962734451857d189e023c0b080a90205023e04a8a5b14f24b6a040c095139a07a438888532132312c25f92db14b5018602e8051161207a40128359000201841ff80810e2227ec429909908ee023c10080c70342156c0e985dc811f009417080010006270c61b93270fd90206000806107fe2c24023808127522c0a040c08f00ba2c240f4849b0102426426e81610db612e4073842b0961020604a806100a2332404f8081012e271204fc4d3099a294a04bc02505c2))) (q (q (ReplayFast.packedGroup 6 0x7c0068027003242c47a0800f009a000c0198e3700e6003400c86490082005c24d805f170204ac2c88030803f007c858800f00060d740068027003219248bf803300820074646824b0129007e858835b06ba003401380190082005c00f802d00b6002c190917f006601cc00e8c8d1da638dc124824b174e05043468b810f7a25d41ba8970805b42c4006802700323d02007c00f01f9009e584802d014a010400180dd004e3db2016c07b002e036c06f84f30f7a46bc83b871903d62e9c029846103fd00663248020801f483c006c07b001e0d640468713000e0032007c47d06b60d6404687130032003c00f80d906260224056400f803245fc1ac808d0e2600cc32f9159001e1b5a00cd17f011a001c00c80df00823dac717802d16c1006600c8b08806f001c0464029816e090a013cb0900c201ec0398b0f01ba01040038dbf011a009c50b80231601009e003832d001619848b84019804e023200bc017007e10648588029008a00dc00b807b000e006201bc037216200a41708059012e091c0224037a16200a401b804b08320122026c2b50006001c3124049a1ba1efa01bd0b1005200dc024804b0f7e17d41508859002e01ec04b81eb049e09342338108809700fc00b4049802e000c1178313034e14f201bd0b1003e005c001807b012e001c38c824f012900660e28c8c802f00641b38017006d006600b8019006f00dc06780ec806f006c01490b116c1006612381070636006413080cd014e0d7402a81ec8053029400e807b06b606b200fc2b901a6002a00bc049012e093c03d801700820d641ae84f7003e031c0548029065a035c4ea80b9006d007e00b8dbf0096012402089f50fca013493192670006007c62b404d9b7e01ec1ac804105b600f2025c04900f6005c02089f5055a0d6401987b702fa03dc022404980f6040c02483590066013435f4049809201ec00380170086025c127804113ea02f40858c57000e010c29240499b7e005e8588016808f048c0054017821601ec4fa801700820d741ad8097049e093421b8047065a0cbc020810101723a3a023c04505c2002c03f80b6802f27d4020804505c2005c017917e802f01044fa8c8d008a0b84592900305b6012c1c886310ce6005c8064045817e01ea020c01b007f000c0a2403d802e25ba01dcd2b065a4cfa01ac073019602c2014c01d0052057c04190df014a00ca014c0a5006600a40f1811a805302940774017802e01ca011c40d0dfa134c071884710d6440200bc023081a019c03d80170052000c4bf4029802e035c5024017805225842c9803512f21a5c0a2864909ba0cb400b4037801642349318056802f1a5c00b8972806b25840118037007600d44b8403b806e00a438089610b26008c4f0936b107e25cc41192b0806f25dc4b0809700460274206889b10d61f248b6806c805300a404640358dfa164c0b4402980f6001c4bc4027800e01ea009c0070006004a00bc4cd00d5002e00b8ac3001602d403b40179586000c0058077000e004e312809080170d3c03d4007800e41dc24a847c800f21f41ac816b20ee002c003809701a201ba005c35903d61c640b58815228e00f404b80531972005c8bf865f22b2003c36b80130192002c717401786b207ac38c816b102a025c0298cb922fe451c01e80170f1a009c06491a11c89009e8bf8b611c5e092408e83210159005e1ac81eb0e3205ac04b805300dd004e16d8c9d12d900460b7804100c5000e04d801701ca04cc01390ed008a004c00890b1003a000c1c8802900ea400c1ff840d00ba03547108ee7006e3c02014c075018603140d58121020e02bc30480b28023004401390ed00ea011400b8133216200740a38029006a17fc07f842d2596123c03e4035804e43b403a90b1002600d429d8c0e806b009c87680752162004c6078371001e04cc0228029003a051c013801722ee0f2c3618133004e43b440a8049060e0452014c0270e16136c12a850908da14ec07f81b5023d0046072839506d20dac1c8851b002200fc05584328027005c8768073010a004c204802880270214022801721da004c014c035028d004e0398477004e43b420680a100d2011c247870101aa028c0148c0505e6004c01d4045804e43b403a813300860954248849501ca01141c8842d007e01cc94b8126802f01940f58017004e01948768075143211140f587d7060e11e2032c065092a009c876870b0a12367425f847701160b841ac896f162643b450c8aef0f664a94382809e80cb009c8768d9d01ca2c041c88065037103968bf83af0faa41dc1a686c3005d01ae31292ed1ffd00be01783af07ee01aa02dced305263e2a00ac05b0029022e3f5808a80df01cc06d840f080601ba06ecb0f0b2201ca010c18d00e5002e005802081b7002c9c74073801601ca06bc00b021d033600580dc818b002c54d40c3801606ba060c00b094d02e600584288167002c07c40b1801603a2057c00b1575029e0058252814b002c059409f8016324204dd07700f5025e00580a480f7002c053400d88862e42005c00b012e003403d80de812f002c04b800b1932068c076409781ae03b204ac4f70771015607d8055040e0872025cbc504861efc5928c5b0ca221ba024c09b018900c6301900080432a6c0a48a6c802b023c017808f0fca3ce40188649029e45fc105804b0092) (ReplayFast.packedGroup 4 0x23a011c395001a2d8a00ec395011a00648bf801d003f0e5400680c8803b280c66b401780e2000c0a290b1000600d405c8f6c801301ec039801d0012025c00b8025167a03840098099169e25e40978325003e2b940768b270682055425640138b2200940118b188013004401b803d001201cc2c88013004e008c5898b7f22560562013c6fb00a2262c1908078801300f40ea8003002e00440098b391686044c09780030012026404b8321003e2bac596834102aa05d405d8104803b007400380170022023450e8a1f0022000c51480970c5e1bec3018073002616441908a13003e0d0433e8a1b0d3e16d40e7401d8022288a00bc011091e288c2478979091e2ccc2478113002e0044020835908f207cc01d835b00720c841218089036d005e2478493002e0b84043401180220036006809680230cb419180111b2e1d941ae81e3021a002c1ac80d7003a16040278011065a0c8c04484df23550076191832d0022365c1ae81e306b208cc65d810d0016005c069873b2116124c32f8a5d03510046196820300220cb40058359003a010405f80290f7e0a4c70c81208023025c1918359065a0074020823f001a007c1ca83af22ea3234008804d01da2d82008c041002e0464592900305b6004200fc0172531003e020867f1919003603d835922fe)) (q (ReplayFast.packedGroup 3 0x3a000c07b0662000c0128a2300022a62007c00d151d0016000807300262d3a000c07b000200340028359005d00160068009012500060068009055a029403d800d001200cc00a80990002006c0218325065e0d6c002808902da16746a3803c800b0024318800f011900063558005001a00240b680ef06b20aa40008334803b0cb41ac815b0015006600f8395001a45fc00c8021018a202c040401980320e548bf80231cce0074001800d004e180c54f4027872a003454a4023803a008c0138029072a00344b0402985c20e54006807b0056464c3ed80d10181009e011839522fe0aa40474023803e0e548bf8023204a) (q (ReplayFast.packedGroup 2 0x1c54c800900e600045cf80051446003437e807b007a0cb400582fb0c16045c568899506462b946f3826f0f221a7a007c007166500360008005145201ec01e832d153e002c00883590066005402382e505f62b52002c007004a001454c400780f6000c04b801720ed000e001800d1531000e03d80070032) (ReplayFast.packedGroup 0 0x28007000601ec01e8a9914460024000808d19a60072000c00f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30696 : (runProg 6 (evenMask 217) (s30696,get4 s30696 0) p30696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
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
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z7852 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5051 u48 48) u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2034,(R Z5719 u102 102),Z2034,Z2034⟩,⟨Z2965,(R Z6692 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4174 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1282,Z5186,Z1282,Z1282⟩,⟨Z2252,(R Z5806 u102 102),Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R Z6908 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4822 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1443 u76 76),(R (R (R Z5268 u20 20) u84 84) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2496,Z5960,Z2496,Z2496⟩,⟨(R u63 Z3269 63),(R Z7170 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R (R Z4938 u76 76) u86 86),Z702,Z702⟩,⟨Z1797,(R Z5380 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2744 113),(R (R Z6208 u18 18) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R Z7286 u18 18),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3773,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1025,(R (R Z5068 u20 20) u84 84),Z1025,Z1025⟩,⟨Z2095,(R Z5747 u48 48),Z2095,Z2095⟩,⟨(R Z3012 u106 106),Z6746,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z269,(R Z4574 u48 48),Z269,Z269⟩,⟨(R u94 Z1321 94),(R (R Z5208 u20 20) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R Z3200 u30 30),Z6977,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4877,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1527 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R (R Z7199 u18 18) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4980 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1835,(R Z5415 u86 86),Z1835,Z1835⟩,⟨Z2781,Z6332,Z2781,Z2781⟩,⟨Z3613,(R Z7660 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z5116,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z5767,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6826 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4742 u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5230 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2353,(R (R Z5843 u48 48) u106 106),Z2353,Z2353⟩,⟨(R u94 Z3221 94),(R Z7038 u18 18),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z579,(R Z4899 u48 48),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5301 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6096,Z2594,Z2594⟩,⟨Z3394,(R (R Z7235 u18 18) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5012 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R (R Z5555 u48 48) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R Z7777 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5159 u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2223,(R Z5790 u102 102),Z2223,Z2223⟩,⟨Z3101,(R Z6875 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4774 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R (R Z5252 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2390,Z5861,Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7112,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),Z6156,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R Z7270 u18 18),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),(R Z5031 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z5611,Z1944,Z1944⟩,⟨(R u88 Z2900 88),(R Z6652 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3697,(R Z7823 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z5056 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2042,(R Z5728 u48 48),Z2042,Z2042⟩,⟨Z2981,(R Z6708 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4214 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1287,Z1287⟩,⟨Z2262,(R Z5810 u102 102),Z2262,Z2262⟩,⟨(R u127 Z3154 127),(R Z6912 u18 18),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R (R Z5273 u20 20) u48 48) u84 84),Z1447,Z1447⟩,⟨(R Z2504 u104 104),Z5995,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),(R Z7179 u18 18),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,(R (R Z4944 u76 76) u86 86),Z706,Z706⟩,⟨Z1809,(R (R (R Z5386 u48 48) u86 86) u102 102),Z1809,Z1809⟩,⟨Z2756,(R Z6215 u18 18),Z2756,Z2756⟩,⟨Z3559,(R (R Z7290 u18 18) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R (R Z5072 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2109,(R (R Z5754 u102 102) u106 106),Z2109,Z2109⟩,⟨(R Z3016 u106 106),(R Z6752 u18 18),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z284,Z4637,Z284,Z284⟩,⟨(R u94 Z1327 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2326,Z5829,Z2326,Z2326⟩,⟨Z3208,Z6981,Z3208,Z3208⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4881,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),(R (R Z5289 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2538 113),(R Z6036 u18 18),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7218 u18 18),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4987 u48 48) u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u98 Z1846 98),(R Z5517 u48 48),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6443,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3617,(R (R Z7670 u104 104) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),Z5142,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R Z5771 u106 106),Z2155,Z2155⟩,⟨Z3071,Z6851,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4747 u48 48) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z5234 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2357,(R (R Z5848 u48 48) u106 106),Z2357,Z2357⟩,⟨(R u63 Z3232 63),(R Z7045 u18 18),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z587,(R (R (R Z4904 u20 20) u76 76) u84 84),Z587,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5305 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R (R Z7258 u18 18) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5017 u48 48) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z5568 u48 48) u106 106),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),Z6612,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3677,(R Z7788 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z174,Z3877,Z174,Z174⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5167,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2231,(R Z5794 u102 102),Z2231,Z2231⟩,⟨Z3113,(R Z6884 u18 18),Z3113,Z3113⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4778 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R (R Z5256 u20 20) u84 84),Z1400,Z1400⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5865 u48 48),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7152 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R Z5363 u86 86),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨(R Z2673 u20 20),Z6164,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3465,(R (R Z7274 u18 18) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z793 79),(R Z5035 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R Z5648 u48 48),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6660,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,(R (R Z7827 u104 104) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5060 u20 20) u84 84),Z961,Z961⟩,⟨(R Z2051 u48 48),(R Z5736 u106 106),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2990,Z6719,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4237 u20 20) u48 48) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),Z1298,Z1298⟩,⟨Z2274,(R Z5814 u102 102),Z2274,Z2274⟩,⟨(R u127 Z3165 127),(R Z6916 u18 18),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,(R Z4864 u48 48),Z471,Z471⟩,⟨(R Z1471 u30 30),(R (R (R Z5277 u20 20) u84 84) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),Z6008,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R Z7186 u18 18),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4950 u76 76) u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1815 u97 97),(R (R Z5397 u86 86) u106 106),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2768,(R (R Z6223 u18 18) u116 116),Z2768,Z2768⟩,⟨Z3570,Z7342,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3810,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1072 u86 86),(R Z5098 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5758 u102 102),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3025 63),(R Z6758 u18 18),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4710 u48 48),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u94 Z1331 94),(R (R Z5222 u20 20) u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2338,(R Z5833 u48 48),Z2338,Z2338⟩,⟨(R u94 Z3213 94),(R Z7016 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4886 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2543 49),(R Z6076 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7225 u18 18),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4998 u48 48) u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5533 u102 102),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2806,Z6487,Z2806,Z2806⟩,⟨Z3642,(R Z7679 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5149,Z1167,Z1167⟩,⟨Z2189,(R Z5779 u48 48),Z2189,Z2189⟩,⟨Z3086,Z6862,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),Z4754,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R (R (R Z5243 u20 20) u48 48) u84 84),Z1382,Z1382⟩,⟨Z2367,(R Z5852 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R Z7049 u18 18),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z591,(R Z4910 u76 76),Z591,Z591⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5310 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),Z6139,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,(R (R Z7262 u18 18) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1927,(R Z5573 u48 48),Z1927,Z1927⟩,⟨Z2871,Z6623,Z2871,Z2871⟩,⟨Z3683,(R Z7798 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1259,(R (R Z5174 u48 48) u106 106),Z1259,Z1259⟩,⟨Z2238,(R (R (R Z5798 u48 48) u102 102) u106 106),Z2238,Z2238⟩,⟨Z3120,(R Z6894 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4783 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1407,(R (R Z5260 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5871 u48 48),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7156 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R (R (R Z4929 u20 20) u76 76) u84 84),Z682,Z682⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R Z5370 u86 86),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨(R u49 Z2719 49),(R Z6184 u18 18),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R Z7278 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5040 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R (R Z5689 u48 48) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6672,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3710,(R Z7832 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5064 u20 20) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2056 u48 48),Z5741,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3002,Z6730,Z3002,Z3002⟩⟩,⟨⟨Z261,(R Z4393 u106 106),Z261,Z261⟩,⟨(R u94 Z1315 94),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5819 u48 48) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3182,(R Z6964 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z478,(R Z4873 u102 102),Z478,Z478⟩,⟨(R u94 Z1481 94),(R (R (R (R Z5281 u20 20) u48 48) u84 84) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),Z6016,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z7194 u18 18),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4972 u76 76) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1825,(R (R Z5408 u48 48) u86 86),Z1825,Z1825⟩,⟨Z2776,(R Z6228 u18 18),Z2776,Z2776⟩,⟨Z3589,Z7484,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z5108 u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2139,Z5762,Z2139,Z2139⟩,⟨(R u127 Z3050 127),(R Z6762 u18 18),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4735 u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1338,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1338,Z1338⟩,⟨Z2344,(R (R Z5839 u48 48) u106 106),Z2344,Z2344⟩,⟨Z3217,(R Z7020 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),(R Z4890 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2574 113),Z6084,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,(R (R Z7231 u18 18) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5005 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6583,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R Z7685 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),Z5154,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2214,Z5786,Z2214,Z2214⟩,⟨Z3094,(R (R Z6866 u104 104) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z364,(R (R (R Z4768 u20 20) u84 84) u86 86),Z364,Z364⟩,⟨Z1389,(R (R Z5248 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2373,(R Z5857 u48 48),Z2373,Z2373⟩,⟨(R u63 Z3247 63),Z7056,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4915 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5330 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2652,Z6148,Z2652,Z2652⟩,⟨Z3451,(R Z7266 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5026 u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,Z5600,Z1934,Z1934⟩,⟨(R Z2883 u24 24),(R Z6636 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3691,(R Z7819 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4034 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R Z5179 u48 48),Z1265,Z1265⟩,⟨Z2245,(R Z5802 u102 102),Z2245,Z2245⟩,⟨Z3124,(R Z6901 u18 18),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4797 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,(R (R (R Z5264 u20 20) u48 48) u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5931,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R Z7160 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1786,(R (R Z5375 u86 86) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2733 113),(R Z6200 u18 18),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z7282 u18 18),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5044 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),Z5705,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6680 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,Z7842,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R (R Z5052 u48 48) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2036,(R (R Z5721 u48 48) u102 102),Z2036,Z2036⟩,⟨Z2977,Z6695,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R Z5187 u48 48),Z1283,Z1283⟩,⟨Z2256,(R (R Z5807 u48 48) u102 102),Z2256,Z2256⟩,⟨(R u127 Z3151 127),(R Z6909 u18 18),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5269 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2501 u104 104),(R Z5962 u18 18),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3271 63),Z7172,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4939 u76 76) u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1798,(R Z5381 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2745 113),(R Z6211 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R (R Z7287 u18 18) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨Z1032,(R (R (R Z5069 u20 20) u48 48) u84 84),Z1032,Z1032⟩,⟨Z2104,(R Z5748 u48 48),Z2104,Z2104⟩,⟨Z3013,(R Z6748 u18 18),Z3013,Z3013⟩⟩,⟨⟨Z270,Z4586,Z270,Z270⟩,⟨Z1324,(R (R Z5212 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2300,(R Z5824 u48 48),Z2300,Z2300⟩,⟨(R Z3201 u30 30),Z6978,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4878,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1529 94),(R (R Z5286 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2533 113),Z6031,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7200 u18 18),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4981 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1836,(R Z5417 u86 86),Z1836,Z1836⟩,⟨Z2790,(R Z6340 u116 116),Z2790,Z2790⟩,⟨Z3614,Z7665,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z5121,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R Z5768 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3062 127),Z6828,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4743 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R (R Z5231 u20 20) u48 48) u84 84),Z1369,Z1369⟩,⟨Z2354,(R Z5845 u106 106),Z2354,Z2354⟩,⟨(R u94 Z3222 94),(R Z7040 u18 18),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z580,(R Z4900 u48 48),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5302 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6100,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7236 u18 18),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R Z5013 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R Z5559 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R Z6604 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7780 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3874,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5161 u48 48) u102 102),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2224,(R Z5791 u102 102),Z2224,Z2224⟩,⟨Z3107,Z6879,Z3107,Z3107⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1395,(R (R Z5253 u20 20) u84 84),Z1395,Z1395⟩,⟨(R (R Z2395 u102 102) u106 106),Z5862,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),Z7114,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6159 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3458,(R Z7271 u18 18),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5032 u48 48) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1948,(R Z5623 u102 102),Z1948,Z1948⟩,⟨(R (R Z2906 u104 104) u116 116),Z6655,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3699,(R (R Z7824 u104 104) u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2043,Z5730,Z2043,Z2043⟩,⟨Z2984,Z6712,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4218 u20 20) u84 84) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1288,Z1288⟩,⟨(R Z2263 u48 48),(R (R Z5811 u48 48) u102 102),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3162 127),(R Z6913 u18 18),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4859 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u30 30),(R (R Z5274 u20 20) u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2505 u104 104),Z5999,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7180 u18 18),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1812 u97 97),(R (R Z5388 u86 86) u102 102),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2757,(R Z6216 u18 18),Z2757,Z2757⟩,⟨Z3560,(R (R Z7291 u18 18) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,(R Z5074 u86 86),Z1065,Z1065⟩,⟨Z2121,(R Z5755 u102 102),Z2121,Z2121⟩,⟨(R Z3017 u106 106),(R Z6755 u18 18),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4650 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1328,(R (R (R Z5218 u20 20) u48 48) u84 84),Z1328,Z1328⟩,⟨Z2327,Z5830,Z2327,Z2327⟩,⟨(R u94 Z3210 94),Z7011,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z512,(R Z4883 u106 106),Z512,Z512⟩,⟨(R u94 Z1536 94),(R (R Z5290 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6056,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3326,(R Z7219 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z4988 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u98 Z1848 98),Z5518,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6474,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3618,(R Z7671 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R Z5144 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2158 u34 34),(R Z5773 u106 106),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3073,Z6854,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R Z4748 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5236 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2358,(R (R Z5849 u48 48) u106 106),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7046 u18 18) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z588,(R (R Z4905 u76 76) u86 86),Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5307 u20 20) u48 48) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6124,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7259 u18 18),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R Z5019 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5569 u106 106),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),Z6615,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3679,Z7789,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z180,Z3878,Z180,Z180⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5168 u48 48),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2235,(R Z5795 u102 102),Z2235,Z2235⟩,⟨Z3116,Z6886,Z3116,Z3116⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4780 u20 20) u48 48) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R (R Z5257 u20 20) u84 84),Z1401,Z1401⟩,⟨(R (R Z2400 u102 102) u106 106),Z5866,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),(R Z7153 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R Z5364 u86 86) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨Z2700,Z6168,Z2700,Z2700⟩,⟨Z3498,(R (R (R Z7275 u18 18) u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5036 u76 76) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2001,Z5650,Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z6663 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,(R Z7829 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R (R Z5061 u20 20) u84 84),Z962,Z962⟩,⟨(R Z2052 u48 48),Z5738,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2992,(R Z6724 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z244,(R (R (R Z4238 u20 20) u48 48) u84 84),Z244,Z244⟩,⟨Z1304,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1304,Z1304⟩,⟨Z2276,(R Z5815 u102 102),Z2276,Z2276⟩,⟨(R u127 Z3166 127),Z6927,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,Z4866,Z472,Z472⟩,⟨(R u94 Z1478 94),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),Z6011,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R Z7189 u18 18),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4966 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1817 u97 97),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2769,(R (R Z6224 u18 18) u116 116),Z2769,Z2769⟩,⟨Z3574,(R Z7363 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),Z5104,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5759 u102 102),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),(R Z6759 u18 18),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4714 u48 48),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 Z1332 94),(R (R Z5223 u20 20) u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2340,Z5835,Z2340,Z2340⟩,⟨Z3214,(R Z7017 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),(R Z4887 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1545 94),(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7226 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R Z5000 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6492,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,Z7680,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R Z5150 u106 106),Z1168,Z1168⟩,⟨Z2191,Z5782,Z2191,Z2191⟩,⟨Z3087,(R Z6863 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z349,(R Z4761 u106 106),Z349,Z349⟩,⟨Z1383,(R (R Z5245 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2368,(R Z5853 u48 48),Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R (R Z7050 u18 18) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4911 u76 76),Z618,Z618⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5311 u20 20) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7263 u18 18),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z5023 u76 76) u102 102),Z758,Z758⟩,⟨Z1928,(R Z5577 u48 48),Z1928,Z1928⟩,⟨Z2876,Z6624,Z2876,Z2876⟩,⟨Z3686,(R Z7801 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3882,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1260,(R Z5175 u106 106),Z1260,Z1260⟩,⟨Z2240,(R (R Z5799 u102 102) u106 106),Z2240,Z2240⟩,⟨(R Z3121 u116 116),Z6896,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z406,(R Z4788 u86 86),Z406,Z406⟩,⟨Z1410,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5872,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7157 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z689,Z689⟩,⟨Z1765,(R Z5371 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z6186 u18 18),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R Z7279 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5041 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,(R Z5691 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6675,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3713,Z7833,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5065 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨Z3004,(R Z6731 u18 18),Z3004,Z3004⟩⟩,⟨⟨Z262,Z4530,Z262,Z262⟩,⟨Z1317,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5820 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3194,Z6973,Z3194,Z3194⟩⟩,⟨⟨Z483,(R Z4874 u102 102),Z483,Z483⟩,⟨(R u94 Z1482 94),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),(R Z6019 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R (R Z7195 u18 18) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z719,(R (R Z4975 u48 48) u76 76),Z719,Z719⟩,⟨Z1826,(R (R Z5412 u48 48) u86 86),Z1826,Z1826⟩,⟨Z2777,(R Z6231 u18 18),Z2777,Z2777⟩,⟨Z3591,(R Z7616 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5109,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2140,Z5763,Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R Z6763 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4737 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5227 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2345,(R Z5840 u106 106),Z2345,Z2345⟩,⟨(R u94 Z3218 94),(R Z7021 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4893,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5298 u20 20) u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6087,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3380,(R Z7232 u18 18),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5008 u48 48) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R Z5542 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6584,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,(R Z7686 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R u88 Z1217 88),Z5156,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2217,Z5787,Z2217,Z2217⟩,⟨Z3096,(R Z6867 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z366,(R (R Z4770 u20 20) u84 84),Z366,Z366⟩,⟨Z1390,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1390,Z1390⟩,⟨Z2377,(R Z5858 u48 48),Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7070,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4917 u48 48) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5333 u86 86) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2658,Z6151,Z2658,Z2658⟩,⟨Z3452,(R Z7267 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5027 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1938,(R Z5604 u48 48),Z1938,Z1938⟩,⟨(R Z2884 u24 24),(R Z6640 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3692,(R (R Z7820 u104 104) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,Z5180,Z1268,Z1268⟩,⟨Z2246,(R (R Z5803 u48 48) u102 102),Z2246,Z2246⟩,⟨(R u63 Z3127 63),(R Z6902 u18 18),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4815,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R (R Z5265 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5955,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z7161,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1788,(R Z5376 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6203 u18 18),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3528,(R Z7283 u18 18),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5708 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6683,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,Z7844,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u86 86),(R (R Z5053 u48 48) u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2037,(R Z5723 u102 102),Z2037,Z2037⟩,⟨Z2978,Z6696,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4202 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1285,Z1285⟩,⟨Z2257,(R Z5808 u102 102),Z2257,Z2257⟩,⟨(R u127 Z3152 127),(R (R Z6910 u18 18) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2502 u104 104),(R Z5963 u18 18),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7173 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,(R (R Z4942 u76 76) u86 86),Z704,Z704⟩,⟨Z1799,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1799,Z1799⟩,⟨Z2750,(R Z6212 u18 18),Z2750,Z2750⟩,⟨Z3553,(R Z7288 u18 18),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5070 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2107,Z5750,Z2107,Z2107⟩,⟨(R Z3014 u106 106),(R Z6749 u18 18),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z272,(R (R Z4593 u102 102) u106 106),Z272,Z272⟩,⟨(R u94 Z1325 94),(R (R (R Z5213 u20 20) u84 84) u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2318,Z5825,Z2318,Z2318⟩,⟨(R Z3202 u30 30),(R Z6979 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4879 u48 48),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1530 94),(R (R Z5287 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),Z6032,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z7201 u18 18),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4982 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1837,(R Z5460 u48 48),Z1837,Z1837⟩,⟨(R Z2800 u102 102),Z6431,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3615,(R Z7668 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,Z5125,Z1155,Z1155⟩,⟨Z2149,(R Z5769 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R Z6849 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4744 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z5232 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2355,(R Z5846 u106 106),Z2355,Z2355⟩,⟨(R u94 Z3223 94),(R Z7041 u18 18),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z581,Z4901,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5303 u20 20) u48 48) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6103 u18 18),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z7237 u18 18),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5014 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5562 u48 48),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),Z6608,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R Z7781 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3875,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5162 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,(R (R Z5792 u48 48) u102 102),Z2229,Z2229⟩,⟨Z3109,(R Z6881 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4776 u20 20) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1397,(R (R (R Z5254 u20 20) u48 48) u84 84),Z1397,Z1397⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5863 u48 48),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z7138 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5354 u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6160 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3462,(R (R Z7272 u18 18) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),(R Z5033 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1950 u34 34),Z5630,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2912,Z6656,Z2912,Z2912⟩,⟨Z3701,(R Z7825 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5058 u20 20) u84 84),Z943,Z943⟩,⟨Z2046,(R Z5732 u106 106),Z2046,Z2046⟩,⟨Z2987,Z6713,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1291,Z1291⟩,⟨(R Z2267 u48 48),(R (R Z5812 u48 48) u102 102),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u127 Z3163 127),(R (R Z6914 u18 18) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4861 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1469 u30 30),(R (R Z5275 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2509 49),Z6000,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R (R Z7181 u18 18) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4946 u76 76) u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1813 u97 97),(R (R Z5393 u48 48) u86 86),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2766,(R Z6219 u18 18),Z2766,Z2766⟩,⟨Z3561,(R Z7292 u18 18),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R Z5081 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5756 u102 102),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3018,(R Z6756 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),(R Z4678 u48 48),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1329,(R (R Z5219 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3211,(R Z7013 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),(R Z4884 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1538 94),(R (R Z5291 u20 20) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2541,Z6071,Z2541,Z2541⟩,⟨Z3327,(R (R Z7220 u18 18) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z4989 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1853,Z5519,Z1853,Z1853⟩,⟨(R (R Z2804 u86 86) u102 102),Z6476,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3619,(R Z7672 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5146,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2159,(R Z5775 u48 48),Z2159,Z2159⟩,⟨Z3080,Z6855,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z343 79),(R Z4749 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,(R (R Z5237 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2365,(R Z5850 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3234 63),(R Z7047 u18 18),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z589,(R Z4907 u76 76),Z589,Z589⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5308 u20 20) u48 48) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7260 u18 18),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R Z5020 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1923 u97 97),(R Z5571 u106 106),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2855,Z6616,Z2855,Z2855⟩,⟨Z3680,(R Z7794 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,Z5169,Z1235,Z1235⟩,⟨Z2236,(R (R Z5796 u102 102) u106 106),Z2236,Z2236⟩,⟨(R Z3118 u116 116),Z6889,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4781 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1404,(R (R Z5258 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2401,(R Z5869 u48 48),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z7154 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R (R Z4927 u20 20) u76 76) u84 84),Z671,Z671⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5365 u86 86),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6170 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R (R Z7276 u18 18) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5037 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2002,(R Z5659 u48 48),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z6664 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3707,(R (R Z7830 u104 104) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z5062 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2053,(R Z5739 u48 48),Z2053,Z2053⟩,⟨Z2995,Z6726,Z2995,Z2995⟩⟩,⟨⟨Z247,(R (R (R Z4239 u20 20) u48 48) u84 84),Z247,Z247⟩,⟨(R Z1311 u30 30),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2285,(R Z5817 u106 106),Z2285,Z2285⟩,⟨Z3175,Z6930,Z3175,Z3175⟩⟩,⟨⟨Z473,(R (R Z4869 u102 102) u106 106),Z473,Z473⟩,⟨(R u94 Z1479 94),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z7190 u18 18),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z715,(R Z4968 u76 76),Z715,Z715⟩,⟨Z1818,(R (R Z5404 u48 48) u86 86),Z1818,Z1818⟩,⟨Z2773,(R Z6225 u18 18),Z2773,Z2773⟩,⟨Z3575,Z7368,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z5105,Z1075,Z1075⟩,⟨(R Z2135 u97 97),(R Z5760 u102 102),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3045 127),(R Z6760 u18 18),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4733 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1333 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨Z3215,(R Z7018 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),(R Z4888 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R Z7229 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5003 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R Z5538 u48 48),Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3645,Z7683,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5152,Z1171,Z1171⟩,⟨Z2211,(R Z5783 u48 48),Z2211,Z2211⟩,⟨Z3091,(R Z6864 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z353,Z4762,Z353,Z353⟩,⟨Z1387,(R (R Z5246 u20 20) u84 84),Z1387,Z1387⟩,⟨(R Z2369 u48 48),Z5855,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3241 63),(R Z7051 u18 18),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4912 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1629 u30 30),(R (R Z5312 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2636 113),(R Z6144 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7264 u18 18),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5024 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R Z5581 u48 48),Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6628,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3689,Z7810,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3883,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1262,(R Z5177 u106 106),Z1262,Z1262⟩,⟨Z2241,(R (R Z5800 u102 102) u106 106),Z2241,Z2241⟩,⟨(R Z3122 u116 116),Z6897,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4792 u86 86) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1413,(R (R Z5262 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5903,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7158,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1770,(R (R Z5373 u86 86) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R Z6188 u18 18),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R (R Z7280 u18 18) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2024 u104 104),Z5696,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z6676,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3715,Z7836,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R (R (R Z5066 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨Z2084,(R Z5743 u48 48),Z2084,Z2084⟩,⟨Z3006,Z6736,Z3006,Z3006⟩⟩,⟨⟨Z263,(R Z4553 u102 102),Z263,Z263⟩,⟨(R u94 Z1319 94),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2293 u76 76),(R Z5821 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3198,Z6974,Z3198,Z3198⟩⟩,⟨⟨Z484,(R Z4875 u102 102),Z484,Z484⟩,⟨Z1490,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z6020 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7197 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4976 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,(R (R Z5413 u48 48) u86 86),Z1827,Z1827⟩,⟨Z2778,(R Z6232 u18 18),Z2778,Z2778⟩,⟨Z3594,(R Z7653 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3826,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z5111 u48 48),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2142,(R Z5764 u48 48),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6822 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4738 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1343,Z1343⟩,⟨Z2347,(R Z5841 u106 106),Z2347,Z2347⟩,⟨(R u94 Z3219 94),Z7029,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4894 u48 48),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R (R Z5299 u20 20) u48 48) u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2576 113),(R Z6092 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,(R Z7233 u18 18),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),(R Z5009 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,(R Z5547 u48 48),Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R Z6591 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,Z7687,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,⟨(R u88 Z1218 88),(R Z5157 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2218,Z5788,Z2218,Z2218⟩,⟨Z3097,(R Z6868 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4772 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R (R Z5250 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2378,(R Z5859 u48 48),Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z7110,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4918 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5336 u48 48) u86 86),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2664,Z6152,Z2664,Z2664⟩,⟨Z3454,(R Z7268 u18 18),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5029 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1939,Z5605,Z1939,Z1939⟩,⟨(R Z2885 u24 24),(R (R Z6644 u104 104) u116 116),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3694,(R Z7821 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4106 u48 48) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1273,Z5181,Z1273,Z1273⟩,⟨Z2250,(R Z5804 u102 102),Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R Z6904 u18 18),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R (R Z5266 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2492,Z5956,Z2492,Z2492⟩,⟨(R u63 Z3266 63),Z7163,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1789,(R (R Z5378 u48 48) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6204 u18 18),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3531,(R (R Z7284 u18 18) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5046 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2031,Z5709,Z2031,Z2031⟩,⟨(R u113 Z2956 113),Z6684,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,Z7845,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5054 u76 76),Z917,Z917⟩,⟨Z2040,Z5727,Z2040,Z2040⟩,⟨Z2980,(R Z6704 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4210 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1286,Z1286⟩,⟨Z2258,(R Z5809 u102 102),Z2258,Z2258⟩,⟨(R u127 Z3153 127),(R Z6911 u18 18),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4852 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5272 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2503,(R Z5964 u18 18),Z2503,Z2503⟩,⟨(R u127 Z3291 127),(R Z7176 u18 18),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1808,(R (R Z5384 u86 86) u102 102),Z1808,Z1808⟩,⟨Z2753,(R Z6214 u18 18),Z2753,Z2753⟩,⟨Z3557,(R Z7289 u18 18),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R (R Z5071 u20 20) u84 84),Z1048,Z1048⟩,⟨Z2108,(R Z5753 u102 102),Z2108,Z2108⟩,⟨(R Z3015 u106 106),(R Z6751 u18 18),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z275,(R (R Z4606 u48 48) u102 102),Z275,Z275⟩,⟨(R u94 Z1326 94),(R (R Z5214 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2319,Z5827,Z2319,Z2319⟩,⟨(R Z3203 u30 30),Z6980,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z510 u106 106),Z4880,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1532 94),(R (R (R Z5288 u20 20) u48 48) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2536 113),(R Z6035 u18 18),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7215 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4983 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨(R Z2801 u86 86),(R Z6440 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3616,(R Z7669 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z5132,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2152,(R (R Z5770 u48 48) u106 106),Z2152,Z2152⟩,⟨Z3068,Z6850,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4745 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z5233 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2356,(R (R Z5847 u48 48) u106 106),Z2356,Z2356⟩,⟨Z3224,(R Z7044 u18 18),Z3224,Z3224⟩⟩,⟨⟨Z585,Z4902,Z585,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5304 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6104 u18 18),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R Z7257 u18 18),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z5015 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5567 u106 106),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),Z6611,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3672,(R Z7784 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3876,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5166,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2230,(R Z5793 u102 102),Z2230,Z2230⟩,⟨Z3110,(R Z6882 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R Z5255 u20 20) u84 84),Z1398,Z1398⟩,⟨(R Z2397 u106 106),(R Z5864 u48 48),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),Z7143,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u98 Z1754 98),(R (R Z5359 u48 48) u86 86),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2672 u20 20),Z6163,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3464,(R (R Z7273 u18 18) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z792 79),(R Z5034 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5642,Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z6659,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3703,(R Z7826 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R Z5059 u20 20) u84 84),Z960,Z960⟩,⟨Z2049,(R (R Z5734 u48 48) u106 106),Z2049,Z2049⟩,⟨Z2989,(R Z6714 u18 18),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2273,(R (R Z5813 u48 48) u102 102),Z2273,Z2273⟩,⟨(R u127 Z3164 127),(R Z6915 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4863,Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R Z5276 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),Z6007,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R (R Z7185 u18 18) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R (R Z4948 u48 48) u76 76) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1814 u97 97),(R Z5395 u86 86),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2767,(R Z6220 u18 18),Z2767,Z2767⟩,⟨Z3566,Z7341,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1071 u86 86),(R (R Z5084 u48 48) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z5757 u48 48) u102 102),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z6757 u18 18) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4690,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1330,(R (R Z5220 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2329,(R Z5832 u48 48),Z2329,Z2329⟩,⟨(R u94 Z3212 94),Z7015,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4885 u48 48) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1539 94),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2542 49),Z6072,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R (R Z7224 u18 18) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4995 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u98 Z1859 98),Z5532,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6484 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z5148 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u34 34),Z5778,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3085,Z6857,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4751 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1381,Z1381⟩,⟨Z2366,(R Z5851 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3235 63),(R Z7048 u18 18),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z590,(R Z4908 u76 76),Z590,Z590⟩,⟨Z1606,(R (R (R Z5309 u20 20) u48 48) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R Z7261 u18 18),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5021 u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1926,Z5572,Z1926,Z1926⟩,⟨Z2859,(R Z6620 u116 116),Z2859,Z2859⟩,⟨Z3682,(R Z7795 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1236,(R Z5173 u106 106),Z1236,Z1236⟩,⟨Z2237,(R (R Z5797 u102 102) u106 106),Z2237,Z2237⟩,⟨(R Z3119 u116 116),Z6893,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4782 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1406,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5870 u48 48),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z676,Z676⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5369 u48 48) u86 86),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u49 Z2707 49),(R Z6172 u18 18),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,(R (R Z7277 u18 18) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z5676 u48 48) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z6667,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3708,(R (R Z7831 u104 104) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z965 u84 84),(R (R Z5063 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2055 u48 48),Z5740,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2998,Z6727,Z2998,Z2998⟩⟩,⟨⟨Z256,(R (R Z4246 u20 20) u84 84),Z256,Z256⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R (R Z5202 u20 20) u84 84) u86 86),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5818 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3177,Z6963,Z3177,Z3177⟩⟩,⟨⟨Z475,(R (R Z4872 u48 48) u102 102),Z475,Z475⟩,⟨(R u94 Z1480 94),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2525 113),Z6015,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z7193 u18 18),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4970 u76 76) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1824,(R Z5406 u86 86),Z1824,Z1824⟩,⟨Z2774,(R Z6227 u18 18),Z2774,Z2774⟩,⟨Z3577,Z7390,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3816,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1086,(R Z5106 u102 102),Z1086,Z1086⟩,⟨Z2137,(R Z5761 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R (R Z6761 u18 18) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R (R (R Z4734 u20 20) u76 76) u84 84),Z300,Z300⟩,⟨Z1334,(R (R Z5225 u20 20) u84 84),Z1334,Z1334⟩,⟨Z2343,(R Z5838 u106 106),Z2343,Z2343⟩,⟨(R u94 Z3216 94),(R (R Z7019 u104 104) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4889,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6083,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3372,(R Z7230 u18 18),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z5004 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5539,Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,Z7684,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5153 u48 48),Z1181,Z1181⟩,⟨Z2212,(R Z5784 u48 48),Z2212,Z2212⟩,⟨Z3093,(R Z6865 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z354,Z4763,Z354,Z354⟩,⟨Z1388,(R (R Z5247 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2372 u48 48),Z5856,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3242 63),(R Z7052 u18 18),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4913 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5323 u48 48) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2645 u116 116),Z6147,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3439,(R (R Z7265 u18 18) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5025 u48 48) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5599 u102 102),Z1933,Z1933⟩,⟨(R Z2882 u24 24),(R Z6632 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3690,Z7817,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u106 106),Z194,Z194⟩,⟨Z1264,Z5178,Z1264,Z1264⟩,⟨Z2242,(R (R Z5801 u102 102) u106 106),Z2242,Z2242⟩,⟨(R Z3123 u116 116),Z6899,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4795 u48 48) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R (R Z5263 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5907,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7159,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,(R (R (R Z4932 u20 20) u76 76) u84 84),Z693,Z693⟩,⟨Z1774,(R Z5374 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2732 113),(R Z6199 u18 18),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z7281 u18 18),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5043 u48 48) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),Z5700,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6679 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,Z7839,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5067 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2090,Z5745,Z2090,Z2090⟩,⟨Z3009,(R Z6741 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z267,(R Z4561 u106 106),Z267,Z267⟩,⟨(R u94 Z1320 94),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5822 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3199 u30 30),(R Z6975 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4876 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1499,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7198 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R Z4977 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R (R Z5414 u48 48) u86 86),Z1828,Z1828⟩,⟨Z2779,Z6331,Z2779,Z2779⟩,⟨Z3595,Z7658,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨Z1129,Z5112,Z1129,Z1129⟩,⟨Z2143,Z5766,Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z6824,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4740 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5229 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2348,(R Z5842 u106 106),Z2348,Z2348⟩,⟨Z3220,(R Z7037 u18 18),Z3220,Z3220⟩⟩,⟨⟨Z567,(R Z4898 u48 48),Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5300 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6095,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3393,(R Z7234 u18 18),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),(R Z5010 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5552 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z6592 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,(R Z7776 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨(R u88 Z1228 88),(R (R Z5158 u102 102) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2219,(R (R Z5789 u102 102) u106 106),Z2219,Z2219⟩,⟨Z3100,(R Z6871 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4773 u20 20) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1393,Z1393⟩,⟨Z2384,Z5860,Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7111 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4919 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1650 88),(R Z5341 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2668,Z6155,Z2668,Z2668⟩,⟨Z3455,(R (R Z7269 u18 18) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),(R Z5030 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1940,Z5606,Z1940,Z1940⟩,⟨(R u88 Z2889 88),(R Z6648 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3696,(R Z7822 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z5182,Z1274,Z1274⟩,⟨Z2251,(R Z5805 u102 102),Z2251,Z2251⟩,⟨(R u63 Z3138 63),(R Z6905 u18 18),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4819 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5267 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2493,Z5959,Z2493,Z2493⟩,⟨(R u63 Z3268 63),Z7168,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1796,(R Z5379 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2743 113),(R (R Z6207 u18 18) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7285 u18 18),Z3536,Z3536⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5047 u48 48) u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2033,(R Z5710 u106 106),Z2033,Z2033⟩,⟨(R u113 Z2958 113),Z6688,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3724,Z7851,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30696 ok30696)
