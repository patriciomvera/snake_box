import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 9002812830075578630164) (lf 90117)) (node (lf 30239724199943) (lf 1117002666804314136) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687883271) (lf 1080973869248675912) (lf 56630687883271) (lf 56630687883271)) (node (lf 1135039063399415980) (lf 122610043519032) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 107756703416356) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 113260167282716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932113) (lf 882780300131205128) (lf 16174932113) (lf 16174932113)) (node (lf 139104664576181) (lf 1062972121699680338) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 138549404860480) (lf 891806191687614506) (lf 9731940489)) (node (lf 101716973740181) (lf 6862999539014284247086) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033349713947) (lf 860278798225293332) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 747672311913824264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 131951059927056) (lf 972886384317087812) (lf 12550627475)) (node (lf 138001260044443) (lf 981884780768084022) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 860280998456541222) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 747674506507878412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3277149) (lf 882786897804951572) (lf 1335435)) (node (lf 3825508361) (lf 1135026961187029016) (lf 3825508361) (lf 3825508361)) (node (lf 8486466157489772093634) (lf 16107044960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 6980100156) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 136352529055768) (lf 1062958370958917668) (lf 11476787339)) (node (lf 131953073684624) (lf 1134992876326617116) (lf 131953073684624) (lf 131953073684624)) (node (lf 133605361377491) (lf 1062924286098661384) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1099008064269221996) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 113255335444515) (lf 118759202029618) (lf 12013723795)) (node (lf 101717107859607) (lf 102266661453876) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389353501) (lf 945837291984273428) (lf 8389353501) (lf 8389353501)) (node (lf 974943) (lf 7305739390291907379208) (lf 974943) (lf 974943))) (node (node (lf 87971467575444) (lf 85766202163224) (lf 972892981789605962) (lf 87971467575444)) (node (lf 35738221977645) (lf 136351925076026) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911047) (lf 122610043371558) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 6789167508031340363788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 801731996492808228) (lf 10000343173)) (node (lf 129204361732267) (lf 7600842270470639566876) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 131948912312404) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 1062957277017636932) (lf 1974509) (lf 1974509))) (node (node (lf 86321394720901) (lf 837764099630121004) (lf 765703200144965670) (lf 86321394720901)) (node (lf 133602945179827) (lf 7379535393577343860780) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 1004396184787566604) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 666607514057605128) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339626117) (lf 79170474541072) (lf 972886383511781432) (lf 99516339626117)) (node (lf 4362543159) (lf 12080283700) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 122606955348004) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7748515291257270468616) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 95663149137944) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 786496) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 118758665084970) (lf 7315742795) (lf 7315742795)) (node (lf 3506485) (lf 1062926485121630220) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 828760191729549348) (lf 11208351879)) (node (lf 59927477723179) (lf 7600896313666168111132) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 1004384089891045384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 100066497658934) (lf 1062968270456193062) (lf 11745239183)) (node (lf 64325524299827) (lf 1116987273641459756) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191327264458147414166) (lf 1004413776973873164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 801715503818375176) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 98965710602256) (lf 945863679390810172) (lf 14429905047)) (node (lf 12416630964) (lf 837769591886659638) (lf 12416630964) (lf 12416630964)) (node (lf 1876163) (lf 122609103093796) (lf 1876163) (lf 1876163)) (node (lf 141304157634800) (lf 8707809033486695284744) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 6509830161) (lf 1135007169977434136) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 1135039055815114816) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 122607492726834) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 882786895388770324) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 972878684514353172) (lf 155655)) (node (lf 127005875298439) (lf 786456) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 13825212494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 1098983324787834936) (lf 7584211051) (lf 7584211051))) (node (node (lf 109960827576452) (lf 89619862126608) (lf 14496006180) (lf 109960827576452)) (node (lf 11745419407) (lf 10469769244) (lf 11745419407) (lf 11745419407)) (node (lf 16107815056) (lf 1004411577682149384) (lf 16107815056) (lf 16107815056)) (node (lf 139104664461493) (lf 14496366687) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715081) (lf 1135017065582231619) (lf 1062968270724628522) (lf 10805715081)) (node (lf 101167217918100) (lf 11677728814) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855771) (lf 860285395295158292) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 765686707470549000) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 79171280338960) (lf 972892981386952772) (lf 14698373275)) (node (lf 1126004372998013082) (lf 102260219052090) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 1004403883113906214) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 76969840771084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7748542319452104507412) (lf 1089541)) (node (lf 1333096278577676296) (lf 6641602571436743295004) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 891820484734795844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 111057654333476) (lf 13624500363)) (node (lf 32439284441139) (lf 6715425585324827770924) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 1099000913752653832) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 6124949611188743929864) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 138549404860500) (lf 909828284765143096) (lf 14161436819)) (node (lf 135801968418983) (lf 9297996781644673400884) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389304349) (lf 105013293416468) (lf 8389304349) (lf 8389304349)) (node (lf 2105591) (lf 828737105206640648) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 1080949679992307736) (lf 118761349513298) (lf 270359)) (node (lf 68723839311917) (lf 1116994970223116346) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 765688909446594572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 909818389160312868) (lf 13221666949)) (node (lf 129205167055019) (lf 7379508363183486566428) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 1117012562409160794) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 909835982755938374) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 927836092177694764) (lf 7231952430489609371686) (lf 702640716170477700)) (node (lf 6863008549520194945170) (lf 8043618180232095678508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617996332616565440534) (lf 860288693293219852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283577) (lf 6789068426640514777096) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 98966046916740) (lf 6862891436130552741904) (lf 972888582535069752) (lf 98966046916740)) (node (lf 8120639543) (lf 136351522422836) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 101161445556260) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002893888271801679880) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 12080021528) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 113256140750912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 122606955855914) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 891789699013197836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 118759201587236) (lf 13356032135)) (node (lf 59926403915789) (lf 9150422815860589019164) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 860278797419986952) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 111063493050442) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 102265520816186) (lf 828755793951522858) (lf 11745222791)) (node (lf 33538930286629) (lf 113261241024556) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043081) (lf 122610043158540) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 891787497707962376) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 7379535378184181071888) (lf 108858631045180) (lf 10330428900450345598996)) (node (lf 16644513974) (lf 900819985864589366) (lf 16644513974) (lf 16644513974)) (node (lf 1892547) (lf 14497079332) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 1098997065461956616) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 102261024309272) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 13422559304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 105015708975160) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293509) (lf 118757188206612) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 945837291111677972) (lf 1138821)) (node (lf 1035927981061849222) (lf 113256140750872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113812943986823) (lf 786516) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 111057050353724) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 100066497314840) (lf 891820483057057828) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 7896134290838605381660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 1004418174752014344) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 134154915053663) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1204243) (lf 14362632278) (lf 828760194950823986) (lf 1204243)) (node (lf 1499191) (lf 95663954755630) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 122605479100436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140754468946164) (lf 765686710423339016) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 33537050976269) (lf 1080943082923098128) (lf 1062968272469459012) (lf 33537050976269)) (node (lf 35738222026781) (lf 1116994970222854202) (lf 35738222026781) (lf 35738222026781)) (node (lf 134156258156740) (lf 882796792805621798) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490073) (lf 118756651335692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 945837292588253204) (lf 4630585349)) (node (lf 32438747488267) (lf 94568469331996) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729259986953) (lf 963883576398102606) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723052) (lf 1004413780731969604) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 80999653353768227677749252) (lf 89620667334684) (lf 1062964968028782628) (lf 80999653353768227677749252)) (node (lf 63225878470707) (lf 98967589650476) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433491) (lf 105012755988492) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 1135026963804553306) (lf 1062950674377441336) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 98962489475124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489042972) (lf 1062930883168428052) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2056439) (lf 891787497708158984) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 94562295316504) (lf 1098993765584797778) (lf 778263)) (node (lf 68723570810909) (lf 13422362688) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274569) (lf 1004400584847409194) (lf 7047274569) (lf 7047274569)) (node (lf 3506479) (lf 7305739392490930634764) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 1062940778772611108) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 8855247889082935050268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175256455500754599946) (lf 9298276037806919712880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332435) (lf 122610043633734) (lf 8255332435) (lf 8255332435))) (node (node (lf 774704907479523460) (lf 11678277678) (lf 118758396362790) (lf 774704907479523460)) (node (lf 8929061901273685835922) (lf 9297996777246626889772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 122604942229516) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284664) (lf 7453151213295266594824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 8043483056850111528976) (lf 9002956965054864048184) (lf 3691192343)) (node (lf 66524816023605) (lf 98962489638964) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 107764957872164) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 9002902895471056437256) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 1080962874132037656) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 6443139136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 118756651892748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 101159096746020) (lf 40133852209159)) (node (lf 130303739125901) (lf 927827290380304412) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 860288693024784392) (lf 16040714443) (lf 16040714443)) (node (lf 66528305913909) (lf 1062972121162809418) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 1135009371618508858) (lf 828755796904312874) (lf 1187857)) (node (lf 64325255864357) (lf 11543511084) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354006221000) (lf 1062954524816015372) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846119099) (lf 74773770305544) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 79171280175120) (lf 118761349333052) (lf 1269787)) (node (lf 67624059232299) (lf 1135007169977516086) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925283) (lf 6980100132) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 666609713080860684) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 113254932676632) (lf 417827) (lf 417827)) (node (lf 109964384813188) (lf 927851480038883400) (lf 109964384813188) (lf 109964384813188)) (node (lf 139104127639725) (lf 1004410481391730744) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227975) (lf 747678906030800916) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1098959680723976212) (lf 1204359)) (node (lf 7046750245) (lf 131948912214040) (lf 7046750245) (lf 7046750245)) (node (lf 127008023109831) (lf 119861129461846) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 14496292924) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 1335320) (lf 1062957271447273508) (lf 9597722763)) (node (lf 16174653585) (lf 1080949679992766492) (lf 16174653585) (lf 16174653585)) (node (lf 102157552558725185994768402) (lf 105012488110088) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 129757338239080) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 16107462768) (lf 1098976173398392882) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 819754093865517108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402715) (lf 891794096455729172) (lf 8389402715) (lf 8389402715)) (node (lf 1056887) (lf 972875385174114312) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 783712100156669976) (lf 118760544206918) (lf 86322065875085)) (node (lf 68723570860085) (lf 9298059835337991585850) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1004413778718703654) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 1098997066267262996) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 117654187327572) (lf 14564270279) (lf 14564270279)) (node (lf 16175194349) (lf 122610043617348) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887652997285959254020) (lf 1116982328255512604) (lf 134154915053604) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 9297969755648862617644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 747674510333100044) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 972854494452875272) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840614172431630340) (lf 774698303697911824) (lf 972885284000137272) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 105014500835364) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 74773770502152) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1080958476085461016) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1135017065582231616) (lf 1564735) (lf 1564735)) (node (lf 8121032777) (lf 1004410480452206634) (lf 8121032777) (lf 8121032777)) (node (lf 3277107) (lf 882782497342455820) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 891806189405683748) (lf 9597689991)) (node (lf 33538124898341) (lf 9297978754052024352796) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314800843) (lf 14966128703) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1062958376529264710) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 1135006070465912884) (lf 882796793409601574) (lf 3154239495)) (node (lf 31339638579221) (lf 94563637657644) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 891789698409218060) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180837560) (lf 8707529810309797806088) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12282159251) (lf 7379472327789397770256) (lf 1062950674377801784) (lf 12282159251)) (node (lf 8120705081) (lf 1135006070466150452) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 108858027065380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 8707773004689676255240) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797329) (lf 100059853537304) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 131948912312384) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 118760075051058) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 747678904554389524) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899086345) (lf 3441023) (lf 118759604289572) (lf 4899086345)) (node (lf 25841409253391) (lf 1116978477548437532) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 105012487749640) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 115461539561554) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971768328) (lf 10939531328) (lf 1062942977796046890) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 94564443127852) (lf 64325524299797) (lf 64325524299797)) (node (lf 6107586635) (lf 1099000914021089292) (lf 6107586635) (lf 6107586635)) (node (lf 8389615733) (lf 6789149491433807593480) (lf 8389615733) (lf 8389615733))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 134154915053628) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 138550679928886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 129757338239012) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 972858892767887372) (lf 3293453) (lf 3293453))) (node (node (lf 3557138469) (lf 138546787123224) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 109957605916744) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590573) (lf 1004418177973239864) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195211) (lf 801722101559345172) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 828743699323617300) (lf 155653)) (node (lf 100617059360903) (lf 1135017065582231576) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 1117002666804510792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930598572) (lf 105015709335608) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 900799099506311300) (lf 837759150552727568) (lf 108856349261860) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 10469670940) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174882961) (lf 1004410478170505224) (lf 16174882961) (lf 16174882961)) (node (lf 139104933028069) (lf 1098993770618060882) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715085) (lf 109962102210632) (lf 8707755008982864412714) (lf 10805715085)) (node (lf 134702591025331) (lf 7379508373079091216430) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825607806998102042) (lf 1004393986301149204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566525) (lf 8707610875103090622472) (lf 8389566525) (lf 8389566525))) (node (node (lf 14698111123) (lf 136349106503696) (lf 8707755023276515573828) (lf 14698111123)) (node (lf 855786745484361882) (lf 900822184887844922) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 860285396503117862) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 765688905285795852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3342685) (lf 9002893894868871446548) (lf 1597579)) (node (lf 7046897701) (lf 131948912312344) (lf 7046897701) (lf 7046897701)) (node (lf 7896134315035445444742) (lf 16643981408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 14966128700) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 1098987168514752548) (lf 13624270987)) (node (lf 16107552912) (lf 9298239962830412316700) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 1062972116733624328) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 119857706909780) (lf 1098997068280528946) (lf 14161207443)) (node (lf 135802102669479) (lf 837768492375031860) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402709) (lf 1004418175557320724) (lf 8389402709) (lf 8389402709)) (node (lf 909407) (lf 7453313342881852227592) (lf 909407) (lf 909407))) (node (node (lf 87971467575436) (lf 10469212184) (lf 945866979402203210) (lf 87971467575436)) (node (lf 35738221977629) (lf 138550948364346) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 105014501376038) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 765688906493804556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 828753594659684388) (lf 13221568645)) (node (lf 102815948431499) (lf 6715425576528734748700) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 136347495694420) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105585) (lf 1062957271447494724) (lf 2105585) (lf 2105585))) (node (node (lf 95118293082253) (lf 837764093187670060) (lf 765703203097755686) (lf 95118293082253)) (node (lf 102816485367955) (lf 102266124582956) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 6124985639985762959368) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733704834072708) (lf 79171279847440) (lf 891813888269008952) (lf 810733704834072708)) (node (lf 35737953558553) (lf 119858847760436) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 105015306240036) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 972885280778911752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 819754091852234776) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 16107044928) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 122610043404330) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 7305793435686459179020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 97860561813540) (lf 13355835527)) (node (lf 59926403964941) (lf 837755298235498524) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173196812426) (lf 105012487553032) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 1004418179181199434) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 1135007172595253302) (lf 1098997067475222566) (lf 13892722831)) (node (lf 29140480991253) (lf 1135001672419377196) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 945832893937762316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 828737101985251336) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 810727103401459728) (lf 118760409694268) (lf 963870385950048390)) (node (lf 136351858475188) (lf 837769592691966006) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 115461539381284) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9002956938666584981512) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 102258876825624) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 1135043453861691456) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 1062972119552196658) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195205) (lf 891794094777729044) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 828743702276407316) (lf 155659)) (node (lf 819750800901554310) (lf 16643981336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 138552290541646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 107758515421244) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 1134996725959720976) (lf 6979813412) (lf 1138699)) (node (lf 16040452263) (lf 131951865233436) (lf 16040452263) (lf 16040452263)) (node (lf 131955221397648) (lf 909832137216704520) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863588) (lf 14967046248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715081) (lf 688163) (lf 1062942977796407338) (lf 10805715081)) (node (lf 134152768102578) (lf 131953073193006) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 7231889363602151653384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 1134986279256752144) (lf 945863680867319876) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 981886979388473402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 105014501015590) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 882782497342259212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3473761) (lf 972888580119150612) (lf 872488965)) (node (lf 1333122668064718884) (lf 6862963500321660567580) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1646665) (lf 138555109113976) (lf 1646665) (lf 1646665)) (node (lf 70926084186217) (lf 1004411581708681284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 89620667170844) (lf 1098989367538040868) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 6862999537914772619308) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970752647314) (lf 860268902083624972) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 6272523563778688778248) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 981902377450422358) (lf 945857082320977976) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 900818886352961588) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846489043028) (lf 81370840555540) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 2105583) (lf 8707691939896383438856) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1134992876326060056) (lf 1062968273408983122) (lf 270351)) (node (lf 68723839311901) (lf 1135009369001033786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720617126) (lf 1062972118746890278) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 8707628891700623392780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3342701) (lf 945847186716147748) (lf 882786900221427845)) (node (lf 129204361715851) (lf 98966515908636) (lf 129204361715851) (lf 129204361715851)) (node (lf 58829979639883) (lf 1135026961187078234) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 1004413780866187334) (lf 7852679219) (lf 7852679219))) (node (node (lf 774698310208405636) (lf 963864889196724268) (lf 972878685722312742) (lf 774698310208405636)) (node (lf 8929061901273753084066) (lf 837764095133827116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 1004403881369075724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641107641) (lf 666607515668217864) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 810733704834072708) (lf 702640711002193936) (lf 909828286778523704) (lf 810733704834072708)) (node (lf 66524279136281) (lf 138550545711156) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 122607894986788) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 972886380290555912) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 98961684070424) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601592) (lf 1117005965339246656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1062972119015325738) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 8707754992490189996044) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 97863514603556) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 9297996768450533867548) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339945998) (lf 1004393985495842824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 111057654505546) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 7231952432688632627242) (lf 13892706439)) (node (lf 33538930286613) (lf 11543412780) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006221000) (lf 105012756545548) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 909801896485879816) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 9297996761853464100880) (lf 945866977925742652) (lf 10330428896601853558792)) (node (lf 16644513972) (lf 12214337590) (lf 16644513972) (lf 16644513972)) (node (lf 1892515) (lf 14496292900) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 1062924286098735112) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1135009369000722456) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 131954818023496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 122607895019576) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342661) (lf 81370840072212) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 118757188403220) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1117005965339246616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 16107044948) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 122609103093820) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 102265520603160) (lf 945863679390810148) (lf 5033287691)) (node (lf 11745468561) (lf 963856087936303132) (lf 11745468561) (lf 11745468561)) (node (lf 63228026216531) (lf 118760074706952) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135041812513980596) (lf 134155385634932) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 14631329882) (lf 9002839868166017318962) (lf 3422724115)) (node (lf 31339772796967) (lf 981880382721572910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 882810540257738772) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946156) (lf 8707628889501600137224) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1946329101) (lf 1116971880478933008) (lf 1098997069488488516) (lf 1946329101)) (node (lf 68723839311931) (lf 1135009369000771642) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 76972793561100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 9002956945263654748180) (lf 1409392645)) (node (lf 58827831894059) (lf 7600833263271384809500) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 981897974907617358) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723048) (lf 945863680263340100) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 981874339434151964) (lf 1098993765584617508) (lf 9887580933094851559428)) (node (lf 63225610002451) (lf 810742496564248620) (lf 63225610002451) (lf 63225610002451)) (node (lf 5704933397) (lf 76972189581324) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 7305541231908302716936) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 131952334995552) (lf 1098979471933276216) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 1080962874132135988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846086340636) (lf 1062972117538930708) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 2056431) (lf 909801896486076424) (lf 2056431) (lf 2056431))) (node (node (lf 778255) (lf 900814488306286616) (lf 129756868477032) (lf 778255)) (node (lf 68723570745373) (lf 109956800512064) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642313) (lf 122606955495466) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522863) (lf 972878683977482252) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1098969576328445988) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 9297969746852769595420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 122605479125012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332403) (lf 108864469794886) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973579) (lf 837768497676632116) (lf 91266444918822) (lf 1140973579)) (node (lf 1482805) (lf 900814488306450476) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 882810539720867852) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 7748299118475156291592) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838675991) (lf 702640713149677584) (lf 118759604682808) (lf 5838675991)) (node (lf 3825639449) (lf 1080962874132299828) (lf 3825639449) (lf 3825639449)) (node (lf 942187) (lf 107758515421220) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 7748542312855034740744) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 1116991671687872536) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 136347495596096) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 882803389875388466) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 1062968268711362572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677795333) (lf 3359103) (lf 882806686598234148) (lf 1677795333)) (node (lf 15906218125) (lf 85767544635420) (lf 15906218125) (lf 15906218125)) (node (lf 13893197967) (lf 828737104602660872) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 1099000918181838922) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224988445433233416) (lf 1335360) (lf 8707691958588081111082) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 131952938975276) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354006221000) (lf 1062926485121916940) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 1062924286098178056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 1116971880478670864) (lf 115455700910140) (lf 3959660571)) (node (lf 32439015923739) (lf 9298059833138968330294) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 14966128676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 6789068428839538032652) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 5637668888) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 8043708267617806041160) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 891813887665029176) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293511) (lf 7453232284685629177876) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 7305793440084505690132) (lf 1335431)) (node (lf 3825524745) (lf 138546787287064) (lf 3825524745) (lf 3825524745)) (node (lf 118211393151111) (lf 14362083414) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 14967046204) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 10939531288) (lf 1098986069003108388) (lf 10403029131)) (node (lf 11678351504) (lf 1134992876326518812) (lf 11678351504) (lf 11678351504)) (node (lf 102158438002440724053245970) (lf 74773770788872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 134153237332072) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 16644333688) (lf 972885283597484082) (lf 10403094675)) (node (lf 101717107957927) (lf 9150404814656219037748) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510305309) (lf 1004411578487455764) (lf 6510305309) (lf 6510305309)) (node (lf 1056879) (lf 9002812823478508863496) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 810733698323546136) (lf 1098997069622706246) (lf 88521223348365)) (node (lf 33539064438813) (lf 12482936890) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 747674507984289804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 1062930883168501780) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 9297933718055750565916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512009) (lf 1135024762163740756) (lf 13490512009) (lf 13490512009)) (node (lf 1974511) (lf 107764958167108) (lf 1974511) (lf 1974511))) (node (node (lf 9887652997286160605188) (lf 1134996726765027356) (lf 129749620686884) (lf 9887652997286160605188)) (node (lf 92487031319405306755432466) (lf 6863008545114027376684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433477) (lf 1004393985764278284) (lf 7852433477) (lf 7852433477)) (node (lf 113643749955258445950943288) (lf 630578721601978376) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371454885892) (lf 810727101253746704) (lf 882806689014251576) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 8043681235024925491252) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 91265840758820) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 1062924286098374664) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 1116987273641295896) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 13825065024) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820872) (lf 891817740988891178) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309875) (lf 945832893065166860) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 118758664650788) (lf 10134560903)) (node (lf 24741897609229) (lf 837755296893321244) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 630578720997998600) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 1062958370959122502) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 837769597188259894) (lf 972892979373686822) (lf 5301985295)) (node (lf 64325255864371) (lf 981879282807078956) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1004411577950584844) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 94567664025616) (lf 1098979471933636664) (lf 14429642899)) (node (lf 66524816023577) (lf 837769590544482358) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 122608834625572) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 9002920909869565952008) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 12214255640) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 136347495694400) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 118759201955890) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 801722100888141844) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899151881) (lf 3506559) (lf 101162049536036) (lf 4899151881)) (node (lf 61026049810471) (lf 1134992876326354972) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 74773166522376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 115455701016658) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956877) (lf 131952334995520) (lf 7305793452179133595690) (lf 9731956877)) (node (lf 64324987297813) (lf 1135001672419541036) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255135827) (lf 105013292859412) (lf 8255135827) (lf 8255135827)) (node (lf 8658067573) (lf 747672308961034248) (lf 8658067573) (lf 8658067573))) (node (node (lf 10537361547) (lf 9298059812248247402512) (lf 129749620686908) (lf 10537361547)) (node (lf 102816351084699) (lf 100062001266742) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 134153237332004) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 666609717644263436) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 13422362648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 1135017065582329928) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135039063399416036) (lf 118759604346936) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244363) (lf 7305712375291212873748) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 7231952420594004721684) (lf 286725)) (node (lf 127005875364007) (lf 688152) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1135017065582428232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399366828) (lf 101162049855544) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 109960357789828) (lf 89619861864464) (lf 111055640952868) (lf 109960357789828)) (node (lf 11745452199) (lf 117658213859356) (lf 11745452199) (lf 11745452199)) (node (lf 16107815112) (lf 891817738707189768) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028021) (lf 1099000918718709842) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805715085) (lf 1080973874818842696) (lf 945849387216158762) (lf 10805715085)) (node (lf 134702322573461) (lf 810743596881182766) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 860280997248581652) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389500989) (lf 9002758780282980319240) (lf 8389500989) (lf 8389500989))) (node (node (lf 12550627467) (lf 138548129792016) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 1126004372998078634) (lf 12482773050) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 801717702841630732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3318163) (lf 891794097059708948) (lf 1335443)) (node (lf 7046733833) (lf 136347495694360) (lf 7046733833) (lf 7046733833)) (node (lf 8486430125394151096454) (lf 16912449632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 129755190755388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 810737553593761820) (lf 945866977925742628) (lf 11476885643)) (node (lf 16107536528) (lf 9298275991627431346204) (lf 16107536528) (lf 16107536528)) (node (lf 1089990970954113218) (lf 1098983321566609416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 6443139107) (lf 1098976173398753330) (lf 12013756563)) (node (lf 135802102669463) (lf 837768493180338228) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256157) (lf 118757188689940) (lf 6510256157) (lf 6510256157)) (node (lf 115457138689183988937637950) (lf 7748461248061741924360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321998758028) (lf 981870486713761816) (lf 118760812642378) (lf 86321998758028)) (node (lf 68723839311925) (lf 102261024522298) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 91266445205542) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 7305676342096147333132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 91263491948580) (lf 10000375941)) (node (lf 129205167038635) (lf 6862999529118679597084) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270217) (lf 138546787385428) (lf 14564270217) (lf 14564270217)) (node (lf 1990771) (lf 1098986074036666436) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 94568939257900) (lf 801731997163995174) (lf 95118293049477)) (node (lf 133603213615283) (lf 7600896322462261133356) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003847) (lf 801717705861644300) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 6272559592575707807752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 8707755016679445807160) (lf 85771907383428)) (node (lf 66524816023607) (lf 12080382004) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 122607492284452) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 882780300735184904) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 98960341893144) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 16643981376) (lf 1564855) (lf 1564855)) (node (lf 7449960523) (lf 105014769811498) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 972885281047347212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 891810587452260388) (lf 11208417415)) (node (lf 33538124849165) (lf 837755299040804892) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478159274122) (lf 74773166325768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 118760812568650) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 102265520652346) (lf 1062940778773151782) (lf 11745222795)) (node (lf 64324987412517) (lf 109962706092076) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 1004418175020449804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 74770817515528) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 810727104206766096) (lf 107759119401020) (lf 31337759285257)) (node (lf 136351858475188) (lf 9150422830154240180278) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 115455096930340) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 118756383457288) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 900822184887795736) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910847266882) (lf 13422461000) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429734148749317144620) (lf 1098983324385181746) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 909808493555646484) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 16912449560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393167559) (lf 14362001492) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 122608700391484) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 89620666875928) (lf 129749620326436) (lf 2885787659)) (node (lf 16040452239) (lf 136349911810076) (lf 16040452239) (lf 16040452239)) (node (lf 16107765904) (lf 909801897895477256) (lf 16107765904) (lf 16107765904)) (node (lf 9298276040563618513076) (lf 129756868477023) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187977) (lf 1335380) (lf 828760191998033970) (lf 1187977)) (node (lf 134152566751380) (lf 927837187193028654) (lf 134152566751380) (lf 134152566751380)) (node (lf 1126021967331868874) (lf 1004403881905946644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 7305676339897124077576) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1286173) (lf 981863890047156240) (lf 9002956971651933814852) (lf 1286173)) (node (lf 35738222026805) (lf 102261024358458) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 122606687060006) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 891789696731217932) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 9002920916466635718676) (lf 1409359877)) (node (lf 1400875) (lf 774704902110019612) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 963883575726997582) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132323242088) (lf 909834889686761540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 10940022812) (lf 118761349333028) (lf 1155085)) (node (lf 63225878454323) (lf 810742495222071340) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 666609717040283660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 6789032397843495747592) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 117658683703382) (lf 118759604322360) (lf 1220629)) (node (lf 7010591510958326464662) (lf 12080119860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305452923551772) (lf 122605479460884) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 2105567) (lf 9002839845076273135624) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 810742494416699416) (lf 1098997070428012626) (lf 778273)) (node (lf 33538661785629) (lf 9298239979323086733370) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584161895) (lf 1098983323579875366) (lf 7584161895) (lf 7584161895)) (node (lf 3326251) (lf 828739301277106188) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3285391) (lf 118758396182564) (lf 1105927)) (node (lf 6862972516324592599178) (lf 810733700471226396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081278475) (lf 1117024657037197408) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896979) (lf 1004418178912763974) (lf 7986896979) (lf 7986896979))) (node (node (lf 774704907479523466) (lf 94568939520044) (lf 828753597881057318) (lf 774704907479523466)) (node (lf 8929043885775664726162) (lf 8855274919476792344620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 105012756185100) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956054201) (lf 7231790284410349322248) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966516703364) (lf 85771570872336) (lf 972892980581646392) (lf 98966516703364)) (node (lf 4362543157) (lf 963869282075836468) (lf 4362543157) (lf 4362543157)) (node (lf 942181) (lf 12818284580) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 891787499989942280) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 981883680853491736) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 117653516222528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 1099000916034355242) (lf 15906726091) (lf 15906726091)) (node (lf 3244349) (lf 909804097522712588) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1062947375842476068) (lf 1122313)) (node (lf 11611234445) (lf 900805692213428252) (lf 11611234445) (lf 11611234445)) (node (lf 12322920488879339913230) (lf 860280996443275272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867093) (lf 122609103339594) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 102265520914490) (lf 7453313361573549899818) (lf 13892968591)) (node (lf 64325524332597) (lf 117659287601196) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564376776) (lf 76972794044428) (lf 14564376776) (lf 14564376776)) (node (lf 16846250203) (lf 945830694041714696) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 9664200720) (lf 118760812396604) (lf 10330428900450345598984)) (node (lf 1531963) (lf 100061195796534) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 14967046180) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1098953083654569992) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 109955995140120) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 136352864600136) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104396091627) (lf 882810542673657912) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 1062930883167944724) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 81370840268820) (lf 1335429)) (node (lf 3825524773) (lf 119852807913496) (lf 3825524773) (lf 3825524773)) (node (lf 118210990497927) (lf 16643981396) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 122609640030268) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 10939269144) (lf 118760409694244) (lf 2885902347)) (node (lf 16174669997) (lf 981870486714220572) (lf 16174669997) (lf 16174669997)) (node (lf 50033618214931) (lf 118756383383560) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982748852) (lf 129755190755432) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570207763) (lf 1335392) (lf 118759201669170) (lf 5570207763)) (node (lf 30239992635415) (lf 6863008549512073887796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 882786897200971796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128748) (lf 801715504489578504) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4093878293) (lf 1134986279256850448) (lf 1062957271447568452) (lf 4093878293)) (node (lf 33539064504365) (lf 900822185693216826) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449944167) (lf 891817740720455718) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 1062926485121433612) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 118757188763668) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 774704904257503260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 1080977167783559246) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200706664) (lf 1004418178778546244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887652990688889487364) (lf 89620667432988) (lf 14496366628) (lf 9887652990688889487364)) (node (lf 63225878437907) (lf 8043591158634331406380) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 122604942032908) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 7453115184498247565320) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801187861) (lf 138549404860512) (lf 7305793459875714990136) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1116991671687970868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846488993820) (lf 1098983322371915796) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 2056415) (lf 945830694041911304) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 11543085080) (lf 134154915053672) (lf 86441664369572614215221262)) (node (lf 95509714830349899919687724) (lf 1080973869248479296) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8121098345) (lf 882810541734133802) (lf 8121098345) (lf 8121098345)) (node (lf 3162419) (lf 828739304229896204) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 828755793682972708) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 819740898383806492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519691862294538) (lf 122608700391487) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 108858631249990) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 98966985769012) (lf 1062940778772791334) (lf 3154255887)) (node (lf 33538930286643) (lf 11543248940) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 882782499154460684) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521802424) (lf 972858892499451912) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5838659603) (lf 9297861653864642740240) (lf 1062968271664152632) (lf 5838659603)) (node (lf 66524279119897) (lf 1135006070466052148) (lf 66524279119897) (lf 66524279119897)) (node (lf 876579) (lf 122608700391460) (lf 876579) (lf 876579)) (node (lf 8657969249) (lf 972888579313844232) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 1135006070465789976) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 138546787287104) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 1062926485121990668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 891813885987192868) (lf 1677860873)) (node (lf 129753983303820) (lf 85768349941788) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714439) (lf 1004403881100640264) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 118761349439570) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 113260637044800) (lf 118758664798250) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644776136) (lf 1062972117002059788) (lf 16644776136) (lf 16644776136)) (node (lf 2072701) (lf 1098953083654012936) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 1134986279256588304) (lf 14496366652) (lf 6107127819)) (node (lf 67623924949035) (lf 12214501430) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 129755190755364) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 666609714691473420) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 6442975256) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 963880277192114248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057823917) (lf 1004411580903374904) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342663) (lf 972868788909555732) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 7748515297854340235284) (lf 1597575)) (node (lf 7046897703) (lf 119853210615832) (lf 7046897703) (lf 7046897703)) (node (lf 127007486173319) (lf 14630518874) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943791) (lf 6979838012) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 131952334995480) (lf 118760543928356) (lf 11476770955)) (node (lf 16107552940) (lf 981870487116922908) (lf 16107552940) (lf 16107552940)) (node (lf 102158438020455122562727954) (lf 122604674154504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 134148204068959) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 16912769148) (lf 972886383109128242) (lf 12013707411)) (node (lf 101717107957911) (lf 837768491032854580) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389353557) (lf 909808494965243924) (lf 8389353557) (lf 8389353557)) (node (lf 1056863) (lf 828737102253850632) (lf 1056863) (lf 1056863))) (node (node (lf 720662262378037388) (lf 819740897712504856) (lf 1062958370959196230) (lf 720662262378037388)) (node (lf 68723570860077) (lf 12483035194) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 972868788372684812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 1098959680724336660) (lf 4630814725)) (node (lf 102816082665643) (lf 6641611578635998052380) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 119853210615892) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248952557) (lf 107759119622212) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720907) (lf 810742501865848876) (lf 134148204068900) (lf 86321394720907)) (node (lf 102816619602099) (lf 819749694476828716) (lf 102816619602099) (lf 102816619602099)) (node (lf 5704818709) (lf 860280996711710732) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259515448) (lf 8707493781512778776584) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980840616371656237060) (lf 79169132363792) (lf 8707746009480191049784) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 900818887963639860) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 122606686879780) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1098953083654209544) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 810743593928343576) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 688192) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 1004411579963850794) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 118756651532300) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 93465468026916) (lf 11208302727)) (node (lf 59926403964965) (lf 7379535384781250838556) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053962173398212802) (lf 1004379691844468744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 1062972120894373958) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 100066497396790) (lf 945847188192903206) (lf 9731956875)) (node (lf 33538661834789) (lf 94564442964012) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 909832137485139980) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 747672307484622856) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 774698307187736592) (lf 9003074058645175894072) (lf 12282159239)) (node (lf 8120639513) (lf 7379535399074901999670) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 111063492804644) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 972892977360420872) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 100061195714584) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 138546787385408) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 122610043469874) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 828743699055018004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499207) (lf 1335363) (lf 1062950674377408548) (lf 110510650499207)) (node (lf 61026049810447) (lf 109961632350236) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174932169) (lf 122604673794056) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028083) (lf 122609640210514) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187983) (lf 136350381572160) (lf 972885283060613162) (lf 1187983)) (node (lf 93089501971846011145191444) (lf 1080958476085887020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8255135819) (lf 81370236092436) (lf 8255135819) (lf 8255135819)) (node (lf 8658067565) (lf 7231871349203642138632) (lf 8658067565) (lf 8658067565))) (node (node (lf 12550643867) (lf 9664364560) (lf 134148204068924) (lf 12550643867)) (node (lf 138001260109995) (lf 1116992771199762486) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 134148203995172) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 8707529812508821061644) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 109956800512024) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 8043744296414825070664) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368016167084) (lf 118760075100216) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260747) (lf 972875385979420692) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 7748461254658811691028) (lf 90119)) (node (lf 127005338427527) (lf 14630469656) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 119860592590926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 122607895380024) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 10939924496) (lf 115454224334884) (lf 109960827576454)) (node (lf 16040452267) (lf 119857237147676) (lf 16040452267) (lf 16040452267)) (node (lf 13826064528) (lf 891787499385962504) (lf 13826064528) (lf 13826064528)) (node (lf 136905641205941) (lf 14497079400) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187981) (lf 1117002671837872200) (lf 118758665158698) (lf 1187981)) (node (lf 134702591025301) (lf 927837185984954414) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 1004396185324437524) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 6789167505832317108232) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 981863889644453904) (lf 972888583340376132) (lf 14698111115)) (node (lf 1126004372998078618) (lf 927843783054721082) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 828739301008506892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 9002902902068126203924) (lf 7158066364012550996100)) (node (lf 7046897673) (lf 138546787385368) (lf 7046897673) (lf 7046897673)) (node (lf 8486466154191170060422) (lf 136355548954736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 129749620613180) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 118760812396580) (lf 13624369291)) (node (lf 1466419) (lf 6862972516317008347180) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 1098953083654496264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 630578717038575624) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 10939531348) (lf 882806686598266936) (lf 14161240211)) (node (lf 100617327796375) (lf 8855274923874838855732) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402653) (lf 122610043224084) (lf 8389402653) (lf 8389402653)) (node (lf 2105595) (lf 972878683709046792) (lf 2105595) (lf 2105595))) (node (node (lf 87971467526284) (lf 85768349646872) (lf 1062960569982451786) (lf 87971467526284)) (node (lf 35738221912093) (lf 1135009369000935482) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 122606687420454) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 972870987395973132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 882796790993436708) (lf 13221601413)) (node (lf 129204227498123) (lf 810733699129049116) (lf 129204227498123) (lf 129204227498123)) (node (lf 972888033719779464) (lf 1080983764853325914) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8255348851) (lf 1099000917779185732) (lf 8255348851) (lf 8255348851))) (node (node (lf 6346382602072256233604) (lf 11544059948) (lf 828753594928267302) (lf 6346382602072256233604)) (node (lf 102816619585683) (lf 837764094328520748) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672326) (lf 1004400582834143244) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956283609) (lf 6567707497755597504520) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966516703378) (lf 6641530507245635469328) (lf 7748542339243313807416) (lf 98966516703378)) (node (lf 3825655833) (lf 131953475846196) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922144) (lf 105015708942372) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 8707745983091911983112) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 900818886352863256) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 16912449600) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 93465468461098) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 882782499758440460) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 909824986230177828) (lf 13355901063)) (node (lf 59927477723173) (lf 8855274910680699322396) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 122610043666506) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 12483584058) (lf 1098969576328986662) (lf 13892706443)) (node (lf 64324987412501) (lf 900814489917128748) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 118756651819020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 882780298319003656) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 837748699823554576) (lf 1098986069003108412) (lf 10330320810210796666888)) (node (lf 136351858475188) (lf 9297996782744185028662) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 122609640030244) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1062968268442927112) (lf 3219847) (lf 3219847))) (node (node (lf 10805805200) (lf 102260219002904) (lf 10805805200) (lf 10805805200)) (node (lf 11953940559313576148996) (lf 119860189937736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 1099000916571226162) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260741) (lf 945837291111481364) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 882786895388966932) (lf 1106053)) (node (lf 1035923583015338118) (lf 981897974504865816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 14630469716) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 122608834625596) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 94568939094040) (lf 134148203708452) (lf 5033271307)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1004413776705437704) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 129757339123820) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1319057) (lf 1597524) (lf 972878686527619122) (lf 1319057)) (node (lf 134152768102548) (lf 9150512897748741242926) (lf 134152768102548) (lf 134152768102548)) (node (lf 999919527894007962) (lf 81370236289044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 972870987127537672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537319477269) (lf 9298140877041540218896) (lf 118760409989188) (lf 33537319477269)) (node (lf 35738222026797) (lf 1080966172667019322) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 882810541465698342) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 945832893064970252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 972892978165727252) (lf 2483101701)) (node (lf 32438747504683) (lf 7379472334386467536924) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 113256140800078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662171752) (lf 909834883244310596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957921293) (lf 927831143905607708) (lf 115455700910116) (lf 24740957921293)) (node (lf 32439284424723) (lf 7379508371979579588652) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933445) (lf 1004384090159480844) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 630578718649188360) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 119857706958938) (lf 101162049568824) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 98961684168756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438240485404) (lf 1062954525352886292) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 2105535) (lf 882780298319200264) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 819749693805658136) (lf 1062964968028962898) (lf 188431)) (node (lf 68723570810925) (lf 9298276008120105762874) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121032807) (lf 1099000915765919782) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 7231952416195958210572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 91266444738596) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 810733701276532764) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12175328519692063694914) (lf 1135039055815114848) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896947) (lf 118760544133190) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907278172292) (lf 1135001675037114412) (lf 8707691956389057855526) (lf 774704907278172292)) (node (lf 8929061900174174208146) (lf 9150422824656682041388) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 76972189777932) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 7305577260705321746440) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 702640712344371216) (lf 945857083797553208) (lf 1237015)) (node (lf 35737953542169) (lf 981883680853753908) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 14965768228) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 8707754990291166740488) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 98962489376792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601568) (lf 119852807913536) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 860288695843356722) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 945832894541742092) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677795335) (lf 3391869) (lf 1098976173398310948) (lf 1677795335)) (node (lf 15906218155) (lf 10469507100) (lf 15906218155) (lf 15906218155)) (node (lf 13893198023) (lf 860285394489851912) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 1062960569982378058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 1116994973108994106) (lf 972878685990748202) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644776150) (lf 122604942589964) (lf 16644776150) (lf 16644776150)) (node (lf 16846250171) (lf 118756382900232) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 79170474868752) (lf 111057654333500) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 1116992771199598646) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 12818645028) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 9003074032256896827400) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 524312) (lf 352291) (lf 352291)) (node (lf 125357748953282) (lf 138551887888456) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507057873069) (lf 882806688410271800) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 1098959680723779604) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1062930883168141332) (lf 1138823)) (node (lf 2617548809) (lf 6443139096) (lf 2617548809) (lf 2617548809)) (node (lf 127007083520135) (lf 16912449620) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194319) (lf 14497079356) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 13086752792) (lf 107759119400996) (lf 5033517067)) (node (lf 16174669969) (lf 85768350105628) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 122610043125768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 129749620686943) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1597536) (lf 97863514685490) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 819754092523339828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510305365) (lf 1004410478975811604) (lf 6510305365) (lf 6510305365)) (node (lf 140754468897004) (lf 7748434226463977652232) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 4093878285) (lf 774704900767711256) (lf 1098986069003403332) (lf 4093878285)) (node (lf 33539064504349) (lf 7896107285733515526202) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 1004411579695415334) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 1098955282677268492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 1062968269248233492) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 8855211860285916020764) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 119310502125765) (lf 981902372551442516) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 118760409915460) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887652997286160605194) (lf 1080953531236483100) (lf 129756868476964) (lf 9887652997286160605194)) (node (lf 92484965266054652776169490) (lf 810742497369554988) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 860278797688422412) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 7748263089678137262088) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83417800140907063963435012) (lf 702640708586242064) (lf 7748515317645549535288) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 1135006070465888308) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 118756383096840) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 94564442800152) (lf 1099008059235991656) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 1117002666804314176) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584161865) (lf 882798991828877354) (lf 7584161865) (lf 7584161865)) (node (lf 3227955) (lf 8707691942095406694412) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 93462515236900) (lf 4765048839)) (node (lf 1417261) (lf 819740899725983772) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 107764958093380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 122608834904134) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 12080930868) (lf 972885282792177702) (lf 5301739535)) (node (lf 31339638579237) (lf 927836086473326636) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1004410478438940684) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 666607518621007880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838921751) (lf 774698305040252944) (lf 1098997068683182136) (lf 5838921751)) (node (lf 4362543129) (lf 1080962874132398132) (lf 4362543129) (lf 4362543129)) (node (lf 942147) (lf 108864469516324) (lf 942147) (lf 942147)) (node (lf 8657969217) (lf 909801898499457032) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 837769590141796376) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 119853210615872) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1004411580500721714) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 1098955282677825548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 909828284765110308) (lf 40133852274697)) (node (lf 1433647) (lf 1080949679992602652) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 74771019038728) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 122610043732050) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784712) (lf 117658683621440) (lf 93465468174378) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 138550008840236) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 6272640657369000624136) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 109960827043856) (lf 129756868476988) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 12214599734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 129749620613156) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 7748299120674179547148) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 136347495432216) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 981894675970031688) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091565) (lf 945860937456959544) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162443) (lf 747678908983590932) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 972885281584218132) (lf 1204363)) (node (lf 7046750217) (lf 1117012562409111576) (lf 7046750217) (lf 7046750217)) (node (lf 127008023044231) (lf 138553095848026) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911055) (lf 12818645052) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 136350381572120) (lf 108858631045156) (lf 13624254603)) (node (lf 131953073684624) (lf 9298140883638609985564) (lf 131953073684624) (lf 131953073684624)) (node (lf 102158438020456222074355730) (lf 1062954524547579912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 134155384815720) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 16913031292) (lf 9002902918560800620594) (lf 14161191059)) (node (lf 135802102669491) (lf 7379535397975390371892) (lf 135802102669491) (lf 135802102669491)) (node (lf 6107602973) (lf 1004413777510744084) (lf 6107602973) (lf 6107602973)) (node (lf 974959) (lf 7231952413996934955016) (lf 974959) (lf 974959))) (node (node (lf 720662262378037388) (lf 837755296490422296) (lf 1098987168515031110) (lf 720662262378037388)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 118760074952742) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260709) (lf 747674510937079820) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 765703198936973348) (lf 9463472261)) (node (lf 96218878664843) (lf 95667980976156) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270277) (lf 1135026961187029076) (lf 14564270277) (lf 14564270277)) (node (lf 17248952557) (lf 122608700686404) (lf 17248952557) (lf 17248952557))) (node (node (lf 95118293049483) (lf 819749701120606252) (lf 1099008059235991588) (lf 95118293049483)) (node (lf 100617462112403) (lf 837764092986343468) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852433429) (lf 765688908842614796) (lf 7852433429) (lf 7852433429)) (node (lf 13872528070710259417144) (lf 9002641686692668473352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626131) (lf 9663873040) (lf 9002893914660080746552) (lf 99516339626131)) (node (lf 66524279136309) (lf 9298059832039456702516) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 105014769303588) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 7453367386077380771848) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 927837185984806936) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 14630469696) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 1004418177033715754) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 76972793757708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 1062942977795899428) (lf 13355786375)) (node (lf 33538124898317) (lf 102265050841116) (lf 33538124898317) (lf 33538124898317)) (node (lf 981897982089117834) (lf 666607518017028104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 12215148598) (lf 118758396723238) (lf 9731956871)) (node (lf 33538661834773) (lf 1080958476085624876) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571270) (lf 909804096918732812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 765686706262540296) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 810727102059282448) (lf 891820483057057852) (lf 14429642887)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 111057050353700) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 945830695518486536) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 1116992771199516696) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 1117024657037197376) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 105015306682418) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 81367887282196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 10939531331) (lf 1098979471933243428) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 9298059818845317169180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893181585) (lf 882810539452432392) (lf 13893181585) (lf 13893181585)) (node (lf 136905641320629) (lf 1062964968028889170) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940489) (lf 136352529055808) (lf 882798992432857130) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 1116987273641721900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107521051) (lf 122605478903828) (lf 6107521051) (lf 6107521051)) (node (lf 8389566573) (lf 972868788104249352) (lf 8389566573) (lf 8389566573))) (node (node (lf 14698127515) (lf 9664462864) (lf 1099008059235991612) (lf 14698127515)) (node (lf 138001260109979) (lf 1135007169977679926) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 9002677717688710758412) (lf 3440913) (lf 3440913))) (node (node (lf 3691372583) (lf 1080973869248479256) (lf 3691372583) (lf 3691372583)) (node (lf 47834057990151) (lf 963880277863219272) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080994218402152620) (lf 118759604609080) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293515) (lf 801722104512135188) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p31800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a36ac6d90e521b523b2c75d0e191586422879c8aaf06340a143f1844a41e2085c6ff0bd10426084810b07e244e2085c10b22ae1db4324914d0aae154c084808b003e15d42b0855f097648641f287e10eca1fdc3b58fb3013e1dc48a447a7a3de1f823b8c45509ee12aa3b5c3e302161dac2c8476da21e45542c6913907a641e40f581090116007c00b810b22ae15d42b0855b1c02486490987e10eca1fdc419876b1f66027c04e914921de171c2ac845508a6166c27b8467219616648a084290ac615842af855b042212ac904476b8aea042c8ab81090b1a44e490c92130fd21dc43d087e50ed61ddc83c9241002e486c8a492330fc21d943d3907903d6022c00b85630ab6096c2e3821904721db4865521b83d6022c00f8011015243bc12d80b9241607ec0c691e92011443e2ee8109021616441f8c44107e11db613b820e8213042c8ab92230ac6158483c924d249244e40218027221e042480480390b1a45540f58575243643bc12e81fb0f3e1db4918510f8c92192c8a68129221d37f637f84bf0cf5042683c92230ac6156c6fe8e010432432c1078289021149460f5803504d207ea927c5c10bc949362b1856105f60b94804910f00820474013523b807e48ea924d079007a0f4c0f592230216455c924803f00823ecc80492110fd21dc43d0920b04b648ca924d079007a488c08591570aea158c2b0802724921fa43b887a1246600f4896924b83d60bdc12c81faa4930f4c90883eb201212d408f914ca48f1c042a55245821a01fa921c10100fd49062c69079007a44e2913d227219548fe06381990336073a911d22320f148f6135912ca4770404065523987ce17a491bc7e5108b218c4225227843241e2911c05d0432432a8f1c2f70fdb1c0433d410b8ac215742c5858f22aa41e489c83d323c6488c913879902161d942e085c30fda45248778461246e086490d8f2700ba432a913d1e320f2163c89c803d03d615d42b1855b1bfa380491381fb043208948658f2700ba083c144810920120bd4896521da43a1e9a084c5630ac2010401391f7021201fa913d0790b16489c8aa5223a0f2163c89c83d30b1645542ba85610ab610ac216843322823c9c02f842508ce11bc8a492232467486c877522784ce44b290dc5630ab6086490d52238b82025c12e9222a3c741e42c79139007a0f4c2ba91e307ce48662159226a3c741e42c591552432022c00b81eb0ac6156c3f087650f4e0864865820f050a09dc8f190ee82171e843b887e920f2163c89c803d07a615d4919900902160f9a91bc46708de45042cc8051080d042e2c7913922a6158c2b0855b1bfa3804215842d08664504793805f084a010423b802723ee042c04052338f421dc43f487990eca1fdc83c858f227200f41e991530aea15842ad923322920f9c215842d08664504793805f084a119c229808f1f6648d601f9214a467163c89c84bd20f2163c89c803d07a6454c2ba85610ab60fa4215842d08664504793846f00be1092918c4bf10ba48be37f867aa45b1db442e867aa4570bdc89652298d6205841985227a2a6005c00884331e4e48960868082a447114c3fb8765108648862db85e4a43f1fdc90ec86d0fc1486e8658285041d486612e826921de02747d943f1804600441f85217802e004490ac1010101484e1e984bb07c948462c2803b09820faa907c6650de20b3a906c4b9022a04ea905c58705f607ea904c6b102c2138a903c13b0f3e1e1e4268786a4031fdc436877490d3011c1f945eb82a61a640b686bf029b1e444178868828f1b942884089829a004c0a340878112003c04345e787be48022a5c5eb0a96179a902d1f70285480e2e085e8a40317640548460a3ff0f6c21f83f2a3fb1bbc1c251fb8ae6189432c8742a3f302741428250a3ef046c08c81cea3831514311847a8e2f06640cd80bf039e04648e047158e2a1c9c38b51c183e603240138199033647028e5c1f7060a472a3f9c8250fe547961ed91e4a3eb1c94319887323e721d442751f190da1fda8f7c7650fd947b608e8148a3d721b43d351e985a6052a8f3c01f02950fde2c683f6a3cb10fc1f84005800a00048f1c5c30471203e3b6880e9083166420347678ece21028f0c11f0289477e00f81448f731db43dc47ef8ece1fba8eec3db07e1476e1ed83f4a3b30f6c1fb51d7805e00ac7c951d58bd2474e3fb886d10851d263a48632a3a30f6c2c783f68fff04740a547b78ee21ffa3d4c7b710c61ea28e7c82b0f03214c3c0460582b6057c01346018c0a15743004b8b82ba05640134adb8dca05fc2884ad981aa03da34ac06904210f3e1dd83ce8d1f1a542af868e867f2b6456d8355067e276256dcad916de0cf44fb4ad986a20ce41a789de95932b641d0838d15922b2c28b8ac695b32b645c5839515b6145c56e4b8b971a145c5c54ad995b20e545c451cda27212bc8a651cb823a197416651c9837207040d151c582f605fc23151c38376070c0d15151897612bc8a84f4b885a10cc7a55113a226470c8e2908f05ae4462889d11305da0b54174906ea38f1cbc393817d070d471616d82f120c5470e8e19113a2260b8417b9060a22741fc16e9112a38741c488682e52265470603281cea37f011c1fb51bd808a052a8ddd1bb237a00ac0178f70a37b46ec76080351d4946ee016803300723a9a8dcc1e30799) (ReplayFast.packedGroup 6 0x1dea3dec7d10f791dbe412876e8ef320943bc4811904a2042428c85310a1201642988048f7f219c3df481790ce205a426c87110dd1f2643887c8907321d441c477390ea1dca40ac8751029200e43a88028f8f21d43e347c390ea1f0a41fc84d10b9208642688208f9f21343e7481f90c6207a3fdc8630ff51f3643187cc8eef218c3bb483390da20ca3b1c86d0ec5202643688088e4b21dc392483d90f61c9241dc8790e4920e643987248b3f20fc2cf45599072156241bc8370ab120d641a8558906720cc2ac4797907a15623cac83b0ab106d63cb81b48f271e540da47738f2606d2006c77300191dbe3b7800c8ed31da400647638ec600323b6c1eb0afe1db2966c04923b10dde1de837686f30ef41bc45038a76140a263c53d098d132e29e84ca899314f426444cd8a7a1332236c53f08d911461eb845088ab0f5c22a444f87ae113a24ec3d909390fde1ed83f6828f15040a352b387864b321fac3db07e94a9e0f992a6a37f0f6c8df529b87864a6a943c3e1256549862d49260a4571d6491552798b8e4a1a074c0e924f1497e1ef925ea4cf199c933523d87be48f2908c3d3242149462c19250a41f07dc9075223877a488a92ac3df24a90fce1ed83f290d30f6c43452ef808e47fa8fec3c323f9479602491e485230f1c148447b8a8a11ea126c1f5049909460fa8250849f07d4127450d8a8214321f7c3db07dd11961ef846488bf0f7c22f445d87be1172197c3c5065d0cce1e28332866b0f1419a44a587c212921c5c3c307150e161e1838487070f0c1c1421183e60842106c1f30419084e0f9821284a707d412942c983ee0b22166c1f7059912b61f084ac894f0f84253420b83e6082a213c3dd084d139e2a184e689cb150c27244e38a86138a196c3c506590cc61e2833085a307dc16842cb83ee0b2a167c1f7059d09560fa825488530f74214442587ba1092210c3dd0841108e1ee842288c30f7c230446387be118a255c3e10955137e2a184de89c3150c27045158a821452288c5410a21143e2a0850e8a27150428951c587be471296dc3dd25b54a961f092a4a51f07d494752098a864822887c1f7221d48a61e29228a5db01248e852eb90521e3e433878ea5d31a54223420f8b52083a973c03b07d14a0609d928107d11e9643387a4903320bc40c47c590ce1f12972c23d07054b8e33c83e90fd2217a970c5a70da14b7e2f685f30ae5051e0c38146a5bb01740348446a5b701a42d48428a5b307dc37386e105a14b5e07480e5004d0fa61e983e8803b15a400e9256a5ab4b5425c84b5203d4b5681784c123114b4e372871089530f8425452d1898212e48c552cf830e03740e752cd8dce0e1294cd299212612cc7f045478a72151a1fac04307e94b2e2a184eaa593463c25e9034a58f18543098572a58b20a4432c86710c90d261ae834906b2276244bc35d06b2225a961c0c303494ad695a8195032e3a9295acecb03263aba5b7c05d008201fa254c66709512b3e5b792b494732b3c53c8a69071e28e2960c17b017e067295fc75d0bee1c3a95ecd371d0a12dc72344a9825212a295dca8d253f149461148ff888e11bc21448a191fe0d5c4504acfa53e2b841c88acea573289403a8992870f0f0c1c352b780ba01fa3d6c7d10f592dbe1ab834716dd4ad64ef834113ed4ace08f84aaa5634a8c95352af80820514956c01900fd4aae2a184eea55306141c452a780ba0842952c5410a861292951c5a70b461d0a15cc1f105714a8625b8f42a53f0e6c1d38b90a53b0f8408f84a8a5371b9c1c35299897a12bc7f34ba1978a2a341c88ba0a4331d7490c529787c212a28f9c04101091ebe8f987aea52b0354141438987860e22949c3c30dce0e22948c17d03454a3e2ec80a904a54a0e310861d0ae546660f7808d04754606223847508512c6e58d918f0862460259ac26325052c6e219842f2331274e219857b07d10cfe19f89d3166a2c5c1ad8b1a966b0d0c1a58b3493a70cfc4e989c3068a2712946c7310e4e1b5a945c03725094a261e186590cba0e12943c1ef012e08ea942c58107d54a0e2c085c307a607bc0468037047648741f547e9904a1fa23c4c8250f114a063f5878b8fa21e2a93fc5650ace1bca93ec55d0abe1bca34ac5a90d2949ee39b87330e62081419a81c9052149e639b8733040e0a4293bc74d07991c5e06180bf0e2e018401347718afe00bc3b852758afe1c042f452738b06170c0f7808d24a208e4938d1eb0f3149be068875b0e8549b61ee85450a8610a2935c09704711ed643687b4a4d315cc33e85faa4cf04a42564317877e0c5a915c3bb2455499601883e6a4c70f7403180ed0851083e0f980690516083a930c31b0d29497e04f845ea4bb150c302802702f2073a92dc7d324b321d43d740d18dc61b842b940cd819a0044068525783e6083a92ac09f08c11a560f98694a4a71754230845d00421ba42b9524d8dca1c4a924c60d0c65490630681ff050548f604f8462a4671f6c416c82f105948c61df83412457078c1e852238dbe05dc1bb521b87861bbc90cc6130e85484e2a083c30de21d0a1f9c04907e5443e33381290599069e32b85730d461a420d2c1a5036e069a5b5c2e70982044c09d47f786ae0d1c5b541098212454a3b8c1eb0edb0bdc13381fa87e341e49159156821304241f88f268ed748f47d946d98dce)) (q (ReplayFast.packedGroup 6 0x109aa00c0970b8e11526c3cd871b3d4ffe04780b89b0f361c1e286cb06d1361e9f7812d2782361c0b28c691b3e4f246c784b71b364fac18453fd899e13b29fdc39107562e9a9f7cd831a7200e49e082d327f24fbc3d053f99a7200e49fc857d1b454fe669c93c105a64fc69f881faa7df1e249f7813aa7ef163c1fac44107e9485602f9214a7eb004412a53f38b1e46fa3c8c79102d119de3cf883f0ced4fc66c08d8aa7df06546c553ed8cb61a2a6c1c1150226366c6c193eb87860f149f4c1290cce0b429f3c5cd0bf54f9642285e2a7b34f6405a4d819a72095c13382591b014f4607f829a9b530f0c1e393d09b0336a46c0932987860f1c9944b7196e20d1c4fc53e38cba0b2a9f0c39116514f7e04680b8a7bb1bd434953db86de170c8cc53d98eee1e729ebc3c527ab1b2c1b253d3948e29141c98a52a7a3027412653cf8986133c6ca93cd8862166402883bea797133c94e53c98b1e110c1fa53c19a720f146d1822327814f0e9e18362a78f196c94353c5878a0d829e1c72f078a1cf41b086d0a7830d846c353bf878a0f1c9dec05d04151b761de86dd10714eee9dd8b2b07262c7a9ddc399074a2e0a3e1c7c30fa54cde3329336a773163c43453b78b9e17ea235c1e101ae11ac2a353b583ca068a9d9c1530ea24ec60ee81690f1e20a42a353af83121bc428840dd81ba037c01353ada5ea0f429d5c6dd06ed4ea63578334a6af07849ab469f83c2151a18cc69f02ae0c623e4c1530d32132a392c7c90e494e9e3d187968c5b20a4415886510a21afc38f862ca74b2e2c01382bf06614e8e3058630a7430d2c0a8869b06313de60ca81971ef14a162da9284a73f0584273539d8a3226aa9cdc6990d79048e0938123039d4e66220804301094e5e0d1929102f6094a9cac44126bd4e4e3a8932183ba4c821e6c1db074a1d341a783cca7230f0c0be81cea71f05f41c4431782ae0c5a978c72b0e211f56169937122251b7e024814886f3078c117838f0dbe05dc97883790f921f529c6c5cf04a14e2e0f192f0a71305f494d53878cba1a429a8c17d26a14e1611e83888f271e4c07a538383c24e068e780f6a6ff00fc063510fa21e060c164537d8b161a329bcc07702d9443e887937905954dee39886ab0d624a7428853798cca1442402c041010111ae235880510554dde0a981b4a6eb0aa4911537385520dda9b8c11d05914dbe0b084e4961f035c06a8b0e862f1a7c18b536d8ef61faa3b7c76f0f551f8e3b387e2a6d71cdc38953698e9a4c541e85367808e0fda99cc3c326714d96020924b004d4d8e0209361a49601fa9afc04323b94d763c787d707a14d6e2ae856d0d214d4e1219352a6b34bd4915535781ae03d29aad31b07d14d4e1638026a6a308f4949534f82f205ec013534d8cb64a729a5c1cf064e0a423c9c7810f251e162db80790f094d260be9292a5d7151c975816ea68f163c34853458e521cc438953438bd24d063bd884aa67f1b8c12a8274a67b1b9c389530b8e9a0e4c985533b823e0522354c6a90e854ce63758387266f19843a142818c220a0299ac03701714cce2eb8254a6631bbc1c4532f81aa03d2996c20306664cae39c8290a653173c12753278b1e476a426c84d0fa920ee41d881709994c9603b80f6a6474ac431853218a8e4bac0b6531f808e477297cc75725f14c763c7877ea6371e8c3f5531980ee03e48e7d1cf0a8d4c5e12085daa62b4a540b6531397160cca988c0db08d94c3e06a930aa61b0114064530b879e4bd407a52f9a5f2215c31853099f4e09a4884530780ba495a982c58d07dd4c0e0bf8512a603182c23552ff8b52109a97ec0d70c1603dc1128632a5f7160c13492510ac217a231ac1890de2144a317c6350e3618ba97cc1d525ef1d5c1e752f58f061f6a979c1e30eb20f3c416c7db105a151a978c759079d4b964288632a59f1b9428948578fba215a958d2770a8d4a563c887da8107492c04152858c1618ca93bc82d10a949ce0868086a4d71844141478581ee1e143195269901e1f9a932c013252d494e3d68796a497016402d81cea47f1dbc3ca5239835e03da918c1b510791e163c28856a433005c03f520b881a13928fcc0d701ed478e0948667059d052e007801902951c5e0228716a373011491f48ff87be23fa6fec58b24d12dae1e9923895b307cc9584acf8afe37f24e9c58723c5042e2bf810a91430f0c97248978a824b3a43dc03113a521e6371921890ef225c450487587824a521a4c349159d21ce1dd927690e30f4c942486f84d249ca436c3d324c9219e2e3926a90830f5442048638072482a42ec5872495214e3ac9230905f0f7c929482580762daa40dc1f523f10ade0f882b687a30eec1e8428187820a0211bc1ef046d08ee0f7823a847307bc11c445787ae115a204c1df15b1100e1ea8402877f0f542044319877e0c62141c3c1050509fe1e0827e88a70f5c229423583de08d20fdc1eb03f50aee0f882ba8fbf0eec8dc43cd87760f321e5c3bb07950f261dd83c887cf0f4c1f343e587a60f921f5c3d307d5126e1ec849a880b0f54202440787aa101a205c3d50815125e1ec8496893f0f6424f449987b21262235c53f08d51f763ef87dc8f671f7c3d947858fbe1e120dac82f0369201e41788068fa320bc40d4783905e1e0a3c8c82f0f2100363e8800c8f471f443d1477b8fa2) (ReplayFast.packedGroup 6 0x504e13986029d0712bc7414df7878a0f0c9b8830105a64f0c32282a7193237dc33c4c71826e085410b8c709bef0f141e1937106024fac1538c99096a37daa08c219026d396602f8e58a42b00fc90a408180be0202a07c26d1b515036009801f280f041c06453f987860f1c2e79404a7e30f1c151410b8b86042a90ec4f908a9394e2b085e49c13170c2e08dc5279e39a266eccbd279e33726efc05d1c2d36561e2836898ff1acc63f4d8f8cb64a5a6c5c70518d132661e28e092396373a649c56d04a931be08a83c3078a4fac168865d1d05112690e83e6877f159430142db87860f141e382b3849e362c12642ab93c60d044eb41379b2a04dc155857d0af63542155ce3b0b1235ba09bcd95026e0aac16d83bf05664efc6c78e531c7632642178051007a0f141e3820b041a501c00b85650b26377c2248641053911261e183c704aa371412b81fb1c3e1e641b791eb23de49e42038e6908ce1182159c1371b2a0efc9f882b3089131b62b285fa8893088c11293bf18e10ace09b8d9505664efc1128ca50d96324a159d3bf056600f41e981eb07860f141e38225041608349df940727f2005c2b28c6f04aa192c636940d0f3247bc41985c7089150361e183c704aa31b442e8c78a8070c3c9e1830aa7e304dc6ca83bf078a088c11293bf06d231c29ebc58b0d1615b42fd53c387860f14910c11d05a139660808e17808236ee22280809aaf05340b443bf9aa20efc63fc3c506920da46a343bf9b1e355c6b783c5078e31fc9df8c6304160834a038017003215942b383bf1a85366e41f8678877f0f0c1e382551a7e07c4028842d0b320f4c6dd87e123de101c1df84670986118494b8d5d1ac6171c6cd4dbb87a621ec25d8d7b0d9635a263fd3bf1ade351c1138c628d1b15b434642db85a6503416d8d430fe6351c15682db05a650346a187f31a8e20d69eb8d688fe70b546a642db85a60b6c3f982dd05ae31fc41a4c85801e00640a44c7f9bd24f5c70b4835855a38223f9d40d1bbe08949df8c6e85b70b4ca06866b05ca0bc46e782ad878a4f0a155c2ab055a0b4ca0682db1ade0b946ef42db85a6503433583c50fe6350c16d93c31a8d1fce169940d078a0f1c172940e855b0ab471d8d51277e0ace1128c7e855b0aac6c794110c96500c1598d57044a363c72c82ad106a32142e193cf1b750acea0182b31aea089491042b3a80610b42cc864b03e20f4c1e183c5078e504c9df8c6300a200c4105820d002e159412a8d3f0b860acc3ca8d5d0fe64fc423054138c960f0c1e283c7044a082c10693bf106a005c2b285c304aa31b2a01cd8f1ca635bc74a93bf193210bca018ceb24a24c6c4365411a822501c6ef5411a822501e1e183c5078e505410542ab87860f141e382ab280e5044a09941580320b442b3820ca8270f141e3820aa8230f141e38d43281f082c02e822518dd50361e183c5078e502e16582c90ace0064109540987860f1472293e31ba1501e1e183c51c7635bc74d8e951bbe0f4c01e93eb0cba0b2c16883051cf20b4c18180130222007c6948e031c3e12dc13381fb0f421e243f4813b02724a2c0c6816519d6032415ac10119310aae6c783c3078a0f1c0f882b51c76394c6b78e9507a64efc64c842f280633ac43687e10fd61e8c92882ab0416083400b85650b26095441985c31b89500e6c78e53085e014401e83c5078e500c734820d07860f1c2b2859305663714a02c09d04a9500e6c78e53085e014401e93cf1b8a09746c78e53078a0f1c10694030fea1e8c0fd82dd1c3d500e2b2859324aa4fc6233840696bf023405a42b5856a4fc45af93bf18fd2d7e5af9221a77e327a5afc2ad16bd32169df8c8a96bf00f46c793bf089232148f7842d106f1f841f34835855a0f4c9fc81f1106a1fbc224cd8f078a0f1c105820d277e013400b8565190a322c230842d08ce2102156c03d07a64fe40f884490b822d7c15682ab0f2a20dc3f4884524420f9a9fccd8f078a0f1c2c98599042601746424b5f8e6e0f0c3a083c5078e095c9fc85650bb6084c00b824c855b00f46c781fb0f421fa41f3842d277e3212155c3c3078a0ab41558b5ea7f30f0c1e3825704ba093c9df8c6ca7e30ad49df8c62856b363c1e183c5078e0894105820d1aa2355c6ba804d002e15942c980310866095469f82b31aba1184233884123de1f8443642b38b860f4c0f883c3078a025c1f387e110661d8c15a82b316bd4fbe08382a2a79f0f0c1e393c18bb202a412a4d95826e0f141e38d950ab608326d6c7890275368e2e384529b3f15942304d959b2a04da6cdc655106536561e283c723b2003c1054d8f878a0f1c2d480690425362e2b28017042534062e6923c98d3160c0fd8561240504de09b8d0118d2363c8f28d9e9b0f005c0644d8184ae0a6a69cc3c70c8209cc08382a098d334e401e858927820b4c6c384af1b3e366c6c58d8103f61e843f483e718d2368a6c3cd39007a16249e082d307d61fac3d193f09b071a1427a44038b32100a634c1371a0210b42198d9518d24f2c2b39402826f4fbc09b8dad098212e46cf8d8f1b364fe43cc91ef1b46360c2af843f23ba4e540098c69279e4a5a6c1d3ef026e36b42608d8f1b3e32de21f83ee826f4fbc6c18d3900724f041698d87097a363c6cf858f27f21e843c4813703264bbc65b5403885610b46ca84cf00be))) (q (q (ReplayFast.packedGroup 6 0x118241ac03d03f51f3604785c123aa114a3b7c1fb076e1f343ce4737806a00bc75843b9848606141c143b5860a4e1a18ac01f019d0ade15d8825073e19ea15ac01f019508de15c87b50f3108d608380cc84031f9c1f5418f822e195424e40958626025409b82191c3d04f62c58692812b0c4c637809519a6330c655803d0b120b7409e81fb0f421e240898195097a04ea09ec25704b2099c65e932919e102561898c6f027a02546378dd105ba04dc1e183c5078e503c39b8db4812b344c01c8dd105ba0c3404a82011c82160c13382b50f3247ac3da818f022604dc1b785c310b60ada100c113007204dc0f683c3078a0f1c9fc8db504b20dbc1398b1511862aec5538e2d0402025c3b79278812b344c1e181bd038a1bd404a8e4127f236d40d0825906de06541398a2a812b00e416e8c570b06099c15a87990f3e1e748f587b50f9e211404a818fa81e36d204ac113026e0ee41b785c3046e08ec15d83b5076e0adc2f1827b04f2025432786530eae063c18a9230827b00f42c4813d05a60ad43d087e9046a342425e83ea846b00f42c482d3056a1e643da91eb106a08d412b82591b52341211ac235281e341211ac36f158e08dc11a855300160aea563c36f1a7234bc2e18ac70476002c15b4b1584e6162c2e68602906b00f42c482d3056a1e643da91eb026e044c41a825906de0adc15d855310b707fc11b4835a81e04dc10c8dc4856b04dc1e381fb0432095c15a829a827b0f0c41a813d1a120b74591836f10b504f62c4803d07860bd45918b2f071e0e440fd8ab3149a1e8406187890fd2258c5a8813d07d2077c3ac9318906b0f1441a8d09098237946ec8cc927aa373a41ac2dd106a12f442d4b0187262ab2435c6cb0d1d216e2c4803d1a0a36a49fc940504ae34bc2de855d0ada07ec3ce884524ea17a49ee8d34906b0b7409b83c3078a0f1c39b47f38fba21aa39bc36f160207fc58a431398de354465883130e6e35346a38d430fe60b8441a8d7a8fe70f0c6a68c6f1a86354465883130e6e503c69f836f078a2c5409b83c703fe2c0239bcd4d1a8e350c16987f319f60c1c6bd85850c9612ec39b8d3f1b524fe4a0282571aea16f4380885a8e6f351c1838d7b0976353439b83c30e5e0dbc3818711174d1fce6a181bd038a04b40d084bd0fe52b1e0ff813695531d4c1e847f39a9a0f0c3f98da91a7e0dbc5548a63074e2e22554c3c3158d275e1d58ad08fe7044c16987f30aa615346fb8d4d04ae36b23f9cd4d05a6044c12b87f31a7e0dbc01d82bb0f761e240ca813a8fe74fe4a028d750b7a16046d6431399622d843f98d43026e0c4c1e183c51a9a503c69f836f16b62d9c1d48abb04e61c146ba47f38fe6350c09b8313066e353455489d71a512aa616a813706260f0c1e28b15162e0dbc1c78d3f04da2aa24ebcd4d1a860f0c1e2830906161a145b28c7f06de4fe469f47f39a861fcc3598b7d13ae350c09b831316fe31fc694c4af1ac531fe6ba87370e5e071408f865b0956144c9e78d3f0e260f0c1e28d4d0e0a0dbc5b34b7d9a8604dc189833707860f1467d84b70982358c6bd865b1a9a0c2458a869106de1574a028d3e93af350c5be89d71a852dfe25d8d7a93af04dc18993f91a7e0f0c1e28d4d06de275a5bed3f91a7e04dc18983c3078a0d6c5ad836f1a992d866a1813706260f0c1e287f318fe2c645b68b6106b62df469486851a9a0e4c5bf4d299a861fcc1e2813706262c6419b830a98ff04dc1898c7e993303540ef930a98ff0f144ee4c71888a021a637d3eb18e232646a88cb11ac634a41698c7f1af60c1467d8c6f096e34e467d8d4d281e34fc6ba85c304c236b601d83c307d61fac3f2878b108a04ec2f483ab1b030e7c5c44c7f98e24fac64c8cb11a520b4c6a88dad278633ec6b184b50c92360463f86789b03360442f4df784e635d26d6cdf71aea4fac2b68d63096a192416983d31b5a19ec37a94129b5b2164a028d3f0e6e07146d685c71aba14446804dad826e07b46d688329c8b09cc2ff4df78ada501469f85c327d6358c25a864905a63534380826110b719ec42d884524e934a69f583c3078a0b249b882cb0026044400f865d1a5136b62cd8d6e9b031fa49084d299af6358c6a88cfb096e00ec3228d4d05f2360469494131ae9360639b872f0dea1c3c33d827310be033c3c4818d241934a6260803b07860be438087ed16522cdc42f83911b5932666388d510af635ba638c2a7026e31c42c48587193131c671d8c7128223a0c01e93eb026e07b41e38d291cf2391417d8df71b01391609b8e9b1c8a506610a8e029b03360443154178b861792a0ac01701955026009801f01914f461f592370bc931be0888c6e9d07504415a8cea9c8b0f0c1e2865d06060b2a15ac137042e0ad271dd4111c7537de32484b9022a1e643d0879f10121e2441f849d241a37b6290867a9993085409b4c99a81239141818c988fdb12e432487ec98e3504409b83c3078a4dc41808c71193308546f64c71878a0f0c9b8830105a604dc1e3803d193221843d181fb042a31c412b93d1199132661e283c326e20c0409b8c99042a332264cc3c507864dc418093c323964fac1538e831bee326435983c5282a0d246f454158c8a0b4c33d86f513a63a54a09c55f0ada504a64cc137042a3262a02c3c3078e50126fbc137042a37da741c4bb1d05) (ReplayFast.packedGroup 6 0x20927bac541181d17ae1ae85ea9ee3017c9364de5898212d46f28d2c987f13e437f8c3e9edf163c02491fe9eb308846b943bf8ab60efa76ccb451496146c5a14ec58b1a4b3275fc27701e20a6a75ac3eb263620d2752ccf91a59042e131810a9d07150c2a0854508be117400f856d095939e62a085451c8302a42ec84649c5b19741674df7802e031a6f2ccf91cf928862a0854508be1174008855d23b127364e68541144215046f28a1c9bb321343834a218a3237da4e6c541139a28846ec8a269c47150c2a08d12939b38b40df81c71c4627347208e79034601146b982dd23da378273cce411c5a0222720ce23037e071c69681a1032a268a716c7350e5a38b438849a5934a390450e85271441390628d8521144d38b62a1868509de3a2a6fbc5231429379628e8a169bb3145c50d49cd8a82273c4e685171395374632e86929b6b06fc0e381a08503036c1404dad887a32f26cdc03d1ae5358e6b183d08eef49dc3194769816a1ddc3b443cb8eae0f2a6b1d2e50fb1350e21184211a7f003c2ad91da90bb21746744d3980ba01049224d09823e12b2677c31b06c1217642e8cee9a0b1fa41f34cf98a86150469a4cc98d664aaa663c65b25492176664857b0a8615046828ccb1a120b4c65a803d0432089465d8c5d00ba21746578307060233e4663864b1a5e12d46728d35823e129a697c54319a34b8c35984ee90bb334465a803d1a5e0c0c18d8cf90416130414283e919821fac3d1885c9a5f04b42a1830d1a531b2c2774d099a1231741128cb49a1332d401e8cb51a0a332c6688cc90af6150c2a08d09195e0bd495586b30d9633e426092e30c92192c6728cc71a270f849334d099a0a332c6688cc90af6150c0208cb509de1acc3658cf902920bdc08f8ce50c9212d49714d05844632d266dccdb25b632ea67dc5410a8a334e2e6845c9993150c2a2842b086610b462e8cdb197b017c2114cb19536146454a4cab8de206241c44c7f87560e7c4f14c578b822e9e2c093d096ff01a497f49a5934a4e744d34b7d8ebe1b5a36cc75d0db12d96047921c9647096c789485f90be0b941738ec090bf3b1c17d8ee08bbf09942ef481190221eea247c48f10bd2c5617b826503f5242e372850c90bf1434409c4f9181d1fb62e785fe8f130a149c6467b8c8217fa2efc2f50322481c0fd43fb8b9a11821f6c56524ad013e2ec8462801b011c02180490b1e16341f6800d001e12cc0274139811e02d2027c04f096240f2027c55b02723b647608edb1d4a013c10c8ec324ae09dc142886f1d8904ee27a86a509d904e611284b11fdd0036014800f07f6003409d81391efa3dc47bf86490bbe1e7c41f89d31ee9177e3b68f74827304e41128fec8273156c1128fef0c9204e47f18425084e230c23384c31fca2d843fe880f09f2125a09dced91d823b6c7528649009e49443cf883f13a63b2a027c2f71d9500362ae857500520044007800d009e04ec7798ea70f7a3b9209dc649022a0f6409d8ebd0bbe127427b846309f23ad22efc2fb03d6204c40788090f462164431867b0cf216bc2ef855882770bec324813b1012216433c85b917c904ee09d8649022a127427b846309f23d6209dc2fb0c922c54928404f8aea156c02787ed044a192408a85750ab604ec48582e710be1e24591490b8ab6242c40687fb16c92d9e2cc843100a2101a5b2c55b17ca10c483284251186119c8338b61811e1704229490b8936130c213813920c9217e42f8649159e04ee324906d05ce242c42f86790d6604ec409878b1647064c906490b8c920454408849b16c242da3f6c55b044a089c10f87ed20fa01c482847ed843e089c32481150aea156c3de87ed0272411418d925720ea09dc142842711864154261907703de098c433849b10221eaa3f6c55b042241123dec2f90fda064442f8789241904ee32481150936130c21384f1213a04e62188be4809f013c1128227043e3e1c7c0807186360842027c04f05ce0bec7c2404f8c9204541ec821f044a3e047c28f950422495c0f88311050a0ae47c187b50f7a170c42c87970b5e19e2006c00d1f2e089475f400d801a42fc1128f6e801b00a40068ef5009e045477a92510f421e2409d81911e79013e17a8f3c801b157c2ad80290026003c112811507b22f94485843121461094213846f08ce130c855808f0b82114c40087fd0f160034407804f00e2126c82981390caa41bc16982cd063641fc175908e958f0c6c16643fb8aea2b1c1fd91b7217a3f5c59182f522f92c8e08a802924a21e843c4813b032245f21fdc64907f646cc85a8fd103d609a417d8863162b1e7c41f8ace87f704542ae85750ab600a4008800f07f642ec7b58fd505f62d94324811500520044007849b093a130c27b842708c646748d38051011e2c521fdc649022a15742ba855b07b22c8c7c98ebb03d60bec5b3849b093a130c27b842708c63f247e68be507f613ac35985c11b3615625b3c2fb16cb204c3c5813900f62f9258ac2fb03d6192408a83d90ec6003442c881316292c8e5918b6505f2422a5b2c649022a2d8424d880910b22b3a5b0c4c309d92c8e324811503d609a417d88630f321e7c404883f162b126c33c84c30d6613c2563d03b207a3fac7bd8ac705ee4052563c64924a21e7c41f922e95771a243874aa78d624e7a461c55d0ab611bc212885b802e)) (q (ReplayFast.packedGroup 6 0x348c1f092671a1607c432583f90d6a1adc41985c5089620f440c84cd098e132c2168055080d13362a185451862146c548448f8a8615142cd85991a064b6c68d43f98c9619d43818d1085fb349c2a185410a8a0bf469184f9087e123c68d8c19180e0fe45f3448f8a8615146a142fd8a86150495284a70abe004c8ff40b38a0202cc17e8cf91bca3a4c39a8e770962123a17ecde51ccd02ce28080531a1233e42ca83d30af600dc05982fd1cc639cc257864907d61f84266883303d63582266c5430a8a166c2cc8d9925b6392a17ec0530af633e426682fd044a359a266c037095e2d9490f83ea85fb33e46488155888a49ca059c5011a12165401b80530af60f4c67c81551cc63a1404785c10b8e12ec7408dbf07d61f843f587e70ef620fc41080b319221334726842d05fa015c2968d9c85fb33e42668e4d23de398c0478e850aaa154c3b188410222112c37d40b399f202cc078864104de087c14f82851b3902ce25d80370af60fac3f5877b185a02ca0aac05305fa055464782251ac1055628082fd1ce634242ca803700a615ec25783eb0fce20fc2a9854302aa304428c86f90ce91ae624a83ff0ec514b62228d2c899b150c2a28dac82ab01b401b857b095e0fac3f38821107e1fac3bd87e1101215042a28497093a002c08881550a5a30cc50781dd02ce11143c6878f17e62054414842d0a8e1c6426642fd8a0234242ca803700a615ec25783eb0fc220242a980ad0e5a150c0df81c70e7613e4200849d02220bf46f38d7f044a32a4020844509e636d436842fd8aa614046848595095e00dc029857b07d61f8440484f9093a125c08891f1011e11443f38821107e1fac3bd82fd0df61ae433a8703044a31f235cc6b90a8230749d98a068df7023c296c54300da010437c86750cf21bec1698143031a02cc296879181ae4e0a17ec5530a0234242ca84af006e014c2bd83eb0fc2202427c849d02221f9c41f80ad037e071c17e80410f2219e41698da68f23150c37cc6b306cf111427942fd8a0234242ca84af00a613e42a082fd18ce10cc5fb42fd8a0234242ca84af0aa600dc029857b07d61f8440484f9092e12740aa808f08021f9c41f87eb0ef61cb439d854108560d9c97186750e061bec37c86d1066e285461e82fd03ba1e443e046f98a82312450f852706a64c8403a80b286cf014c35c86b3080235146a58c670602087c1b3831b1a7916562a18e310b2a1acc27984450df235523dbc5430a8a166c2cc8d9325b638aa37cc053044a320a2cace4719f238d4029857918aa14dc6e48dd51aaa07ac2ca85c71b72086411282231b26320c6f8859780ba0c6c142820a8b2b12c427c86490af20f5c5b287fd0f6e20fc40787950cea125c24e85950b2e166437c86fb02aa20ea6e4c4b10c92100440488590cea1c0c7064db58602369e0d181429a13014c68482191ad9342602985430a8a368496d8d091b4234b464b8d9b844a35b26b9c5430a8a368496d8e509a5b0104042c05d0109342669c8446993b150c2a28daf25b6397a549c5430a8234224e6c11d059d2496078862709111406029850125da273439a8d2d1ae62a4c4924c598a82147c6cd4a93998e39dc01b857b011e150464e8c9108660f9c3f5877b1526316405c8d9b8a4a3072492c0ad124935ce257848e9a5b331c0568735037e071c2a08e3509f2123c60e852503462a1a64ec543088a13b262cc08f198e150c27c851f1c6a2a4c2bd8037017239dc3bd87eb07ce10ac2764c2d832e3852549cd6704ca38524e6ccc7015a398c71884af124b06fc0e38541181e304428d81a31505248614282128a03331c05681bf038e150468f819f1a4613e42808a95095e345c3c5cde51a4d1dce3828d108a03065c688444d8afa00d40fd440189f2063a1fec65d023a0c1416741758b1220d2049d3df26da21c2048c5410a8a497a029ce8b00a6379471f40538f16331c73e84af0122366c02940918b1235ca029c78b198e39f42a18e8b09de1b2c70380530222045408b8d2d1bc20c140a480411eb23272029cf751d163a941f487e1124a395c0298e9f089a1e2c2a184ef198e39f427c88090f16331c73e8e6d1cf237240f780910936191432a8de10f16150c28c851b18762a4c3429349059e04746da409187b2124c1fe40539d163a7c4e6878b0a8613bc3658e0700a634b40b284451939014e3c58cc71cfa15142a18c2d092627340a989211d163a9474f83e90fc211344928e5703ba0f6462c85370a8204b4048805300a210040b388330f1a16f43b9850108ba39b2048c12d139a15142a18c2d02a624847458ea51d3e0fa43f0844d03ba1e2c27786cb198e39f41ec8c590a6e1d8c0ba8da702ce1e343b98093012237b47364da79eb2381a492c4391d3d11363c5854309de1b2c7038cc71cfa0f642a08545187a30e46178925092a124c1fe8e5725b610f46d3821b19390ff62a0854507fe0ff43b18833011611342de84651cd93a7e2a18e9e9d4b150c2158e9f89da3a2a74cc545087e041c2434de58a8637923c5c78b1c7e150c7458de5887e13b23c5ce9f1bca366c3c54ded9cf23722412d2c50d7d1e2e3c586b325563a2a3c5ce9f0f1619247ba858507d61f9c41f867509f21bfc7368cfb1d311e2e7ba8e9f0b0a0fac3f3883f0fd6150c2a08e7d07c2499c6f08ea50c961e2c2c282e71bda) (q (ReplayFast.packedGroup 6 0xf8493384a7254a379c08880190ace191417185b105720c4410845b19a0a1eea247c2fd091e35542608d7e891f123c6638d668b2f37e41138c90891f0bf425b8d5487b3320c1138df085fb0f642af92a50b1e0bf21ecc3f507b2379464b43d9844a37946b642fd897e12cc7424085810a150c2a282fc810b021411288288163332433c4085891e383c2478d5b010a16c43f14085891e02143db85670afa02c41ec80390bbe331c41e84b71c5635cc38c883a87b3150c2a08111022a12b441e40858f6e15a464e83d9010a123e21d859687b3150c2a086490c9620f49338840810b356c0f58d97193a15e43db85670aca0fe4042848f00aa02cc3f18a930b8a20f472583d91066171c2e08dbd0e4a3972247cd5b1026365c02e8c9d1ab602143da82fb140e082c2bc87b70aca0fe41428dbd091e2174715448f83d615042a283d31066171c22e8e4a810b365c2bc87e110b2123c01c82fb1ae6021471584c107d216e433c485d810a35ca3dbcf711ab61edc42089251027088c40947b79ee2365c02e81cd0e760a9c3db833104211ede7b88d97254e4c1c6ad848f00720b8c2be82771b2e16c43f182851b7a096c04681fb0f3247ac3da82390aa6281a2d8cd970b3301742a4c03f2485123e6cb80550166123c3f143f98b26166c2cc85490f6e20a47b883f90b62217442045b18b26166c2cc87b710523dc449285b1102524967b8892490bb0b74707481586360b3400c80708f6f15242cc859b0f6e32741fc82f7102921062a1854510811ede2cc859b1ae61c643db4819a39636123dbc5990b36089c40945b18a9216641fc82e91c1d02162218043010916be1af84ee8a9316642a487b70b3637946b945498b32166c2d88549098212dc42e8c9c8a9320642cc859b1ae6152464e86cb0b5d281e188831b1bae044c15c45afa55635ca2a4c5b1007615242a885ae8b6316642cd8d73103215242a880b307f233e438c803d107a327425a85af8b6216bc97149259b2e0174038485d998e20f2420cdd725b6361241ec5430a8a367496d8e4c9077110c396873b27921b4496548298a86151464492db18d520662cd85991026088c1fc48159c1e150c2a292db1b19204e2a185451bea4b6c6c447e38a86151466d47c1860247b23cac3010f1b04743c5c04502910fe62a1854507f11dce04e82508e4b09c440d47198d964aaa2cbc5430a8a32f2229c0b300aa165c22992ed19ad165e02a845310b914de2578812891f03fc5b740b380aa32bc05984531a65115618d82ca88a71514320877281670154657845500a601546578453016614dc68b445399fe07ac2cb84531a6e1c64029848f0afa0f5c3ca87e90f16345c328c03d07cd14de74c8d2688a70154657805308a602cc29b858f1a2d114e2cb805319fe15f402a8caf08a6156c2ae858f1a2e00f42e28d1f07ce1f848f586511a0e09b410c881b1a0519460f5825d10ce089413b821918c24c1c68145c58a82151404f84648b2f17042e18d1f1cf2341a29bc42b016621a468b44538b8a33fc02a8caf00a6114c8df8d1688a7114c22ac0911a3d114e01e83d90afa07ac2478c530a6e0f9c3f087eb0fca47ac8f888330f462114328864d0caa342c2cb8d07012e097493c886708a611540fd85e516d60e640bb83770c2218ac3924597844608641128d0d1a06165c6304773820e122238cc5430a8219243258d231a26342a37cc42d1c711ade6608e7919c10ffe73884f91d01015602a8cfb07fd155e12f84cd832e02e21ffc05307fe133402a8e791a0e155c5108d168aaf170c1318577006e02cc2ab45c5998e348a2abc77316d513361ff80b100aa39e40298d41099a28846aa44cd8b86098c046857707a600dc2498d7f19f2359c257928b166a1f843f587e506da20243bd884507fa02e42f48d450a42063a263c7e307cd124e1e984bb021648dc94543ff9af202c602a80530b8a1adc1ff8d33092602c467c8e808927150c2a2859b0b32131a058c0b11cf219d42be81eb0a82151424985bd08b902c60468e790cea00d42a085450eea1e64226822504320b4c6518dab00822dbc07880b1031a479c22f449387b247ac41991990caa19241b68de307fa3a8a1ffc6b700aa39e42e2867500a6133424985570a8a150c2478d230432340c96d8d1b0b86023401a857d03d60ffa2abce79092b02b413a44939d060152059c0b3085a346a1ffc3d90a8615042a28aef15d22bb424a83ff092648fa266c6b70b86015473c85c50cea00d4029857d0a82151422f845d0022007c2ae86f924a2089410c82d30aae4b3426685e50c4e16dc24483e701e21bee3f5877b16bd1be62e185450f421e743bc884516be24942f2455790921de42ab93de8d6f015473c85c50cea02b46838dcb0d6e09d46d9819714611ade0c680351cf21cd40e383891b661adc3d092510eda0b746e683fd1b611ade3bc85410a8a117c04580b88d6b0174922467584d2096c6e545c599f601522cad1f116c11556086850180824ab40a444cd990634e46c944cb886621b2263ce5d25b636aa225c5cf04a50fe62cd859905fb34f496d8d5a83e34db41f340b38a86151421584330846017c630405580a614040598d1f05fa34dc68b80ad037e071c0cf80551a6e345c25d8f7480ab123c25d8579006e0fac3f3883f0fc247bc1eb8c530a8614dc2a084f909fa) (ReplayFast.packedGroup 6 0x19c45a54a3d826604c451e4c618ce62d2262ecd570d792d4e3a885468c370af491445df82c20cd20d4c5df0c3610c40d44a9996a62a645284b53825e04c45a94a9982662a6258cca4302622c622efc5df18ba340c85e41a983523182681c2e705f641aa66bc75519ad33a615e830c99c307942ac4cdb82b612aa66bc1512641334615e929a99970af494d8cc983820cd2660c5130a1a060c94b4cbda52a13aa641c7550a8d05a60a8816898bb177c7f5461b8c36320a58dcb1b18b932ee2198431212132c601e83ea995f1d6499046f78dee20e2654c59d0815328e0c48181095532763a8816d029a1af264bc161066532467b59195085e467255dd3e50f39217e09184aa8353217c76d82e31e3505be399872b157505ae0b781a902d5323e03282109913456479584332279320e8518fe305ce419263ed1e3066920963a888248bc317845f74c7583120e2a635c06924ad319e365836a97e701945f94c6190be3bd262ecf651e963d0a62acf511eda10b47a44c538d96164261fc05d00b60cd261ec75103ba151a618c00f1bed2d968398b651dc530b691b887097e70c841084afb8dfe2bea3efc1e30fbd2dae23a806908492d962179074805b00b477343e5816e4db41f24b35823a0b3256dc4310866460a3efc759105a1f7a412c8250a8d02ee36584f4816f02ec00080b6851f0a3c3124ad195b60e941c68ad095b72afc1cc8ae295b302740654a9395ee2b0c1c98ad4952307940ce4a8188e2495250fc01704a1283e0528250940f157c2ad831b00e20064168471783e61c5a492c1dd25d521ee2c08b6a880312bc2004557811a155a3dec57f0f79219e0ef930e90c74efc56c45b1824a16c21ecc58907b102162bd80848db30f0c36c485d860e4f1242cc03707d521062c09202907b09849ed483b83be4cba41bc3c1248119462c486508473098c11c4737807a1cda41ac3d3251520a61e9887a903707bc433481983d6218a409c26d10351f7e3ac87de901b150456d44cb8af6132a3f1c589097a0f6211cc08d0b8608e23ddc041029110f602f843d23e51ede358936e8f6b197418186908e4b08f4655471982fe144237cc06708451ae62d0842480c7018c0e746b58d6a3ff416e8fe88d6b0bd416f90688cf30d7c106461b8c360b9417190268c373fec17d911e8bbf177c89282fb1ffd177e17282e32079171609b8219283116c60e381c50b2f4cdc16745598a8a038c0e744eb83b605a2256c1f307ba16a4068440189f21004299881f1019123e24784ad165e04bc4f944ad826a04c44e2448f9342291c0998a7288db0e341c88a4e88a7186c2b943f981ae182c23643d9807a3ad217ec09d04a502ce39587330e1902c63ad86ce81231d449cd408b85f60b9c6a24085885a4b9a02ac08507aa06fc0e385410a8a02c4663809119d239dc02a8033025a067c0c980b305fa399c73c845f19f6370c0458e8f03de098c05c8a8715021ae43ba42fd89f22a1a059c543150902469f980b1010a0f541fc86f907b215ec17e80550166114c67c809119d235b47478e771bba07ac01e8655091e20cc41b448f8b7a17042e28e6688cb1cd40e3838681230bf405980b10122472c18d8d6d0446380217ec09108ca150c2a082fd0cb612b400986b485fb11941ec82fd016215ec01d80911cee04546b6859919d2177c70d44658162325c0588d9a87b302c471c42d799622a5a058c0b108ca0f6402a871905ae332a1ecc0b105fa123c1ec8e991aa9123e247857d044a00e466384eb279238d47068cd7022a177a275cc91022a13aa247cde51aa9119611182271aaa4f2463340b1810a15ec21680b108ca123c1118d4f196a0154019819105fa04541759280891f1c6424744eb98fa177c62e448f9a9602c46658055006615ec17e8465022a177c6f5446581620214216857b198e339402a803305fa0fa43f587a300aa15ec6638d671c2a0bd4132883487b302442cc8223044a1c6463a40b18e32024416b8223044e02c463342d78122352c1128c75016300fc02e80ff1b7502466d080b1016634f467c8d9d0122123c2588dae8123368405880b300aa32ec69e82d719f236742be808508ca36bc32480911b2610b41ec8d2e812336bc67c8d9d0e6a1cb42a0809126ce36646d5870d187d123e38c82231b110b5e16b8daf05ee363216bc1cd0e761c646c4833305ae2062058c0b11b5e11966d092ab0d9636241118d3c81630bf4042848f1b2610b41ec857b07d21f9c41f84651b3a368432480b105f23632247cde51b4111966d08465091e10fc6c9448f88ca10ac2a1854107c2499c6c282fd1b4215ec1ec8cc7254a36bc32282e719a1119617e8da1010a11946c9857b07b210b42328d930a8615041f092671b0a13ac66392a50d6636bc32282e725c511962a18541254a129c2af801323b50f6601e8d3c86cf07ac431927110cd0bf623282fd0a860d9c2478e391a520f62247ccc70a8612dc73b8d290b2d0d9e2328cc7091e156425b8e7706ce088c6fc455988ca123c17e8e3906ce088c6f843678a861b2c1b34465891e15f40f582fd010a0f541fc85430a8215142d88d931c8e0bec25c8e3507c2499c25392a51baa044400f80190ace19142b684651c62089464192a70622495c15c87b90ab20a142e38db88b63123c01c857d05fa04b404285430a82130421692bd1b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd407887330e561c3c7ba83071ee246ec7a58e9922f906161438184816b10fc851842b020e1bd416980f10e661cac87280b5030a3dd4387830723763dac7558d051de23a9c76f85771d3134167fd81fb1dfa34143d04f6b9ae63dc42e18f9f1ed621ec84b4f9f842e089443d90d8830b1ccc39581849d47098c1359056816b0a1c13b81070dea0b4c0788f75016a3a8c7788ea71dbe3b9c2bb80371d313a8e754886f1ded02d67b88d731d46419c015808d04721eac3bc80b49d47085c112886f1f3d35ce7b8906504c6419a0c2c5d31ae63a8c0c250e5a1463dd47814eaba1ca3aaa8c0c86f1e1d45f67ce82171f213d467a8905b04c63e42872c26304d23b7a7c0d1091fa6096c85b4f6b8aee3dc4112821f1d323e02781cf0321ca42ec10b8f6a9e0745f477982191e0545f611290429d0b11d42424e4d8e661cac72649a7934e3a1288fd0df042e42d2885c85725ed3ace759842d1d7543e6219842f233d215e42b8e5e9b47025c6d150cd946e2b7a861cfbd2112096c87a4147828e0fea854c4bb095e3d8a851cd290d12427e39992f0a1233e4c10b8f9ea0db41b4753825f1dbd41de2c68d28a0db3aa412d8ef69d533aa410c8ebaa0cf3e4c10f8f80a0cb3dc410b822504b63e7a828c1750b1200f49aa504f84060da276ecedd06d141262c290bca08f42a410f9048a087414410f90baa07f05d498d86509c7f111c23f8e3e9fc70c3c76ec31b0619086e10d8f011de23b7410e8ee29e033f8c11182151e013f8e7f18f28843740fc113821b0442413a81fd03b2086087c83d503b844a085c8664efd9e8a086477e50278b0215ec85d4ffb8afa160c2c491949fdb168c92b4fe384323be278bc6490c963c5a7ebcfd71d9a3b4c25a8eda9faf3f5c26084b71ec53f5e7a484b91e813f3625b90b29f93139c277431580260c527e0d097208e087c7734ef79e22086477b4f979f2e3ce477282191df53e5e7cb908b043e41127cbc217044a434a7c2d0931fc212e484d4f7f8e661cac387816f0d024b1a7becbb106ae27ea7bdc68501613dd6145829c984f16e42db8c269ee33dc410f8225207d3dc682e821721853aae755825d1d4d3d6612d910a96473af45918ef29ea309749844f4b8b0615dc85a4eb59fd2059483c4ea584b245da751c3030e1d32a63338ca89d3f00e47664e998b86098c046934301693a4e79d917b044a4232742ce8514e928be344859083ab28bc5368ad307362e0a0e9c1d503a53a2e399872b0e1e05bc7454e8f8e661cac3894e8b8d02114a2b4c47f0ad13a165c6839b15b92b0628d8c0e945f28bc1d38391158128be517838f14b91a6e1a5869a9b7f304c2928a8a83a736fc0e94e839f7e09a48454e819f8243e412d908c9cfb0e441d38ac29ce70e6c5c24acb8246129a51bcacb146e0e3c5334777990616cc3bb4e7183c639b60ed889a9cc71d5c1e84e5f8eae18c2416c82d2455397608e81449caf10bc7e44e518eaa4c8a726c711060e06924d3c9a714ca0e3c51a4acd8d0a1b42565c3a707222b324d3c3a707222b2a0c2d2b3030a4a6a1edc3dd07b6111a0eacdbf03b607544d34e4b9c960e4c1d58a649c972eac1c88aa09c8f08f49c74baf85a20c32552c7330e561c3c0b78681250529a65528393075629a2552caa507222eba4bac94912e936ee3a0873f0ba609546dd80a1039d259e1cc8b849297478c55349499292252c1cf89669c7f16843124e358d020c32718c397073229ea6f6c7531bd92c3606b80d5161938ae01f80c892930e4c1d589489c37353c6d686909c1f17242fd4e0da006443417190709c0f078c2a34e018b9237e62fc8572995304a4255405780ae32a26fbc5d323f537d620d806a9b0f005401080c89633003c6c34a5794ae2c626f8c13f033937b63a38bdc9bd745048a9842d2271379e1cb8b909bcb0e5c5c14de3857a0ee26f0c68105820c2a6ddc0a51b75377601e8039203d375e53a8b8d073e2f726e6cdcd151e37561c98a5e9b9b149c1c88ba29b970e4c52e4dc98b4210a2599c65d059915be2b78b33171e0e5c53b4bd98ea21d4c5ec4dc381be01aa6dfc1e303ae07744d04dbda2ea458c2198f369b77174c12a4bd797a2147c5eb4db9803e0b3a6dac5a1084136ce06f815d00d536b62ad8dac9a3f2f8453b839f171d343668f8d0c9b630e341d183a514d5074e4fa81d314e936be8c085a1088d36b62ae8624964f148460e4a5187460e34534456f8ade29441c88b268adf0e8c1c68a668ad315a42b74dab8ba211826d3c09b0132073a6d0c5d304a1367605281ce9b37269c09a89ce9b330af494d81c10661365e2e89254819f003c00b80ce9b2701148ef80ce9b1b05445b64d89802e10926c2c519168535ce2e9824e94af04bc0998a569adb0cdc1974d5b83ee0cd26abc4a10cd1353e2b3856d0c49352e0a88cbc8d37054434d8c5c9a870d3c5a44a2b945628a41c88aaa94570e8c1c68a2a9a7b0cc4197815d24ad283e5078386830b06141284d378872139a2b7c56f0c4934ce2e485fc9a5f05f415e83869a5b07cc0fb832e8ee7174c3b94d298b9217fa229c61f08a5349e1d88a2c829b05342754d23808a051268fc3e107ba137a68dc2c10661345e17390689a23427c21790969a1b18142724d0b8cb61a42684c17f0955341e07781ce9a07148c57b4cdb89ca336c26f46719856) (ReplayFast.packedGroup 6 0x4d049ef408d83de02343b14115822a12e4324849ca73b16349f3539b808e03229c6c183025548ce34f92331cc51e369c4817d25221e340d053878d4a137a9bcc3c70c421d0a990c1e50186068a0c3c18726414b8e01f92e29a1f12f468753718dd24c2c289536f886e4ca29aac12f16a14d2e2c585faa6871ba42b984590a254cbe32c865b0e314cae0c486f1070d482e35284e924151aee3f986baa653163c1f7530b87be162c98553218306009a98dc04123c11ba637486ed0ae549a62c29268a3bf00448ef5319850a31aa988c29318d54c3e25f8d24a61717342b953098c721d0a97fc53f0a76025c2e38456a5ef15942ff52a9a5964aa496f52f18ebe1a943674e61899e3982975c01902891dc63b88e0aa48f09ac92344518a7e14ec22852e789764b7e29d853925bd49a625a83e924d24b9629d853d0c92125a971c09f004d4b7e37f852aa59714fc29d85c1089d100e29f853d080511460478450a58b49a495ec53b0a7a045424c52a9a3e22072952c11f004d4a2e02884048573195415c5281895e0f62938c7010afe178a700c1ef1c0149b633e868308a543fe1e286a70e8517ae0ec80750bd5013e054804ea1f701a49364f0b8d4a1b4215ac01305693ba600a80210195344687d90ff08623c2a65dcee919763442936c5a908493ba67788ee7085a3ba2630c66d18c1197e331865f0e85424e2589092a4d7305c5a0866f182927ee4fd807512ed499e32c86570e85494e91e86ef0bb20e22922c13f02824b5a920c0db24d501563ac8054a47f1a8c3508572a41b0f440d787d70f1e48323e4c3570f9137e62f88df8a4631d7c96f86a10cfa1b42908c1df242148be34c86bea44f04e49008b60a43b077c03a9211a75a03da3e4c075195d1af60a986990ea60f443eb878f102e219427587c909721af2906c1d926f11a7e3aa869ea40f116c23d52038eb61c328ffc43b010147ee38f8632a3ab19f40584e87878a0da41a485c51a8d35a609b8d6904323a1a8dbc6a509c936d62108db5234f16943a1463181b618c28cfc5b122251ebe9dd87aea33b16348ed519b895e12ec8d8519983e60a428cad32b0669460e25e90388f5f2ee41c68b988c63183431887af050545f69d680f4a1db12cc8c550e58cb6129243bc877232d437e86f8b2b07522cfa86fc3a1075e2ee2868c65d05a1428e2ad85650bf941de82e826121152c060e181a095572aac5808ab881bb06ec0e180c3152237c40a080dca0cb01248ee50278baa11727eac5cb0bf91dde3a7877698fb05843db920918d631f27e6c36b24513e7e3428714905b1d4c02ac1e31059014e02a80529d4709bc3f64e4ba36a10c48cd43dd87ba3a8a551c3931545375e7258dd697c31d543a58be09f07130482847bd80661ef2121c24325510a3e2e9828e9f0318dc83b4f758b12409a6f6c7511bd92f663a78bd88c2318449884f6b8dca4c0a64bc6b1192d31ae2d48c6a950317445404daf878e4d2a1edc3db1b5d185e311861705393d661ab8ad49ea3489c8a946b988ea1ae277fceff044608748264effa16a085486f4ea38b4215ca73ece8b1cfa2f12745c35906ba27ba740c26920a91bee37d83e69cfb0d5c5054e3f9b7e3a025cfcbc3173e0e445454dbf9c7e36fa518cad51cfa28c2742d0bb1eb23f5271fc26b04c2099c7c14dbf9b7e3e2412e8fa29b7f09a47514d1ba1163efc12d90f69a0b45d4868821921112f5e5e88a730a362f3a5b5c5b518850fde02183f6954b05b494a83c8920f14ac40fc81f0fc92416053850703150076086801c90ef46c425b903c9097212c7e68fee909712d42608fe6803b18ec00e473f9ea23e022b4c84b0a9505be1ac8a24816b3414781402387222e7200ec0b5020e1ccc3958569154a05bc38786851b0600741f7821b0b462dac58d802310ee241c48285b522a5008e399872b0e1e1a040b782931fda37dc032873e803b15a4399872b016a2a943878685020e1ce41b4827503ea174c14984851d16008c00e8ccb04a92a962b480b5154a12143118bd7003a086a5ebc5f90436188c39c81f31fda37dc22980651a352a9639c8569154a3dec1b485dd020e1ccc3958e85090a1edc23887110d022f5a552c7330e5615a46c187108ad302d46df81070ad211fc71f8aa505263dd2552c16f0e661cac38783db0d021ce46968aa50e7e05747f6821a9c7f02d40b787330e561c3c34281070e720da413a85d305260a3c71f8ccb27ea47622b4c7330e5602d46df870f0d0a13bc0b78681020e0a4c2b48eff1ed63dd66fb821a9ed7058439f4df78b46083239fc7410e7e1cac39c8d2d0666114c2d18df704e93bfe399872b0e1e1a14340816f0e723bfc13a81f30ba6114c1474e4da1a23cdc10b90889b7f36fc399872b0d0a1c42700c5c724a6206a6dfc0b5052615a46df821b03e6168c7008de1041936fe23f80b50bf2041c2e482931ed638fc8ec801106d217746a7862507f616843db8bd7866e1ccc3038e4d1982074c6df8c2110ae2f5c53a4dbf9ca236fa7b5c0b50b920a4c3a087330e7e1cac39c847f0c4a4a8c77f871090af215c7314f4b857a4aca77fc30306d2177c277428f8b460a3a6b9c5c10b8643b2682cd731d5502d614e8623090a02d47ba821a830b41f47db825b21e502d68518185016a34147ba8e999eca3bfc10c8eee9a0b428c87280b5020e)) (q (ReplayFast.packedGroup 6 0x1d48fc877f0f1e05b40a8815311ba177c47b43f99dfe3d421dec8fd077a1d6470388310fba07dc0f9922b10a60cdc1ab87a911210ef6468948d11fa14e4a42888511ea23940f080d7077a256447d87550d3e182c413882b2646200c3c0885128760fe24acc8d1291a23943208295118a52441ca8f9f11a923f6468948503e607d4a4392fd110a23d447e81e10ea22564415878110a2522c14a88c516464c049ab548ba50a23ea97ec1e30eb2151c41887dd25fa48aaa43c1f3290e086c19b87df11e541b60f981f520d94e8e2ef84eea0db522c836930184be3dc297ec1f703e6227e19b835706b20d0444887a9113d18ce19b81f706161a141a443f981ee07dc0f981f50c160fe49d1930125fa18cc1ea85770b5a087c7b890411c02193c3298838a943035c908549f916a0e44476549d910a220c1c88880a937433c8ac821920f9432e865821922a552662db81db06ae358aa4bd49711460e444605497871e0e9c454549581ae51daa49c1df1cc513c62ef84f0a9232314480839d11c9523e1ac85b51ac552360fb81f507060e140e187332331522e0f98ea9a0ce3aa4753548983920a42a43c01b002a01fa90ec35724395216076862323310a8632082a0a9074304a40c21921ed361e2fb82750532361aa3fc1f328fb04347cb547b80fe3e5a1c5c189071551e630e8290a8ef1d4c9085475a2021b543538360a8e7133c5bf5471850a0a72a37c6c10d8e1d0aa36c09f261951ae39c872b0d9d51a635185aa960306ec5805467874a2a3a825c21f20953c5e78b8f1b0caa3d8aa32c5c3006221ea625c51f0a5214946255463873e2cda1c5c1f703ea1bc41c55001a0020a6aa30d461074a0e8c54d546196aa0eac5264d638eae358aa2fd45f1e5e10c48b2545f885e10b479c545d8eae4f42a2dc58507d1516683c915504ba43ba89ac43122694e06108821aa2031d7c3674f219e4210b47944eab885e10cc8a14acd8eb62b32591c0d72701247e7558b22922f10cc88049138d4e0cca487c7310e210f7e1ef8917121e148c48f43df87be244aa2bc1db1cc5515639c84e6868b0d149154913921e245c28b8912a8a70594079545182a613aaa27c2bd06110aee32a82baa89b038c23d544b8e9a4842a24c1c70e85511e1349088a7c30c1c0a152798c820a923d4c6a7065d0aee08b836f05761ea493c53db82fa0e0a95fc731257d4e9e1748174893f14f429d849ea34307ac2c185c1274e07ea88fd1890966407a6d8d3e11b6140ae8d084b72055413615e832f065a1cc49ed4e999d32447c112821f20995116a229079044a454aa22c221044e42d2a21c58104c6179491b886ca5ab4b548c99039096e46b2a20c1e101e9400632082749ff33fe4800509186460842833d067044a42429d0c7c52741405e78187051f2d17aea15901687c31d3c2da85ea87bf0f7c1f0890aa87f182c728543d857a0c2aa1dc26b26ad45ce8b984af22c950e60e081b9034150de25984af1d99470607691c0a86b0bdc834543382f204fc0d054318cc61292a17c4e925e14f861d593d29b634f4c6d893e0a85b14a4544517f8b1617fa846c6e50955405e80b908d05f645faa15d42b05ee4002a15d42b1fde0b847ed542b85be0be483754298e861414a02542789da1b5aa12c5c90b961d0a683cda71a0d3ff681c8fe905ca3ff24e8c2f105d245e24d4ca99135204d44e853dd860e0daa68fc75b0dad2eb69ee8fe895471a1c2c84a679a3e2a8c53383ab17592a8e1c88aa28d1b15743465423a12a42b425b8fe8a843056ca0950998cb612aa7fdc7390e561b5a7bacffb1eea42642bb9096a83f19f4341857293c727e41cc89e2a83b0f1c07280a7039d506e1d88b92a83316943528428a8271a942714b5380760f9a4d9c0bf23bd00368ee800d07dd09c62e7827105f925660f08b529273256403c807b127125664ac80751365177e35885de8ddf0914377838a8cdf19bc96d540f88de43eaa02c65f0955367e461846f23b6003c0088d9f084944662c786929ff30b9417b82fb1ff1400680082e305ea4462800d01905ba400297ad2f501e54fe61a188569297252c91453f58aba15b434953d3a7a636c47188a5a899b023c26653eb8976216241ec83d05ba47ac3cc92508d53150c35453e5a66e0b42952c55f0bf52c56144925689bb137421443ed8b0e2c520d5c041254903e614283ed102503ce07981ab01f147ee3a787d70fb2219442891fb0d7d4f7625f90b8a7b707041c3526b8d560ccc19a82c106d535fe21c847a811733fc0458d7e9b3b156c2b38692943f08341058565143d217e076865f10bd318612680a11b3919c69358c610ce14f566548aa68887110c9af4d4386020daa505d3d51a86282a9eac35106b627229e8c16b26bb076c9ae42b9822e0ae26d6cdad1c1d3eae2e684628c0715c42b186029f2b3e5412c8faaa79f09ac7c34ac3a79e2bdc1c98ac2a79f0ea41c78ba2a79332a49e3830aa6db4db405b50498af641229e1c1f1016d4efe1ab8856a54f15c42b185faa45f4a9c148519983ea4662337d2090d290bfe1a883a50cde0bfa71dc6a7066105363a98153029a48ba6a8ce3b1aa14ece019819101714eb61cf8b84a3570f0c1e28301059146468fb87baa06f40dc8c884b72355250e0ed81df128516c61bf85b0a73f170c2f444b99506305c2938c10893b) (ReplayFast.packedGroup 6 0xa642fb8275015a245444388f30eb2219a010c01b28fe024200dc01b020e008400d810d20da231a063d2ed0e2900861c580210036030c0b681f504ea177414c81f725660ef447388f312320e34306885711ae00840b681f703e60cdc31991c90659006e47981f703e6227c44383bd012209dc0fa801b24561f6c3c1883b015a400200dc887077a05b4048827703ea006c47081ff053617dc13a80ad1076077c3be878124b21f6443a871b07a1006e048801b071e221c0b6875d119a17dc92680c702ee24ba063c1f703e6177c44483bd04ee0a6c0ef83bd01aa05b41e081f50bee09d4056879303ee07cc2ef892d02a6226a00dc1f703ea05b4959801b11de220c04883bd04ee239414d816d03ee07d495980c70f021f6406c922b11d903660fb81f3066e0d043d488da803707dc0fa816d2566006c44940c783ea05b41de85f704ea02b441d401b81b207dc0fa816d2566220c00d80c711b503660fb81f502da4acc1ad88e4818f07dc0fa816d256607cc2ef88eb03b2239435e88e880371acc1a5831103ee07d40b692b311060ef400d81f3002a01fc03a81ff06d23be2048c3bd04ee0a8a010c8f30122031c010822f03ee07d40b692b3077a527c0a7814304ea177406c88b70c1a4fe444641438042050c1c882a08287041c01081f703ea05b495988a9071a22941de8091116e1834117949f018e5274139888f068a3e7c45c40c791e6008406381f703ea05b495983bd078207cca4f8539029e1d6404881431152229c45b83710c1a320c413883110721f7434b8d6d2455050e0fb81f502da4acc01080d98722239a048c3cf045d008604888df054208bc0a1814f0a72031c0b683bd078207dc0f981f5111643141b980210c1a09f406c938b0fb606d40a88d87113903661e788fa804323cc0fb81f31116431415780c7077a08c40a1822f004207d400a81d701aa036436e81f3208a095c0f482731f3600d443e876883af4e2c92d8282829f078c0eb88aa828708bc04888e1018e0ef40fb81f502da4acc4768231116a050c0a7823310fe095c37a801b03e6005413981ff218a411486a82b1055e0aa413c92431df509e62c183bd03fe07a4112802f03f61e643ce87631066211406c80510c1e1a742f188370f66167a0a7c3bd03e607fc7cd414382da0ef40fa80ad04ea17742fb89330c1a4be447c4091922a02440fb81f502da4acc47381731159024647983bd01220354117802103ea00540a188810532200c0a7414381224e2c3e987590a7207cc06383bd04f207dc862827d0bbe07d40b692b3078209dc012856b002a239c488837510721a5c34c8d3d12360d7c0a1889911ae04bc7f8414f83c60a041de40918a7207dc0f985df02da0ef41e088f303c64e2c3eb87db10ca06d40a7832d066a0cdc39487310d4e1c443358090850322dc306910a81232444048891a845f08bc14081f703ea05b4959949711890a0611788cd1146075c0fb81f502da4acc4608173018e0a0430183bd118a4e2c3e992592482232424088d08c0723149c588cb0fb50a061de8277053508be06383bd045e0a82063c8f3018e07d40b68d8705420a041c880c7004207d400a88b70c06200e2ee86dda80e09d2301c3bd0c1a22d43ac81e326450f3e0fa8d8702d9031e06381f703ea05b495983bd04ee2314466829b053a525c3ac83cf0fa6496436e42a183ee07d40b692b311cd031e0fb81f502da4acc12b80c711ca525c14040c7818e0e6c140c1f520ae07cca4140c7818e22d41de828104ae22ca140c25703ee07d40b692b3077a22aca4b938b0fa649641408890818f095c0108015018e0a8445581f507363e8c05788868543095c00a8021018e07dc0fa816d25660ef413b9497054238fa0b6c16d1006095c0fa8603112b38fc0838ee891231204457488b83fe0ef2401c80302da095c0fb81f507520ecca4893db1155200e0b681f703ea2404445838f074e200c478488b82da0ef40fa888b03fe238c45e88f1045e520482b488b9122222c0b681f303ea4114860825b1f3603fc7cb489182da0ef412b8ebe911f1f6442887db0f060ef40fa8e5f112220ea444c53d0a7624aa1c5ce7111f2077444a427b820e09d20b6c38b077a09dc44488c5119e2304466874d0726078c9c587d70fb61f4c3c7925911a20a6c0b6924104f505b692c83bd02da1b76140827b890223220b6c1f703e60ef40ff88bf119a14e413d86dd0d2e0cd4197814f066e232c447837302da085c831488987162224479891d0726239a444c8f311a6222445d893511aa4c840bf89310a2e24a2444c8d30716237405688b101862224291890c91130ef444488ec916322d429188b091bb07d413a85630ae2235414c85fa91ab006c0f9801528f50f3e1e7938b1cd9222664c888891a724742938529124d232e1de83c103ee07cc0ff8279117e177c465888f0a7a4dda468c3bd116709dc14e438b923a0e2c0fb81f5070605f446888b30a3a22c2468c38b0a52148449148bd83ee07cc0fa838507061cc466448918bba1252442c15306ba1a643818c9c90074f6c45d43bd922a23441de80e105264664401948d110a23144729491072a007446a4885910a0e3c1d483a111e20074469488591820e4c1c688cf003a22f2401d2f311e50ef6468948503ee006c0f98015077a01fc10d83370fbe221447a889503c2))) (q (q (ReplayFast.packedGroup 6 0x44cc17d9002954b10cc7574a878ec6180a510c70b1191267e26b842285e70bcc84749879196032a4a7c7430425251e04f80ca92772df436a858b0ec5040e08e802681f7040c07d81ce926f253c4a3893b026a24da4a3c1310266251a4a7c94112c604bc4a749598ad6139a4a9c1870a2125460558026928704840b14935a402368a3bac035027102365af808d0ee924ce1bd8274923b24744998fcb04b6440a499c25d04d23e92498c509068924be1c082528a271ba4289492d87020952495c03518d11676047859c9253099c493c2651fa5248e7fe82fb05c6448a48ecf8d2142098c82c491b8302009a1bccaaf16562cec5818b1f06f22cf248cc0a708c524461c792f2921b32ac65442e79ff20b9c7ef490180ea07641ab9315292523f62c48cb091f7053c14848f9887251ca032c06500c2073a40bc1290cce2b1a03ec05b00fa016440b48f786f6073a47acc97095123ce00f814891e306640e748ef91de40cc25d901c91df12bc258902291db02940e745e18bc22b92475c2fb1f0517862f08bea91d3118422f85d50a2119662c5813d27ea195c32c88990bf9239e35284e90dad239621d844509c9018e75a8eee80a7014c031489380a6224a41dc05310752266029889891c7014ca3748e180a6507246fc0531a0d2376029942491b7014ca1448d780a6501246ac05318c1234e02993e491a3014c9bc48cf80a64642466c0531595165e02985969197014c6d3465f80a6197a464c05324cd231e0298db48107014c04148c580a643fa36cc0530db1230602993369167014c9c8412380a6048a319c0530c6522960299362913b014c6d7487980a64ce2431c0532495205e02991b88fa3014c43c474380a64a8a39dc05310c5181602986048c07014c301473580a6486a396c05323ed1c360298742839f014c0e746b780a60664902467580a6018c212459da4a200d49ec45458b3a20ca2a1c9f314360e4c4f34541850a09d2281c70110f5132600f82528127098c049446984ba4e7a232c353069a27b21ffc28504da0a7a154c95512a214644a941f9913a29fa0e3c57b00760faa0dac00f25d5067e4c38523131d014e39a872d038e151402988c90e2617dc45293210911022e3eb87db102e1f440da84c908d2140a029c08b00a62d14464819f114907361a18b7680a7014c39a872d039a1c3446441cd8a82150c87280530a82022c60e8af103f207341548e790cea35e41318d4085530ffc13488c083f3014c2a0808b183a2bc42a2925f07fe23041338e1309f238520e6ccf5196a339412e84f90d6d014e04588b3118a119402981f916ed014e0e6873b066a07f402941f995e22e7415481f91a8923162a0854519a6022c60e8af10a86344c0fc88c19ac213e46b348b3918a2322045c08b114906fe5058bc513de0d54596419f837e071c0cf408b837e071c04588c9033f23040d0408b8a82232c45c8545119a067c6aa808b118e359c67d8e7924be12bc6bc8d41196a098c575408b8a86150467c8e2321ca022a0cfc8a50e6a1cb42a08a21033e35843868cc725da359c4598cfe919b233428b81f915dd23360fc8aea833f06fc0e393671d8a067a465cb430a2e2d02464c541117f22e445f8c1c918f15046b38d550a6e3582462c7350e5a1c42460c7350e5a15042a287130e2233e46698ec50d0a4aac71c8e770a6e399a45fcc250a3a304245cc8b90a46145c60f48bd82a64ec245dc8b7151e146454348b9982e146460748b78a36149c60f48b591122d2a459c4f90966303a452c541114a22c64588525158122c65438517150522be2b6855f0bfd22b62c68cb6915716342ff48a9801e5052453c26d15b122965448c591821228e255865b0dc21c4242fd1dd07de003c2ad84248b8b188c2a283c710bd0dce2e28372913f04dc70f82191a9922766e58a6c913731fc4cf83931341226631f9308912b004490c4893807e4d82448c6870cfe1372447cc6b0f6d223608e83050291222e65582d0911336145a24887a73e474ca00406380ce018a441c1890de24ebc2548386804334bc15e8573004120b61ad882c85cf423c1739062910303ac013487f818a02fc2b5487d99464a6a43ad28f052a4f02433c7390e561b42432c133069e054c65e83c8907716848d343df87be507a41bc3df1bf106ae1ef81aa90070f7c9b847b387be4b8a3c9c3df26851ba61ef86e8830f0f7c0c3478987be4d3a06ec3df01b91da61ef92308ec70f7c91f471b87be491238bc3df26251b761ef926c8d7b0f7c7bf469d87be4d4a229c3df08a51a661ef93a48d2f0f7c941463387be4d92307c3df258d18161ef87168c070f7c93745a587be37f22cfc3df24b9069e1ef81a681a30f7c068457387be2e2a2b5c3df0c09009e1ef802689bb0f7c2b943ed82a632ba012c025002a05221e7c5b523f50f067b88ef71dbd0e2e0ed8aa486eb177c1b44373826e35bc10e8d4686e31a942748b7c86973e6410c8fb4868b0714a2442a183c648ca0a1c1431e010a063ac8e0684fb169426e4279806a0fb2119c58527d508c62c49048845f078c4a141ff813e4e6a0f4c26f0f11075e35091d482f31d645f04177886a367a0b6c11d2355053e1ef8277077a4b5a0a1c221207503661c68e30812305e46f840218e620cd200dc1f50122006c12b80210c822252048c021003605b41de81f5118e) (ReplayFast.packedGroup 6 0x2192383cd0315d50f363a68707109a0f32240c48113da0d645004ef7a18e08648974eeb830e143a774ce23148e0ea45294edf8736291a76ec38f074e297a767c30d1d9b12a496a4e3f8d8638fa75fcf1d20e208948974a45871e0e9c5224ea59f5a41c412d90e89d0b0f142b98027039e049419a4e81a1863a047d382591f213a0612f826520b539e60c389189cef007c1fd4bcf97a22f5428c8bce898f15ec26385ba942b285450b8519143538fe46e88909b971cb40a24dc5977a4bcc6084d8991623074608851f15113516464868a816b190405a4d078d5a16aa54fc6ad1a0d283e8649073043244ea1a5c34b1f0d267e1e181ce928741dc133907704ba43da284c5091de524a628b8a9e8a1314247894927a1d241c412e9130923f247c76f82611dc9247e12e82671e1124763968d2292230b4c34748f78ae60da2463d0471dd51cfe71f8f9504be099482f46f99f2224a47de45b18ab6159c345450984b23cea241cea5221112061ae8357176d0e06879825922610de62eb870c864b45dc49390b682df05bc4fa42979d5a3b8c1348f2a849f09947db418584ce09a47d640b5820e093c14b8325016a120c240810d01fa18ec087875f118a095c0c283811c7e437c37386e506f20e541d08b8287031d7c4628185123e1a9c1e28dbf1d0a10c439f891d21f623dc0e085b10669061648f835f0309093e0838325016a1a9c1e2875f0906095c14b810d01fa18ec08788c50bae093c12886d90dd60e0475f8017039e142475992570642156c34992e08a131a9c1af9426816b041c05a42b3972a2ecc4888bf8816b02d4159810d06c20b6e48f818585b60612159c0b5021a043c14b83250ebe0d8473c40b5890602d4159810d123e384c16dc22704423a147c9826320b90ace192875f04ae0a5c086863b021e142415986c50df21c3416d8eb28df3095c2eb8eb304a2005c105450984ae120c192875f016a0a5c086810f056614241838685034a39da284c75f0d9e1a8c1068eb2816b0c9424184810df2043407e863b021e247c39f80b523ca4ca418785090862231a284c50919d635bc12d8dc48a13316427683ef23ba00342af80131286134c2558509039d250e7e790af04b6441205acd4521f602d2463c85f12391be6192875f0906120412b8297021a03f431d810f0df2231c6a28dcb23ca4ca41e1830f061a0df462c48c79b120f0c47b8381118e238c62c8f0a91ef014c4cf81ce8df31d7c12b86f911ee372c99483c30d9e4bc43988a0f061a0dec0e7894318fe003c128855d23b5283e6e583f30602157450748f79a8a43ec75946f98dae1b54946873d0d4a4ca44638d44864b043c321863b01fa043414b810709061204740832509ea1cfa192c25711ee0c9475f8257064a0cdc1b582bd09e61be41b5906526520c3275fc3c502c21ac40e783810e191be675f8e131a8a43ec21086f927513afe2ef90fb0f6d0c961e2824f11aa175c1924eb5a16a089c7774eb19ece46cc11290b691ef0f1412b8eb11d6a058447b92289d6b13cc73e876a9d63093c1268565002e495c10d4e819d620da47404d3f841a34fc1054e81820e0d240c2c1851d6a098c7404eb59f0e09747d0476b8ed64552758c3691d613ace7cb8f0304ce09ac8338ea69d630a5c0868643021e39e612b82b384360dcc73882b3070236126e5c24f049a15746e54e7797d22fbc2938a7c9ce3086c1b98e709a8b32ec56d82691a8939c63a1820c9cdb15741f74e6782c21ac415e83349cbf226c4d54ac384ae2b0c5c2839d178d395e1d383b307362e4a71cc06b0f113626127824d0aca3622718c8c911820c32711c3a1075a0ebc53d4e158cca0c2a2f9c5ed0be603446b34e13976201545f44e078d5e0cc26fec049233937e62ed84dc947b029412949bd8ea21d1c6274999947a266409a89bc9be3027c23d4dcb8022476a369c7390e561b4a68bc3c30e1a1cd639a8d169b6b44f4795842f228936be3b186ce98eb1bc463a46f391ba1bca6d3c5ab09b9367e2c5868d0bf9361e464937c98ff005c63f4325864a1c3254cc65f252d26a654c89a914313616032820a9af303ec465818a9adb33042524d678d5e1c326a2cd451d6610cc72b4d618d4e0d7c5664d578eb623126aac743042135167e18fc708623ac26a0c1e706d20c840e74d2f897a23ba095c12b004d345e37584dc8d531aa435684dc9a27149c52549239ffa248c68b90b89a2313d478584ec9a0f104c2d5498b88fa4b6a0cfc19f0a2e14644c54cff83ba24f267dc3df10cd33e63748d5699eb197c672c123252d332625e84bf227d331e66390211dae10bc8124cc7998e10cc2168ece998f3b34218901a8d5f1abc35584dc997b23441ef4cb58baa1c32658c59109b932be8e886d4993b1b0c364870c99333bbc85a8433212932462e784dc98ff007c0b14c69a12a12f47f44c61a0e612f47ee4c598d8a1b343864aa59f7e2a947dc4b8f91ba17f400e8a8694ef29dc1cd8b8e983f354463c84331c3d303e25e901295b7324456d8f47085a3d3a48bcd11181e245c7864c0f885a10bc7884be18ebe22445c5c7630da12b06a2f8ac122bd2c8e591873115992d7e2d39090950f2a1c2fe4b3b83fa04dc460832911ba1372591c68524052c0e10887890ae6073a56cc7310e4e1b42565cedd06d52b1e0238ad8958345a42198f30955f)) (q (ReplayFast.packedGroup 6 0x21ce01f859911f519b63368872a06b4fec54d4ff597823e165ce83931849212e4258f849f3b34147ce8219236a46a48d98fd10f7a40d27ced0e321b643847fa87bd1f3949ae2cc82a3054a424444a801b007e09b42b9814f24d61a5c148528385460a941b4801b16de30fc8ca82410d5d369e34b829104821abc6d3526f8bf220dc34b85aaa32b424444a801b00822dbc1808573029e4652936c7330521499e27487b69b7f09aca23473f9b7e1cfa520c60d0c16290292ed1f70c05496e09a81331345445e92d8b2d14960eac5a545a1a22e16847d1510b8be2442a173d42b05cd4426884923ea4b7496c5e383b114dd496e1d19466a48b3414922924ba23646248c382bb21f9491681f9422a48729a453c4e35858238d261dc70b0e12359a61bcc3b0a3230da700c1c11c01490601f8895019548fe5a68b51165e0fb44e5523385ea05d2866c73d0e5e1b3a7e9d3d509dd29de2b68ff0824304847e94a37946e29dc8665231a18a180290dca9f11ae1ba438652198c2a16aa697c72d029123be47784bf1a5d481635386cea403402c83d82e3222117f62c588dd0e1217f28fbc20528d1476e8e991da99af174422e4b3d967a01545954b7596ea304c5028cd7182141168228aa69f9724c47e549ad955a0d5c4d651db93920d5c596499f824a04844cf82ca984f16d43168c3c97db309c5f649d98ba2118a1a9c353069a26c219dc353069a0cec4ec51d58eb61b428e9c353069a27ba65ac5a50da920466a788c88ba3174465a468d8d1a4d2a232c46510222caa8dcd3f5269546ae6ab83609aab23146aa51a783ae1a5c7d143b387660e9c59b51a18bae174c64e519d878a1a9c46e4c6d8ab631b28ccc6010eb643143675191954636ba8c6c5b90b6e2f7a8bbc75b171545a63ad87109acf0f146b3515f8f1225424f0c357068227828a2d32b009d445e0eb8836a21717e47d14dab8eb636ba376cdab08c2117c3768c9ca2134a5c96a4c9386f6324c1684f599eb226d255ec6a70d311b4e44886d2935f26bc55e8347136140762eb901d04a544160be8ff0a2071cc439386cea1ff013c99593c0a1e72bd44da8ad5105a2bc27e1c7390e6619a42294b6d895e46b24f9cfc316da0d1c4f950e987562e0a86fc01b2616470424450d5a07e12ec85c50d3a2c640fc8444fa38eb63e8a54dca6315360e4c5394e3f8d9238fa864c55f0bf92fb65f685b517d5431e39887330b5543162c5870b11ba17fa861d27f0e8543062ad92f6985730ac5e283ab151942be5458c2907562f0a850c56d2549424600992aca11b2e842da8b9e975b2eb481f8df89fff423417a82dd1ffd423688b82e32029388e5de8c11181a0fb45024d4385ee40fa61fc895008201fc38b8d43187d38060dc819c80fb005c03e4a458dc24232515c1db1c0126f64de8a2a9477388c51d49bd87422912234c58308d11bae32e888a829b0d6c0a64093806e024a162c6eb05891d3e3a789bc84fb019c13e508f803613723a1c1fd0e8518b63a7862ca0ef170ca21506d821a3a62700c60d27f134b63a7928487af0f5c7004c7d8d6231f234ec1f70d391a6669686988d7b006c35e4f139e262bc2833c35d12e5412617a82f7201937e68c984bf203d276e00d8df88fef1fdc4ed4a75a09229d41d283ab149d417e1a68357139d20461ab89c68573063c40882b89bdb37b43a58be2a0b30cc469685729c0f381c0f9832c9a5f12cc697918c94270d641ab8a1282df05bc1ab835d17b529d659883b114e941265508bdd07462d62823cbd5076229ca822c6671946478a38bcd2d0e2d40ee91b85e2839b07345044e799cf2073a7e9c125039d29961ab889b14c937366e68dd6858b0b141c2413982724d0492749db93de0d044ed4fc386ae0d044ee4dcd9b9a3f4a532c3571f8627aa236ca6508da2cc41cb8b8c88db11b41d18b2494cb29d42368a6485870b0c1c150338d6a404c84482e3222937668ba9089044a3cda5d2cc45174a0e4c5e848738e9a37644395025812a38c26f3cde71691408ea318b1ca03b0df418640d981b2506a80dc56b09c540061c88b989bf3183c6fc4ffd8a462f1a7fcc1dd13dd3fc605282549fa72e14537839f178d3f3e5248b2b07562cfa7e5c12311ad3f1e7d384b89f870e4472f4fa78a4614945474fa58d4a347a693c0c123911aa6354870c85332ae414c8aac95572b445554a3b9476349c5714ae78eba1c4a569cae700aa2b4a7d1c7631b5e1c243864f999a2e0b427cac06524ad3e3632d830c818302f406080269eff42241ec91628e0f1c1c57c46f382fe1bca0a8c15126d126be1ab8341135d28a61cf8abe93af0e444eb4299875628a205ac0b505323dfc56a4f8386ae01527bfc0b5053226d41ab8f7e95ff015457f4f7f80aa2bc24dbc055136d1da63b48b229ee331ac74c4f4f827e050401346f3838a0d140be86f29e27015456a4f1180223eaa51dc3a5074628ea786cee5207e3cba785cebf1e033bdc84582211e713bde11182271dc9085610a9071208a087484542159dee088c10a90d29dff41e48a982251e4d26ee77f8ae106ae26ea77fc35906ba26c255dcabb03f51da63b486a315993bee30986151122219a63ad3af095231d277cc1fd041a1d0e09b87429a072adc02a8aac9403177c6358aa693db0f5c8d0488f95ee2bc42918aea90cb223c2ef484d83b6) (q (ReplayFast.packedGroup 6 0x409a3c8c7510f212b0e2d58d16944b2d24598835b139d0d461a88a2495272b0c54951958e6216aa493c01b1a2e1cc49c74261806200f4771424f849e09844935191a276461e78f822520e5458614a8c6aa0cf50248de4e53818a02fc38b40c9919603223d4c7a906752a0e5418bbd07222e6a4a2c5831ca607ea49ec93d06ae419a49ec93d06b225124f8ca1313e1091e12380c8a23f091426e51098616488418750f5827e1812123c09f048e176a81dc58120760fa26d3c7b71b4d438e00784269d9f006c1e18d170e62276c460838493f303bc396489b9136397c4fc839113d52dc600c8ece93c327845b850e184220a424e8c30f037d0fc64e883f0a1bf080c14d50d78e621a844ed50c9882a01aa85bd0b71d59092e1258290a16f3ed41128f86a13b41ec81f913a987b2bc45748c3d24ee34b27e5d079207e44e277fcfcb039d3ad631190369b1f3bfc658ceb50446363a241ccb10906099c12e90f4996332c485b50479dde10c484e503781da0a42815d33109b9407e142829a9317262c2234f9d80ea25fa375c6eb0611287e1428a1e9a0b34142234ecf802e062c0324bada2d21802130c26104ce41521c0c57b0b024562127c38120f906160c28bad049e41f2766c1c305210ffe08383fe9c47097c82a4ddd82420b426dfc2a5053603f41484185975a06149e74da7991e13926d0c1070e7d363e1108f649b03162c45786909a0b11fc2144b17939a444a124c249053527165db813c93870a1c6d0433b86762c5c4e2834113852c5e1ab8347162d32c682d8261211130fe34a8c8f236d303e2ec82908a4314844c64bef878e0a6a5f1c07b17bb16dc7944bd99dc63c741338f2a979b04941c449d193a2422417690b8955f2abc83849ad82420b3a1a9c35313592f1e655923c975b3eb4838826922612e46320832496eb234c168855f1c1d29a607f92408f27299c53485b50f252c9673183d117b23132494cc4b0a4624a24b3c967178d29fe592839316b1248e1c683a517451e4e9218b91073e2f8a1d8d461208e2cba14eca7f17720ec4536429b853602d414e402180420f141b48793110b1b2c6b4479380420f141b4810d0e7a0f1c04382a3088a4402010c10d010e008415284450c82225491d8337064a3c4a2f1c64118da437c151445fa1c21a049eb402188be0434043844508760da43db833700da388c0868087088a10ec22f83690f6e42440108d8f27ba0dac169825708822254a118ddd110a1bd471a86890f26189c23e86411eea40dc0fd879d108a178c2de85c108c240ac8c34793821a021c21d801b0546122493590e101da1e4c13a4885821a021c220845f088a10ec1b487b700424f748488d8f28460dac1698257085616c44918295260e2212491c10d010e11149ee843b06d21edc8488d8f0882508c1b582d304ae10ac151848927ae47042388dbf050a221681f90d68043117c0868087088a10ec1b487b706d6225400d833716ea2eb40208b6f187e4abc4918021257e22125d6c10d010e1104222845f06d610ec1b487b716ea006c19b8ce91fc60c3418f82c1110a2eb431d86410fa216ac6584bad80360a8c244926f01da16446d34885821a021c222806d1a0a150c5d281dd00aa2f4c5e6888517a92dd622f810d010e111421d83690f6e0dac1698257088210ac7678b6f16e9248e1b58369021a021c22082a32506465413785908f270a146d3445f821a021c222845f0d4a10ec933836100362254686804109ca070426f8923021a021c222845f0d4a10ec93383611ef6006c27281c109be424436486870cfe336c3c9863b052a4ef490d47938cfe1a1c08680870876424400d82a3091243246368792924750bc88182a3270a4fa418647bd8d4e2f7222fc45f066e01b471147bb874a311222fc10d010e1114848845f0f7636043de8d8f0882508c12b842b175a2fbc17a8922975b407c257902e9247303c8b147bd821a42443dd8087088a51aca3a8bad00da0cdc086923f054642443dd8361010e1114491831b095204348488dbf04da043404384451f3a341485b90ad1fd242e43de8f90975b043412b8087088a11042158ecd12462eb222fc257021a0cdc036845f060e2dbc71182d3021a021c222844108562dd686a90d688bf043404384411b022a8c1af82d304ae10ec222842b2122225400d833700da117c1818d8f21920a8c9de847d0c7651a4376889123424914711445f86be36040868087088a110419b8ecf16ea0c340868087088a440ca35844115460d7c8488895003611f43219101232238c446986a31106091422f89da96eb01b45ba50d7a1ae425410c918ea19319fc34b8c9d1b7e175c1429469112136fe43982749b0304340438445003619041518d810be217e48d34d81821a1904151826f010e10ec222844121220cdc0368dbf06c21eec6c080ed238211c48dc829127ce0c6c2af82e7221140d608684889b7f043432082a304de021c21d835f1b0203b48e0847118da48ba6c0c10d0c8212225f7d423207e447a5eec69724b92ede2b690c8971b2fbc5d883ab14f92cfe5db85b517692a3e5d18bc707222a3a54dd035153636045ea4a7f874a0e8c53f47afa5b21c421cccb8d07322f7237cd3bb0f5e2cfa192c3251b7e1be26a2c58b0bee18e431f8d4494d3299c2da8a68a1c3162c34b868b0be230ea86dc4b322c1) (ReplayFast.packedGroup 6 0x482435887b70bbe01a410780270f12236c055445d894e2a8449485250a4605e46558e5f14f629ac9e8807b21aa43f41b7911a82e30c3404584a708ba05c2253d1790976458a22ec5f10bf20c34045801b027e05046d5808b00420da400d85f90be21abc13991c9066a1bcc41b80d10cd2470c137845d094d1bce00d8209040a1e2499082a2894f4a7425385671ed605fc99082a3040623fc246445d8bf217c435787b700d216a40138789106e02ac67c846f08b905c633691df04de4acc0968369257605c40118525211a2a14537814d134519ce3dd8bd08cc71b9c15e916906d118c653f8b308c1b428494e44918d2a3a620abccab1952055a1ddcfe31d3105c613792b310ca0a4c8d44169968a14945254157870a0e0c3318ca28117304c19b81690116145c0ab86cd25a601545df41578bba0cdc02a8bc313de309c5e2408b84e619cc8e481a502d217e4609801b04de177419b86310d9a1b148b492d30db61ccc37080d1250e2f04306836102822d6c34a84e709da022c5048c2118362ddc4bf81571201022e1dd8293264211fc0b886f30a7628246108c1b16ee30240ed945702ae124404546f39702311c50e8a2b1625183636692d3178206948b486e1250e006c06886c523924d241af8a75066a12b4553860d14122e7460d838d109918c613991c3239206942f885f9003609bc2ee833706d60da427784f5027e050418086af066a18c41518203004e1e2405588e10de607445928bc08de730841e78c228c6307f41e291c3052600740f2847f18d62f2c3a28c21161218c4604460d866e0d7c10289cf16ae2c140ed860d10ad19ce60983370ce6149402a8a6e8ce719cc0e98169182609bc19b8d8919561b948b4871106d613bc27a92bb0e8a1cac5e08b250fb2214437991df060246a41498c21161216d492446f3803638d47f18a9f106d19ce0b483690cdb45a41e6c6e51b1105a64298c13066e05a41e688b90a4605fc6149321054226121e6c1691ffa304a0b4c169078a09cc42981a5025a42846368c1304de177419b83cd06be0c0427784f50ec24f6c35885df178219b48508293264211fc6d686f28cdb1d84151822f0ce60a2c3868c231fea1b6c33643cd834a04b48e4836b0d8a2f0453a93db066a0f141e68293264246140bf888916b10f361b58337054619cc1458c5914122d147fa86db079929d68e181a5063643e44e681e5271e49b4151416990a6304c010826f06c20da489a8273034a04b4636826f066e29d47fe922b03c6148c3eb8b79141a1e3c0b44a75a7b60cdc5e08a750cf20a4c11786730e9a0f443eb878f141205a45bb4a759f0a3e5a529c17f2641214e6098fa718da09bc0108c1310a6294c1af876109ea13bc1e28a75036a0c042ef925705260a2c14481e71d9929d66748fe31bae3e5a529ca5314e9214e1b08369226a0c3409681b50422214a339ca27189e265403a945c879b19cc1e64c4b82fe143a529c36101120c6c1738c4b0a4a148c5294c4b96b214a45274a59a7460da2429c33706be3e5c55085250a4626ac52c8a7b1a96214a550cdd71956312c54ecaa10a3a2a7253ac08911de3e5c8298a750a4a148c1738a529d9b10e45e542c580360b141c186971d9925f64be8c108c5b16d431651a98bbe058400d85f90be21abc1e282a303ce081414488370e5a073c67c818a88b7116c2444b5ba386006ca34829116b60a8c9908789082e1212806c2a3201a12226c6c543276201546c64c13866e2ef402a8c1092fb304c5de82a112f9462675a8488a30b0c6c92b8c8505cd4576215848ca23f447c22351358602243447750f9a0a643e404488eea23f103c2445053a0a632a287cc1a525222732829ccab23c5241609389049deb3bd485e821f20a542b616e82f7224a3c6e1128f1aa0d312ec25790b2a0b732a439291e2857742b482d90a7057641a2815d02b21af435c1709434a1af448c16e90b8a05745e488a82e521111aa639887390e7a1aa248cc5cd1231267e4cf82cca01b3ad434a91c0a00b43548c98fd389624622486c90d27d139e62e684731cf13f3e7ef81931f113e366548f8d095502a6054837d04a93b7675382271f252f2e0b086b11dfe2a9a011cbc100462a22509cfd3245117562ea925493e3284c5e5835d13e1261e0cd898686ab0d542f2487790ee4b4481884b52041315662a90f9230a10c48cb492f814a24ba264c5d706fa132446949458b822512035c43900d539ce76e8e7314dd0ace47782b29f8f3f1c790d42d1849373e14d863b052121e643c911f1b9d37a69f486f1195130b6068870e8ceb014c0e7867501ce009a476cc2d0a95185630a8de8814302844764dcf90f240aa42dc11d0b2d108e83b8ee288431084211856510b52f6e5ed8eab1e41351e26888da99f72b6c48b825d1975184e30986d88c2b351c16e8dce8c27006c309861519f51d9656c876496b7103c20c84ec839b07345e043478e0a1c0c8ae42ab85560d5c1a38b5a9c2b1a8c86b4509923e1422664c5d12479057e0af8cc898f331e46528701193d37d670a91089be3170c4a24da9813237c2664c0eb1be90a7614e8fce92bb332480284bb20190de66d4837905f9255e4ab805512b92f6e89d91351e3d2e9e01b8ba6944b170c5d34355a46e0f9a051c0a3039d0d46512835506a227d21aac355069e2f6a813d38f1956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4593858d20b62dca2b7c951094e0c3c0b4446d96ea11142538b75054609bc4a885dd061e074c0df8961091203b43118a7f08da32ac48c929288db0c3c785846d0ade320c41588510c5e16d45288a7496eb2544253830f04ae2dd40df842b201241e48ab88eb088244e25bac9511b1d1abe145821a894f022415189510616129c5ba82bd0d5e05545bdcdcd1e152dd61e38951061604745c48c6d0ec22dd411e8b7a9713129c4a8830b023a4b64137909f17121c9494982431f56070c53f4b89a212159c5bdc1b516f5129e253808896f7084442644a7854625441858b7b0582047400d84a70b1a012434b814f170a31b43b085fb04de2ceca3c44a7894e2dea5c2c5f9106e1a5c102826f11f5129e4a8830b057a1abc25384b896f73b1495792e904de21325bcc62309112dce47784b8964f383c9f38a7e92eb0bbc17482f12031104600d8411088d25ae21f806e8d5f25442fc85f100361abc1378de1106e0a8c34b820529120cca4aacb27184925264ba894912d60e444aa4b6da60a01ba5add26325b60a425a6c01300922eba4a8c48d00de25449ce8435091247041514b2f82f602aa4a8c2a3078e17c4137801b00de163421f91a71d8a2542520c69523822902542c435087e1eda53ecd3502fe2a1228ece4b1ed1067e0cf851c86c70f1486683628cdb431c26e42318cda08c484d8579212d272e26984d11dfd233e80782fb22cd1d1e3a394a0833b233c0ce4963803650243d947ff8ffe0362444c88915810fb6597896316a22d344e5807507d91c6e38d8a78931b070c23d416982d22d0228ec989132a14744c645a18912111c2d08475144220da28fca7d17ca147c5f34b5983464a447f84b55806200ec760445d88ba2fea5a1d03f1f1125865a38961165a0a845a24b2ba14231b42c5930b1c1e11ea58fcc6d1c7e4f5a589c0bf018a009a470c7090e161a044704b0983fa04dc87a4b058636502a3ffc045237a1ffc08d838295432c7c5958391149129ce5978b89072e29ca542d29d1a6a159c2894a7f9afe122253cc1c30376067253acde714f1297633b81490ae6047419a439f99560ee4231437f863a0c7c1bf8345039d07e652e8a74811b07e404690e906da0e7c0fc4a7b85f23faa53ac2f714d73db410b90e694bb0bdc4f5c22504323c124f1c9e3071a0e944f54a2b84323b0a06cca2b27a636c406c4a4198d6082c6fb806108f528ae6d8902327a525f65208e5092a30dac1b48fe3109922060738880921f2cb45378397170923ce1c68a5c8b43447c24645198242234a1f0c97f1842282460d83e1184514567888e7885771ca448741bda1a60aec81f924a80df01bc4798951037a46e4365801b090a1b74209cd69221506f64a8806f11e61b2c36186c9004206f48dc43dd8a322d420dec4470b16006c13985f10e1219f41ef85a107ba0d14209840f037a068c48081470a2a36224a8c8f300de1a1436586c30d924d2c6b488dc828f051c66948f386d601bc9eb858b003617c4479801d18760da2484c4191a0d240625292971cee3302479c01b04de1c24340870b109a23863a188369163117c151488998aa0bdc65d42e19f2e42b477a82e120d6410410f8ee090af177c82992088cef004447945878b0e19dc0fd4853861a243496a44f189e20da2208c489082211dc2378950909b462415147c581ba1c6c15147bf93962cbc4168b508ccb19949c747bb9782145c5df437f839e0dfc4d6472b8ae60cd2379c6e5286119b611885870afa465a334d0c324ad0bfe83482fe8cc7089404546318cbe4a720a6d19b0299129e2538793236a12ec8c742ffa126426a0a6d18b0962465a046d0011771022e8548f4109623d22037c02104de09cc045806f011a18c48298663034a4724096811d029a0bfc18b833706c2285490482ae862f483c38c42ff854e0cdc5e88c4116a2311433983cb0fae1efc3e282ff1886504c61c831716f60c6c7cb414d84e606940b6811d04de05341b5466384de01bc318808d0116008460888b11956443c18d8e988a332d5428c8b4e8c630234037808b20562d02306c60d09763f4a306cb6d2325150e5a1851716890236045806f06c20dac046831b00423a621ccc291054505363ad916926921ccc2cb408d894e09bc046814d27b605e429190d7169505e63188399074a0e345d5414d81120b9c0b4408d8d4e02c2037c08b004209cc037808d0602069425c8301034a198c336836906362a0c726408d80de0b4c045826f04e60c34096808d097204fc0a093db029a0d7c0bc445d8a322fda107cc17177a0e4c5cd41798042095c19b8179174a37620bcc1791b1a3dfa0a6d3db238604b400d8257066e0da43b0820f029a3dfc2a182af02fe4c844be42af979e30dc915929528a105365e88c41142e30e462185b5029905c64fe807512f102362f885f900de022c00d8dab182230545de882d140901be045806f060201ce6fc84bb230501be169808b04de095c19b830d025a05c422e813f028218341af833704ae09bc045812d08ba4f6c37981790a46008474c826f27b604b4010827304ae0cdc34a84471636280c5cc90d512122ee45b993d100e601bc03a90fd1f8a446c157808c8c1b09cc19b825704de022c096845d2386008400d83690ec2083c74c82570c1a19a2379c08b1fea129a334d00508562dfc58d420f878a) (ReplayFast.packedGroup 6 0x12dc86c4a1fa7aa48a24fac43f263d261614c82e71309261e25e90da930b4acc2b349239b86248a1f9c58f07e525c61358ee492cf2b5c51983911589142e28589d892a31b94660493ba08a48a23dac58f0f69248e6ad8e849237379453649018e5e4daa14cca3b05310ece5a58d1316890a661d9829885e32f6c65d82f118a923a655f8397145922de5988ab7074e293a2fec7310e4e17f21cac3950acd147628e90bb0afe42f228ec57d0af215dc85f42e58a3a0b9445b90b485cb411c1728f190862447245ecc231a5a302245bc2e522411bde0fc8a7b1de918b631680550ded22c62d991fa8def463459f462d91621bdc31648b18b7216d4600489b84d63e4a377c73f143e3aca336c01b070e1bbc33646f78b6e300a357c6290ded08be11786af03b225c2426c92312cd1abe11786af13e91f262b282052752094ca44470f8e1e465461647c5903215849384791961a48720a3c901028d0ece1d98ee88d6b2ef47fe8bc08d5f078467f469991722e92346c0cd008a261a31fc8e90a1d18e609e86008c2b412c77645ef95e22ba44ad879115e9026604c80ee8bc704f493c45a1896644da28ac5271309117e104869882571e2409542d7916e0b5a208c3830772246a1f8c70d0b561ba21f6cb451682148c5a5415382a61f221f0cecb03e740541128fde837b226c03a894882d31d5445e413d827a05a40de864100360a8c1b5845f06d106f60b481bd027a19040f942af9fe6085c76841f38d861b2400d82a307da0f1c7bd8b1e837b04f400d81690d960dac1b483c51a8a22c20b4c13d0c82254209ec64102d20abc09e826f27ae07cc42641698c8205a4157813d0d0a19fc21a85e282d309cc09e81bd04de0abc1518685078e258c184858b1c1e4f9c33f900d02d20afc00d804b088e104447d8069030e29d20dec13d055e1a14137830525da162c9f3867f05a6095c21582a3078e258c8069229253a06f2157c2af0c820fc2157c01b14420abc31f85f50bde2e2a157c26f027a0c2c18782a310ce2b647628c6d055e0af49c2938f038606d487042af86160c3c36a84e909520abc957814d09710abe185830f05461b5427484a910ce2b64096801b0f8a1c641488b6f029a3c2c3dd8a15174a0d5c15741698876178a09ec13d07c214540b4863f0bee18e46b48d8682d314541f0868d037e04f42c582730b4206940b486910cba1ad470645a185460f1c137801b25da16845b7884c8a2b04f400d85150bde24ea28ac3e10b16006c28a85f10e161d8c1f64515a3720f8209ec3e1027a2ab409e81bf07c2145430a858b04e609bc34881a50cba4a24706908d240118562c585010d221a3c2fb81bf05461abc30a451587c204f455681bf0a292ab62fb868e8a2b2d2412b842b087e145209ec3e10d8e1b0409e83ec953b1b74244413d8bee18e409e8a7d86e623221f6c01b23720a8c2f8870919790f8632083e100360fb4510c5f10bf245da1f6c3ed05da09cc0d2816887db0f84139826f1d8a428404491c9144227348898e3b06761b5428084e9253a05341f64a2195b24e3a30ac65d0c2a288253ac1a51b11296e0d291c3027e457a4b1d3d726961b1c36088dc92ab2c5c17645f3878a17ca35bc1c50d6d238658c89628e37006c38d48b7916e25520f9c1f311c129460528c92946318848fb490986be2af22cec2690b390ebe1d78ad08497187c48440a98bb202a2072c0e50495040e0fb810283eb07d46484a13816a2e3a494c1f3160504160828d788be71d742f946b7836e1ada401c58b10051da600d87688f771eec5de42d785ae24a454e44c9938613224dbca7d0abe4a724d8c2ed166a444a48cc919032e06547b943ad8f12068a1cac3ad137a0e5452d49758022479a1d7c3a1072a0ebc5c94961859a2f341654919a006064c7d64877a2a244fa3eace731461198e75282651c45053617f866302991d3e4db89b08993132438643659f9a0d92355c877109608947eb46a9887e3a62317cca9094a12ac2ef82890245181616682cb024a4a4a2b3c9bd163a3b7c55640a39232028c7d545438a862d02253c045056a05221f8c2a512a20fc2236d1c3239238e40d1445b8ace1aac69e43f188da116c30283e10282006c137934906160a8c253910927d2159c406900d19a63eac31183f088b7428430283e108da04fc0a0826f04e60a8c317845b27cd18be8e491c300362cbc013862f265a4422317c30b057a403222dc55d23924284a01830b0ec231b40a091c50c5e4424354937b0666080c22d86988d53334c93e8623206e0ca4386462f857a4e3c65590270e663eac1f8c3f1206d181618783e192a20f822a3c1fd026e181228acb470b6a42721f0c3e1037e25821f8c01704210f862368515214218bc88989cd02fa2cd40df826f271e32ac39982a304de1774889848901da22740e883f10872284c1f0874f0a8d18b6626805517bd0bce5a58b2d07262c82176c62d12ea0bb41798fde85db0bb41758fee8c5b2abc824907f05f23f7228ac951037e2584151826f0c5e11b40df93510bf2444c8f1880d07e2444c4e685670faa444c1e385dd0036122421c884d0c4647044a58b3b04060c9c3a2851503a2151c1f0c3e100aa2f122a3c3e100aa151c3168bc28c5f11b413981a48adf1ca435444a7857e0b045c2446d92a2129c187846d0ade444c2448b750546)) (q (ReplayFast.packedGroup 6 0x31400d80bf004e09b41cc82a32692080c16842318146006c09f8901046202fc584819b033218cc10d423181461c54182934523920cc413a93890d121a0409f814116460b4c12b86f5069208c4529829321324f04279892a8463028c13a8e8f268a006c11882a3047e0a14120802709ba16ac20b841d091508c605182752392240474793450eba1f4414a924d11ae095427988951b1d072e0aa8d68838b015450440a3838a028c93941c58bee028c24680a30036079406192c3038a050424285f7018e01bc00e80dd0be24c841d691c508f601a410d41c58146030c13785f7018e01bc2f885f90036095c99081c5238a121423381cb0ec6347c2d29176839706fc5f6914b1f6a44bc79490f123ae24d426640a3827a4b0c09e810d027a030c0f285f7018e01bc2f885f90526028c385870923924a441fe8e071ce1028e09e829314a6030c0f280f1085617dc063806f0be217e400d8257031a45dc0e587290e5e47245ac80a3046214642a183e5222632a40a64519a392006c0a08a5b279213cc96e8e988397006c2fc85f10bee031c0379177027a294c06181e50dae04fc0a080dd003a11fc1378cd327920c2c9a48b2f004e2dd46b391090a3219840e584f31ad12dd600d80d11bea105c1048db28daf04f4137934914a617dc063806f213e4c848cf854287cb06fc8c883e5216d031e0638ec5018e4c14961813c818f1c54063858f0dad031e06381a49257455483c914912563eca53ec349021108be1b58a7c81eb03d4a20822e873309b41cc4b7386d633441b446d7818a476219fc63b067d0f7e043821a867f006c14a86d70ab615742c883df067e1b9c0df8a7d0eca086c635894b04190cfe00d86d70b22156c2ae83df0eba0dcc386833f0d6229f60df84ef02110cfe3ae801b0dae16442ad855d07be0a5477c833f04361d960aa81088daf1d7436b871514fa1a4236bc765052a24049a287d10db21b5c4fcc1a504ea19dc12a46d78eba4d1436b86d90036240430187d10e2619f414a924d016a48f406280bf16e611141b8847d094a2dd40cd878b190a27e25bad1db0a6e46445a584af097a401a5b9c6d9090a2dcc2568a4108f641640e181bb139a06825b9c0b5043602042d54b5b87de47742ad90e293ef2d245e9813313ed2d2e5de8b9b071a2d0259fc53d0a76306259dc1070349020e01f810101052cd626981ce903f207c1f54b1f850a086a236c01b08d9174e08c80fa849b094c12685650ba60f1c30147418e721d0484f90c51d1d08064108029040128f69ef9341273d263651e898c96073a0451a4a3d821a28f46c74a75a52e183251ec10d160619042c6858b0abe15742ad8601003a041c07e810f17de0a6c53a847f088e2c7c0588369166a341496d8b5b00a6332c51e4b3586d2058427181cf194628f47408ad696631ac41b44b1f8c822c7c3004a758c8218045818a751ef62c7e2c582ba94eb19043008b03066e043458f858d06d241b4a388f4b14ea384a593d20506c12c0e5818641162e0dac1b086a723312c7e320860115fe069457f92790c82162c2b1855d163e05f451e810d238a0aec84f80b11b1e0a6c1b583691b7e05041018a5a963f2bfc9da9278962f04346c74b038b1643347434aff820e49e222ec45d17f12bbe2f1848c933f0504025437f86fe267a40ac55f0ab6205251ac1a514e2265a29bd129225614dc8934a2d816a021a4cbc997146a3e0c5164aeda72606bc9c14aeb83b201dc3a9835b241a4842571c755256234b2570c5cd22fd05a605a8af3136a2bb40b48af095af02d457a8af3187a26d2568c5c304751ea63d481be83e300dc0f89334958b2b145e081db14112b160f18ff8957f417c5e049598d4a256255ec0871b1d121e38285e8890b121405a8486955f041c24648f591ea243248dc4d712351ebe3d7830c931b178c5564383873e26341c14aad8c821232550c64124f204f45b64a7b80ee1d3a53bc323041929d63ea8dbc9247190403746a98d2a36140e091b689e713d469b84ee814b1c54052431d89ae13ca052c30d0036029405a83690ec23f8c16082bd063a0c7c53a829b01fa043c0e786a90b221a5c4914a75861a0af47f180b50ec212140718617021e073c491cdbf0e1a175c51e43bb8c5a23a2052ca75020e0eec1b480fd021e0c3418d831d063e09d402581cf014a248c21c8e98877729d421f83bb06d129d61b4810714ee006c1868fe304ea012c18e831f01fa043c0e780a512463a1453a906c94ef0c34149810704ea03f4087836919d20c740e78e6d1fe10e6e51b839b287e269a538cf792026064c7de48258e3e2092530c4d709d926f64de90ab05f23f924dec2f705ea40b2467c8cf2101259e2c6806e9237019c0b148e9a366246c7e848d59c02235470088b2874f2bfc570439b92ce0e6c530838f14e10e6e1cd83a7170d159e4de839511d2159a53ac0b5087212140af84f289a7134c6724a2994522b8a387c0b30e1d29b645c8be891232bbc578851715d5039613b83bd28d203944484a3b8daa347c349491b923642d2496c83b084d246e2ce91a491e72a8448d83a311e5187e69a929d031229da17fc01b0b2230b2045c08b04420bfa28ec5830a39169636386c111ba16944b1861f0e12238a285c22304423d12053c6cd0d8a11ec62c80a70a150d1605283450bae24b2519cff721ba) (ReplayFast.packedGroup 6 0x5b60b68372870f3a6c3808e94869721741b9432d9c123a52120d2af00fb0104086808700fe09045f7807d0ad109061208087027a09d40cd8199048b072c4494241808209b408691c916de0904446832c8483472c9fb810d02aa021c5b788950876090412282a304aa18ec32183c302fa0e1c464928d14fa19b2122c26d27ee04340aa8b6f112a090414a823d021a225412a8287078e47245b783fd065a021c21d91c302aa006c81a847b009e09149a688e5241615bc1a48764848b1c643988727251a29f41f8424184da472413782570b7a09042ec824505460ea41fe8627278e0cb43fb91cd0696283c5d3949a8ad301040868b6f054a4724446832d0c821fdc0c28f12875f373c15243a98c6a4ccc9814347868e44cc37f9130873b0ebc1ce8b3715720e3c594439d8dea2aac1ce83a9163914d607682a28a6736749704501816a36fc08785cf0142094a27dcdbf003a0daa1bfc8c106fd061e0c384aa89e73fec7d144c58b9a22aa22dca1506ae2f3a160c2c108b50e4639887290e8629da1adc2930279008e1ad8a830a4a008a1adc4c5151e13cc546875b07221a141ad894d016a1f547cf85f909f60d7c03792cd23b2004c3d744fb89e613ec54644f3934629bc4168a8886b729bc2808b9f0a662e8427981df13460d6c8468d628a6703c42628a8f07221f5400d8f9f0eb61a142fc85f115422e2a280c391098a2a3c3ea85f70a023e7c54645018faa29bc3a98295147e035490e89a289f7131454783910d0a1f5400d8a2089e71acc38f87570c4e42341ac86bf0fe6524a1c8c90f0722297c1c68a4a87230e441d18b2089c72b8c5dd44c5898a375453744c587564eb2261d28d1ff6355224dc26d203d11ae7a6822122850db61b693c0880f133c94b4381887243ea19fc58b1faa34cc64e8d9e846310d498f420180ba48d20f8c439281d052e892906f02963c6a0d3c6a723a9052e0aa912281a710ac93940b98296016400786b70336218a049c9d9003e235a005c70d11c64d6c0d34007833a028c00391590016024c795822520f9024e8ac859920fa0864867400b818e028c0ce80071f6e45641188257031a002c83e8225034a1404795400ba27a00dc1c080f1016e1dec3f5810d19120f9a003c19d018e095c37a818d000e44ec0498faf001602e407880b70ef616dc2b440b9818e028c118833f22ba002e0ce800b000e384c06384452321024e0ce80c7000e44ec00580b901a611148c340078016067412b86f5000e024c05c80d304da07c401e822510f6170c2228f0683e3111482a94651dc5034e061819d0462028c0638bb117d225dc150833f17d502e606182310146031c0694093800e0314061819d01460e0411880c7225e024c80580b901a710ac19f848c8173095c5a987eb0f4648cc83d409383364cec3c6914f095e2d2a003c19d01460e04005892b04ae1bd40c680931f6a00dc43f914b147a43c474781a501a61f843f587e70fca47bc3bd8821108a02e405b85e9000e153c2df81f1009e1bd40c684f7101a4934997853127961d142358407228507c600580a3085613d43ad924d009d034e01b8e03106a0f9c257842b229e13d49e386e511c5024e0518275033a028c1c0800b04ae1bd40c680d30bd221243f484cb012621fc0aa8eac8127034c495819d034a07c49e3804f012612bc8a341f19256002c1188c850cee0674063801b04ae1bd4406932f267606ac9e5802917b621ea069c5bf0b82153c0ce80a30702002c4958231018e006c12b86f5031a024c0d28677190a12bc100804f09ee20340bf924d265e4d3499d81ab03461d149e584c300522f6c0e883e70fc21fac3f387e523de1dec41088450a62152c641882b0f02034c7d893cd1d59034e0f880b7000e034c07b846b0816089483a42019ed64f1c8a34093833a028c1c0800b125608c406393451d1e24048e481a501264f1c02784f30a6e238c3738b4a81271bd40c684f7101a14cc100933a801724ac0ce82310146031c12b86f5031a37fc8aa8dfb22721604271894b1f6600dc43f9149034a4d34406914d239a20d404987e10fd61f9c3f290ef10121dec41088451c8202e405b85330a6a17a42a5846f00161a7c27d87550aa618248a088270936131441c494b8186031c0ce91390146455411882570dea09b419f907921de00f42e1915d10f5138e084801b1f4a252c7d28109268a472468584e29297031405f935b0d22069c32d901a926b4bd4a49492b81461c5243fc08f10824d0499a46e38526082c10d46d7992e31ac4a546618cee4b0228cc155043506760ce82310675122e2378446883b29fc24644178dc64c5a0cec231037e08c4051801b0eb61a9c36886830cfa067437386e301a2107410284170cee273482c80c513f110763538e532392244a20bc0c725860cfc151419d8eb61a9c368867d0d06028c1e2823100361c34307869708a606741479349082e38ec71680191fd9105e1938275018a02fc82c419d8d4e0f147298913038206e40e4819d04350f9600d887f1c0108c611881a5017e031405187150d121a04a1c8901268a2c8c16980c70036095c1f2875d0fa2493426e8309195213cc20b834908be394a20bd07920121f8c89c43e581462c8c73e823106124b0c246842b01461c543408b0128720694747934516460b4c06382571f960f9409484f287cb))) (q (q (ReplayFast.packedGroup 6 0x285c9aa8a9693f33e0c50d49ed977a30447c18a0493b327645de4953804e128c4a949d994323e0c62049d78e1a1b9449f49d591920c2243cd3450b561f5212dc25b10350dde911837702e62a523f9c8790a4212c48174095812a1fca42ec09510b91f5604a87d48237025408d49d3812a377220bc095082d273604a8ce09397025469749c9812a372a279c09509e5028604a80a0801702540054083812a020a261c0950985024e04a8092909b0254426492d812a24b21bfc09506fd1aa604a86a8923b025448e40a7812a029a2d2c0950b4926b604a8f9492c702544b143f1812a0fc2264c095099125f604a89ca8c6302543184979812a2f2a2e7c0950b9d216e04a885a92ef02546644675812a19d24b8c095153125ae04a89ac92cf02545b84957812a2762090c095024117f604a85fc929f02548d0494b812a46622e8c0950ba124fe04a8cd69023025440846ed812a1bb2495c0951aa924a604a9230922702547d1490f812a38fa480c0951c61041604a810491e302546a048e5812a3272471c09518b1237e04a8a8680cb025403248dd812a24a246dc095142503ee04a80fa8cb3025432c4053812a014a41dc0951075226604a889891af025447148d5812a237a469c09511b9233604a88da9197025446b48c9812a234a460c0951199165e04a8596914b0254465465f812a197a44fc0951191156604a8558824702540914633812a18ca44bc0951149221604a889690c7025443147d1812a1f42301c0950c05167e04a859e8e5b0254396470d812a1c320e7c095039d054e4bc8bf9176627f40a98bf4904b025467a47e3812a2cd23e7c09503323d3c0cd8052870f12f41c347cba52e02546a7865e8f1b025405082548eef4a643f192811da51dbe0ec9324859702541658b330dce00643868697129d1cd6102829a8da7275c514461d8c3a1b4a22fc5a708bd03be04a8c8501de34ba2d9c7310e69165605a813c8a2f02543c64503912a38aa275c7770b66209224ac5f50bf51126251938c88431a0434484dc876f06341db8a0524b627221dbc12f02622d021b7cab3156e149428b8997101a2ad219fc46f084108ee04a806f067d00061b782dd0b061c142e183b70f961f3c8f5879f047600040fd43c785ea00e43b743c58b02112440d41f383e63b2c0aa901287870974a0b43ab8b2a1e621c3c4bb0a410b5617482d505d63f6a1b9c9d50756266a064c095008e0322189d3ef04e9072e5e3827482db18645bc409586e605b404a4137a6ba13aa04ac1cb026e477404a41cba78a025409b83c3078a0fbc2af8b4c82db04dc9948094826f025421f8d68812b02545f7892306e502565f781cb026e07f410d8095110a365204ac2571aa204dc1c38c6f0626025401e816d199a33ac6618cf119ee09d417b859b0c9608b44f68cdc870f095c6a883c3078e12549e081cb070e3a546ba8ea1193e38942198d42870f354401b8503070e227c09b82f71d36087c65243879aa205d481f879d183e21141c38e690866322a1c3c13710820e1c10f8c788a0735bc6ae8d4d1af6318c21985c10a05224e32d93ca911b27ec03c807b127d221e8a2928e90ff11bc92a487b9c3216f470840a59b2a029215bc26b0b82023c93a93412765065626082b6832706540c98fbe90f312fc25991ac856f1614089864b056d19ee2e6867a90ef10ac043454587aa151242ec3211b09213653c88d4904f209c16d48359d4e25c47794827a03e086a3f9c0bd033215cc07d47ed86be244a3eac4dd01a2237438947bd907e274a3d7c26d01991e3608d8d228ecb508490482cc8ba718ec246411b8236174ca0440b982da02e2346c16d0d191cf60308b14833b0cdc0ce42c381ce481a0c0c18105851cbe0928a508beb17d44b3431d816a0c7235bc19b02da23c2123c247019919b69158b248c5f0f143de45f7878a18ba012c02514b9173e6a38a988a034a9c59543558b020d52225c01b10f10eb600d83ac873f47f41cf439b8b1630ea179c84d05e50c7618e826f072b2634751431d8cda1adc142826f0b9e17dc086872f04e2112c008801f063a1d6c39e8ea91f2e065c4cb839506be05143d7431d84de1adc2e7872f0bba074c1e38287050a4a3c18e839b28f90c76a26847f063a1402397c6b7078e0a1c142866d021a1b9c397873d06d20dac73384ee8e7b1adc142810d04351cbe62c821a8d7f05841b446b784de0a6a2e7c66d014607942e78107272d19b613786008bef09bc2c587ec8bd317dc33685e9027a028c2ee86b7158a0a4c23f86bf151225f454546bf8bee01bc2fc9367259a29c235bc5f712d519b62f4813d0d3e09bc051810d0cd91a7e8ed8e7d1ac21fda336cebf0c4b008c304ccab1b1117a67be8e1284bf3e4c82e825f1a3517262e486248bb329ec4ab40f583c2473c07a44b99f8e12e22dfd28d1ff6176a290c521207116f621c856f88de1212290cfef02aa148476d427384e62bfa27cc4f9110d15a601f91fe810300fc0404521844a40f2269c03f128d092e1258484882f196c26943a98a4e14821b1cfc308f50d2e43b9151096244da196d12b224e44342009128855b187420b416d820e4fc4313834b015a2fbc12b827302da35441898373055a0b4c0ba879d108a504474d8e1f065a49c474a416d869647940b683a906c60dca1d4c72f0e7a1b3c1e283690615) (ReplayFast.packedGroup 6 0x30ba028c53f0a7a01442058551159e0bec6a9405b84f2006c25a803308b614ec29c86b719aa390c64086ff00b64aa471784d311c2095c0c681ab0a5e3454411857f8f4615fa0d5c53b0a7206340cc819b0a5e218c40e91f11012171c97281ab1c65016e35b8c81096a335413c845b097e12c471b8d1500b638ca35bc45b0976203a02dce172636016602d80590d6d203e019845b101e00ec3dc8ca102aa3a32407c80f04f220fc43d803d103d21ee019845b0f7223746988ca11d1a396472d483f8066116c74b8d71007a1ee240fc03308b635dc6b58cfd18ca4b7c70b8ddf103a017c69d91ef00ae3562407c45b096a12ec407803d196509e640f8107096a09e240fc4b5103e20fa42cc7711aa51ee62c287b8903f00c422d84bb103d20fe0838cd4903f041c407c45b0b0a12d40198cf30f73207c96f45c7813e02742e3478784da08d22dec2570aff20646a944b5896a14e4608452d885a39ea26ac53d0a72306a02bc53f0a7a015a25ac45b09aa12ec25884bf0a5a12d471991e51a4114b625d930f20ca38da25ac4b508b61bfc2bf853f0a5a1e1c8f28d1919fa05dc2de47878a7a14e471484cf183514b63c38d151aa638f429e82191b221ee49e6852d19011ee601a87f50f46203a3c3d1e5088633f4695822518bd16f668e82690f9912d601984b51c863a340198d7708863a5c1128ca0896b00cc74684d500661e1c72d84b527fa39fa25ac0330f0e396c22d8585096a21642de8e6e8f0f00cc74b80370f72116a26ac03309aa20fc72187871d2d20fe019843f1d19135626a843f088215e674487e319291356215883f1c7a00dc2bc84d51caa1f848f784a119361114744483f8f0e065464084451c6d203e3b68e0a8fc708946b547878af210ac22d803700661e1c72d87b9897623723c3c03709aa1f9c41092e68af310ac21c85790c6f12ec22d457988b600dc019945b0fce3a3441092de8067116c01986370af2178c29f853908fe12ec6174637806610fc2c680330fc618dc33d8e648c6f10d42158e4f0b1a0fd429f853d0c6e100c2028051193518de3f887fb25fe370432083948b8f36dc97f8e2e8af338dc0198407888a0be671e8c81032b08946a94033a60a065422d803304e6335422882f9100108ce71e843119010656019845b0b0a065425d8858832b09cc22d87e3032a101c24284b519c608cc29e853919da055462d843317fe133c22bd1c10535101e29c8bf919da10cc5568279821a316a0cac033260a09cc22d8e370b0a12ec42c8ce6822b065c705408f8c6e34a2019c033260a08cc139845b19be38bc68e808f1c92399401b8e6b022a10cc646805f23e5045629e853924d239845ff408f84664c1471785391cd610b45f44033a60a08cc3f1827308b6241c08a8033011e38bc26088dd1c9221ec0ca82651abd065629c8af8811f116c13987e304664c144838579022a230c047853f0a76382c0ca845710021e8c13c419588b64c1413987e30466241c2bc81151186171c0ca8db685f31e8c705827984f2354a08ac90719aa337c08a87fd25fe32fc0cac31d15590456320853b101e045467187b90f0e20fc260803b11ba33644578ccf05f206546628ce70252101a483cced13a6241c73549d3898238f2483ce3d0b0a2162461c4c110b108ce3f1827308b619ec2c686410c021bd44618ced046638f2461c7e308b609cc33d858d118619044838d53044a3204086848c935b04ec3864907920e336465984bb007a2372483c6410c021bd4119c53b0a7212ec483823290b3114490f8858867f10e4267833e91bb10b4a2d87a78f4e100a3f1c7e3027a2ab23f1c5dd11ba1f8c98248dd816a01bc46e482f905e26b246ec8dd1a9204344d6cc65044e35c246ec10d105e38141128c72905f088c1108c9a8fc702d4391853f035a14e423f8c3514224efc5e4476f885a100a280c641155d116e6be850108b6329a2cfc03709a914060aa8e9089ab16041f344a18a7e14f4028842f0809116e1128e9c86570c34187835f13a50c9e23f813c82cf0a5446a407780ee1dbc98e816685b714e45e0420f841e0554160c3371cfa1fdc3538b7c841f0a8c06ec10d0fee476c055ca1b01560a4c0ce80b5041e31b492b800f03ca26b40bf81070036037419b82c1012231ac25582db12c614048e8844709090b6e0bf8fe31d8a053422d420f820e02ac13a833705260b0400d80dd033a286c0f2820f064e05f47f882db0aba1a9c3454327a64202aa16dc1c102fa0cc41fe81a4841f3c2c6358fe3061650f40a08327039e1e340bf855d143e34d48ec814d041d02ae50d81070036079405a83371b1e0a6ca3880fd0516080c10284a108fe10fc26a899f0f1223740e7889d01560cac2cf82db13762a8c41788d70615167e494830a89ab02d419b81bf06a61a9c16d860112524752250c01b14360a6c10282030942109c0f2810701fa02d4a38940f165e167c26a899f23b5135619b8d8f0942286c14d82050406109c26a8107016a51c48f2936f0fc647547f181be8fc70cdc05a860105b63d62250c0fd066e363c0f284ed143e2a9c250817f0fc5286e19b821a9433280c1ab8bb88cb3162c32c870b001528567a98f631ec23b4c75b82b71e69275631d89d4942733ec57d8ada88e7143c239863e941f077c8be49fda37e111a4e0cbbd13820d5c02a8b1093f7)) (q (ReplayFast.packedGroup 6 0x15ec03b876e809b01348f787e10ca235c2026c0090a7e14f40428405088a013491a40778a7247bc3f0865110da31942228be880b700cc2c791bf0011000e004803327e6000c02d80771a29016e02d8003257a202c3f7807d80ae3644004853f1c7a2d9c2cc8c8080b7000c03b84b300b501de0018e37001201dc08b880b0fde015c6c8807d01ce320203ec53d279a38f203bc12d1ba60474004803300b601140a4830525da374a02dc00900664fcc68a4003895e000c3f091ef10121dbc95e8076800714ec29e805b257a045c24c8497000604442a683e9085610b42178115193634ac004803f006602ec03e8144822b00240198d25192a376c0229217060a02e4081405b90161fbc02d876f00ef3a243b7805700ee00246958da501cf04046ef40778942326c216808480b7202c3f784a100b63a2464d805b10161fbc02b8009088a01461008da4801314e4608853901ce2a2400480771a1e0142004c1970011039e03b81a481a710b474b408f88fe11f431c40778066071c04781150a7e14e460489150c6a01dc9678f6b01ce008c06940e78cb6114c344808881a7070c29f8539181200cc32d847b2796386203bc53918223094a168033038e196c29c89150a7e302494e808f022a04b40d681b103664c0c39387331412034c23d82c3289a03ac0738f4f12fe21ac347807711ce2fa2069c033038e196c94e853f0a72302448a808f02fe045402883e300124f2c26d8419083610344e6880317d220140698c9881cf072407580e708ee3d3c8db868e838f023c08a8539182214e44858c4b1e41045629f8539022a30220adcaa70702482208ac4d5022a00cc29d853908e211bc0ad81c7278e2a9c5c041c789aa04b4019866b0e4206b40d8871d0a722ddc55387b72452141446b833718463174504415b88de11c426a812d00a20f8c019853902b64f1c28282c3122a07340e386a51a1a01042458b1b17d1071e29c8c23006619ac0d6871d038d073609680330cd606b438e853911ae07320adc46f08e2135409680330cd606b438e8539011e0b0c0ad84e70d4a073661181c78d3628220adc539122a04b426a81c7062201441f180330cd606b438e81c10372056c3198a090d36308c27486cb17d207345ed41c7806619ac29d81ad0e3a14e426f938709c21cc40e0851118921a6c50e41378b161c2c31e85fa822b00cc8e583fd04d614ec29e8137038e4ebc19f811517f9071e0f88032826f04dc29f8539181104de01991cb0cba0ff418281c7253a058409681b10e3a14e49058351141204dc16d426b885609aa19fc53f0a7614e4619426b80660ff48e581c703e3197408e91cb253a1ac40b0848508e211bc46684e50d8e13d20e3c53f0a764ebc59f8c07022b11bc55340d39cca071c746405181a60144019842b2651034e71e805100121c8c0d681b30e3a034c7218e0b032e1c1413581f1104620843bd8847016e1e142a540d380a210ac00480330b16034c640802b086238a42b78e2f08a220043fe86410ef6208408a93b71b6e155c70541158a7614e437a81150a61034e0698050838f14fc5b091f1108620043bd8723035a06cc38e858304d21dd43c2924e80a301440e38407067d06560ca8e3c867f014471b41c780a238dc71e84f500661b2c6f782231aa501460e3833f087e349421f843500120fac1f98e4f001201443fa87a31d120ed470c43f3887e35aa1f5c4350066163c1fa8c9b18ca321c20187f50f4631ec1dac26505ea113219fd3290065086621a83f283e314ec29c81970e0a14c20e3c1c703e238f46a982191a7236420f8c2f9038f4bb401940858806014464d400980660214656800925da335208bc655022e127a004cce70012055462d400999ce33b40048cf30996087c3f08cb923de47c425092cb19b207c466f408f8a7614e460e4009810a32b4019858b0012071c384870b095e338c9a6865b2796134466c870d19da10b42f4808e838f00cc0c7c64112c50026019858b010a32b429f853900124d3432d84d1031e1c24385870d0036114c617418f810a32b4019934d099e336429c93ed19da13a42168bf8801300cc2c58085195a14fc29d853d19c6071c3f091ef23e2202424b818f0932154c2a88645198a002422781f7060a0ed41fe840b19be4c2c34986c70dce20ec66c41c791fa32ca042cced19ce021466c81c719aa09e625e805a838f00cc0d5c43f2651021667380330872021425984bd19c6335432d84cf24ca4c9a042c08518b6339c21c803303564ca466a41ab88662f92042cce7006614f49fb8cd5097a071c3f08809257a338c2678c0c80b710b43d38084806712d4019805b272a32cc676822518b5016e01989f500664e542bc40518a7e14f49454033896a00cc22d827900b601440d58cd51c8612fc2588e371a2a38cc6a9833f0f321dc219fd1ef23e20cfc9658e2e867f047c022894728da0cfc2a38e2900ae36420d5c63700a3016c028803108b616141f587e7104200cc29d85390f7214ac3818e2680a309e425a803308b614ec29c8cd51c861bfc9548e2f00a21e6440e852f031a51b406685bd1a29014625a8cd508b600cc72192a91c5e1bfc13c853b0a7206ac297818d28da033468a805104ae15fc43041ab88b600cc721805b10461e8c42c405188b647bc0198e43255238bc02d853f0a7234540288e2908de) (q (ReplayFast.packedGroup 6 0x70c4b5837b0c11094e8df827482430c6c18f83030b1e19740fb82530e1a1a5c14d8e8f04de0e2409042538b1e19740fb87330e1210d443c412182420b3a117d4371e81048608780fd024106c632e81b10aba1a2411782cf003e09ac0038253056a1cfc0cb426b83621a24005836a845f05f49a481b10d12002c32e8b73000e08bc14d82850436325c84882cc836306c43ae800b268a2b9c99e83fd28722c0413593e327d24b64181801f000e132484883af1b1e1a547e4426b83621d7499e83fd287219740fb93450faa002c348830304930ccc00387348363002c32e81b10d2108ce06a80f483630c0c00382a4835b1c2c384858b01d21c3444c823281d3028c32082a504e607940d2929107fa028c8e1831d04924f1c8e486410e72006c2c5870900161bd40c68ae10bfe4bb4074826b0d6209e432c8d83060e043486481fd035a2b141a487bb03620cb213cc1f509c109ae2778e811121092632086570036162c7b5880d26161734356934d1c8a06920fac41b082a1212074d1c3165e069400d8f4f26b5002e34180e90e12006c00585ed0ec62262005c0e900361c2433e86830d0a1d6c37a818d04922394386800b118a3e94351841303ea4c2c9a489611ed643941358271a6ce3b140d2426b8a862b248b8916322da100488a424981d21a0c119c0a31a51089e00d860e83e3014ca0c41cd84ee0ef434b40e98cfa1a0c342875b003603a43739349039a1b2c360800b000e184c34b89c30ee60a7c33b81e51099073607493490dce0734136809d2476270c4728d8e839b1d6c92680e9271232a4342867d0eca1b9c00d8683039a472c8f68c85259a355c02086dd07b612120e6c0e90cfa05f4373801b0d062a440e688e50dba183c24441cd81d24d2400d8683000e347c124876281d307340d2934501d2073400d86830d0a19dc126873f035903a60748006839b03a4003810702020a92074c6c30eb6006c33e86830d0a03a40e6810103e21a5c301837904030d841028dbe83e303a414d41cd81d20a6c361801b0cfa1a0c34286970c0606941fe86770f920d82074c6c3003619f4341868501d2073434b860306c208140f841cd81d21a140e6867704ea253c12a41cd834a03a608080c3003603a454e88e481d31a143418101003603440e6873304da02fc06280c3003603a41b08027040a49ec08e8b01073107c60d291c907fa0cd20e6c685053607341518101034a19dc99f41cd8d0a07940618661267d000e00186ae838f000c8fa41b3800620e20d8c66d00aa0e3c3eb89e917524e845b141ada1e61a140cb4103820641620cbcab1136a2bc456a834f00a9065623b81ce82932b644954137873a36f4536411780ae1ba2088cac30b2d040605a86850202129c341801b0cfa183c04286c302021a1447286cb016a006c307875f0c82180c08886d906f2045c2d48e98822f1b9443c8cdb08aa1bcc819848306dd040634180850d960cdc010810110d2045c58d8e12822f02143658021022b0a547b841018d06006c33e860f010a1b2c34286c30db20a541b08c7d004211f44fe92db1d31021604286e50202001c6c44101810a02d400d868301a219f43078101022316642b4946882031a0c00d808501a2086c39a80b500361a0c04286410ebe19f4307928d25de1b9c39883790d0a1b944bb82b511460cec29b824f15922ac2073c045019502ee1278ad2810b19043af8683016a006c33e860f11ae1c3446286a30ec602ec07385db04da0274618937f0109039e05a80cd11c20a54069c20d043502ee3af801b0c1e1c3435188c50c8202ec4ed8007016a134c6c740bb8d4602d4136809d115248ec042c921043501f68c884bd18c2402c03bc2251d91019e7a184bd1da9015e14d8a3106c1014637c93db053900ce47783dc80131cc405a82b5019a0efc36c827111f60a440228b008007000c0048e5500fa08946ac400980ae01f40368d8f00ae01f403680770012089403e400988720144019807d001214fc29d853d1ae235942198067095e33f40228bf112062fd45fb841b08de3baa028c05700fa01446b882271a91014603e805700da363c47c8142806701f40288195001200cc0238437264d015e03e8057017600ca03ec003006601f40428c95190e02ee21c80ba810b021400480031c9e0404638407d8006002403e8c7300b637ca03ec82f00fa000c04282231ab1021602d800880fb000c0048e891caa326c21c921480cf12dc962882880b704042b4405980ce00640228199033619d2026d2171c5601644024003800601342bc40578fc63a22001c057001200fc0268003006639d47448d251ad64cec18382231bfd015e02b804d04f23a2202bc04d00a3016c71b404d809a10ac00480510a02016c0694051810a016c0288e2f00fa1fc43fd92ca80a3002402680e7010a10ac2168e6b25961fe43f7805700a10216026808501cf039c216842f1935039e02d8232810b0214026842b00b6039c08880d381a6390a088c00900662a0468085cd0a0a04dc4d640e7810a016c0738009013e48ec12b810111c2063400d803f114e00846a98db71c1600046e9812911ea01743d940e78012027c91d8257020200fc026842d0b02229c0108d711b8e388470285c3274e15842434085809a016c001852d1c65013602d804d05f2111429c8be880ef20bc702404d809a) (ReplayFast.packedGroup 6 0x479474c413780e6145c00d807113663d3c32083070e2a2c2409f8199052a008419b8025033e06ec09b815f09d904de05a851703321d7c00d80ad08fa13a409b81cb188a18fc45c41bb8a2e1d7c00d81bb08fa13a40a681cb8c62365c4db41bb8ebe057c0a6863b0c61067e3af844716361b3c978910328d61a844b8851114ea1172039c071052a00841af80250ebe02d400d863b00e61a1c36186cb237e111c58d8e990416003c00b80191a1a25c40a9942325920894033407380e2190414a802100e6156c5518679010327d474c407380e20c3431d875f120209b4320829500420d7c01280b5003646fc0408b192812082c168946915863b3c35286c511fe01cc58d8152810346fc1af807104da0c34486863b052a0cdc012875f016a02b40409349124e05f4655946924a629044778195826e2f544fc8c44826f270409b8bd112de1d2c119413780aa1d344c48791142d02068df8071061a09b431d8641052a00841af80250ebe006c464801904161c3c04084471636214c5d98bfb172a0e4c7cb408180361d7c320802500e20a541af863b061a232400c820b0e1e09b448691bf00421b141f8808080e302d415a835f115206540cf84e902c61a34320843f0d961644362847d0ebe0084012801b0c76238c4b885d5026e2b0c03841378d1a033480f871511de312c38381371409067e0ca80b5056a22a401080250ebe111c0238ac70c760a6c47d892b23a2440a0cac75f0c8202d406688a90042009400d84850ba636a414d80cb1e9e47040768047032a2c6c36586c511c631544ab901d0dca14144778a12832b0cdc0ca86cb0d8a238c56989570de2141415941959546006c0ca86cf1b5e2d7c6074195866e0c0c443816789062b4a08ac203121102163658b1a80b3190c14a805901071b4456c86a71df1016e584851680b3040414a80250c8618ec05a84851b52016402d830916124c3202dc0b50c76190c01282950202121402c830501061a9c02d408384da190c320820d041629042b280190396275202dc0b50c76190c01282950202121402c83050d0e36a400d944f057e016c23d81c3037601840418b1300463c2a02dc2f908be00fc0628b7a80b314cc9fa873d041a495c23d86a71a7a006458c923d119a0c5a026c04d087210ec08a404d8c8618ec05a82b5086a016421c843b004a016c1b492090d6202141bc80b50bc6013209bc50900ea067a042c65f242612aa02dc98b1d31016621d84391b1d013624190f2804b02d402d8045004a10e423e804d16325024a0c910127c22df2026c02508fa10e402d8045033606640f8805322022df4183804d0392272a026c0b502ce1a32012c0b50ebe016c0268059010a04dc0cd8199004a086c5bf90fb09ae0652012c0b5004a129c15a868d06be246a012c045003602fc8b087cf004a0d8209bc51700b502163af80b500b601641a8804d010a011400d86cf16fa040418390670336066402985d3090a11dc453872d06fe2c4c9ed933b189604da02cc01b0d460162042c01b23ca10d443482190ab61b3c02cc33f00b22c62038c8c90619017e45a8f031f2e0f0480b81f90dee26f427c861480b719043af80b5003608c402f8013003e006415a940900b601c421c833f22c2086c3658085061a065e3958360810b10e400c86b922c2086c62986cb0036004c3c4875f02520e3c19f870d05fe112c374808191de1a647cb407180be016c05a81150569017e040805f06de01c4320801b162602142418196810301c405a80cd049645840408e98849702d4066805f06de01c4042847d283244045be81011b3a10a48b0885706c1021605a87af00360274013875f018a021423e941922022df408093f51b3a0bf412884290c320a141b0870d06fa177a042c01b013a009c062875f0d720cfc38683790d9e2df437386f11b3a232c1b09209084d01c61b7805f08721ae43af833f046202143208c530e1a01c4276875f0036092c1b08d170b2e177a038c6cb0c82006c2d4807128e6314c06886e900670b9c01940858c821d7c1a880b50872016c10d86d1010a4584a3993f5019a312c4098197049e22e455f437ba3b6093c0cb436f86f6016c3af805f067e1ae400d836f04362b3436885a922c21a1c1c0cd1715263c2a1b7c6410ebe017c1bd86b907020cfc11880ad06be1b2c34a8aa3204a0c341b7838f849613b21c0c05f0ebe0dec19f8b7d06be1a5490a8e9886f7017c21d843908fa50645be835f0921017e02f80691d3201a402f843902be10e4276436f8036183c7cc435d853a3e5a1a8c5d110fd0cfe39886a512590cb675e8ea704ce3aba18fcfe9098242e217cc70d0dd2255a167c79f0aa648b2017c02f1d3d0aa616782a885b7173c4b888cb0a26134449842cf8752263c28d89948587253428a897e852304742a38e5c84f31a0c33e86971aad09563a8807506ba2bb2126c75b00164b4a0fbc12f074607ca0afc15f0909073691b846882430c0c1b5830303ee197434186c3039a048405a806f04f507de181865d0d061b0c0e6836106360a4c00580890eb6048401081f7129e09b426e804b049a38b4373869d107636ca126c01f058e09520e6c75b03ee09e418d829b039a038446282910dce36e41264279859a181400f84c882430c0c3da875b02420d82135c3251469048699483030cba1ed40058121036e))))) (q (q (q (ReplayFast.packedGroup 6 0x57c2ee8177142a054c11291a282bf3e3c8598fe7210e05dc15b90a482a700e413382f51b15052617d82f72021028e12e8df0802b052405180151156172c3008f8123560daa0a4c0a3002a0e5421a8f81131a36fc2628ec523b227b4007814916be24a2051c3f71b1d00560a980150bea01bc9f384952142057c2e58369150a028a0afc06f027a00542fa8e0f092a172c47293e718da4a9c850831d02be0d7c0b3827105ad059e289818311163b14186415f80de00542fa84950b9610d49f390a106c2499c051c27119820b5a00ac13d064e17e405185f102a601bc21a91d9002200541fd815f1226075c00e836124ce058e4a88d8882bf17e40a9806f23b20054762843502be0dac1b482bb213e2b2c71a85ab106d057e2fc815300de04f48ec80150be20dac1b4801d0735054e58b813c82930c343f981291952199c25486350f6e0b4209bc9670421045e24e94168223456c080c22520fd01de7ee900b00ee055480440eb8e161c32074c31d112a07a2072c037006200f475340c19232020a05cc7591bd9002619b8009001602e43b481a7067502e60ce80dd0549026e0058714801306fc04d801b06920cdc0ce80ab05360a943ae86190e1a1b84004871503621a2419782050fa90026055875d0c321c342f98249040a00248e440aba68a03a415d409b837e0d240ce8337015606b400d81e528660aec04d80c1034a05041d640ab86920cdc0ce801b03ca50cc38a93451b3202ac199833107fa069486f80c08157006c0ae8d268137003c00b90df0e2d02662918a04810f4a7c60a408394de268c7c18a8880ff1d4c06b8a0e80e309bc18e927880c33b549508f5c80bf04c40998a4880b304f413a405186a6340a019c7f70156008a012c75f00e201640288b2700c21214030931f00b21b14019802100fe0144136863b0c820a5412b8071004a1d7c00d8f750b22020c4bb847b039203ac1b0808715860cd442d91e300bd021e92b8669063615941c140838c8201440198591004a18ec6d480590d8a0084030826d052a095c038875f016a006c90983f1160a020c02290670336066499d84731395020e31382e716722b6c62a8cc7158232ec48b85c30f8901fe028807d8c821c52030c0510c821c5423e805100b200cc31d829500e202d40308b1920ce02643af80b503ce0dfc17383ec80c311f402c80330c76009405f80610baa1184471855d004227f2030c05100e2018421f947480c3014402c803304da18ec3208071004a1d7c00d85911c2a0d840308019190a0fb4173831b0221018601980bf018a02d400d807100b201441b0857308fa0cdc14a8b130f1223540cd806107da1ad41738055058e05e2030cdc507da0e1c467405180b20094365805127e600842234051820201c46ce93b900b21b0c3658101006618ec14a8071004a1d7c05a801b090a36a40288061246a2c6c1ae80c516260d847cb872b058e1be2030cda911ca1b0c00d800f003203ac23d8957241e065a028cda92772239436186cb04da4c1c92b8061041a369c58d8019163211ec18d854712ae01441f08505130e054a02cc03304da01645be86a1251a01c435389610d460a541068025016a01f403f84411d3101fe2158257088e00fc03f833b017244e483c9033207d01f602c8b7d0d4600cc14a86a7041a02d41ef405993ea00cc03e847d00b2146203ec0330c760a54038875f016a31c410d8059010613a408088d71b3a175492b8019163232144b88c4b1e160fb435a88b90ce60d3403e4033810e00cc05a88a9004a026c91a84851b52032c0238b1b01ca48d46c783370c8203e40b340e5915248d474c409b8ebe00cc03880250136363c0398b26813702d492040878066009405a946b0ba629a4039c44700af163c4fe403380e201cc01289f5010e13a431d80b5094e190462986c50d960ad43af801b11c625c402b81170c0616cc2cb8032810f01c43208073016a00944fa8c53090a174c6d484570d8a1d7c00d805705f101ce32080b52482086c45480f906f601c603880b500e622a4012875f00363bec14d809b01ca130c04380b500e6006c0388efb01361b0401280cd0536039480f86870ebe0ad445484851b5247047a782f912ae08143754087816a01cc920801b00e23bec043864101361b0414d802501ca407c08082b511520dc409b820502c61a340af89f3049e1c1a09bc68702021d7c00d8efb0701039600d8efb0436039491d409b816a22a43af81492482086a039c07100e6021e02389f5195d01ce320807116460a5431d825705a600943af801b1546021c10d808300b20dc44fe86c111ae01cc1068d170dd234f487283fd01364a6403e82210eee08ba04dc6991e1501ce039863b052a1d7c03880870436020c0128641154601644fe88d70baa0dc433f8b23026e005c00f809b017e477c10592970a1e0c2415e927e826f164c03982950ebe01c4043821b0106190402c8371085619fc7ba8b2304ae0b4c35980b50c4e04dc58c94090a2e501c1059297061200a415e8195153637120cad29903f61e6c3b385bb004645ca09bc0ad018a2c2422f813702bf1fdc03e413793e60652043c641154601cc136863b00e202d4043844516fa1a8c9468371007e19043af80b500362f842df824724be1c64848897080e701c405a847d00b20f7a038c071004201cc28b8b09026e) (ReplayFast.packedGroup 6 0x16d40418525184106668b4836a826f03bc1e680ce820b02d408c90c101de033c18e836106d2007408286e70dca043c09b8dbe820b033c00a916881f702d407d40ef821a005408c80cf13da02d4457831d01de3b14082824d02cf4a1c0a6410580020a6c0f280b506d60da400e81411b7e080c1d640ef819e005408c831d016a03bc07dcacb09f503be08680150232033c14d89ed01c202d4457831d269207943ad832b049a0d842fb919d11561aaa067c119016a180200ac0b501f60c7407781210e120e140d6810d016a11fc00a90c112522b840b3844704fa0664067810508521364485419982ce0c740cc83071605066605a80ef0e121d044728d80820b0c54082416781de1c2405a874111ca24a459884ee81df162c05a801b01de04648518bb7121e1a2a08cc0b501f7005416840ef816a005411d40ed9dba088c1108eba81cf047436f40cb93722bf47c18ade817b170c81d409f94d63bd2037c9991381014e1ac85b5291e0f4438f86ba8003041c0cd819902ce01bc0298001013e0daa000c00101cd027e5848e9880a7027c037819b0332059c012805309120004022844725da032ca35853505fe0d72029c00100de006c0cc819b008a1f3c02987c10f16272c99d811908ee5084214866f27520d82000c001033622940cc816700de02f402689fd0ab62fcc74c40bd817a02fc1524001817e02f404e819b0332059c037818d008a1f045508000813f00942464001890624e47b38eef1e323c3c0008f3680df027c0378095804a13ba037c09f09de041c0cc819b112e1b2c037809513ea164405f87150d9a01143e0809f003613b417c87cf00a64cec4e580ed1b9218fc12e80ef045e228493f40ed8036103c23c8fc301da112c1ca80fa85f3027c365806f012a27d42c880bf0d8a1b3402287c1003612241ba813f1612220417c863108e226da17ccfc306c651a417c4375812a06640cd8897091202fc03786cb0e2a1b3402287c12676272c642847301da03ec136835081f719a41c74095813e011425380cb0d1a0d7c63f406f813e190427786cd0d961b144698aef26ce01bc00d8199008a0c741be90c1012a03ec84f8c8f1b7d027e00d8045073215ac26b809f06ea4704242839b07310dd61ba829a873713a435f439986ea066407d868c86eb0dd4061848d0f2a0e641bac0450f8213a41b5813f0a8e0dd21ccc02506d62c242784397924609d21cac9b718950e3e17088b487072b0465d82e917b50e061d183a1132d09161228e8285670acc9ad4173872e05ca1bec4950c010dee72b86d286f3070442e41ed83da15120c1c7570305005621f801486e306b40d8402f807a00ba156c5f105590dbe1838c6686bb0e6415240a78386029a001c62b00050d4e19b87a886a3006c208433f85a626c2199c97d104907260e48416866323bc4f6432d865a40842579030865b12f487642ff818a2c240cd89ca838b0714041426f8106022417f41c5811209ba04cca0913de071434f809914190c9e28688be862f01244e442ff876e01da134d3290da9072e45681ca84cb0cb441a826904ca3cea07fc0ff0a050b462ca806e85930364163c23d04e9039607287371dce00ac7c542b5821a4242159c08900164fd2138c65b1ad909be1db81f284bf13a41b5425d884a13a4214425b95b21c42038c1a700e206120d3c663034d0966087855884972bcc05a895a804f15ac01388810836515423d417382e64dca124cd1b04be09641328fa8848f07cc70682ef05b2418a122c267113508e62b885630bfd03ae38480ea8463069495a8082845f238c2774219837207248e489c883d313d401f41a79f5a3e8412c8f8682130224247807681d3022403b40438c021a9c49481a680831ca43988739271e165a01fd4451e4e3d4402e939901d245540219139288a3c9c0208f5120f200f402e810d053e09dc14290ef28b2042401f9235128e10ac1e29148821303a4a228f2700823d440868043053e0a14877827722aa454c89c90790b1200f47d982390f5647ac3f4884307ce16dc1e140e99ea251147938109008644e402090790b1200f4086867b01d209cc14f914921de3ecc13b825b0f561fa41f3842b1579010e32080b5288a3c9c7a8805d0c86130c0f4803f00862af20f8cae50b722bd2021c0b508fa010a0f4cf51288a3c9c02e80410c86130c8aa80b50c4e44e483c803d23fe48946f5847d008603e44a394591ae60d52021d44500821dac2f74041a88a3c9c086912d288a3c9c02188770081010e83c90cb288a4adc7934041a0f2095ca228f27008601047e582f500ed075e02684468397190400a93048377154c2c3419f897a16820ced03f21d644f44378fae832f00f45aa402d807600e401641959b760d120c1c7530e9a31420b3c0ff0489049e0938d0882a72a9c2d7414985921994166411b82360512006c43702a60524221800d260a42c48d782251ec1057e17a82f70a41054e21b84cf16b5052621b935f086e0fbc2ad91dd001e109c2679065001a4c7c9b7815f029246c41128f6282934dbc21b931f001a41941f7855b23ba003c21384cf02be217c233814902a63eec0bb9251075645aa0a9d36f086e4c7c006906507de156c8ee800f084e133c0af885f08ce15d4133870102a63ddc3e681772051054e9b78437263e003483283ef0ab647740078427099e)) (q (ReplayFast.packedGroup 6 0x4f0c07640518162476c02840b1837e0434058868f0ce20dac08040b1837e0054083836b030a001c8794051802a026c08789ed09d2041c33b812d021a01440b4829301623c2c94882f2816313a423f800d021a02d443580a58d9a0cc40a64051802a043c083825700e2368436689c306c2231406781a28093005412b8107021a01c41af86ee805705040838218801f1d3c03d8ad2801b003c006843f08fe005408680f100921acc7588d8f20da041c1b4836b06360b4c6ec802b00a23f4489088e9107a179c8834051864a02d407885b5044a032c75c82750b3a179c7aa402b864a147405a80f1216a3bbc7c885b50056032c09c82750bce429a024c00d087e00540838325001a10fc0288f13001a10fc0868e99014a003421f805101fa043c149800d001e10fc01f8379039e0e4436780b1020e0054086827500920d8418d902b1bb20ecc8e38b2d00aa05e2024c35f0cf204643978565061a441402440a5821e03f4083800d001e10fc00a847f00a200fc08680b506d20dac8368321064602940e78325074e0a4c13a828f068a1d84063831680a30434658400f801e0144063810725da003421f8a710105038e0b3871280a3003408392ed087e0054135400f8972041c97681a4801b4ca4007800d021a038c1b083371d320c6c0289311026e40ac59e4137821a02d4172809900f63d942db8b4680a3041c05a947120563a0402840e3801e0434071800d00be02d4169835f020e04dc74c8d3f050a09dc1498eb1064e097209bd10300be480a071c00f00be0434994836b20ca0292053c107016a0c9409b80b501e209d4149862d21fe23a2006c4f5001e0434832800d13ea12141098361021e038c30b80a711c61564548816706423e5a071c00f021a4ca4109836120ca017c12880e30bd60c6c78140e3801e27d499490650d9a084c0878485001a0d841288257066e384c08691bb01c6119c07881a906360dfc7548471244e231c157809905f601ec7ad425180be0fb490186e525863b62109c00f20ca27d402f8f9f034a12e2007c10d001e084c128825909d9094610d82931a7d084e134803f20ca4ca44e8400f821a363c276800d090a038c10991c10c4647741f7800f0022156c2ae8463021a086c0878285042248a455385071139084e12c9329016a13d48ee83ef10ce003c008855b0aba09441098dbe84b34ca4006848501c648a40b08aa70252199c27a84ab10ce11ec2838258867324fc2e8846118fe2212198c11f0f95022e045834a864f17840a7c07b013104de19380ca81c30cc409b8339053609dc070847f029e0794237847f001a0ef427684f513da135c267841b11663d3c62591db0a6e0d2c005839c829f04dc0f2829b01c21cb413b83bd0022005c530814e867310f421c836f09da27b4267800d02990cc621c8484826f10e427a8137090a10e427684cf08de312c45f414f829e1e240e7432b8b0607ea168c2d1007d04068ad81011e590c9e1d38ad309d62b7473188b1074d0c5601181f281db03b485b42f9800246f2168c2d1148e266c1a18a4285a30b444d0833913390b461a7833d14a909f65138075132909ce6cd81310266293a12eceef1ece460475c425b867600fa126c7a103f509261928ad68477160c55d419f833e01da117c02d1fc1080679f89451e8d075606b80f4836f0c0c52c4199a68a1f420c3c4ed007d05c613a829e828f0c0442d413d8d9a1d8202fc64100be2bba075c0010111017e00a80b516da02d400a80eb06d200840a3805f027a0cdc0e9817109ea37620b8ca37134e07542758a38827b0c7405a8f4b0c0103ae05a813d01d62eb405a813d01d60c746df805f06be051c05a89ed21821c9c398801b0422236c0da858d061a37a447740eb8bfa239202fc0b5063a04f46df83610646017c07589c480bf02d418e813d1b7e0d84191836b129605c400a80b5063a04f46df83610636051c4c281f305ce0a6c100836b0036008447185cb11be163419894731582271c02f89ec82e3051c04441678ace1b9c14c414783ca02d418e8015027a36fc14d80e10042180445790c1035a2fcc0e7817f020e06946fe816713d904f600a8617090904de2468125801601f208cc1c3036e1cb4092830c820b0d5c04c407982e201ec03c8940809301240a240fb802a04f2077c0c5017e242206fc00f002e080c38b40d3802a178a067c5d7125d023e9578d8e803b073c0918186802b005405a808f162e0074300892915c206b436084ef09a2242c6c4401d811e02d400a8b1708fe258c38581ad0e12006c0678837003a051c0b1401d8e8602d43568a9f11ce234400e8e1a819f023c05a8015162e258c385847f06b62042047c0cf0526005458b80d309d2023c05a80ef18da172407d820d24ae056c06f8761021e0cca069c015021a033c05a80ef18da041414980d2820b005406780fb162e023c05a80ef18da13bc56c86a7052634f492b84a9002e0fec19340fb821a005410d408f811e03be067842b0bd1033e05a8601002a033c3ad825a819f02d400a80cf115e043418e830f1e163b1413989ed029a189409393b48183069406040cf816a180400a88af063a033c0df8d03020e01c2067c95505da4d240444015819e041418e8015023204dc0cc8d6101f602d408c801501de033c082831d026e06646b089ed08fe364c56b82492576) (q (ReplayFast.packedGroup 6 0x22a407c8f96814f05548ba40a1839a21c204dc1e126b247e202ec0a700ba028464b809b0691029e51680a5888a00fa050c09b09de0b0401f409b813628b4012844516fa1a9c5c889af007d017604d901f0c821664050805d0e7e26ec01f405d80ba1d7c26140a1888a28b204dca2d088a0a54107803e81231904313818515d22b54125949515e900763b6801d0f3e154c3de407b86860c62028c24705aa01dc17a82df20c1007e00f801111f608fc1524027801a0a8a00ec2670e0208ea00ac31f2129003e01b86fa801b009c00a80b500f604f400e8293021e03f4007800d02460144242825f0f95014600a810f004e02d403d813d01fa00341998607066e11fc04c80b11c26526435a400d803a003c03d8361004e005405a813d0526043c07e800d08fe13b45538a0108ea0dfa006c015001e01ec633800d090a27b44778051011101ee00791db002a041c007810d016a02640588be31c2609bc02881a4802b043c07e801500f605fc0e7801d162e0a4c1bc906c80f7009c45f401580f600740838027002a003c006810d0122070404d80d912660284988844716360a72050c21b06d60d84361833481370434726800d00f604346de8091003a0a4c00a800f2622111c13d8f0b06d6253c7f881890a3d024600e8293021e03f4013800f001a04340e7809126220de42238b1b053a3c2a048c027001e043488b8f9680f741b400e800f262204340068b1b088e384c19b86d5037d00ce06c81f2804f003c019836b004e002c007875b002a1c4c3738023038900ce0078033037e0074003800f04dd010e19d87391a7a168c1a94033804e0074003800f0086476c019805500f5010e35386c104b5009e00a8714803b005400e8715004d0076013801d0016020c4f68043001e149404d81c4803b010c05a8091003a11fc562866d0fb2214405080551179028604880b50161026e1c088b68123010c0078a0a803b00740f4407b811201dc025c27313f5010e5e08099002a012c02180270eb6003c00a8089091e1c4c0b381f28097009c04d8043808602d45e14043801e06fc021807b03ba1d5400784eb13ee2492021c1dd176211fc2718bc4806747540058108804f003c01382990389009e083810f034605fc45f401d801e0daa00ac02700be007418e8015001e003408680b5214218048dc82930daa2b64276803300861b5c49d838880870cec19f8bdb167900ce02f80b5004e18040868118804f041c02f801d002a003c05a875b090a009c11c8043218200cc36a8cb5035a0b441598a708067005402f80b50b4a3442013c75b00be17c42fc801b17161694279401d802a017c050400f821a009c019800f00be00546c18d8e801f00cc05b801d04f6009c342836902420cdc0488681001e00340868107052643fc052804b0872054c43e80c10629012e22393191d31007601980b7004e048419b8685001e0b4c0e9801d08fe360c053401d820e02dc01380330d0a0da405b8091021a003402580330036009c09086810d0a03f4087829b003a13bc124401d8bbe05840ad8203003903064f680990262020a05bc02700661a140488e7d020e0302048c033021a0c1c6c78091004e00cc183800f036a0c14342810d09de48a43714091804e00cc18383050d0a003c08680911b1e11fc277851724522b5c1a480708163308402a8bc2814b0b4c05a80f109ea0eea019c0270066017c38a4091804e04346c7810109e900ce0198091014313d458b4091804e005438a40498bf228ba019c0a5004f12e4007c0270066041c06e80cf021a02d400a831d034e032c0078bdd15a500ce59d8049006641b2024c033004e0a6c4f681e5001a0c1c0a0800103460eb4306817f0406081c69a8c3f06d100ce05a8027021a000414d89ed060e050409f801b00be0794006859100660a2c38a83ad029a04f410382da8067009c086800101c205040f2846c805727841c982aa804f030c0d2810d01860034078802700560374019402b84ae0634169805f1eea03947498049016e00ac3bc824d211501267dc8aa5168500ae05b87790f420cac840802b1dc900ce013810d0186095c0c6800d225e3c748938fad01e200ae9b684ca804f012407e80c303ca0a4c0588027006613d4015813b0d9a4ed445981948067009c180800d021a02c4061899f03ca0a4c019886506d21aa40484033860e003414993210c3e18344f64027821a02c402480c303ca009c9488033007d02461d681f508d9009e086801b001a030c4cf80fd03ca0244149802b09da4ed445980a102fe4f049e48027090902c6024810d001a030c4cf8397016213d427693b502fe05ec00d810d2792256408cd311043502c600680c3072e2c5a024c049262210e48364049821a003422380490186079494880c303ca04341498015016a0c4c006844709de3dd421580fd04ae06340788119000e00ac3b08dbb12f21fdc058411989de07941b4815302c24ed43c6856d024d0406052805f1f3d029634282bb1599012600a81070092029496180cf819e03740c240cf81ba3c4a052c107021e0124274847f002a043436586cd0d8a0d7c19c80a504ae1bba052c9ed001a0434355847f021e03f405a88c102461f2c7b58293111d012607889ed031a13a423f80150856041c006810d016a04b47ba80dd009205a414980b10d960292058c0e52322) (ReplayFast.packedGroup 6 0x90200fc00d003d04ae00d812a82ff00340ea417b801a09f20bcc00d273505de00682a882e300347ce416d803609e20b5c00d06e105a600681b082cf006c5894059801a01620adc00d0465055e00d887882a7006c4a94079801a01e20a6c00d02d904fe00d8f4e81930034064413b80361f5207ac00d01e904e600685d8826f00341ae4131801a1072096c00d0379049600682c28247006c7754121801a24f208cc00d1291044e00d862e821f006c47b410d801a23c2084c00d126d041e006930c820300340ff40fd80361ba207cc00d163103de00d8d0c81e7006c22940f1801a4ae2068c01b01a1039600681e681c700344b240e1801a25a206ec00d1325036e006897a819b00344c840b5801a25fa054c00d130502560068488812300344b6404f801a256a01cc0e30531000e00180391e5e08c48f28f368073000c7578f0b1f2e017c79d804f1e16017c79d8f9700063abc00686270072030c784408f807a1bfc25d80a08007000c0478091037e3c72048c08f06d5000e1698002811f3c2c00d8ee51f2e000c16980eb03e60bec1718f3d1e2a1b24361865d06362054165869280af00341524039801a189c05685dd045a09d415240039dca3c2c7cb8003007209dc1428f09011e017c79d886f00ae3aba047c05f1e763cbc03ec03d014500e602f8f3b00fa003c772857d001a0e440478eaf24a21e74422924f1e660244321863b0e1a017c14d803904e9024602f80c302e1023e635808f00be3cec03e80571e19023e798805728bd01f602f82650936247a01cc0a921fd000e785805f1e76003c772857d1f2e3bdc00686270b5a16d406185091e1201f40478277051600e45a48095000602441eb80b51e660f4c1ea8f2f02ee3cc2001c05f1e7618ac314857d18ee06cc36d88e51e7a480c323800311b202d204ac00d0efa1f4c07983cb12bd0246327864d1e2a205c79a40399e16003c77b8f971dca15f431385b700be3cec314862b0b5a16d40478277001a030c03e8eaf1e12142401c835f0d2a3cc41ea80b5012a02443278f14816b170c0f588330f2e1e643d6800506550246007805f1e7618ac3148c77012a3c5432586550ca6024479e8f3503660ac4365868702ae1f4c4fe83cb170502561af8f0906020c0c0f98f3d11d60d9c3248f2f1e663cd44fa81ff27d2440c9c7409186be003c02f8f3b0c5618a463b864b0ca63cf40d986cb0d0e1f4c4fe83cb16d100e613b800d00be3cec31380c300fa3abc7848c7706d20c4418d8f15012200e4329864f036500e61eb8f33012e07cc01c8113046e07ea048c00d0efa1f4c07983cb12e5023e006805f01860c4c14f407d815a1774784817104ee21ba02bc9f51e6d0136016801b009a363c036807d0d12015c14d808f08fa1cc4068843b243202441028348811f01341fc86410d7a1d743868d8f00ba02d439d8329011e0c2202bc04d145a363a026c07d02aa1904016882713761a2414d827705a601347b7821b203e086c01686410c4e2b9c2568bdb033a41cc7c3907d08464152026c641005a02d418480770362265c785819101d900b63208ae703321b9c016804d0012001c17e824f1e25013605a8b190a92190406d804d0e2a02544fa8056812b190405a8b1901b601340668295005a2b9c372821b03ae082c50f809481b7190405a8b19019a0a54012802d0e2a4ee491a821b22c2082c0658bdb1636360c0df40d9804a0da2016c641005a0f34573402d804a0dac01086410e2a02d40cc82d31d1e0364063825700022c04a1c8371004a0cdc57386e5247a4d140568369066a07f48b0847b090a10ac05a8099005a25fc02a896c805b1904313807501e61dfc3c787a502d608a4016903f04010366320871515ce1b9c0cc82fd016a0dc4012801b05360dac1b4927b0841032e5d88be900aa032c19b8481024a1a9c566861311e64bca065c0cb09020152065c00d0eb2032c3538055066e11945be92f309da0e4c30d835713c9032e4bd81df1406286403a80c1a43a0f440d79314816f030405b8c00818327fc1ab8bb4816f01545da40a7801a123204ed089013a27d47c4409da3ca02b40d28fcf0105013e04e8037015a09940538231016e3c2480f9161009d02de01b83e30b86124c1aa8f3d1b7a0dbc78540a7815a09940fe8af304ea08b41428b0b001a260406a827f0f621e0c07b81d90131013e321863b07c62b041aa8f0b0b82170c7998f0910ea013c14283912425027600785770866132c83b87e10fca47bc422822520ae4c64142908316ce119c2f39085249e095c14d400f801e029c79c803b801a2232007c0a7007602b4067912f00be45ec122809d22ca1604006842b0b3e1fac3f28f970ef621144f680b722de0304065800f08fa179c87b40c1814e3ce403a8098816f00dc9ff85291081027606081f3007602b406c403b9f7e45d4067912f0076003404b81f313ea459425e89ec812f0004a36403b807645944fa9174807700ec136809d247602da01dc097007607ca04bc0cf225e000428b403ba1ee033c897805f22f645bc70e803b097a21c43f087e523e221146d1940109fe13f44a191eb012e16042e08c5710822b4440d860b0dfa036c3a481c710aa213c40392590f8e184414193ab0c9e07b206cc193034a020a067c0a71e01032e4ad827501870a1415140c1a3ca45d205bc26d001a)))) (q (q (ReplayFast.packedGroup 6 0x20c00b8349037e4134026837b0122033c012821d1f35021e0d3804e8103021c041407f80ba12e203ec3c90fb61e0c02a838b247202d2027caf10066013c04d8ae8805b12dc15c402584ae3a2c054401d984651dc05a4017802e02940108017804a007401681d7002e1904313803b00063d0c7b28f671dde00f413381f104da0dac78782d3014500b600b8337005a009403e847d013200cc02a8c25016a308c0b88747181101f601284f4803b27d474c801d002e000401293f31595007600b80d9002e020419080e5019100660018225001d005e012801708fa006401680ad024205bc05c817f13e1006600b847d015a00cc02a8c23016a01fc60440179cfa005c10d829b050a190401b8019049e04e200cc6410175005e6c789f5002e0a5401680ad0032120423e812102de02e407a817f02b603545834019802e190410d916119760e0c56d826d122e189c110822300fa3d1200bc0b1002e086c8b0826d04ae007410d8f0b002e0a5401685b10d1e0834a27802d006601547fa401784360a5400b873d24ae0bfc0da40179e16086c2d380bd002e00642a38106817b01141058103017e25d46f18022803b257401780370c82189c17680f3003a41fc5b2907320aa41c438080bc803b189c07b913f003a449a07bceab20a103ce89e907d1b6a4142074c05502e1035606b80d5161e2c3441689be81bb015c3928026814b017407f40a1806e01960529272807f1bfc17d8064806f00dc78f803f03963caa01fcee30142037475685dd17b23cb401f807710321e7442280e902163c1a074c5dd17b2050c01f80771e5a03747568583050a000c15b870103223c8c1b683c6807f00dc78f91e5007d037601b8f1f016327d401f40a1806e3c7c2c78cb7007d019625f80dc806f00dc0378f2a806f0f8c01b8ee304c2000c133870500ca02844768f070c4e0ffc10d406581623b8c0018267008a0f8c25d84af00ca3cb401f8f250436224c08f8bdb0a8e47a481f40b187c63b8c0588267000502c67718f1f00ee12f407483d880cb3c7c058821b097a12bc03b803f1e4a01146c9865b022e066c99d88a500c903a617a800281633c7c25d8f2c806f086c2ee80370c4e003413a8056806f177475682971e3e3b8c0588f07006e160498c800301d2152c2f292470dea153c7968f2917b6131c81f86b3122103a678f88490fd22f6c32840b1806e160407b8a2501460634169813501d10246578852715ed01960938065027d01ce11290d880c3002c36a40339782024404c8255178a2f040088ffd13d90046079800b8016055c04a400b8022055c342800b0066029a008c06f0eb61c4c037815702a619f4341875b0dce0184008807310d2015c089868310d201bc2a081531d3101ce06886e7081e02c403980570a82044a008c01123a10186946868301a21b940a6815702a604bc342800b0eb6039401383610b8a02bc03041578c82002c3ad83cd0e25054e0aa80210d0a01bc33e8683268a28ea0a6c68500160222097c12f0eb601bc389412f8d0a04bc5a88685025e002c52686e50a362d3a097c6e70d0a002c097815314e504be00586e517ae002c09787c70fa6074c1a683c8825f1a1400581570dce1a14005812f011205b2097c68500161a0c06886e50dce1b6c398875b02a604bc19b87de825f02240f9812f06ee05340b08a5713b904be4f3812f14c5058615382d924520cbc0c382090066130a0abcbd1152e02240fb8a1682a70e341d18a62829b05cc9ba8a94827703144cf411783720722089c709267d03de131811681e701bc38a40dd8b06494416792fa81a72c34a2540af840a009a054c08315ea02bc054406f8c82034c053401b8c42006a021c09d210100e635280f680671b1c3658439006600e40218693029a227a021c67d02260cec137403980661b0436386cb09d200e433e802708fa089c4eb8162807302243498dd100de227c02180768067022436386cb087e13a42af858b0d0600e403781f300660ec444184a501b501be084804b091e01bc140882b25e601543c082eb081205941b94039958a13a406e804b01e60a5401c81c481e7123c08489a919064bcc150882b05320b241758781015a514c1b940dd8066037401c81f281bb08f463a82d681b74a640cf82230659030e501807501b502ae145802680cf019c34280ab09dd02c6747815680cf008405593f30d021a24183802d00be029c04a848b088e03cc20780d1211e176c4f6827118d2019c98c8168815700b402b816101860c0c3408689060e017c1f280c5017e09b4058880d025602ac20d841f24be03448478e8f0bb502ae05584e68163058405f80c5005a030c02f86850d021a24183866b015a0cdc0938b011d1e4d140d081d1004e0da409b82050406034409d81530e8a1eec02a80b100a603c449a80dc805f065c017822e82c3030c11a8189281a0c0c34286810d1200b401381950bbe05840728289040a2294086908f0316064c156419581861a141b4419388b202520c4c0c306060622061c0c3005a017c0c4816b0cba503411a82cd04da4a4c0e1831b1d1e04da0c4c6e7070a4e243c340c3805a030c013416d891e29cc0f9406180c2508c0b4c225042e28ca061c36101865034716816106ca319ca098a4502d9030e02f800b02d20d9200dc01b0c39003600680c2812f003404b4185801a) (ReplayFast.packedGroup 6 0xfc01380770156043c144816716be13bc048844912ee029200cc01900160024006809b04e900e6005800900ba03740588083006600441af826d007e01b40fe869501ce000409d80bf27b60c3401c866b009a006422380b7017a0e4c5ae89e501c201ec5cb40e780da4ba400c8b1b171902c600580dd01620004004803f061a0064033826d01bf4f6c01980991f063fd2058c00b0012037400c809b81be019c029c66b0066074c058809b00a630aa06fc009007e145c18640dd80ba002c12b8275001a0364038d03f00e50176005805d001201c401f800127e60c3203bd04f004d01c60238009007e03e49f980f30619017613a806d0083003474c400b80ba006402082d301d609d4019802706d60e341d2823d00162e8a02ec03f00ba08947ff4035844201da009c06d0446089401b400380da053c00182d30d663aa4781803524a21e7442280130d963a62009c06d1e06007400981bb24e90126340804900e1022e036800305d200da03bc2dd2221017601f806d00060bd416e8ec6808300fc17b805c807f010432e803f00ed010601f804101ce00fc004815f003101de020911900164d1a01fc07706060c0401f8057004e01044fa80831596440c0458e4701b7281c8df408b804e498408091c100c1020e0368e9880ef00fc020805727e601b4020821b008e0a44040405f825a01da01fc05700da022c180830300be031c00e80831e0600fc754408b804e0104045806d04362c7c2a080591bf9022e0138041061e01b458f8059265101de0018a65006d0106060805700ee022c020401980da0062045c00900be009c036836106363e5c17a81f9010604741fe82f9058d020e036808280ef015c020806d060201dc01383030116023635589ec811704a47c6872527d101de02082d306020c0c18d807301b20e1c828404180ae009c0458077023a01bc04683fd047a09d402091bc811b0024019806d069a00dc78582f70221022e06e808b060a0b4c013806d011a2c7c48680df121a035c06d905081bf01b40a1869501ae053c6638bdb044603a44f9408d804e01b40a182030116035c58f82bf060a0b4c1ec808d01be059c0c78274811b01b40138b1f02863c2c06c820505160a2415e865d060a023407d80e5097222740248071120a036a046cd830119022e04580dd80da363a045c30f05a6037403680f70cce022a07bc06d01ae022c25d93cb18aa40fa06ec2d307b2035a039c0dd042e01ca06ec06d1df9020e06e8225145501de0368009010601dc17a8f0a81af01b406b40f3823626cc09f40cd819a1fb206fc30f02d60142053c5410429020e174808280db49cc220815501be463c03680a681bf037c16992730856030481f40a78446029a06fc00900da037c17480a681bf1554004806d03e60bbc053c0210141006e19b8033004e029c1ac835706821ce400d80df13bd01ee1a1807b0f86524a074c4b71ebd03767f58ff7042e3b5a061c05502f5007e00f8026804b009c2a08056802700947cb400781ba02240098057004e001c06180b900020dbc07d8445001209d42a08287047a051c1704013804e030c0038089088a03cc34786c11b3a19dc64280e90026040c9c040e980ae111407440f38012030c02b84450112444c08e80e8808309b40b381490082037a074cb1f0436151c02c400780ae03a4003808881d300441b540c3a0ca49cc00480f70186017c444871501e603a2061d27300de03dc00482f108ca030a07bd27300120dbc27a800b00660e0c05e83a51e1503d658f802681e702f41d2803281d300ec00140c38e2a00dc1a38bdb0185038e93f821081bb10e403e40cb8196020206cc42b00f9035e285919081ab09b4069ceb500c103461b58057018e2c2456540cf82fa1c9492940cd82b205740b38e008197434402840c995960c3a063c541004d02ee18591130011020e17781f280a30c24028800881030bb41878009801200441f6400996921efc05d808301022cb414088310fba078c1f68b2d00222d240048aa881771494040c081066e031a040c0e301022cb43ab89cf00ea02ea063cb2d139e038c82f80750141030612b8056810b01d404240bd980a286402a8bb88177076c06040b596d602d200bc01701b902ae00b80aa815f005c057400d802e003205bc017016d007e00b801e8173005c09e40b5802e2762058c017030502a600b89a8814f005c09b40a5802e04c2051c0170cd9027e00b87928137005c8574095802e299a048c0170ec1021e00b8a22810b005c0664081802e2d5a013c017004d015e00b805680ff031c0bc407d802e029a038c0d10bb6423a030c0170129017616e814a804b0094781404f89461344466404d810a3152012c701003b3bd44f5809e802f026400b8337006603a40198ac50132005c19b801d06d6015403e8b45074a0044612401d8066026400b8337004a0d7c02a801d184602d423e8aeb0195009600b8033158a026419b8369002201545bb81511849005e00b8033013200940748036804b0414019401d981202d461180d706b2007200bc05d24e611f4222806d002e0a54019802500c20b0402680b501a63092026c0830a4e049404d8c0a804b00cc02e806506b2020200bc02524e611f4222806d002e0b04043402585360a14939847d00da005c0128071009d00969398445004a018403f402580ba)) (q (ReplayFast.packedGroup 5 0x24009800501aa09d438d823f034a050409f821900d500160098f97004e015c0198337000a004416b87251bae02541508118800b000c00480131e06009c0058ac504ee015c01980c1066e028c3eb87a5002a09b44fa83c11eea3f040f785c307a6003c014802f000a00c48f08301060e1eb477882291e2e166c3cb400f800600240098f0300ae005413683c1001627d47e08f97004e10ac13b80c1078a231c007805704da0da415e839e802b009c005800900263e5c02b8275047a003e00781b70e29004e013800b00ae00242a089f50026000400a86cb09d200744f64015804e015c0048541018a02fc000800b05160a241b4807701a2043c18d83230256019c05c84ef014a013c04940138016009c02b85410512039400986cb0022247400c4013804e039402b854105122474001833703fa00cc013800b158a028c3eb87a504560da40578289021a015c004854113ea0a2c0068acb00263d2c02489052532015405a401380060cdc0fe8033158a028c3eb87a5045608a41b4831b06220394005802700ae15044fa80ad05160a2405c8333002a004c00b88bb253202d200ac003008607cc8318015210e13dc016401d861a12a4355401989d2009c07280b905120a2c21f8825011900564d2807502ed002e02b80210082002c74c4013802600ca005c0270512002c13a8045000203944e4400b8082002a009c12d023224d404a400f800604b404f8ef08017000c004800b001e004c00a8eef0006009c551835f060609d40338277005e326412b8019017e007434a8fc120860f0475a83c50dda231a00ec4470075006609682c525d200ea00ac0090016004c181827500ce037c029400f8016163c129400b801e000c004800b004e00541868079088e4984069401380064222005c0090016003e0018eee801709d40058011016601fc064801e8017000c0138275008e0274186800b001e440c9c7806101b63ad2007c0c91d31002ea03812d19d2090c8818368800701bc0058003007e004c0458035001d002e02b80090032000c0368f0b0436007402d806d0006004c10d8c6b08d6002c06092ed01ae05d43d08779007a3c2c01f80ed04ea133487f903f085e3d5a00ec03f0a820a14144804505fe03e41a880228033000c01f80508017000c01f80ba8007015c036800b001200e400c86cb00ba0074781800304da27d41e0808f00e5000e00482570006013202ec03f0d960c34008835f018e02ac5848045012e041c47180f923c2048c1dc80e2803300e4005801901b2013612b80710356002401f91e50619006601c800b0012003413a89f5007e01b400c800102760c3403380bf0002) (q (ReplayFast.packedGroup 4 0x1407d8011000200cc10d80f51e16003c063800305fe011402f801b003a0512001c0fb00023c2c01980050022000c8e983a501860282001c0fb00020144002800309d212a410d80c713ea02ac0078f0b0066004425c80bf018a007c0528027002a00ac02a8ba4800703ec0008f0b00660014008928d000600241d283a313c6005c4d5400981f60004040821b018e3c2c01980050022004c4fe869500d2008400c805e800b03ec0024007800e0022013c0cf004d0096053802680470334004402181de002200fc027022a002200ec1810011006e16987fe8007000c0314019a89e002200bce47004d0056001929880271a1c004400f8512009a005c23d004d001600080051cfa0192003c2b5088a009c02c88730b321524146801a800b39f40008ac5006600dc051805501e20f3c0428086800301f4010800b000a000400782d3000e0052007c0030872001416980070156097c013836118ce0dac4718a310b2203f4a18884b13d9002e21f80019d32003c00980010015005600b89ed02660262009c0251d31003e009800505a6001c0078337002a005e0018ec11fb2087c7f540158096042405482a1091d004e74c800f800a003c16983610636319c169800705cd003e00282d30112002e00282d319de40ca002c00b02aa01f402b80270016) (ReplayFast.packedGroup 1 0x2b807d01f60004001806523a603ec00080050006111436a8065002200cc0038185056a09b4005800d004a032c0118a648007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31800 : (runProg 6 (evenMask 217) (s31800,get4 s31800 0) p31800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7106,(R u1 Z4 1)⟩,⟨Z934,(R Z5019 u76 76),Z934,Z934⟩,⟨Z1785,(R Z5783 u112 112),Z1785,Z1785⟩,⟨(R Z2803 u102 102),(R Z6476 u44 44),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z189 u76 76),Z3978,(R (R Z7238 u82 82) u94 94),(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),(R (R Z5157 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2066 104),Z5991,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2998,Z6668,Z2998,Z2998⟩⟩,⟨⟨(R u104 Z392 104),(R Z4550 u96 96),(R Z7458 u116 116),(R u104 Z392 104)⟩,⟨Z1317,Z5419,Z1317,Z1317⟩,⟨Z2313,Z6106,Z2313,Z2313⟩,⟨Z3195,(R Z6776 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4873 u38 38) u102 102),(R Z7736 u44 44),(R u79 Z656 79)⟩,⟨Z1493,(R Z5643 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6234,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z6901 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7134 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),(R Z5050 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1812,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1812,Z1812⟩,⟨(R u127 Z2850 127),(R (R Z6523 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u76 76),(R Z7263 u82 82),(R u65 Z232 65)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5189 u112 112),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2121,Z6023,Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6710,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4621 u106 106),(R (R Z7624 u44 44) u116 116),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5523 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u46 Z2358 46),Z6147,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3242 63),Z6820,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4910 u76 76) u96 96),(R Z7803 u44 44),(R (R Z720 u94 94) u110 110)⟩,⟨Z1511,(R (R Z5678 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2632 113),(R Z6276 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7175 u82 82),(R u65 Z63 65)⟩,⟨Z1053,Z5094,Z1053,Z1053⟩,⟨(R u104 Z1857 104),(R (R Z5847 u106 106) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6562,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z284,Z4266,(R Z7296 u94 94),Z284⟩,⟨Z1265,Z5353,Z1265,Z1265⟩,⟨Z2156,Z6044,Z2156,Z2156⟩,⟨Z3100,(R Z6731 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z502,(R (R Z4744 u76 76) u106 106),(R Z7655 u44 44),Z502⟩,⟨(R u20 Z1399 20),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6842,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4959 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6331 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3569,(R Z6990 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R Z7215 u82 82),(R u65 Z126 65)⟩,⟨Z1085,Z5130,Z1085,Z1085⟩,⟨(R Z1920 u102 102),Z5960,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4454 u112 112),(R Z7390 u44 44),(R u79 Z334 79)⟩,⟨Z1295,(R Z5371 u96 96),Z1295,Z1295⟩,⟨Z2237,Z6072,Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z6751 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4817 u38 38) u102 102),(R Z7691 u94 94),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5591 u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6204 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6872,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4990 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5751 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z6440 u116 116),Z2768,Z2768⟩,⟨Z3632,(R Z7043 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R Z7113 u44 44),(R u1 Z9 1)⟩,⟨Z963,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z963,Z963⟩,⟨Z1789,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1789,Z1789⟩,⟨(R u63 Z2808 63),Z6490,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4034 u112 112),(R (R (R Z7243 u44 44) u82 82) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5996,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3009,(R (R Z6679 u44 44) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z396 88),Z4587,(R Z7481 u44 44),(R u88 Z396 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5477 u38 38) u102 102) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2340,Z6118,Z2340,Z2340⟩,⟨Z3208,(R Z6782 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4885 u106 106) u112 112),(R Z7754 u44 44),(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),(R (R Z5656 u96 96) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),Z6248,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R (R Z6906 u82 82) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7146,Z35⟩,⟨(R (R u20 Z991 20) u24 24),Z5074,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1817,(R (R Z5815 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2860,Z6535,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R (R Z7269 u82 82) u116 116),(R u65 Z239 65)⟩,⟨Z1236,Z5327,Z1236,Z1236⟩,⟨(R Z2133 u106 106),Z6028,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6715,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4670 u106 106),(R Z7635 u94 94),(R u65 Z452 65)⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨(R u46 Z2367 46),(R Z6158 u116 116),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3249 127),(R Z6826 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4918 u76 76),(R (R Z7834 u44 44) u116 116),(R u15 Z727 15)⟩,⟨Z1515,(R Z5703 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z6943 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R Z7180 u82 82),(R u65 Z70 65)⟩,⟨Z1064,Z5105,Z1064,Z1064⟩,⟨Z1871,(R Z5864 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6571,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4282,Z7333,(R Z295 u102 102)⟩,⟨Z1282,Z5358,Z1282,Z1282⟩,⟨(R Z2211 u44 44),Z6054,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3110,Z6736,Z3110,Z3110⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4756,(R Z7662 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R (R Z5557 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2509 49),(R Z6187 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6847,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),(R (R Z5728 u96 96) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6340 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7006 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R (R Z7222 u44 44) u82 82),(R u65 Z130 65)⟩,⟨Z1095,Z5136,Z1095,Z1095⟩,⟨Z1990,Z5966,Z1990,Z1990⟩,⟨Z2961,(R Z6618 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R Z4486 u106 106),(R Z7423 u94 94),(R u79 Z343 79)⟩,⟨Z1299,(R (R Z5382 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2276,(R Z6084 u44 44),Z2276,Z2276⟩,⟨(R u127 Z3162 127),(R Z6755 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4839,(R (R Z7702 u94 94) u116 116),(R Z588 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5598 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2532 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,(R Z6877 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z811,(R (R Z4998 u76 76) u112 112),Z811,Z811⟩,⟨Z1736,(R (R (R Z5757 u38 38) u102 102) u112 112),Z1736,Z1736⟩,⟨(R Z2778 u38 38),(R Z6450 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3639,(R (R Z7048 u44 44) u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7122 u94 94),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5032 u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1798,(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z6503 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4070 u76 76),(R Z7248 u82 82),(R u1 Z206 1)⟩,⟨Z1181,Z5166,Z1181,Z1181⟩,⟨Z2084,Z6008,Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z6687 u44 44),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4598 u38 38) u102 102),(R Z7575 u116 116),Z406⟩,⟨Z1341,(R (R Z5490 u106 106) u112 112),Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R Z6128 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6790 u116 116),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z688,(R Z4898 u112 112),(R Z7761 u44 44),Z688⟩,⟨Z1503,(R Z5661 u96 96),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u116 116),Z6255,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3437,(R (R Z6912 u44 44) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7160 u116 116),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z5079 u38 38) u102 102),Z1037,Z1037⟩,⟨Z1828,(R Z5824 u112 112),Z1828,Z1828⟩,⟨(R (R Z2883 u24 24) u40 40),Z6540,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z268,(R Z4162 u106 106),(R Z7281 u82 82),Z268⟩,⟨Z1248,(R (R Z5331 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u46 Z2142 46),(R Z6034 u82 82),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3063 127),Z6721,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4706,(R Z7641 u94 94),Z472⟩,⟨Z1390,(R (R Z5538 u96 96) u112 112),Z1390,Z1390⟩,⟨(R u46 (R Z2372 u38 38) 46),Z6163,(R u46 (R Z2372 u38 38) 46),(R u46 (R Z2372 u38 38) 46)⟩,⟨(R u127 Z3253 127),(R Z6830 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4941 u76 76) u96 96),(R Z7841 u116 116),(R u15 Z737 15)⟩,⟨Z1519,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1519,Z1519⟩,⟨(R u20 Z2657 20),Z6300,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3542,Z6973,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R Z7186 u82 82),(R u1 Z92 1)⟩,⟨Z1072,Z5112,Z1072,Z1072⟩,⟨(R Z1893 u38 38),Z5872,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6584 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4334 u38 38) u102 102),(R (R Z7348 u44 44) u94 94),(R Z299 u102 102)⟩,⟨Z1287,Z5362,Z1287,Z1287⟩,⟨Z2218,(R Z6060 u94 94),Z2218,Z2218⟩,⟨(R Z3119 u116 116),Z6740,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4763,Z7677,(R u15 Z518 15)⟩,⟨Z1407,(R (R Z5568 u106 106) u112 112),Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R Z6194 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6855,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R Z4976 u76 76),Z758,Z758⟩,⟨(R Z1631 u24 24),(R (R (R Z5734 u96 96) u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R (R Z7028 u44 44) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z150,Z3875,(R (R Z7227 u82 82) u94 94),Z150⟩,⟨Z1112,(R Z5140 u96 96),Z1112,Z1112⟩,⟨(R u104 Z2006 104),Z5982,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2981,Z6624,Z2981,Z2981⟩⟩,⟨⟨Z353,Z4510,(R Z7431 u116 116),Z353⟩,⟨Z1303,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1303,Z1303⟩,⟨(R (R Z2292 u76 76) u106 106),Z6094,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z4855 u96 96) u112 112),(R (R Z7718 u44 44) u94 94),Z618⟩,⟨Z1456,(R Z5607 u96 96),Z1456,Z1456⟩,⟨(R u113 Z2536 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6884 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5004 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5761 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2788,Z6456,Z2788,Z2788⟩,⟨Z3645,(R Z7057 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7127 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R (R Z5039 u76 76) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1808,(R (R Z5802 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u127 Z2841 127),(R (R Z6515 u44 44) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7255 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1224 88),(R Z5175 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2105,(R Z6018 u116 116),Z2105,Z2105⟩,⟨(R u63 Z3024 63),(R Z6704 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4610 u38 38) u102 102),(R Z7587 u94 94),(R u65 Z434 65)⟩,⟨Z1366,(R Z5514 u106 106),Z1366,Z1366⟩,⟨(R u46 Z2351 46),Z6135,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3233 63),(R Z6813 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R Z4906 u76 76),(R (R Z7788 u44 44) u116 116),Z702⟩,⟨Z1507,Z5671,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6264,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R Z7166 u44 44),(R u1 Z43 1)⟩,⟨Z1046,Z5086,Z1046,Z1046⟩,⟨(R u104 Z1849 104),(R (R Z5839 u106 106) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u88 Z2889 88),(R Z6552 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z272 u38 38),Z4182,(R (R Z7286 u44 44) u82 82),(R Z272 u38 38)⟩,⟨Z1259,Z5339,Z1259,Z1259⟩,⟨Z2146,Z6039,Z2146,Z2146⟩,⟨Z3086,(R Z6726 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z483,(R Z4735 u76 76),(R Z7647 u44 44),Z483⟩,⟨Z1395,(R (R Z5542 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4949 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,(R Z5716 u96 96),Z1553,Z1553⟩,⟨(R u20 Z2667 20),Z6312,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3559,(R Z6982 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7193 u82 82),(R u65 Z115 65)⟩,⟨Z1081,Z5126,Z1081,Z1081⟩,⟨Z1911,(R Z5942 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6594,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4419,(R Z7359 u116 116),(R u15 Z317 15)⟩,⟨Z1291,(R (R Z5366 u96 96) u106 106),Z1291,Z1291⟩,⟨Z2229,Z6067,Z2229,Z2229⟩,⟨(R Z3123 u116 116),Z6746,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4789,(R Z7685 u116 116),(R u79 Z550 79)⟩,⟨(R u20 Z1412 20),(R Z5583 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2524 49),(R Z6199 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6861,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4980 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5747 u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6430 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7037 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3883,(R (R Z7233 u44 44) u82 82),(R u20 Z160 20)⟩,⟨Z1141,(R Z5146 u96 96),Z1141,Z1141⟩,⟨Z2016,(R Z5986 u94 94),Z2016,Z2016⟩,⟨Z2989,(R Z6662 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4538 u96 96) u112 112),(R Z7442 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5399 u106 106) u112 112),Z1307,Z1307⟩,⟨(R u46 Z2300 46),Z6100,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u46 Z3183 46),Z6767,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R (R Z7726 u44 44) u94 94),(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5624 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z6228 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z6896 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5011 u76 76) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1770,(R (R Z5770 u106 106) u112 112),Z1770,Z1770⟩,⟨Z2797,Z6472,Z2797,Z2797⟩,⟨Z3663,(R Z7096 u94 94),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7107 u94 94),(R u1 Z5 1)⟩,⟨Z960,(R Z5020 u76 76),Z960,Z960⟩,⟨Z1786,(R Z5784 u112 112),Z1786,Z1786⟩,⟨(R Z2804 u102 102),(R Z6482 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z190 u84 84),Z4002,(R (R Z7239 u82 82) u94 94),(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2075 104),Z5992,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3002,Z6670,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z393 88),(R Z4562 u106 106),Z7459,(R u88 Z393 88)⟩,⟨Z1318,Z5421,Z1318,Z1318⟩,⟨Z2321,Z6108,Z2321,Z2321⟩,⟨(R u46 Z3196 46),Z6777,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4874 u38 38) u102 102),Z7739,(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),(R Z5653 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),Z6242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z6902 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,Z7136,(R u65 Z30 65)⟩,⟨(R u20 Z985 20),(R (R Z5051 u76 76) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1813,(R (R (R Z5812 u38 38) u102 102) u112 112),Z1813,Z1813⟩,⟨(R u127 Z2852 127),(R (R Z6524 u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4126,(R Z7264 u82 82),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5191,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2122,Z6024,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R Z7626 u44 44),(R u65 Z447 65)⟩,⟨Z1376,(R Z5525 u106 106),Z1376,Z1376⟩,⟨(R u46 Z2360 46),Z6148,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3244 63),Z6821,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z7805 u116 116),(R (R Z721 u94 94) u110 110)⟩,⟨Z1512,(R (R Z5679 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2633 113),(R Z6282 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z6935 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R Z7176 u82 82),(R u65 Z65 65)⟩,⟨Z1057,Z5102,Z1057,Z1057⟩,⟨Z1859,(R (R Z5848 u106 106) u112 112),Z1859,Z1859⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6563,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z287,Z4267,(R Z7304 u116 116),Z287⟩,⟨Z1267,(R (R Z5354 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3101,Z6732,Z3101,Z3101⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4747 u76 76) u112 112),(R Z7657 u116 116),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z5554 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6843 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4966 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6332 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z6992,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R Z7216 u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z1086,(R Z5131 u106 106),Z1086,Z1086⟩,⟨(R Z1922 u102 102),(R Z5962 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),Z6608,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4466,(R Z7391 u44 44),(R u79 Z335 79)⟩,⟨Z1296,(R Z5372 u96 96),Z1296,Z1296⟩,⟨Z2238,Z6079,Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z6752 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4819 u106 106),(R (R Z7692 u44 44) u94 94),(R Z562 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5594 u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6210 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6873,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4991 u76 76) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R Z5752 u96 96),Z1712,Z1712⟩,⟨Z2775,Z6444,Z2775,Z2775⟩,⟨Z3633,(R Z7044 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7115 u116 116),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R (R Z5795 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z6495 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z4046,(R (R (R Z7245 u82 82) u94 94) u116 116),Z194⟩,⟨(R u88 Z1162 88),(R (R Z5162 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5998,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z3012 u106 106),(R (R Z6680 u44 44) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7486 u116 116),(R u104 Z397 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5478 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨Z3214,Z6783,Z3214,Z3214⟩⟩,⟨⟨Z669,(R Z4888 u106 106),(R Z7756 u116 116),Z669⟩,⟨Z1499,(R Z5658 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6250 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,(R Z6907 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7147 u44 44),(R u1 Z36 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z5076,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1818,(R (R Z5816 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨Z244,(R Z4146 u96 96),(R Z7271 u82 82),Z244⟩,⟨Z1239,Z5328,Z1239,Z1239⟩,⟨(R Z2134 u106 106),Z6030,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6716,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4674,(R Z7637 u94 94),Z455⟩,⟨Z1387,(R Z5532 u96 96),Z1387,Z1387⟩,⟨(R u46 (R Z2369 u38 38) 46),(R Z6159 u116 116),(R u46 (R Z2369 u38 38) 46),(R u46 (R Z2369 u38 38) 46)⟩,⟨(R u127 Z3250 127),Z6827,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4920 u76 76),(R Z7835 u44 44),(R u15 Z728 15)⟩,⟨Z1516,(R Z5704 u112 112),Z1516,Z1516⟩,⟨(R Z2645 u116 116),Z6288,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,Z6944,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3817,(R Z7182 u82 82),(R Z87 u82 82)⟩,⟨Z1065,(R (R Z5106 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1885,(R Z5865 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z6572,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4290,(R Z7338 u44 44),(R Z296 u102 102)⟩,⟨Z1283,(R Z5359 u112 112),Z1283,Z1283⟩,⟨(R Z2212 u44 44),Z6056,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3113,(R Z6737 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R Z510 u106 106),(R Z4757 u96 96),(R Z7664 u116 116),(R Z510 u106 106)⟩,⟨Z1404,(R (R Z5558 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R Z6188 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6851 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4972 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),(R Z5730 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),Z6344,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3598,Z7007,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R (R Z7224 u82 82) u116 116),Z139⟩,⟨Z1096,Z5137,Z1096,Z1096⟩,⟨(R Z2001 u40 40),Z5968,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z6619 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4490,Z7424,(R u79 Z344 79)⟩,⟨Z1300,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6090 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),(R Z6756 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4848,(R Z7706 u94 94),(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R Z6881 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5758 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6452 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3641,(R (R Z7050 u82 82) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R (R Z7123 u44 44) u94 94),(R u65 Z21 65)⟩,⟨Z969,(R Z5034 u76 76),Z969,Z969⟩,⟨Z1799,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1799,Z1799⟩,⟨(R u127 Z2834 127),(R Z6504 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4074 u76 76),(R Z7251 u82 82),(R u1 Z207 1)⟩,⟨(R u88 Z1211 88),(R Z5172 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2095,(R Z6010 u44 44),Z2095,Z2095⟩,⟨(R Z3016 u106 106),(R Z6688 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4604 u38 38) u102 102),Z7577,(R u1 Z414 1)⟩,⟨Z1343,(R Z5499 u112 112),Z1343,Z1343⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3227 u94 94) u110 110),Z6791,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4899 u112 112),(R Z7762 u44 44),(R u46 Z689 46)⟩,⟨Z1504,(R Z5662 u96 96),Z1504,Z1504⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3460,(R (R Z6914 u82 82) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7162,(R u1 Z40 1)⟩,⟨Z1038,Z5080,Z1038,Z1038⟩,⟨Z1834,(R Z5828 u112 112),Z1834,Z1834⟩,⟨(R (R Z2884 u24 24) u40 40),Z6547,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z4170,(R Z7282 u82 82),(R Z269 u38 38)⟩,⟨Z1251,(R Z5333 u106 106),Z1251,Z1251⟩,⟨(R u46 Z2143 46),(R Z6035 u82 82),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3071,Z6722,Z3071,Z3071⟩⟩,⟨⟨Z475,(R Z4710 u112 112),(R Z7642 u94 94),Z475⟩,⟨Z1392,(R Z5539 u96 96),Z1392,Z1392⟩,⟨(R u46 (R Z2373 u38 38) 46),Z6164,(R u46 (R Z2373 u38 38) 46),(R u46 (R Z2373 u38 38) 46)⟩,⟨(R u127 Z3254 127),(R Z6831 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4942 u76 76),(R (R Z7846 u44 44) u116 116),(R u15 Z739 15)⟩,⟨Z1520,(R (R Z5710 u96 96) u106 106),Z1520,Z1520⟩,⟨Z2664,(R Z6308 u94 94),Z2664,Z2664⟩,⟨Z3543,(R Z6977 u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7187 u82 82),(R u1 Z101 1)⟩,⟨Z1074,Z5114,Z1074,Z1074⟩,⟨(R Z1894 u38 38),Z5882,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6590 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4374,(R (R Z7350 u94 94) u116 116),(R u15 Z302 15)⟩,⟨Z1288,(R Z5363 u96 96),Z1288,Z1288⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨Z3120,Z6742,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z519 15),(R Z4764 u112 112),(R (R Z7679 u44 44) u116 116),(R u15 Z519 15)⟩,⟨(R u20 Z1408 20),(R Z5569 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2518 49),(R Z6195 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z6857,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4977 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5736 u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6411,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7029 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3880,(R Z7228 u82 82),(R u20 Z155 20)⟩,⟨(R u88 Z1118 88),(R (R Z5141 u96 96) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 Z2007 104),Z5983,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2984,Z6628,Z2984,Z2984⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4518 u38 38) u96 96) u102 102),Z7432,(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5387 u38 38) u102 102),Z1304,Z1304⟩,⟨(R (R Z2293 u76 76) u112 112),Z6095,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3175,(R Z6762 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R Z4857 u96 96),(R (R Z7720 u94 94) u116 116),(R u15 Z621 15)⟩,⟨Z1464,Z5616,Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z6889,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1761 u102 102),Z5763,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2790,Z6459,Z2790,Z2790⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,Z7128,(R u65 Z26 65)⟩,⟨(R u20 Z978 20),(R (R Z5041 u76 76) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1809,(R (R (R Z5803 u38 38) u102 102) u112 112),Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R (R Z6516 u44 44) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4106 u76 76) u112 112),(R Z7256 u82 82),(R u65 Z225 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5177 u106 106),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2107,(R Z6019 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z6706 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4614 u38 38) u102 102),(R Z7592 u44 44),(R u65 Z437 65)⟩,⟨Z1369,Z5519,Z1369,Z1369⟩,⟨(R u46 Z2352 46),Z6136,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3234 63),Z6817,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4907 u76 76),(R Z7790 u44 44),Z708⟩,⟨Z1508,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z6921 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7170 u116 116),(R u1 Z44 1)⟩,⟨Z1048,Z5087,Z1048,Z1048⟩,⟨(R u104 Z1851 104),(R Z5842 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6558 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z273 u38 38),Z4186,(R (R Z7290 u82 82) u116 116),(R Z273 u38 38)⟩,⟨Z1260,Z5340,Z1260,Z1260⟩,⟨(R u46 Z2153 46),Z6040,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3093,(R Z6728 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z484,(R Z4737 u76 76),(R Z7649 u116 116),Z484⟩,⟨(R u20 Z1396 20),Z5546,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6171 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6837 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4950 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2668,Z6314,Z2668,Z2668⟩,⟨Z3560,(R Z6986 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R (R Z7197 u44 44) u82 82),(R u65 Z116 65)⟩,⟨Z1082,(R Z5127 u96 96),Z1082,Z1082⟩,⟨Z1912,Z5955,Z1912,Z1912⟩,⟨(R u113 Z2946 113),Z6595,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4422,(R Z7383 u44 44),(R u15 Z320 15)⟩,⟨Z1292,(R Z5368 u96 96),Z1292,Z1292⟩,⟨Z2230,Z6068,Z2230,Z2230⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4790 u38 38) u102 102),(R Z7686 u116 116),(R u79 Z551 79)⟩,⟨Z1413,(R Z5587 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z6200 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z6862,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5748 u96 96) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R Z6431 u44 44),Z2750,Z2750⟩,⟨Z3618,(R Z7040 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3885,(R (R Z7235 u82 82) u116 116),(R u20 Z161 20)⟩,⟨Z1142,(R Z5147 u96 96),Z1142,Z1142⟩,⟨Z2029,(R Z5987 u94 94),Z2029,Z2029⟩,⟨Z2990,(R Z6663 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u88 Z382 88),(R Z4542 u96 96),Z7444,(R u88 Z382 88)⟩,⟨Z1308,(R Z5402 u106 106),Z1308,Z1308⟩,⟨(R u46 Z2301 46),(R Z6102 u82 82),(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨(R u46 Z3189 46),(R Z6768 u94 94),(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R u79 Z646 79),Z4867,(R (R Z7730 u94 94) u116 116),(R u79 Z646 79)⟩,⟨Z1490,(R (R Z5634 u106 106) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z6230 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z6898 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z889,(R (R (R Z5012 u38 38) u76 76) u102 102),Z889,Z889⟩,⟨Z1773,(R Z5773 u106 106),Z1773,Z1773⟩,⟨(R Z2800 u102 102),(R Z6473 u44 44),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3665,Z7098,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,Z7108,(R u1 Z6 1)⟩,⟨Z961,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z961,Z961⟩,⟨Z1787,(R Z5785 u112 112),Z1787,Z1787⟩,⟨(R Z2805 u102 102),(R Z6483 u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4006 u96 96),(R (R Z7240 u82 82) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z5159 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5994,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3004,Z6672,Z3004,Z3004⟩⟩,⟨⟨(R u104 Z394 104),Z4580,(R Z7476 u116 116),(R u104 Z394 104)⟩,⟨Z1324,(R Z5427 u112 112),Z1324,Z1324⟩,⟨Z2338,Z6110,Z2338,Z2338⟩,⟨(R u46 Z3197 46),Z6778,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4875 u38 38) u102 102),Z7740,(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R Z6904 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7142 u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),(R (R Z5052 u76 76) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1814,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1814,Z1814⟩,⟨Z2855,(R Z6526 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4134,(R Z7266 u82 82),(R u65 Z237 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5192,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R Z2130 u106 106),Z6026,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4657 u106 106) u112 112),(R Z7631 u116 116),(R u65 Z449 65)⟩,⟨Z1377,(R Z5528 u112 112),Z1377,Z1377⟩,⟨(R u46 Z2361 46),(R Z6151 u44 44),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u63 Z3247 63),Z6823,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4916 u76 76),(R (R Z7809 u44 44) u116 116),(R (R Z722 u94 94) u110 110)⟩,⟨Z1513,(R (R Z5689 u106 106) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2634 113),(R Z6283 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,Z6937,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R (R Z7177 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z1058,Z5103,Z1058,Z1058⟩,⟨(R u104 Z1862 104),(R (R Z5849 u106 106) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2912,Z6566,Z2912,Z2912⟩⟩,⟨⟨Z290,(R Z4270 u96 96),(R Z7321 u94 94),Z290⟩,⟨Z1268,Z5355,Z1268,Z1268⟩,⟨Z2203,Z6051,Z2203,Z2203⟩,⟨Z3107,Z6733,Z3107,Z3107⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4749 u76 76),Z7658,(R (R Z507 u76 76) u106 106)⟩,⟨Z1401,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z6845 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4968 u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2712 49),(R Z6338 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,(R Z6996 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7218 u82 82),(R u65 Z128 65)⟩,⟨Z1093,(R Z5134 u112 112),Z1093,Z1093⟩,⟨Z1923,(R Z5963 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z6611 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4470 u96 96),(R Z7395 u116 116),(R u79 Z340 79)⟩,⟨Z1297,(R (R Z5373 u38 38) u102 102),Z1297,Z1297⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,⟨(R u127 Z3153 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R Z4822 u112 112),(R (R Z7694 u94 94) u116 116),Z579⟩,⟨(R (R Z1443 u76 76) u96 96),Z5596,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6211 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z6875 u44 44) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),(R Z4992 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1733 u38 38),(R (R (R Z5754 u38 38) u102 102) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2776 u38 38),Z6446,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,(R Z7045 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,Z7117,(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1796,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R Z6496 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4050 u76 76),(R (R Z7246 u82 82) u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),(R (R Z5163 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5999,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z3013,(R Z6683 u44 44),Z3013,Z3013⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7567 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5484 u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2342 u110 110),Z6124,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),Z6784,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z671,(R Z4894 u112 112),Z7758,Z671⟩,⟨Z1501,(R (R Z5659 u96 96) u112 112),Z1501,Z1501⟩,⟨(R u113 Z2573 113),(R Z6252 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R Z6908 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7151,(R u1 Z37 1)⟩,⟨Z1023,(R Z5077 u96 96),Z1023,Z1023⟩,⟨Z1821,(R Z5817 u106 106),Z1821,Z1821⟩,⟨(R Z2880 u40 40),Z6538,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,(R (R Z4154 u38 38) u102 102),(R (R Z7278 u44 44) u82 82),Z247⟩,⟨Z1242,(R Z5329 u96 96),Z1242,Z1242⟩,⟨Z2135,Z6031,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6719,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4678 u112 112),(R (R Z7638 u44 44) u94 94),Z459⟩,⟨Z1388,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1388,Z1388⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z6160 u116 116),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨(R u127 Z3251 127),Z6828,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4938 u76 76),(R Z7836 u44 44),(R u15 Z730 15)⟩,⟨Z1517,Z5706,Z1517,Z1517⟩,⟨(R u20 Z2654 20),Z6290,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3525,(R Z6971 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7183 u44 44) u82 82),Z88⟩,⟨Z1070,(R Z5108 u106 106),Z1070,Z1070⟩,⟨Z1886,(R Z5869 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2926 49),Z6580,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4298 u112 112),(R Z7340 u116 116),(R Z297 u102 102)⟩,⟨Z1285,Z5360,Z1285,Z1285⟩,⟨(R Z2214 u44 44),(R Z6058 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3116,Z6738,Z3116,Z3116⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4759 u38 38) u102 102),(R Z7673 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),(R Z5566 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2511 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z6853 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4974 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R (R Z5732 u96 96) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2732 113),Z6348,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3601,(R Z7013 u116 116),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7225 u82 82),Z141⟩,⟨(R u88 Z1105 88),(R Z5138 u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2002 u40 40),Z5970,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2977,(R Z6620 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),(R Z4498 u112 112),Z7426,(R u79 Z346 79)⟩,⟨Z1301,(R (R Z5384 u38 38) u102 102),Z1301,Z1301⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6091 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6758 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4850 u38 38) u96 96) u102 102),(R (R Z7707 u44 44) u94 94),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5601 u96 96) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6882 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5002 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1754,(R (R Z5759 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2781,Z6454,Z2781,Z2781⟩,⟨Z3642,(R Z7051 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7125 u94 94) u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R (R Z5037 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1800,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1800,Z1800⟩,⟨(R u127 Z2837 127),(R Z6512 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4078 u76 76) u96 96),(R (R Z7252 u44 44) u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1212 88),(R Z5173 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2096,(R Z6011 u44 44),Z2096,Z2096⟩,⟨(R Z3017 u106 106),(R Z6702 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4606 u38 38) u102 102) u112 112),(R (R Z7583 u44 44) u94 94),(R u1 Z415 1)⟩,⟨Z1355,Z5509,Z1355,Z1355⟩,⟨Z2347,Z6131,Z2347,Z2347⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6807 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4900 u112 112),(R Z7766 u116 116),(R u46 Z690 46)⟩,⟨Z1505,(R Z5665 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2595 49),Z6258,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,(R Z6915 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R (R Z7164 u44 44) u116 116),(R u1 Z41 1)⟩,⟨Z1044,(R Z5084 u112 112),Z1044,Z1044⟩,⟨(R u104 Z1845 104),(R Z5832 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6548,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4174 u112 112),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z270 u38 38)⟩,⟨Z1254,Z5335,Z1254,Z1254⟩,⟨Z2144,(R Z6036 u82 82),Z2144,Z2144⟩,⟨Z3073,Z6723,Z3073,Z3073⟩⟩,⟨⟨Z478,(R Z4718 u112 112),Z7643,Z478⟩,⟨Z1393,(R Z5540 u96 96),Z1393,Z1393⟩,⟨(R u46 (R Z2374 u38 38) 46),Z6166,(R u46 (R Z2374 u38 38) 46),(R u46 (R Z2374 u38 38) 46)⟩,⟨(R u127 Z3255 127),(R Z6833 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4943 u38 38) u76 76) u102 102),(R (R Z7847 u44 44) u116 116),(R u15 Z741 15)⟩,⟨Z1522,(R Z5714 u96 96),Z1522,Z1522⟩,⟨(R u20 Z2665 20),Z6310,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3553,(R Z6979 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R Z7190 u82 82),(R u1 Z103 1)⟩,⟨Z1075,(R Z5116 u96 96),Z1075,Z1075⟩,⟨(R Z1896 u38 38),Z5914,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6591 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4378 u96 96),(R Z7351 u94 94),(R u15 Z308 15)⟩,⟨Z1289,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1289,Z1289⟩,⟨Z2223,Z6063,Z2223,Z2223⟩,⟨(R Z3121 u116 116),(R Z6743 u44 44),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4767,(R Z7680 u44 44),(R u15 Z525 15)⟩,⟨Z1410,(R Z5571 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2520 49),(R Z6196 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3272 63),(R Z6858 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4978 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5737 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7034 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,(R Z7229 u82 82),(R u20 Z158 20)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5144 u96 96) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 Z2009 104),Z5984,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,(R Z6655 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4522 u96 96),(R (R Z7439 u44 44) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R (R Z5388 u38 38) u102 102),Z1305,Z1305⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6096,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R Z6763 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z633 15),(R Z4858 u96 96),(R (R (R Z7724 u44 44) u94 94) u116 116),(R u15 Z633 15)⟩,⟨Z1465,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1465,Z1465⟩,⟨Z2541,(R Z6226 u82 82),Z2541,Z2541⟩,⟨Z3372,(R Z6890 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u106 106),(R Z5768 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2792,Z6460,Z2792,Z2792⟩,⟨Z3651,(R Z7063 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,Z7131,(R u65 Z27 65)⟩,⟨(R u20 Z979 20),(R (R Z5047 u76 76) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1810,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1810,Z1810⟩,⟨(R u127 Z2847 127),(R (R Z6521 u94 94) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4110 u76 76),(R (R Z7260 u44 44) u82 82),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5183 u112 112),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2108,(R Z6020 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3036 63),(R Z6707 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4618 u38 38) u102 102),(R Z7600 u44 44),(R u65 Z440 65)⟩,⟨Z1370,(R Z5521 u96 96),Z1370,Z1370⟩,⟨(R u46 Z2354 46),Z6139,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u63 Z3235 63),(R Z6818 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4908 u76 76),(R Z7794 u116 116),(R Z718 u94 94)⟩,⟨Z1509,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z6927 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7171 u116 116),(R u1 Z45 1)⟩,⟨Z1051,Z5088,Z1051,Z1051⟩,⟨Z1853,(R (R Z5843 u106 106) u112 112),Z1853,Z1853⟩,⟨(R u104 Z2899 104),(R Z6559 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z275,Z4258,(R (R Z7291 u82 82) u116 116),Z275⟩,⟨Z1262,(R Z5341 u96 96),Z1262,Z1262⟩,⟨(R u46 Z2154 46),Z6042,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3094 u44 44),Z6729,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z485,(R (R Z4740 u76 76) u96 96),Z7650,Z485⟩,⟨Z1397,(R Z5547 u112 112),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6838 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4952 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6316,Z2700,Z2700⟩,⟨Z3561,(R (R Z6987 u44 44) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7199 u82 82) u116 116),(R u65 Z117 65)⟩,⟨Z1083,Z5128,Z1083,Z1083⟩,⟨(R Z1918 u102 102),Z5956,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),Z6596,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4426 u96 96),(R Z7385 u116 116),(R u79 Z328 79)⟩,⟨Z1293,(R (R Z5369 u96 96) u112 112),Z1293,Z1293⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6748 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4795 u112 112),Z7687,(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),Z5588,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2526 113),(R Z6202 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6869 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4984 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5749 u96 96) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R Z6432 u44 44),Z2753,Z2753⟩,⟨Z3619,(R Z7041 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z174,(R (R Z3939 u38 38) u102 102),(R Z7236 u82 82),Z174⟩,⟨Z1145,(R (R Z5148 u38 38) u102 102),Z1145,Z1145⟩,⟨(R u104 Z2062 104),(R Z5988 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2992,(R Z6664 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4546 u96 96),(R Z7448 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1309,(R Z5412 u112 112),Z1309,Z1309⟩,⟨(R u46 Z2303 46),(R Z6103 u82 82),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u46 Z3191 46),Z6769,(R u46 Z3191 46),(R u46 Z3191 46)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R (R Z7731 u94 94) u116 116),(R u79 Z647 79)⟩,⟨Z1491,(R Z5636 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6231 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z6899,Z3392,Z3392⟩⟩,⟨⟨Z917,(R (R Z5014 u76 76) u106 106),Z917,Z917⟩,⟨Z1782,Z5774,Z1782,Z1782⟩,⟨Z2801,(R Z6474 u44 44),Z2801,Z2801⟩,⟨Z3666,(R Z7102 u44 44),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,Z7112,(R u1 Z8 1)⟩,⟨Z962,(R (R (R Z5024 u38 38) u76 76) u102 102),Z962,Z962⟩,⟨Z1788,(R (R Z5791 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2806,(R Z6484 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4014 u38 38) u102 102),(R (R Z7242 u82 82) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5160 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5995,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3006,(R (R Z6678 u44 44) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4584,(R (R Z7480 u44 44) u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1330,(R Z5456 u96 96),Z1330,Z1330⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨Z3199,Z6781,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),(R Z4884 u106 106),(R Z7743 u44 44),(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),(R Z5655 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z6905 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7144,(R u65 Z34 65)⟩,⟨(R u20 Z990 20),(R (R Z5053 u76 76) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1815,(R (R Z5814 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2859,(R Z6527 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R (R Z7267 u44 44) u82 82),(R u65 Z238 65)⟩,⟨Z1235,Z5315,Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z6027,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6714 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4658 u106 106) u112 112),(R Z7633 u94 94),(R u65 Z450 65)⟩,⟨Z1381,Z5529,Z1381,Z1381⟩,⟨(R u46 Z2364 46),(R Z6152 u44 44),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3248 127),(R Z6824 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z4917 u76 76) u112 112),(R Z7815 u116 116),(R (R Z723 u94 94) u110 110)⟩,⟨Z1514,(R Z5692 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2635 113),(R Z6284 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z6941 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R Z7178 u82 82),(R u65 Z68 65)⟩,⟨Z1059,(R Z5104 u96 96),Z1059,Z1059⟩,⟨(R Z1868 u116 116),(R Z5863 u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2917 49),Z6568,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z294,(R (R Z4278 u38 38) u102 102),(R Z7332 u94 94),Z294⟩,⟨Z1273,(R Z5356 u106 106),Z1273,Z1273⟩,⟨(R Z2210 u44 44),Z6052,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3109,Z6735,Z3109,Z3109⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4754,Z7661,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R (R Z5556 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6186 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z6846,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4969 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6339 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z6998 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7219 u82 82),(R u65 Z129 65)⟩,⟨Z1094,Z5135,Z1094,Z1094⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6612 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4478 u38 38) u102 102),(R Z7396 u116 116),(R u79 Z341 79)⟩,⟨Z1298,(R Z5378 u112 112),Z1298,Z1298⟩,⟨Z2241,(R Z6083 u44 44),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z6754 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4838 u96 96),(R Z7696 u94 94),(R Z587 u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5597,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z6212 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6876 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4995 u76 76) u106 106),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1735 u38 38),(R (R Z5756 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),Z6448,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3637,(R Z7047 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R Z7118 u94 94),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5031 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1797,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R Z6500 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4058 u76 76),(R (R Z7247 u82 82) u94 94),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z5164 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R Z3014 u106 106),(R Z6684 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7573 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5486,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2343 u110 110),(R Z6127 u94 94),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3225 u94 94),(R Z6788 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z683,Z4897,(R (R Z7760 u44 44) u116 116),Z683⟩,⟨Z1502,(R Z5660 u96 96),Z1502,Z1502⟩,⟨(R u113 Z2575 113),Z6254,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z6911 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7158 u44 44),(R u1 Z38 1)⟩,⟨Z1025,Z5078,Z1025,Z1025⟩,⟨Z1822,(R (R Z5819 u106 106) u112 112),Z1822,Z1822⟩,⟨(R (R Z2882 u24 24) u40 40),Z6539,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z4158,(R (R Z7280 u82 82) u116 116),Z261⟩,⟨Z1247,Z5330,Z1247,Z1247⟩,⟨(R u46 Z2141 46),Z6032,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3062 127),(R Z6720 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4694 u112 112),(R (R Z7640 u94 94) u116 116),Z471⟩,⟨Z1389,(R (R Z5535 u96 96) u106 106),Z1389,Z1389⟩,⟨(R u46 Z2371 46),Z6162,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u127 Z3252 127),(R Z6829 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4939 u76 76),(R Z7840 u116 116),(R u15 Z735 15)⟩,⟨Z1518,Z5707,Z1518,Z1518⟩,⟨(R u20 Z2656 20),Z6292,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3536,Z6972,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R (R Z7185 u82 82) u116 116),(R u1 Z91 1)⟩,⟨Z1071,(R Z5111 u112 112),Z1071,Z1071⟩,⟨(R Z1892 u38 38),(R Z5870 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6583 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4310,Z7341,(R Z298 u102 102)⟩,⟨Z1286,Z5361,Z1286,Z1286⟩,⟨Z2217,(R Z6059 u94 94),Z2217,Z2217⟩,⟨(R Z3118 u116 116),Z6739,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z512,(R Z4761 u106 106),(R Z7675 u116 116),Z512⟩,⟨Z1406,(R Z5567 u106 106),Z1406,Z1406⟩,⟨(R u49 Z2514 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6854,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4975 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1630 u24 24),(R (R Z5733 u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z6402,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,(R Z7024 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3874,(R Z7226 u82 82),(R u20 Z149 20)⟩,⟨(R u88 Z1106 88),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2004 104),Z5978,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,Z6623,Z2978,Z2978⟩⟩,⟨⟨Z349,Z4506,(R Z7429 u44 44),Z349⟩,⟨Z1302,(R (R Z5385 u38 38) u102 102),Z1302,Z1302⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6092 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4852 u96 96) u106 106),(R (R Z7709 u94 94) u116 116),(R Z591 u44 44)⟩,⟨Z1452,(R Z5606 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5760 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2783,Z6455,Z2783,Z2783⟩,⟨Z3644,(R Z7052 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7126 u94 94),(R u65 Z24 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1801,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1801,Z1801⟩,⟨(R u127 Z2840 127),(R (R Z6514 u44 44) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4080 u76 76) u96 96),(R (R Z7254 u82 82) u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R Z5174 u106 106) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,(R Z6012 u44 44),Z2104,Z2104⟩,⟨Z3018,(R Z6703 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4608 u38 38) u102 102) u112 112),(R (R Z7585 u94 94) u116 116),(R u1 Z426 1)⟩,⟨Z1364,(R Z5510 u96 96),Z1364,Z1364⟩,⟨(R u46 Z2349 46),Z6132,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6812,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4905 u76 76),(R Z7767 u116 116),(R u46 Z691 46)⟩,⟨Z1506,Z5666,Z1506,Z1506⟩,⟨(R u49 Z2596 49),Z6260,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R Z6916 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7165 u44 44),(R u1 Z42 1)⟩,⟨Z1045,Z5085,Z1045,Z1045⟩,⟨Z1846,(R Z5838 u106 106),Z1846,Z1846⟩,⟨(R u104 Z2888 104),(R Z6551 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z271 u38 38),Z4178,(R (R Z7285 u44 44) u82 82),(R Z271 u38 38)⟩,⟨Z1256,(R Z5336 u112 112),Z1256,Z1256⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨Z3082,Z6725,Z3082,Z3082⟩⟩,⟨⟨Z480,(R Z4733 u76 76),Z7646,Z480⟩,⟨Z1394,(R Z5541 u96 96),Z1394,Z1394⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4948 u76 76) u112 112),(R Z7852 u116 116),(R u79 Z742 79)⟩,⟨Z1525,(R Z5715 u96 96),Z1525,Z1525⟩,⟨(R u20 Z2666 20),Z6311,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3557,Z6980,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R (R Z7191 u82 82) u94 94),(R u1 Z104 1)⟩,⟨Z1076,(R Z5120 u106 106),Z1076,Z1076⟩,⟨Z1897,Z5915,Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R Z6592 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4386 u38 38) u102 102),(R Z7357 u44 44),(R u15 Z309 15)⟩,⟨Z1290,(R Z5365 u96 96),Z1290,Z1290⟩,⟨Z2224,Z6064,Z2224,Z2224⟩,⟨(R Z3122 u116 116),(R Z6745 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4788 u96 96),(R Z7681 u44 44),(R u15 Z531 15)⟩,⟨(R u20 Z1411 20),(R Z5581 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2521 49),(R Z6198 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3273 63),(R Z6860 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4979 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5743 u96 96) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6416,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7035 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7230 u82 82),Z159⟩,⟨Z1129,(R Z5145 u96 96),Z1129,Z1129⟩,⟨(R u104 Z2010 104),(R Z5985 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,(R Z6656 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4530 u96 96),(R (R Z7441 u94 94) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5389 u38 38) u102 102),Z1306,Z1306⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨Z3182,Z6764,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4859 u38 38) u102 102),(R (R Z7725 u44 44) u94 94),(R u15 Z634 15)⟩,⟨Z1470,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z6227 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5010 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5769 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2794,Z6470,Z2794,Z2794⟩,⟨Z3661,(R Z7065 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7132 u44 44),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),(R Z5049 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1811,(R (R Z5810 u38 38) u102 102),Z1811,Z1811⟩,⟨(R u127 Z2849 127),(R (R Z6522 u94 94) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4114 u76 76),(R (R Z7262 u82 82) u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5186,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2109,Z6022,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6708 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4620 u38 38) u102 102),Z7604,(R u65 Z441 65)⟩,⟨Z1371,Z5522,Z1371,Z1371⟩,⟨(R u46 Z2355 46),Z6140,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3241 63),Z6819,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4909 u76 76),(R Z7795 u116 116),(R Z719 u110 110)⟩,⟨Z1510,(R (R Z5677 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2619,(R Z6274 u44 44),Z2619,Z2619⟩,⟨Z3493,(R Z6929 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R Z7173 u82 82),(R u65 Z62 65)⟩,⟨Z1052,(R (R Z5093 u38 38) u102 102),Z1052,Z1052⟩,⟨(R u104 Z1855 104),(R Z5846 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u88 Z2900 88),(R Z6560 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z281,Z4262,(R Z7292 u82 82),Z281⟩,⟨Z1264,(R Z5352 u96 96),Z1264,Z1264⟩,⟨(R u46 Z2155 46),Z6043,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z3096 u44 44),Z6730,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z491,(R (R (R Z4742 u38 38) u76 76) u102 102),Z7651,Z491⟩,⟨Z1398,Z5550,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z6840,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4958 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z6328,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,(R (R Z6989 u94 94) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7200 u82 82),(R u65 Z118 65)⟩,⟨Z1084,(R (R Z5129 u38 38) u102 102),Z1084,Z1084⟩,⟨(R Z1919 u102 102),Z5959,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4434 u38 38) u102 102),(R (R Z7389 u44 44) u116 116),(R u79 Z331 79)⟩,⟨Z1294,(R Z5370 u96 96),Z1294,Z1294⟩,⟨Z2236,Z6071,Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z6749 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4815 u96 96),(R Z7688 u94 94),(R u79 Z556 79)⟩,⟨Z1424,(R (R Z5589 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u113 Z2527 113),(R Z6203 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6871 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4989 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5750 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2762,(R Z6438 u116 116),Z2762,Z2762⟩,⟨Z3620,(R (R Z7042 u82 82) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3959 u112 112),(R Z7237 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),Z5156,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2063 104),Z5990,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2995,Z6667,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z391 88),(R Z4548 u96 96),(R Z7450 u116 116),(R u88 Z391 88)⟩,⟨Z1311,(R Z5413 u112 112),Z1311,Z1311⟩,⟨(R u46 Z2304 46),(R Z6104 u82 82),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u46 Z3194 46),(R Z6774 u44 44),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z7732 u94 94),(R u79 Z648 79)⟩,⟨Z1492,(R Z5637 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,Z6900,Z3394,Z3394⟩⟩,⟨⟨(R u20 Z922 20),(R Z5018 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1783,(R Z5775 u112 112),Z1783,Z1783⟩,⟨(R Z2802 u102 102),(R Z6475 u44 44),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3668,(R Z7104 u116 116),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31800 ok31800)
