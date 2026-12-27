import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086916624) (lf 129755526299716) (lf 57349)) (node (lf 8486322024707295297670) (lf 837755296490553372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 1008919579651211342) (lf 7315628045) (lf 7315628045)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 117660831105076) (lf 13624369291) (lf 13624369291)) (node (lf 1089971177395601554) (lf 131948911951916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348821) (lf 105015306240008) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007727) (lf 115458116829196) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 1008923977362178134) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 900825490267832366) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 11006631972) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 8707664933691781955620) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939732) (lf 136347495333904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 1117024657037197364) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062972122370768988) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 7305739413381651562546) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 89620667072540) (lf 1062960569982451786) (lf 1597587)) (node (lf 1053937981793255562) (lf 1134992876326256668) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510206993) (lf 1117012567778066522) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710259286072) (lf 6272640659568023879692) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10470137988) (lf 864793393975787578) (lf 10470137988) (lf 10470137988)) (node (lf 1499191) (lf 109964048203820) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1564680) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 6567806583544469602324) (lf 1958111) (lf 1958111))) (node (node (lf 118759605141652) (lf 85764859985936) (lf 118759605141652) (lf 118759605141652)) (node (lf 68723570860085) (lf 9298167915131978907694) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 882810542271004722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457327) (lf 107763145932836) (lf 3457327) (lf 3457327))) (node (node (lf 1269911) (lf 1080966172666970128) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 9150548930943806783542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 882782497342062600) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342697) (lf 8707709980683172020280) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 10939170860) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 981894680399265820) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1089988771729391762) (lf 9298239990318203011150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 8707664920497642422284) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 113255335444524) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1004413776973873164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050849) (lf 101165002326036) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698373275) (lf 100059182366736) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1135009369000722484) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1004421477313478724) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 6936777503711955402790) (lf 3506491) (lf 3506491))) (node (node (lf 12953329821) (lf 123158724870160) (lf 12953329821) (lf 12953329821)) (node (lf 14497161414) (lf 8855446063959214129210) (lf 14497161414) (lf 14497161414)) (node (lf 7449731119) (lf 846770192460890120) (lf 7449731119) (lf 7449731119)) (node (lf 3219847) (lf 7453367414664683094076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 138549404860460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 8855446047466539712540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 7305793435686459179020) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46731190509573) (lf 138551888470140) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515703) (lf 1135026961187029036) (lf 1515703) (lf 1515703)) (node (lf 6510321693) (lf 12819005460) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 129752305074196) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 95663149137936) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 963883575726948404) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1004418179181199434) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8707691958588081111082) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 138546787287056) (lf 55528894341157) (lf 55528894341157)) (node (lf 614413) (lf 963875879145603136) (lf 614413) (lf 614413)) (node (lf 17248952557) (lf 13153894408) (lf 17248952557) (lf 17248952557)) (node (lf 89620666875920) (lf 8707854098070271393852) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1138821) (lf 123156241842192) (lf 8707809067571555745862) (lf 1138821)) (node (lf 1515685) (lf 1008892084880769052) (lf 1515685) (lf 1515685)) (node (lf 113813078204559) (lf 119860189937748) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 6125057699778824273932) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957888523) (lf 123158389325876) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579237) (lf 100061195714604) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977364) (lf 122608700391432) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2105595) (lf 8707854071681992327180) (lf 2105595) (lf 2105595))) (node (node (lf 12416376981) (lf 1008926176385433690) (lf 12416376981) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 963880283097710638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 12819152934) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 828752498369429540) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 100061195714576) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 129755190755432) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 8707709977384637136946) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 109964250284060) (lf 8707854110164899299410) (lf 1409359877)) (node (lf 24741897609229) (lf 900822190524940316) (lf 24741897609229) (lf 24741897609229)) (node (lf 925713) (lf 1135030264822464608) (lf 925713) (lf 925713)) (node (lf 140754200477912) (lf 6567806579146423091212) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3154239495) (lf 107214866645050) (lf 3154239495) (lf 3154239495)) (node (lf 65424633258023) (lf 981890277923356716) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1004384090159480844) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 93468420816916) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 864776894657298448) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 837769590141796404) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 12819300408) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 8707773020082839044132) (lf 3375413) (lf 3375413))) (node (node (lf 1237135) (lf 927847081589604368) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630956) (lf 738671705165299720) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3441009) (lf 8707746009480191049784) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 105564055535660) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 1135017067730141212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 1135024762163740756) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1135012670153392192) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1135020364117164076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1062972117002059788) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018049) (lf 103364025614356) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477269) (lf 113254932512784) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135012671898730652) (lf 981890277923356724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1062972120760156228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 7231970444888118886438) (lf 3408193) (lf 3408193))) (node (node (lf 15101075617) (lf 113255335444496) (lf 15101075617) (lf 15101075617)) (node (lf 58829174300683) (lf 927851487286640704) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943823) (lf 11945787400) (lf 16040943823) (lf 16040943823)) (node (lf 3441021) (lf 8707746011679214305340) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 109962841055278) (lf 1138699) (lf 1138699)) (node (lf 16107700398) (lf 9298239962830412316700) (lf 16107700398) (lf 16107700398)) (node (lf 135804250415315) (lf 9298167939321234718810) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224653501) (lf 8117450174931155845132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981059645083369476) (lf 1008919577168183374) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 1117024657037197356) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 882810541331480612) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 1116988373152940048) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 117653516222516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 1062960575552520266) (lf 6912794663) (lf 6912794663)) (node (lf 3375445) (lf 846770195413827626) (lf 3375445) (lf 3375445))) (node (node (lf 15369281669) (lf 1135024762163740688) (lf 15369281669) (lf 15369281669)) (node (lf 7315628107) (lf 1135012667535818816) (lf 7315628107) (lf 7315628107)) (node (lf 16577880275) (lf 1062960569982205960) (lf 16577880275) (lf 16577880275)) (node (lf 10939170832) (lf 129754989428796) (lf 10939170832) (lf 10939170832))))) (node (node (node (node (lf 1138823) (lf 131954482479120) (lf 129755660517446) (lf 1138823)) (node (lf 58827026571307) (lf 8264925057125391384604) (lf 58827026571307) (lf 58827026571307)) (node (lf 999912930287337614) (lf 138551887888468) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871))) (node (node (lf 3020038157) (lf 864791194952532022) (lf 3020038157) (lf 3020038157)) (node (lf 29140480991253) (lf 864793387331960876) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 115461539381256) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105535) (lf 129751768203276) (lf 2105535) (lf 2105535))) (node (node (lf 14563942549) (lf 1080987063388209187) (lf 14563942549) (lf 14563942549)) (node (lf 9224227823600260169882) (lf 1135017068938100782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 860290894329774122) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8117414159328276348964) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 1080963973643681808) (lf 778263) (lf 778263)) (node (lf 125907571875973) (lf 1080973873946427446) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 15839256684) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 111062620389426) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 981874339434151964) (lf 129756465823826) (lf 2483134469)) (node (lf 59926403964941) (lf 900825489059872796) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757764691) (lf 1008919572671791182) (lf 63227757764691) (lf 63227757764691)) (node (lf 140754200232120) (lf 7305676342096147333132) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11745222791) (lf 1080966176089964602) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1135012667535654956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 97866467393556) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 963856087935844368) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 963870381587218484) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 1004413780195098684) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 118758262374436) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 1008911876090232848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 864793388674187322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416036) (lf 9932275720) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3252619) (lf 8707773031077955321912) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 119857706909740) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 1008892084881096732) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1135026961187029076) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 117661167542358) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 131948912214060) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 860280997248581652) (lf 51133398294557) (lf 51133398294557)) (node (lf 9482761497348356702400) (lf 111060607123476) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51131384569869) (lf 123151745122320) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 113263120072756) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1004418178912763974) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 115459861659686) (lf 3522881) (lf 3522881))) (node (node (lf 352291) (lf 1080977167783411728) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 1008916280579457088) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 990893079265738760) (lf 16040714415) (lf 16040714415)) (node (lf 3359103) (lf 8117477222917199183932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033517067) (lf 1080959579020197934) (lf 5033517067) (lf 5033517067)) (node (lf 63225610018867) (lf 100059182432300) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804250415255) (lf 9298240000213807661152) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 8707754992490189996044) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85771907383428) (lf 1135020368882270286) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 864786790262145070) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1004413778584485924) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375389) (lf 7305676355290286866468) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 105557411659792) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559201) (lf 138546787287092) (lf 12953559201) (lf 12953559201)) (node (lf 16577781927) (lf 14966931530) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 8117477213021594533930) (lf 3539285) (lf 3539285))) (node (node (lf 56628540203047) (lf 1135026961187029008) (lf 56628540203047) (lf 56628540203047)) (node (lf 892997) (lf 9298140903429819285568) (lf 892997) (lf 892997)) (node (lf 16309182643) (lf 14093533192) (lf 16309182643) (lf 16309182643)) (node (lf 105564055535632) (lf 111063828348996) (lf 105564055535632) (lf 105564055535632))))) (node (node (node (node (lf 1204363) (lf 89620667007004) (lf 8707836091368343273546) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 864776894657495068) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794703) (lf 1117010368754810966) (lf 794703) (lf 794703)) (node (lf 66528440295481) (lf 8117306059743079727116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85771370446980) (lf 981891933365026870) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 1008908577555300396) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 122610311200776) (lf 15101272265) (lf 15101272265)) (node (lf 2056383) (lf 738671709728833556) (lf 2056383) (lf 2056383))) (node (node (lf 118757994446996) (lf 1117015865977405536) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738222026781) (lf 8855401021365870575662) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890961569) (lf 1062972119015325738) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 7453367401470543560740) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 109963645501456) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 963870381587464246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 738667307118723080) (lf 15772246187) (lf 15772246187)) (node (lf 3342691) (lf 129754318340146) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630814725) (lf 1080971123422527516) (lf 14764802140) (lf 4630814725)) (node (lf 59927477723149) (lf 8855301932278463594524) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 8855446074954330406990) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 765688909446594572) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140957193) (lf 927847087293972544) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 123158724870188) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1116978477548142608) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 864793387331960884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 12819333180) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 11006705700) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 113263120072720) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 109963645714490) (lf 118760746303684) (lf 118760746303684)) (node (lf 138554573168868) (lf 990882084149297160) (lf 138554573168868) (lf 138554573168868)) (node (lf 3449251) (lf 8707854095871248138296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 123158389325868) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 8855401011470265925660) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1117024657037197396) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025499227422780) (lf 8117414146134136815628) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1220629) (lf 131954818441328) (lf 1220629) (lf 1220629)) (node (lf 1405189058262908980) (lf 1080981565829988396) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321749) (lf 1004410478975811604) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 8707854076080038838292) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 837765192095219728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 131954818023476) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1062972120894373958) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 6936777505910978658346) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 119852807913488) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 927847081992372288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211049) (lf 1062952873400696840) (lf 7584211049) (lf 7584211049)) (node (lf 3473791) (lf 115461338054716) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624254603) (lf 100066497314868) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 113254932578348) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 122604941836296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060608667254972) (lf 8707773006888699510796) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 5838921751) (lf 131954482479188) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 8855256906177794457646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 105014367158308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522845) (lf 8707628904894762926116) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730837) (lf 117653515960336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 1135026961187029044) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800420) (lf 1062972122102333528) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490135) (lf 120957688315946) (lf 3490135) (lf 3490135))) (node (node (lf 11745419399) (lf 1117024657037197328) (lf 11745419399) (lf 11745419399)) (node (lf 892941) (lf 9150666030031676768320) (lf 892941) (lf 892941)) (node (lf 8121147495) (lf 851976) (lf 8121147495) (lf 8121147495)) (node (lf 13423370256) (lf 8707854102468317904964) (lf 13423370256) (lf 13423370256)))))) (node (node (node (node (node (lf 155655) (lf 119857706909712) (lf 8117477228414757322822) (lf 155655)) (node (lf 1368229) (lf 864776894657429532) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 1080977173689270350) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 119857706909748) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 138546787024940) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 105015708942344) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 8117540246923703418892) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8265006131814288850990) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 14966620196) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 138546787024912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1135039055815114804) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 14765514844) (lf 7315742795) (lf 7315742795)) (node (lf 3490139) (lf 8707691962986127622194) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 878301993364799516) (lf 13556842570) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 7084369465202851627036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 1135026966287581274) (lf 7583948817) (lf 7583948817)) (node (lf 113643749955258445145505848) (lf 6936723446222775697420) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 109964250529850) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 927847081589604396) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 778248) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 6789167512429386874900) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 783712100156669968) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 9150666020136072118318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564909216) (lf 1062954527366152242) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506479) (lf 8707755005684329529380) (lf 3506479) (lf 3506479))) (node (node (lf 1269903) (lf 1116994970222805008) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 9298140897932261146678) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194605) (lf 990868890009567240) (lf 7584194605) (lf 7584194605)) (node (lf 3244397) (lf 103366441533496) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 13086654508) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1008916278163537948) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 981902372551442516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 97865930522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 1008913531800387648) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1008919572671741996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1004421473555382284) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 7969840197942238478356) (lf 17249050817) (lf 17249050817))) (node (node (lf 8043618171440365453450) (lf 102258474057744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 109964048203828) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 1004423676336767044) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 97867675353126) (lf 3522875) (lf 3522875))) (node (node (lf 15100813469) (lf 131954818023440) (lf 15100813469) (lf 15100813469)) (node (lf 14497161412) (lf 9150593969139103825978) (lf 14497161412) (lf 14497161412)) (node (lf 16175194347) (lf 1062942977795899400) (lf 16175194347) (lf 16175194347)) (node (lf 3375485) (lf 7969876248729490063420) (lf 3375485) (lf 3375485)))) (node (node (node (lf 145136138895364) (lf 95668450787374) (lf 145136138895364) (lf 145136138895364)) (node (lf 1581231) (lf 9150593952646429409308) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180221) (lf 7453367388276404027404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46732801187861) (lf 113262784577614) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 1080987063388209196) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 9932890132) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 6272640672762163413028) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 981880382318559248) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 1008919572671742004) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 1004421477716131914) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 101166478721066) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 1008923970718318608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241738821) (lf 1008911876090396736) (lf 6241738821) (lf 6241738821)) (node (lf 140753663541484) (lf 1062958370958917640) (lf 140753663541484) (lf 140753663541484)) (node (lf 107212852920336) (lf 120958896275516) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 1204357) (lf 123151745310736) (lf 8707854103567829532742) (lf 1204357)) (node (lf 12349391012) (lf 1080949679992438812) (lf 12349391012) (lf 12349391012)) (node (lf 131405532717199) (lf 123158724870228) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 6272631652368769122316) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946263563) (lf 131952334995508) (lf 1946263563) (lf 1946263563)) (node (lf 31339638579221) (lf 1008906378532012076) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 108864469516296) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105591) (lf 120955675049996) (lf 2105591) (lf 2105591))) (node (node (lf 14563860629) (lf 1080983770423492698) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 1008916279371497518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 14966636582) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 8707691955289546227748) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 963870381587218448) (lf 270359) (lf 270359)) (node (lf 6778691653) (lf 9298023804341949300790) (lf 6778691653) (lf 6778691653)) (node (lf 16846266603) (lf 1564776) (lf 16846266603) (lf 16846266603)) (node (lf 3408225) (lf 103366038880306) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 120960372670546) (lf 2483101701)) (node (lf 59926403964965) (lf 8264979100320919928860) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096273) (lf 1117024662405972080) (lf 7584096273) (lf 7584096273)) (node (lf 140754200477880) (lf 6789167508031340363788) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5301985295) (lf 981886984287633466) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 1008911876090232876) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 1004392886252634124) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 7305712375291212873748) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 109961631989776) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 864791188308672564) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 14966784056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 111061680865316) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 105558753935376) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 9298239977124063477814) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091627) (lf 801722100888010760) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457393) (lf 107764488110136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1543577607) (lf 10939433004) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 1008926169741606996) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846250171) (lf 8117396131735627300876) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 113263120769102) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 117653516222508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 12818939916) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952545) (lf 8707745989688981749780) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 5637505040) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1008911876090232884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8707709970787567370278) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 963883575726948368) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 109964048367680) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 846777889042399240) (lf 16040943791) (lf 16040943791)) (node (lf 3473789) (lf 107764756545596) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2885787659) (lf 95668451049518) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 109962840096812) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 9298239996915272777818) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224522429) (lf 882782499758440460) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840616371454885892) (lf 1008919579315667022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 1135039055815114796) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 1004410480049553444) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 6789167521225479897124) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 1135002771930857488) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 119852807913524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 8707709972986590625834) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 1008926169741606928) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241738765) (lf 8265105220901695832128) (lf 6241738765) (lf 6241738765)) (node (lf 16577880243) (lf 13556596744) (lf 16577880243) (lf 16577880243)) (node (lf 13086654480) (lf 108864805060676) (lf 13086654480) (lf 13086654480))))) (node (node (node (node (lf 1204359) (lf 136350381572112) (lf 8117513259410799607882) (lf 1204359)) (node (lf 58827831877675) (lf 8855220867485170778140) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998050958) (lf 981902379933450326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740957888517) (lf 927848737836482614) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538930286629) (lf 109963645501484) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 122609640030216) (lf 14564384969) (lf 14564384969)) (node (lf 2056439) (lf 6789140490831622602772) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 1080987066810892384) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 8265069182209072152622) (lf 1548349) (lf 1548349)) (node (lf 6510321753) (lf 882810541734133802) (lf 6510321753) (lf 6510321753)) (node (lf 3162411) (lf 846766896878944292) (lf 3162411) (lf 3162411))) (node (node (lf 516111) (lf 1116992771199516688) (lf 516111) (lf 516111)) (node (lf 125357748953282) (lf 1117002670965456950) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040943787) (lf 15838576735) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 118759201898546) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 981891931620196380) (lf 120960775323736) (lf 4630618117)) (node (lf 33538124849165) (lf 7600923335263932383260) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834460741651) (lf 1080977167783460942) (lf 47834460741651) (lf 47834460741651)) (node (lf 2056315) (lf 7453250294686092181516) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 1116994973108994106) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 113263120072748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 860288693293219852) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 6936804515414115024916) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 981870486713761808) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 1008906378532012084) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 945860937725395004) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 8707854084876131860516) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 1080969471201902608) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 8043645209526441345082) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957302051044) (lf 765702099425329160) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375481) (lf 115461069619256) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 119859854393388) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 1080949679992766492) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076869) (lf 1080987063388209236) (lf 51133264076869) (lf 51133264076869)) (node (lf 68726792364093) (lf 7305757406889440149516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 119860190797914) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 136347495596076) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 860290892853379092) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 115458653700116) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 131948911886352) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 13422460980) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004421477447696454) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 120957419880486) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 1117005965339246608) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1080973874617516096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 1062950674377408520) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3383707) (lf 8707773033276978577468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 1116988376039227438) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 102258474123308) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 9298276029010826690656) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606779068) (lf 108861046964236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237015) (lf 117660831105108) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 109962840145966) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1004418176631062564) (lf 139103322218653) (lf 139103322218653)) (node (lf 3391773) (lf 7969759141945038684196) (lf 3391773) (lf 3391773))) (node (node (lf 121508719763613) (lf 13422198800) (lf 121508719763613) (lf 121508719763613)) (node (lf 17248559293) (lf 1008923970718318644) (lf 17248559293) (lf 17248559293)) (node (lf 15503777959) (lf 14094426194) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 8707809052178392956970) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 1080987063388209168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565261) (lf 8855446067257749012544) (lf 565261) (lf 565261)) (node (lf 1126035163082014898) (lf 14496235528) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 107215269134352) (lf 8117513256112264724548) (lf 107215269134352) (lf 107215269134352))))) (node (node (node (node (lf 1335435) (lf 107212853051420) (lf 118760812511306) (lf 1335435)) (node (lf 102816082649227) (lf 109961632186396) (lf 102816082649227) (lf 102816082649227)) (node (lf 925775) (lf 1135024767264325718) (lf 925775) (lf 925775)) (node (lf 66527500640313) (lf 738667311682322444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9463480452) (lf 1008913531129298998) (lf 9463480452) (lf 9463480452)) (node (lf 93089501971846011145191444) (lf 1080966172666970156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711950553) (lf 12818645000) (lf 16711950553) (lf 16711950553)) (node (lf 2023663) (lf 8707601874500905631764) (lf 2023663) (lf 2023663))) (node (node (lf 972878685320429716) (lf 1135030264486920288) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723839311931) (lf 9150548926545760272430) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942040) (lf 12819185706) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 8117450188125295378468) (lf 3457325) (lf 3457325))) (node (node (lf 1319055) (lf 102260219002896) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 1008906378532257846) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234301610) (lf 765688905285599240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178857) (lf 7231970454783723536440) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 1134996726765027356) (lf 129757136912476) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 9150449837458353291292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102158438020456222074355730) (lf 9150593980134220103758) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 8707628891700623392780) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214731785) (lf 927848738507571264) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 131954818023468) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 8117396136133673811988) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 1134992876326060048) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 109963645501492) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 14966816828) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 129753378816036) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 13422460944) (lf 6509830161) (lf 6509830161)) (node (lf 118760746303684) (lf 1008916280176803898) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 1062939679260966920) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 120958627840056) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13356032135) (lf 131952334995500) (lf 13356032135) (lf 13356032135)) (node (lf 16040452239) (lf 8265123215508996046876) (lf 16040452239) (lf 16040452239)) (node (lf 12544200349672429731908) (lf 1135039055815114836) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 114852675792889672121417788) (lf 846753702739410956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004465171) (lf 131954818023491) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 1117010363385823276) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057749) (lf 1004413777510744084) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 120956211920916) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 864786790262095888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 136352864600116) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 13289119814) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8707664936990316838954) (lf 3293509) (lf 3293509))) (node (node (lf 1466531) (lf 123151745450000) (lf 1466531) (lf 1466531)) (node (lf 614469) (lf 8265069192104676802624) (lf 614469) (lf 614469)) (node (lf 7584194665) (lf 12616957960) (lf 7584194665) (lf 7584194665)) (node (lf 3506559) (lf 8117540273311982485564) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11476787339) (lf 102265520603188) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 5637570604) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 122605478772744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056891) (lf 111060070252556) (lf 1056891) (lf 1056891))) (node (node (lf 1237139) (lf 136352529055828) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 9297978763947629002798) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 1062954526426628132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359007) (lf 93469494558756) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730829) (lf 119852807651344) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 1080987063388209204) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 14497079384) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178841) (lf 1062942977796407338) (lf 3178841) (lf 3178841))) (node (node (lf 15503581351) (lf 1135039055815114768) (lf 15503581351) (lf 15503581351)) (node (lf 7315628101) (lf 9298239982621621616704) (lf 7315628101) (lf 7315628101)) (node (lf 8121147479) (lf 15838576648) (lf 8121147479) (lf 8121147479)) (node (lf 113260637044752) (lf 120959433146436) (lf 113260637044752) (lf 113260637044752)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119859854393360) (lf 8707773038774536716358) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 109961632120860) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1117005970708299854) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 666609717644263436) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 119859854393396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 864791188308672556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 105015977410568) (lf 66526963769431) (lf 66526963769431)) (node (lf 974943) (lf 8707836057283482812428) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 927851486078681134) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1004421475300212774) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 6936804524210208047140) (lf 3227941) (lf 3227941))) (node (node (lf 8117414155484147122316) (lf 864791188308672528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 900825490804703286) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 14764728412) (lf 7315742763) (lf 7315742763)) (node (lf 3539291) (lf 101167015591986) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 837759151358033948) (lf 129755928952906) (lf 1089541)) (node (lf 8633913991695749628042) (lf 8855256896282189807644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 925793) (lf 1080987069293920352) (lf 925793) (lf 925793)) (node (lf 136905775325369) (lf 8707610877302113878028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154255887) (lf 927848738104918074) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 105558753935404) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 1826824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 8117333085738890510356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378259) (lf 85765396856848) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 9298239972726016966702) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 12819251250) (lf 843877) (lf 843877)) (node (lf 3522863) (lf 108862657576996) (lf 3522863) (lf 3522863))) (node (node (lf 1564827) (lf 1135009369000722448) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 8855446061760190873654) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792429613) (lf 1062926485121237000) (lf 68726792429613) (lf 68726792429613)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 100066497314860) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1080973872201596956) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1008923970718318676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1080977167783411756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 105012756545548) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 846758100785922068) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 105557411594256) (lf 1286173) (lf 1286173)) (node (lf 105565801365660) (lf 105558753935412) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990851) (lf 107764958167108) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 136352864600080) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 11408850952) (lf 16175194343) (lf 16175194343)) (node (lf 3391869) (lf 8117450201319434911804) (lf 3391869) (lf 3391869)))) (node (node (node (lf 145136608681990) (lf 819750800632234030) (lf 145136608681990) (lf 145136608681990)) (node (lf 1974447) (lf 9298167905236374257692) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 8855446081551400173658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067049149) (lf 7748515293456293724172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182836931262867980292) (lf 963883583041880142) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 1117015860944044076) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 14966489108) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 6936723459416915230756) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 1008901980485435408) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1080977167783411764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 1004423676739420234) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 7969840210036866383914) (lf 3162451) (lf 3162451))) (node (node (lf 10773348927598900822020) (lf 1080981565829988368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315480645) (lf 1080969471202066496) (lf 7315480645) (lf 7315480645)) (node (lf 1990771) (lf 13288128520) (lf 1990771) (lf 1990771)) (node (lf 10939105296) (lf 1062952873401057340) (lf 10939105296) (lf 10939105296))))) (node (node (node (node (lf 1335429) (lf 123158389325840) (lf 120959567364166) (lf 1335429)) (node (lf 1400875) (lf 1134992876326191132) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 131954818023508) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 138549404860468) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834789) (lf 1080963973643681836) (lf 33538661834789) (lf 33538661834789)) (node (lf 136904298930391) (lf 111063492804616) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 1062926485121990668) (lf 2105583) (lf 2105583))) (node (node (lf 14564139159) (lf 1135026963804553306) (lf 14564139159) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 1080973873409556526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 860285396771553322) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 101166076067876) (lf 3162407) (lf 3162407))) (node (node (lf 221207) (lf 981884780365135888) (lf 221207) (lf 221207)) (node (lf 5704818693) (lf 109963377279030) (lf 5704818693) (lf 5704818693)) (node (lf 15906726091) (lf 852063) (lf 15906726091) (lf 15906726091)) (node (lf 3440993) (lf 107764085456946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 107212853379100) (lf 1062964968028962898) (lf 4630585349)) (node (lf 33538124898317) (lf 8855274910680699322396) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1135039060915486832) (lf 1728595) (lf 1728595)) (node (lf 136905708208312) (lf 6936741460621285212172) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11745222795) (lf 1008908582051905594) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 1080969471201902636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 860280996711710732) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 801722104512135188) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 927827290380009488) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 109963377033268) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 882810542942093372) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 115459727441956) (lf 3359031) (lf 3359031))) (node (node (lf 1826967) (lf 963875879145439248) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 9298276005921082507318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 828743699054886920) (lf 139104396091621) (lf 139104396091621)) (node (lf 3482023) (lf 108863999754296) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 13086916652) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 1080983764853276756) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 8707691942095406694412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 113263121031246) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 119852807913516) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 9396019212) (lf 6241869909) (lf 6241869909)) (node (lf 17248952513) (lf 107762072190996) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 117653515894800) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 1080969471201902644) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 103365233573926) (lf 3473729) (lf 3473729))) (node (node (lf 303139) (lf 981897974504865808) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 963880284305670208) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 882806686598234120) (lf 16040911055) (lf 16040911055)) (node (lf 3506557) (lf 8707755018878469062716) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033271307) (lf 963877534318641198) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1008901980485435436) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 9298276025712291807322) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 8707745985290935238668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312403) (lf 1080977171206242382) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 1135043453861691436) (lf 2039993) (lf 2039993)) (node (lf 139103322218715) (lf 891817740586237988) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293461) (lf 6936741473815424745508) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 100059182432272) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559225) (lf 123151745450036) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 13557555274) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 103365502009386) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 1080983764853276688) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 9150548936441364922432) (lf 7315480589) (lf 7315480589)) (node (lf 16846315731) (lf 990907372917112840) (lf 16846315731) (lf 16846315731)) (node (lf 100066497314832) (lf 8117477227315245695044) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 1335431) (lf 136352529055760) (lf 8707809069770579001418) (lf 1335431)) (node (lf 58827831894059) (lf 819740897712701468) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 1008923977697722454) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 3020136461) (lf 107214598209590) (lf 3020136461) (lf 3020136461)) (node (lf 33538930286613) (lf 102260219002924) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885015) (lf 122610042732552) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 7231862348601457147924) (lf 2056431) (lf 2056431))) (node (node (lf 14564139169) (lf 1080987063388209219) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026805) (lf 1008901980485746734) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537184) (lf 105014769811498) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309867) (lf 8707709969688055742500) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 1135007169977434128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 109964384813188) (lf 7896134305132256542774) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846250187) (lf 15839518828) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 120958225186866) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483200005) (lf 1008895937198424092) (lf 129756868477016) (lf 2483200005)) (node (lf 59927477723173) (lf 864776895999770652) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 1117005965339295822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615723) (lf 7969759128750899150860) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892968591) (lf 1135009371618508858) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 13422460972) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 860290892316508172) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 7231952420594004721684) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1008892084880637968) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 1080963973643681844) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876131) (lf 990896933999181884) (lf 1876131) (lf 1876131)) (node (lf 3522871) (lf 120957285662756) (lf 3522871) (lf 3522871))) (node (node (lf 4362346525) (lf 1116998268757737488) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168874) (lf 846766893925957640) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408249) (lf 8117540271112959230008) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355835527) (lf 123151745122339) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 1116978477548601372) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 1117015860944044116) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227553884) (lf 7453331359479384997900) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161240211) (lf 123158725681248) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 138546787287084) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 1004406080929234964) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8117540251321749930004) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 136347495268368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 117661166649396) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 108864469794886) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 11140923430) (lf 3178821) (lf 3178821))) (node (node (lf 1351843) (lf 1135020364117164048) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 1117002671636545600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 12348489736) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 111063291478076) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10403029131) (lf 1135002774548742190) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 105557411659820) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 9298276037806919712880) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 7969903243938975268876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691175955) (lf 119859854393428) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 1008901980485484590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553499295962) (lf 1004421475165995044) (lf 138553499295962) (lf 138553499295962)) (node (lf 3440925) (lf 8117333094534983532580) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 113254932578320) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559289) (lf 1080981565829988404) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720617126) (lf 14093639762) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408215) (lf 8707836073776157229098) (lf 3408215) (lf 3408215))) (node (node (lf 10847144912192639614982) (lf 1117015860944044048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 893021) (lf 9150593972437638709312) (lf 893021) (lf 893021)) (node (lf 2023543) (lf 1062970465587003400) (lf 2023543) (lf 2023543)) (node (lf 13423108112) (lf 115461874925636) (lf 13423108112) (lf 13423108112))))) (node (node (node (node (lf 1597579) (lf 783715955829489692) (lf 8707854105766852788298) (lf 1597579)) (node (lf 837765199679471754) (lf 85767544537116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647185) (lf 1008926176720978010) (lf 647185) (lf 647185)) (node (lf 13872528070710259417176) (lf 8707601870102859120652) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10470137994) (lf 1135007172595253302) (lf 10470137994) (lf 10470137994)) (node (lf 11363464596172608782372) (lf 1116994970222805036) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16711885001) (lf 129755190755336) (lf 16711885001) (lf 16711885001)) (node (lf 2023647) (lf 90169885884436) (lf 2023647) (lf 2023647))) (node (node (lf 118759605059732) (lf 1117024662070427760) (lf 118759605059732) (lf 118759605059732)) (node (lf 33539064504365) (lf 8855446057362144362542) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013431976714764448) (lf 14966669354) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359023) (lf 882795693897973796) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 981886979388424208) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 828739301008310280) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 7453331383668640809016) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074117765) (lf 1135014318951071772) (lf 15838576744) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 9298023790048298139676) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035172900632860393480) (lf 107215269298240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 136352864600108) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1004411577950584844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 828743702276407316) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 95660598984720) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 102260219002932) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 891820491177246788) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 6936741474914936373286) (lf 3440955) (lf 3440955))) (node (node (lf 6510092321) (lf 117661166649360) (lf 6510092321) (lf 6510092321)) (node (lf 13490503876) (lf 1080973874214862906) (lf 13490503876) (lf 13490503876)) (node (lf 7584211023) (lf 11006148616) (lf 7584211023) (lf 7584211023)) (node (lf 3539321) (lf 12348883000) (lf 3539321) (lf 3539321)))) (node (node (node (lf 891803995751956615) (lf 136350381572140) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 96218744414351) (lf 8855419025868775440412) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200349672429731860) (lf 1135043453861691476) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020088513050138345532) (lf 8707709956493916209164) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 46732801122323) (lf 131954818703472) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526455) (lf 1008926169741606956) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1062954525352886292) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 1062930883168501780) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 109962840096784) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 138551887888436) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 13288333382) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 97867943788586) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 131948912214032) (lf 1351717) (lf 1351717)) (node (lf 761931) (lf 8855365002464456196160) (lf 761931) (lf 761931)) (node (lf 13577380161132323242088) (lf 909834881834975240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539327) (lf 8707836083671761879100) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13624270987) (lf 105564055535668) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 117653515960364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 105014366601224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 8117513225325939146764) (lf 1056879) (lf 1056879))) (node (node (lf 1237127) (lf 138551552344148) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 837765193840148526) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 1062972118612672548) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408159) (lf 6936777502612443775012) (lf 3408159) (lf 3408159))) (node (node (lf 6936696433977169445004) (lf 123151745187856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 1117015860944044084) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 14496292952) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359067) (lf 11409358890) (lf 3359067) (lf 3359067))) (node (node (lf 12282290311) (lf 1135043453861691408) (lf 12282290311) (lf 12282290311)) (node (lf 6241689613) (lf 9298276011418640646208) (lf 6241689613) (lf 6241689613)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447)) (node (lf 113262784528400) (lf 1062957271447568452) (lf 113262784528400) (lf 113262784528400)))))) (node (node (node (node (node (lf 1106053) (lf 123151745048592) (lf 111063962566726) (lf 1106053)) (node (lf 1515687) (lf 85767544471580) (lf 1515687) (lf 1515687)) (node (lf 131405532717255) (lf 117661166649428) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 81373255860236) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 123156241842228) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 109963377033260) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769429) (lf 107764957872136) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138689183988937637950) (lf 118756651761676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 1008926174237950042) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 109962840408110) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1062972118746890278) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 8117396144929766834212) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615890572) (lf 109963377033232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 864791189650931766) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 14967079004) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 846774593460338738) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 118761349382226) (lf 872488965)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 794641) (lf 1117015866312949856) (lf 794641) (lf 794641)) (node (lf 141303956054201) (lf 91268860657676) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5301739535) (lf 102265520816186) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 963875879145439276) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 860268902083624972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 8707628896098669903892) (lf 2105473) (lf 2105473))) (node (node (lf 1946378251) (lf 837755296490422288) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 14966734898) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 8117477209723059650596) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 109964048203792) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 9150593966940080570422) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389500973) (lf 9395339272) (lf 8389500973) (lf 8389500973)) (node (lf 3375473) (lf 8117450199120411656248) (lf 3375473) (lf 3375473)))) (node (node (node (lf 882795696851353733) (lf 102265520603180) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11142112669538808283150) (lf 1117002669220626460) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 1117010363385823316) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1117005965339246636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1062954524816015372) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 8707709960891962720276) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 13422133264) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551351550138) (lf 963875879145439284) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990819) (lf 1062957277017636932) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 101166210285606) (lf 3375425) (lf 3375425))) (node (node (lf 1843361) (lf 138551887888400) (lf 1843361) (lf 1843361)) (node (lf 6107553867) (lf 9298239979323086733370) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 846774590507466760) (lf 16175194319) (lf 16175194319)) (node (lf 3416479) (lf 882808888037507132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 145136608681988) (lf 837765199141748782) (lf 145136608681988) (lf 145136608681988)) (node (lf 1974465) (lf 9150666010240467468316) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 7969876222341210996748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046450943836164) (lf 981897981551394894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581241) (lf 1135030259721961516) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 860285396368900132) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730843) (lf 1080959575597105168) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 1135020364117164084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 111063493050442) (lf 7047274535) (lf 7047274535)) (node (lf 3277139) (lf 8117414162626811232298) (lf 3277139) (lf 3277139))) (node (node (lf 88255274414894044026257412) (lf 1117010363385823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5033730061) (lf 1116998268757901376) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 945866977925742600) (lf 7718199347) (lf 7718199347)) (node (lf 95668450738192) (lf 12617318460) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1597573) (lf 131952334995472) (lf 13288407110) (lf 1597573)) (node (lf 32438747504683) (lf 900815593455075356) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 136352864600148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 6936714439023520940044) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946296333) (lf 837769597188259894) (lf 1946296333) (lf 1946296333)) (node (lf 33538661834773) (lf 1116992771199516716) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272279) (lf 122609103093768) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 9396092940) (lf 2105567) (lf 2105567))) (node (node (lf 12416458901) (lf 1135026965952036954) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150619963546) (lf 1117002670428586030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 828755796300333098) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 7969840206738331500580) (lf 3211559) (lf 3211559))) (node (node (lf 221199) (lf 1008906378532012048) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 1008916279908368438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1826920) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 108863597101106) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 14093713490) (lf 1409392645)) (node (lf 59927477723179) (lf 9297996768450533867548) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 1135043458961997944) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315055288) (lf 7231889365801174908940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13892706443) (lf 1008913531397734458) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 1116998268757737516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 765688908842614796) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 8707664924895688933396) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 85767544340496) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 100061195714612) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 909832140706365500) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 8707836070477622345764) (lf 3408183) (lf 3408183))) (node (node (lf 1564815) (lf 981890277923356688) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 900825491073138746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 882786895388639240) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539313) (lf 8117477220718175928376) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4764803079) (lf 117658683621420) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 981870486714220572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 1117012562409111636) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298289549712696230074) (lf 101164465455116) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 13423370324) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 123151745450028) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 14966423564) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248821441) (lf 108861583835156) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569877) (lf 119852807585808) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551351550108) (lf 1135012667535654964) (lf 138551351550108) (lf 138551351550108)) (node (lf 7047258181) (lf 14966882372) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 1008919572671741968) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 981894682815184960) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 909828284765110280) (lf 16040911023) (lf 16040911023)) (node (lf 3539325) (lf 108864268189756) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2885902347) (lf 1008901984982138926) (lf 2885902347) (lf 2885902347)) (node (lf 30240126951443) (lf 1116988373152940076) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441649815) (lf 9150666047623862812768) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 107761535320076) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537312389) (lf 1080977173353726030) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 837765192095268910) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 909832139095752740) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326229) (lf 7231889378995314442276) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 102258474123280) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728441) (lf 131948912214068) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 13556768842) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 8707755008982864412714) (lf 3490133) (lf 3490133))) (node (node (lf 30239724199943) (lf 1117012562409111568) (lf 30239724199943) (lf 30239724199943)) (node (lf 761925) (lf 8265123235300205346880) (lf 761925) (lf 761925)) (node (lf 16846315699) (lf 1062964968028782600) (lf 16846315699) (lf 16846315699)) (node (lf 102265520603152) (lf 8707773037675025088580) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 1597575) (lf 138549404860432) (lf 115462277578826) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 837755296490618908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1080981571735781462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295513) (lf 7969732107153134878732) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85771370446980) (lf 963877534855512118) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638464533) (lf 981886979388424236) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 120959097602056) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056415) (lf 8117306064141126238228) (lf 2056415) (lf 2056415))) (node (node (lf 101165808402580) (lf 1080987068958376032) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738222026797) (lf 1080959575597416494) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474265) (lf 1062954526829281322) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375405) (lf 103365099356196) (lf 3375405) (lf 3375405))) (node (node (lf 1319067) (lf 864793387331960848) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 9298086854736732602422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 666609712007053320) (lf 16846250155) (lf 16846250155)) (node (lf 3309923) (lf 11946229810) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630683653) (lf 1008913529384468508) (lf 1062970465587101788) (lf 4630683653)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8265123242996786741326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 8117333081340843999244) (lf 8389615707) (lf 8389615707))) (node (node (lf 927837190347636870) (lf 109964250579008) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107957911) (lf 117661166649388) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 1004406080392364044) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 7305739396888977145876) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 1080949679992307728) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1135007169977434164) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 1062954528037240892) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 1062939679261524004) (lf 3277113) (lf 3277113))) (node (node (lf 6509830173) (lf 1135012667535654928) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 9298023806540972556346) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554371817700) (lf 882795691481792520) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424633) (lf 118759604551736) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208417415) (lf 123156241842220) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 1134992876326518812) (lf 11745419407) (lf 11745419407)) (node (lf 48933972254741) (lf 1135030259721961556) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025499227553852) (lf 7969840193544191967244) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14161436819) (lf 131954818023459) (lf 14161436819) (lf 14161436819)) (node (lf 1405158271937331252) (lf 1008923970718318636) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 68725718605853) (lf 882810540257738772) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 118757188632596) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 138546786959376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 123158724870196) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1062958376529264710) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 129753513033766) (lf 3195205) (lf 3195205))) (node (node (lf 1368227) (lf 117653516222480) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1135017070146060352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 882808885621522440) (lf 62129856946281) (lf 62129856946281)) (node (lf 3441023) (lf 8117513251714218213436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11476770955) (lf 1135014320159031342) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 13422198828) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 105012755791880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548160517701820) (lf 8117477196528920117260) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5838659603) (lf 123158389325908) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 8264961095818015064110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155868) (lf 1004423674189283364) (lf 123160135155868) (lf 123160135155868)) (node (lf 3490077) (lf 765702103586127908) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 5637570576) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 1008926169741606964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642341) (lf 14966997074) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 8707854088174666743850) (lf 3424599) (lf 3424599))) (node (node (lf 12282355879) (lf 1135030259721961488) (lf 12282355879) (lf 12282355879)) (node (lf 761869) (lf 9298167925027583557696) (lf 761869) (lf 761869)) (node (lf 8121147507) (lf 14764703752) (lf 8121147507) (lf 8121147507)) (node (lf 13422321680) (lf 118760409858116) (lf 13422321680) (lf 13422321680))))) (node (node (node (node (lf 1335443) (lf 878297595318222876) (lf 120959835799626) (lf 1335443)) (node (lf 1053944579064422562) (lf 1080949679992504348) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096335) (lf 1080983770759037018) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259417144) (lf 90169349013516) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771370446980) (lf 1135014320695902262) (lf 85771370446980) (lf 85771370446980)) (node (lf 11363464596172608782356) (lf 1135009369000722476) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1117015867454570696) (lf 129757338238984) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023615) (lf 91269397528596) (lf 2023615) (lf 2023615))) (node (node (lf 118759605141654) (lf 1135039060579942512) (lf 118759605141654) (lf 118759605141654)) (node (lf 33539064504349) (lf 9150593962542034059310) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005191840) (lf 860290894866645042) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408175) (lf 8707745998485074772004) (lf 3408175) (lf 3408175))) (node (node (lf 1826977) (lf 1008908577555300368) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 8265105215404137693238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 846753699786227720) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 8117414170323392626744) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 95668450738220) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 927851484870721564) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 981902380672499858) (lf 9150666037728258162766) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 981890282822516800) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 138551887888428) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 909832137485139980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 8707691946493453205524) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 3490021392) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 1008908577555300404) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 1004413780731969604) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 8707628905994274553894) (lf 3473723) (lf 3473723))) (node (node (lf 1319069) (lf 119860189937680) (lf 1319069) (lf 1319069)) (node (lf 118760746303684) (lf 1135017069743407162) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 1062940778772611080) (lf 7584210991) (lf 7584210991)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188959098322862084) (lf 136352529055788) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 9298140883638609985564) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672429617172) (lf 8855446079352376918102) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020102025498287898684) (lf 103363488743436) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 29139004465157) (lf 136352865214584) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 1080983764853276716) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 1062972117538930708) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 9932963860) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 927837185984806928) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 113255335444532) (lf 1564847) (lf 1564847)) (node (lf 129757741613220) (lf 14966898758) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162439) (lf 6936804527508742930474) (lf 3162439) (lf 3162439))) (node (node (lf 29140078338053) (lf 136347495596048) (lf 29140078338053) (lf 29140078338053)) (node (lf 893003) (lf 9298086860234290741312) (lf 893003) (lf 893003)) (node (lf 16175194349) (lf 1062957271447273480) (lf 16175194349) (lf 16175194349)) (node (lf 10939293740) (lf 118759872987196) (lf 10939293740) (lf 10939293740)))) (node (node (node (lf 11476885643) (lf 13086916660) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 123151745187884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 105014769303560) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 8707809035685718540300) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 981902379597906006) (lf 1499287) (lf 1499287)) (node (lf 138001394393267) (lf 8855274920576303972398) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553499295900) (lf 12819136548) (lf 138553499295900) (lf 138553499295900)) (node (lf 3490079) (lf 801730900605157412) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 131948911951888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 1135030259721961524) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 14967046232) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391835) (lf 129753781469226) (lf 3391835) (lf 3391835))) (node (node (lf 15503646887) (lf 85765396987932) (lf 15503646887) (lf 15503646887)) (node (lf 7315431437) (lf 113263120121934) (lf 7315431437) (lf 7315431437)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575)) (node (lf 10939432976) (lf 13154189380) (lf 10939432976) (lf 10939432976)))))))
set_option maxRecDepth 524288 in
private def p30046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f2188c35b06210c2e1ad830a86130d6c184420183ae0802111c1d904452aa603d8aa884fb076c13e428183b60a02222c387088910fe1c3843e87670e0c1d9447d8a1a11f223dc50d08f511e6286847885870d7416142c786ba0b1a142c1db050909fe0ed827e8507076c141422583b208921dac38307690ec61c183b0875b0e0c1d643af87060eba1eac38507a90f5e1c283d688870e1c22144778a1a11da1bbc35906ed147e284851e8983142c26044bd8a1612f225dc50b097512fe28584bea0bf0e1482f451d8a12147228dc5090a3514862848520a2af0e0c8ab515585ca455288cc387223143f60ec90fca11f1434847418783b6061a84ac35d21291bf637e8194a2d7136c894516982be06c28b3c037071d1de63c887788e631ee4398516580a606c28b1c13502f94586129807b0441457e2b8862a873715641cd515d838e126408f515b8b5616b42a45159827e42228abc05b0ae60ed2056c0b1015a008a1c7c37b071d45561ae860701fe0b1a8a9c5010d7614528a8c64109e219ca220c3870881453e197914d89ba44a28a5c1b5063245260948154a28f1acc2829143085e1df43bf87d30f8e1e243ba90db0316118a8a2c6b3090e137489b81b70f26055437cc7530df144a60de9128a28704bc31d842f09494506321830aa27f121c2418beaa27b1434284849ea2770d7407f82c2a2731e343dbc7b90f6d44de28081b709ba145289ac251043d44ce7668ff708963fd2898cedb1ff61144815512f8d161a4c33750e386f600dc07490e3071d11062f884409ea33a7c7a884511e9d44b66728d7708a2353a895cec91fb33f642288fca8883035c22051298a021aec28a90b506d1449e01d9086a24b142424c81c70d82147a186c35b0619448e0cb81a1022d44860cf81ad022d447e022839aa23b06fc0d08180a237033422151198a16143421e51178ae215b43525115837e045a889c387019a1102888c6430619170e35f85c2a21f1b0c1bb510d870e1102885c565009e15ec884c063220f1e7c372c7870dc9441673984051cf53fae7f584051fe1440e052824c861f0d6c187510186b6190c18750ff826a060a87ec5990106088a87dc6a90cb143e62e785cb0a9143de0e8806b0431148e3658522a1e727d40468a629cf339e48798e6907ca3a22879ce7921e60f8c73650f58a9e0e3a879c3e91cf339e473b83fb1cc543c61fb83f307c23fb2877c6ab0cb143b60808478a1d70fac1f38ff8a1d3065c0d0811883d707540f5475b8f0e1d6a873c1970342047a872c6eb01d11bb63c386ec83d700f40f550e38eba1bbe3a286eea1c337dc2278df0a1bf14dc29c864ea1bb038c0aa50db890e145286cc3590d9e07241bb50d78d9e148286ac5bf06ae029412550d38d5e0d9a868c5550b0a0744035909d042e1c4c38041218d9e0482867c071042d1c9e3df8726a19b168c2cf8ae6824314240e48522823b04740cc8120a197035c22242b186aa0ac23abc6e30ead42ce1a890b2a1930e0c02a80b50769431e03c83d2a18b04dc09983d2a1871d1c38ec7d30e3943063c586f38f8e1bca85fc1c5217b040408f40a18c7e18f42a4409d813a002405050bb80f20f5285cc64109e219d2209c50f016a104a85bc07907ad42d63a7878f8f221e3a859c1bd06d542c601d80c7004542be07f81c505ba047a856c63b025e0bda855c35b0c96170e2e186a4a153142c1ad864d0d490e5e0218396830f17c406b8280830b06140cb8186a14f15440f250a580c21f0638186e38f821b8a851c03b02ea03c2850c04f00c518c632186a48c5b18c4345862ca13f1afc337509d839a00c411b81e6a137071408d47b1812e05740b481b08f471ec43d150998bb615e284bc1bf038a0d1236fc75b0dbe1c2482b50958c22041c16341e380660744114855703c5424e2a28531073542462f7864d0505423e308810708f1423607586eb8e0e1e94375508b807e0e5a844c6410979421e03b8096a10b14242915081870a4202841c10f021206c2840c59901060f5283fc07704a20882063c0c9018e06c283cc4750c251c3683c870c88271744209507d8a1e174420b4679845e3bd21cac381072919de33b86890cf141ee28784128ec31e1c3b0475f87020e6a36ac6d50ebd41e63df879a8e271efc3895077803203c23b3c10103611b6e36d87668f3b15941cf46d98db21e721ccc38107311c3e3e0870ea0eb032c07850738f7e1c32838c1d503d516e606680f08b6b16e429785b4a0df04140818022a0db03f407d8022a0d7190409b84bc8327064c0c7863905f2196c834c7390fa61f0a1b4c35106d1419e06582809553075c12e821c952f2aa41948315152e2a642628a949553419c834831d155213145555069976a13145d95067954a2ec618e8bb0a0cb277c4ed848513ad418e0cc81a1030541860df80ff023d417e099813707ad41761ff8fc0a0b71a44347816102da06c282cc19b0346060a82bc1cd03c5413e0eb853904f20802826d04d209e3c5c1448f8aa09b413414382931e0541563488689026a0c32829c385070241467e58fd507c63f8a827cfa3209b3c341468f84a097309421389c2a093109420d8c00a08f014c02b81b0a08b0b8407f811ca08700fc1cd5041807603c26cbd0411b2e009c0158dfc9b2f41046d480311b2d4106014802f006a366281fc1bd06cd) (ReplayFast.packedGroup 6 0x43d410f89a3041e0c5c8bd874f0e921d1438c823f07ee0f84927915113de18ec8cd524f8cda3de2926c427249143d6321834121e949268c6826704ca27d45fa92492497107461d5249a31a2c7c05281b915ca1afc2e385e30b3a16ac0489249248e2f0c32190f5826a440491d90f50441491e1078317248d492618983411786083c923c23f0e2e1c6c38e874d049619f41b45245984e27142108c04a487106421389b8a47f48fc4fa842513f1490609a9110a47f109c2148c6e93270b3c4c9523d8256134486e523b83464584187522fa45e04ec13e5239809a07d2917c187245e09fa91bc597044548d631b865aa4670a0c84885f1097948c6349860b0c22444c25e522f8bde12f2916c69321220b1a915c26d215948a6065827ca44f145489a86588327083c0c95225870e0e1425d5223841e4352910c5ff0561487e09f84bea43b46840ab471f8e761c7a8d1c1290c72468c0ab521b8202433a38ac1a3097d049610c804d000a1c5206dc0db024948660e191cea42f00fc1cd51e386b6478a90ad1350a292e062cc907a96b715bc1d9498196b626025bec6cb23792d6e2138b7d08522e045ad92138d9645ca908c3a70821483e24c8120a41b1b048b951a5844208742cc91a4a41718cc18752098ab641c2903c1bf030148161d38414a40706fc87f5201841a0c3a8ffc67523fb1a542f151fb8d8246f28fcc2e706ed47de3bf878aa3eb1d1425351f386d2055c8f8c6f70e9d46e68dc838ea3df040423e45eb8bd6184a8e8c12923a147b609881330045474619391d0a3d70af414051e985ce43628f3c1352201479630486a4a3c7191c18691e18bd61a928efc5c1049547760209070a3b715ec8ecc6d90e05475e325830ea31f0ccc8c751d58d3609828e9c12923a318e417c51cf8d9614828e6c58f043d1d9e2868766a3971abc8e4c369238f196c8e2c7a50e9146660779198a387083c17c51c18eee11928dfc48f21794636360918ca37b071c29051bb807e0e528dcc70b0eb946de0d48116a36b18ec1e384a6a36741bc16451b18c9a1302092c12502a946be27f84bea35b17fc07c8464a35703fc16351a98a620a028d3c03b013109ee323813904f60c428d2c141097d1bf637986fca347196c8d0c6f90f9d467e097863b05f1467671a82371ee9460e38e87392306092a8cdc12f094d4666076802284ef09dc1615197833606a408c519581fe0b228c9c559072546468c08368a31f1abc1b4518d838613cc290518b826e12fa8c4c57307651e9e31b84a6831f1e9c38e8739031e092a0c9c6390cb6064c3e1871d0495461e0a0864d097d461635c8368a3071a0417c51818dd21d3a8bfc1bd0d760da43a4871904760fe411e517d86d2090438d874ca2f71aec1b45179a182055a8bbc0d9023145d603c809e8f5f1d443d75173838e45c624c9084831f063c17c516f825618dc21784a4a28f170412651438352047a89ac7a50f15440e03d90f5810641ea875c0050df5436e38d8240a1af06543cc50d38b8e1052868c5c70bc5433e1d1847aa14f1ab42718514a0ff035c2f88282a07f001c00980f08f6300ec3d847dd8bf6451a3edc6b321b51f6628191428faf0fb487547d3805a43d22e1c63f0b851f1e0eb91348f8b0d5c88147bf8a12435a3dcc35121a51eb611b90d08f3b161c867479186fa1e723c3c1cd214d1e0e0ec907e86d70d441b5424b86ae092a10cc1d10431085e0e8821687430df41d042b386aa0aca0fac1cf03e907ce0e781f2849b0d5c126424786ae091a157c355055d0ab61aa82ac85eb0d4c17a424f86ae093a124c357049107960e681e483cf07340f3427583a609d23a9c351207d0d9e1a8836686cb0d441b2436386a20d8a21bc37f086d0e7e1be839e88770dfc21d443586fe10d2253c503094d1d463a987508e871d4c3a147358ea61cd2392c7530e4906563c881948edf1e443b746f78f221bda3a2c7910f051ba63c886e88e171d1438546e78e8a1b9a002c78700091eae3d687aa8e431eb4390471b8f5a1c6a3b6c7b90ed91cae3dc872a8eef1ee43bb47a58f8e1f123bfc7c70efd1dae3e3876a8e771f1c39d47198f8e1c623cac7d30f291b763e986dc8efb1f4c3be47738fa61dca39cc7d30e711cb63e9872c8e6f1e9439b452b8f7e14aa369c7bf0da51d963df87648d0f1f6434347d58fba1a1a3e8c7d50d0d1e663ed86868f2f1f5c34347958fa21a1a295c7950a551bfe3cc852a8df71e5c29541958dfe065236ec6fb0329001636e80048daf1b5c00246d38da600128b6c0430ebd0bde1a982f685f30d4c17c44a58a061292231c50508c51196282846488730dfc21c45158a0214528b0c1d922c10e6e1c0839aa2b3142c8ac5153837a454a8a0c35b2281422628590888a471424291510f86b2443a821c3812085447e1c0911ea1db1434876511186b6444288dc387223542ce35d90b2a18b0e1486250c7870a431a865c5f1219542de1c290b6a13b155484e509183b64242856c353215942ee1c290baa12700fc849439787020e5a845c381211541ae278906a84c30d7c13044178a1e105a10ec1d9043908860ec8220843f076410f44b98a1612e21c9c38107250f661c283d887a70e141e943d1870a0f42833c1db20cd10462878410881f143c20744158a1e1052162c35d05890b261ae82c885970d74165443d870e)) (q (ReplayFast.packedGroup 6 0xc6c53a4d1b9916346a6b6cd1b258e35b2945c28d06b6089c921c2f114e5052617680e5130205246c550e38ea21ef285dc1130785362e35a86211b131ef43a8836a9b071ad41b54d738eba1bbc0734a1586b60d741ac8b2916560c6450a4211842233fc1ad835d1ad309f413f8d5b801614c4838421183ba32fc1088d8a9aaf002c00c809a95fb004404d47a380161d5600c809e869314c41a4443986ba0d6c914421186b60d74914821084270134031421199c2352c01c837b0092159c3d181cf06b60d741af827d04fe02fc00c85e50a7e08946658d1b1ae6114421c9057071e1d54295821104262bf221cc37b0092073c38087650a5610e42c28587094236449578d6c99170d6c1af858f1915355611b90569a8f00ac82b87010e121c0c36a86e50db23342686c04f1a1935162b290989a7b1c2437292a89a530184691d1070af1345e30d857a9a2b0f041cc4d0d880a0e7a684c6a30d224a2a67dc5650af13346027856519a133e629f82248093342410180488df71d8437d4ce9805a4af2673c5370b6d074e10f92b10439012602481d3197f32fc2a8854f19d132fe6a2855719f1074e02481d31a11328629b85ae992f17542d94c878a5a14dc2d947c18b1a42ea1a4c53f0b6d074e67f81d306924adc6ad8c8700721f046504c87990e00ac3e0c04f24e90d261a48d4a800b01ac002434999fe1f041468291051200e495b835b06b2356c69c8ce11a52328402792bd071e325c08983491af619b42298d82992f05e40ba8d8307fa332a3e0c7c11a4932068dc81e483a7074c6404c9188a2438a640d2b706b60d7c6ad8d4b0f82339c6918039192214dc64090570456490a640ccbf1901324601c835b06ba0d7c1008011190232fc82b822b1a191f061ad835d06be09fc13e8539002608020e9c1d31a8a33e46c48c9b0f820f946b34c8b80ee08923e0d2c71a2a08ac95b8d55009e00e40f1c7c120ad074e0f18cfb190e32741f28c8d258e074c2c28c7e83a70f9464681d30bca179c1ae835f19220fec1ff8c971a2e31da0e9c03906f6322c0e9835b0dfe1c2c82b822b1a7a43f463f4c8ba56e15946454d3d8d320d6c351835d06be34f429b859b0402004410e4d3d86b60d7c115821f18fd33ee63e81e3a56e078c69e83f11aad078e0f18ce907e233ea68bc4a900f2110c1eb80130a6e080265fc02d19b9078e2b2804f0056078c6a38cbf0e021c2438186d50dca1b64668c79100c2108c2bc4cbf86b60d643c3905705220a3466b8d2d068a08dc0ba8cb883c700ac1ad8359197e078c1ff8cdd0f0e415c148828d04563344688929f1959337602787c083c700ac0278d171ad21b543c881e30e121b9420e806083c70d6c1ac878703c60a441468cc719ba4a7c69b4d698056013c3708062997f32fc9638d6907ce4a8c66352c786b60d7c962c5990106089265fc3ff07ca4b1403b8083197d4b161ad835f04394af63ae86e700c5012668492b706b60d741af92bd0a5a152c29785310aba156410080490022004c11282851942356c6c58d2519fe364468d837d0aca074c01585850456415c38086d50a560e842f38461221a35ca961d1d90af14b060038398a57f002c3af52bd9a1206ac0ce875f00864aee1038116a3b715448ed87868f831f0403152b98f82415a686c21d1a19490e10f8d0c81d3030414880e8800b00143844c01a486300420e89c0a56f0d741af92b58ae6016c10052b3806a0a5c07452b18a6e004410052af8b1a42da956c01101314aae25490b6a55302e403047a386b60d7406b85f1050916a63d185a8a54f1c943ea52a58356067408b52a386b60d7c94952a186b60d7c8e6529f82ea0d1294ec55d03d54a6e2ad81eaa5330d6c1ac8344a08305dc82052978172019a94aca19142e0c6c510529380ee0872074c0e90dd61e1a948c565009e0e82947c1dd04154a3637581e4a517178c944c35f06b209a2943d0e503c94a1619687b8a5070d4c31c8794a5034a045a1831b16754a06190832d175d49fe18d80f90bfe09b416782b10f721cb43a3527da092270c6018421184949ee21783c7099a404a8f0c5ef23c149e631c865aa4ef040408c527580c649ce3e081e4a4e3050432684bca44f1ab49135181a3020daa045c08b024e055a937c1290c720bda3dfc1c90f7d49b60e1851ea4d717fc07c82b2a3a70cec10791d2a4d31cec3e851a38aae0e3a866c327234542c603b81d92161380e70190cd15c545e68bc85149c0743342d38c7082a340f430d8fbe829f053c0a88e02a4cf168432f5265820e11f2931c5fb0c41498673c87d71fda0ffc80e40d181aa03440d8525f8b46167c576524b89be138426c8a56a2a3492c8a889f4a497109c925525d8d5e18dc26991c8a4b70d6c09a81b0a4b313bc29052058166171c90251eb826a0c3a61acc350842277a8e0d04f23d543d68c690f5247d30fe0fb8260987703e42ff91c10e952e0611085c91701274e4e98c6f13f2108461f49d393a610ac2118c3a93a727d420f89d2a4af174405a8414a44303e49105255862e083c8cf5253a4524132928c269249f07041a182e7221d45ee0de820f062e18ec097917b05f21cec3a4524d80ee49262c78220a3cf0d048f3519b837a45ea87ad249249a43d48a8c41913a543d69248267249a26d413286bf0b8e178c2e381bd12d2255435f859d0b56) (ReplayFast.packedGroup 6 0x4b041d74c43833e069c043900f02fa34341f68cde939b3394284850b0a1e350c6a98d2d1ae2310c6bf913d076e36046a88c93080a02e44e489cf098a27326c0cd431aa635c46218d7f227a477c6c0513d8d1e1a7494c913ca3bf0edc6af8ca51397101405c89ca9b03350c6b884a3188636046bfcd2d0d1e1a7428586291afe35dc2518447189d310e6a18d531ae234b48ef85090a1a142c6bf8d77088e310a8efc6151a5a1424286850b0a1e127c1db8d77194a357c25191de9b031a3c34e92991b01354e6a98d4e9b03142c6274d5387fa350a682c50d0a1e34148ab8d529887128c625848518853596286850f1a16455c6af4d439aca36048e48d429b030fb46c05299822618aa6a1c3e71a854a5e2c785b0a51b00c482b528b81960a0a642c55719091e5e30e87b70f2d4a1e05c840513962722932c0510ad20e7a921c03f0736490a4e5c50d0a16143c4e5842f1399490e34b868f0a12142c27a84f702f619c28f9c531257d339e2968ce6a3bf02e420289cca39315648b651898a12067c0d3850b09ee34340be50f786da0d3a872c53905014236285850f010616641ec500f8a12142c27b4edd8a16143c1e983d1001214bc3af4e0585f60d1a6fbc2fb068937ce05591de9bcb1a5c347916d02f215643384dc58c7649a49154d918d720d9269bd1c50cb134ce95c80669a5f1d7437390a09a5b143428580cd819a10fa690c3872195347e2ad91dc9a27142c2878d118b1a0f42686c5090a1619b427a4cff8d5a197a668c6c109e649b2527ca570992293a65cc64d02820c3a64bc6af0c6e47223d6c05b23111cde28084db0fb644e4310470f8d8a18ba318c6bf0c611c1e17082c88bf31cec17b45f78452370a2c1c53f044514a637680e681d3010c0748db0894f1a6c2f144618c8212e21bfc58f0b6d08462c785b283cf094492440e981d200141c98045004a10b46de8df90aa2079c22590e11be60edc6f28565042210ec38186d906fe325c2bc4211845208442c78dc483cf37e40228dbd01d2001401281e68877154482b41e78aa2030c0f3837f8b1a0b661f08dea83cf0b640f38ddb07ee37dc33685b683cf0a640a5908d03cd0b6610883f71bed0b5e2c683d4842308cc2db866d1bb5051e2cc83d681d30fe46fd4005807e01140218559072203a40028dfb07f2369a002c0070012009465c844f089600141088e910a96387c297814720ae1c0c36c852d0e1e051c82b87010daa1c2437287030db2334473983b308c21d94061843b09420f5c13ac3df1cf5051e061822b046a38f472f822305de0bec0a38e42842308441fc8f3a8423009465c852f0a960fe410890570e121b9494b421181860094004823304523fa47bf822305de0bec7cc81478bce0a441088274800b030c298852f0a9614b41bf903d1e723a3c6fc8237000a001c84e87010eca41cc0e680c3004a00241bf81471eaa0134369806b00da3df481183d709420b5c12181f30a5215a421d900f08c20eca16bc0090441051e003909d0e0e1cdc38486ed0e021d940e680c3004a0dfc3d682010542081c7de82d701ca0b640da86b50296051c1b4874b0e9e1edc3a2861d0cfe17ec2fb85f9087614ac2c184a68f5b090c12887ad1ef9335e08a810d0361334e27a813709fd331e27a84ff195b04dc26040038006018a074ccad01d232e665c8e06997f159c02681f299730fe47704cb59b320fe46dd4cb38aca013c1cf4cb18aca3432393c585046243da21bc6430ce107d62b3923881d314c42a58025001610dc70f8da703ea03a472141f58186387c9598e4f1d2207d4943470f8a5242620fac29905020a0c72f82a1056a0bec7138e3d0ace013411581f50e4e415a21bc0c30a62152c296802500160dfc1fc8f3b1bf607349598fbf086e3e64658829905020a0c7f482a1056a0bec7ab8f7f0ace013403581f50e1e1b5a658d2871e7510de0618025000e179c14881e50e021c2438186d50eca1b9436c843708c20ecc6689010995b14c42a5837f1966030c81e8f391d1e37e411b8cb1000b0734012800b05220a6414b8cad1f2e3f9c7de82b505063d5417d804d1efa001482b4cb1818600946584cb39dba0fe47024cb1a1ca4272656c29105023e5a653c10108ed322e3089264990b00e40f34a15806200ac6d0475b80761d563aa80f0842308440f247278e1e1c0a178c55700720792060c6b506ce438c310406980d20bc40608cd684231c9c38040c1842234840608cff052200d41ad8359068a05140728cbf25190bc60348cff04220bc237fc6dd0e8d0bc66928ce10aae00e414880c103ca1c243769299028a0392139c1b523e503ae94680ea8293155c01c905680d333fc10880691a5a32d40a483f11a6d052666980390aae347c060829103ca1c04384875b190a322c688837b0092073c02686d300e234bc2c6838f08a2116469992ab1a6901a667f8211033a06946898cb91962329c0be80390aae0a3466381e70e021c2438586ed01820dec0248a1505460aa46598d1b02920bc40348cac82930d6c1ac8b39167a115c0a440698092073c1ad835f06b209cc18c8af103e207bc37f86d30b0201a41124d1b81820392663c227046a32b49508cc69a2733fc1088d1b1a26089c6c84d1384223484146835b2546490c6894d91a546344a6b6c58d0b6d346e692928b1a3635b41f28d90a553))) (q (q (ReplayFast.packedGroup 6 0x129631d812f09494cd60038200a66704dc2215331826e05fa997c31b0c721962996c0b703614cae0db8928a6531e343c587b70f4a188433f90faa64f01ec1105325a21a1302991c6370256055632c91a102a94c863db87a5262d42d619690b481d7030c075530b8d524c2a98fc4f12315257e4af841912c937162818dc49627109c20e8b12a63b0cd435485a709d605648d0865ea42b023c50242cb8916148a083c107059533fe90a8cfea63703e423153198cda1efa6e2c3551b890b7e16f862aa5674acc79c4cdf99be01820adc15b1b794c5e32b867f0c414c5619f8282a6271ab426d8514a6230684165530f80c21b5e37186d6a56f12fc25c813b22193c9695b8f24a61b455c1de52738e620aca02fd27300bd4bb602792ed19f54c2e272865ea613137c56a4d33805634ca329c6531f754c1e19590b4a60b050409c84428e0b041c16445a98b521c1297cc0d325f148d68468cbea43b04ac90e923482b736c41488dc882b305640c4815aa60704a48a2c0e322894c065b2897f08422dea97fc98505a225c2935c72d24d54ba60a083109e534ba47948f1f07c63cca97ec567197e1c36386857893a3274420c89f297bb2f742108bf28e6f17f439b52fb80b211bc1d952f985fa0a0a37ac72b0de94bce3548620a55b001c9564a8fa5e62a3c1678aaea5ef1d2c398926aa5eb00a46db52f385a20b5454252f18b3e2a0a977c17b013942d68a990b50ea54bb68838060a5d707dc38352e9a5d23c6c1f48f18a5d30f941fd8f26958b108456252e785aa3e8a54fd2e7065a0c5454f52e795220c8455852e59caa0f9472852e387ce3972970c07701354b7e0bb875aa5bb400481283e71d214b6e0678280a57b0c3c8f5813d013d33ce3578cf2a57306e495c47378d521cda8e0c0572381499e35592668fbb12143ee4c938996324a6aac0311aa90e8601a83a0a2cf153c8b3463186b618c26a2c54d1a8946d609791b4a2df13448b747db8a021f6a937c10525794966015843a8e0f03fc3834a15807228528dfc32724dd463e0e192588fa706d48c7479d838e46fa1bdc37b0fa507460e8879c8ea71aec3a944a381b2128a835c50b20d54b660ed81d925af0d1c1a7813506214b5625483d6a5a705e407852d1818e03c239bc4870e6d4b3e2fe82b0a59b13bc90c52cb826e12f2964c1c30a394b0e02c83aea58306840cc817ea57f01540d852bd83fa0b2295cc36321861f1295bcf8f05223b3a959cf9705223b7a8fad1e10505447e0eb83830ae60282527c485149d446658f80a513e9432e136829ea133166404184f107ad36562e48548895f020425783d69ac301dc1114d2f8d1a1a543374cf78d7a18a2679c4d30c6e48d492e87cd031247d264cc1c106ed324e09581b702ad293e35992629397157488f476fa18e358a075c03501d517965278a5088b734bc1c743c9a13227321d0c29703c908166198c530842277206ec2fb069902fe102803501ba03646b285650a1a142c287912d070e432c21f91191a4e02fc00c85e50a7e0a441ec8d71194a15440e6837d009e079438086d50da614ac1e48cb2840b340c84c82051a15037606e85591dba35c41ef8d9481bb3594286850b223e324c82180dd257e10fa06ecca501b2365c76e838901ba32ac67889cb19e5037602784c306fa15940e685512142442c37086e70dc61b543d0870319660e842bc81e5090617ec358829701ba188436987bb0ede116c218852b079235c2649d2b71932113c6798c930056013c03186e10daa32cc2028edd1ac132662b28cf71932154495986e10dce1b543d08cb3083615e295bc3810a1a142c28790cb087e446400c853f07b2340c6528d271ae215440158291080a079465987618ec21c22959cc99256300a4850468f8aba01143475299a586079293ac175234d4996286850f076e0eb28efc113195134560218d14a35305dc27b509981b244822b2c5670aca3592846d0730dc1320601c8c809a7b01dc1104cfd8b1e1e0a66fc6e70ec5336e015804d24e933662ac908a995327346548cfd19be336c90b8cd899b7142c95783db19b533f64e68ca90a16143c1ef8cfc9a63142c28790c699fb431c66d469d99ca128e251869d174705dc807469d939a333a347c3b70731128e34b868f19fa19bc6728cfd139a128c1048ccf035a1a7410182c923ba14c46988041174534c66ca8d870ca634ea251cce519fa27342518d869a3b032c8d491dc89471a740208209035a128c8ee85310aba080c1648ba319920fec65d4ba38d2e069c0ba834d234e421c00c82810621128e347869d041218ac6678ba31a5a35dc285850f094634748638d309a3b363c350868f1b2a35c48468d1d0bc608bc2ed8aea9747067c104868f06ee142c6368bf11a5606b434e850b05a62e8c10187069a0f477c5344cfd939a347c94d8ca8939b27346898cfc959310845644cfd87f2273466f8d0719fa142c28783d11a3314bc8ee4d07939a363c84c83f9211a34640188c9f1a0e34f421d51df98d6132c638513d84d2081c1304d19846e08a468c50999a2627326c0c40524c935fe2a690989aa7186c4e94d078a1a143c027804d1ab2455c68349cd939a354c6ca4ce9809a33a26a9c3ed1ae1350e2b38578939b350c4e64d518b1e088a6a1d1c907e6353a621c1bd0d760dac85a9152939b336c62189cc9a1b) (ReplayFast.packedGroup 6 0x4ff6336817e80cf006c1eb406582fe021c034400180ce000403253fb875a4e049fcc56f0d491bae94086eaa7ef43a40bf43998ab20e629fac55d0731147e363849b0a3d4e3607780ed06be02b40d8813323314aa60eb8260a54f108c5a8521d882643f4130519180aa0eba817c2e120c13fbe0dc83688dd72f5c18a8bbe8a0f141c1ab85c1254e09320f2c0ff022d039601a81e50dd603925d8c1b9232202f259ecbb1167a29ec18a8a94967b0ca418b8b3c97632a945d88b449a1f40bc7ff4ca1994229dc550832d157d32866508b4306622d72650c329066e2f5a539c52d194127be1178f1293db29cc9548a82933b06cc19d808d2439263602183948bf316541e8418b831606242fc497b8e961d1c39887391fde0ac231fc6410c7e27bc9c689af0d121a4c174862a8c7f19049c689af04ce4fd4320938d135e27b4173864112f6071435889630b7e190c4ce863f0c661a4c88783130686253c10f8933041e04a417c8d0f0e7e1d0c390898d049207b48ca53f58c824e344d786430c7a1a4c16681c512f60b444c691ab01fe4a2c08b538d86c21a5434485e304d14e260e3849b0d8e4212515ca2b2711470606791c08fbb13143ee50eb8aae43aa9c2c6b327194c7e3589384a48300ac3c34d558aaa3552776c641263d1c16308870498330d049204c159dda30546138481183139261fc83df1c914b7696e83f107f20f7c73153f1a7e24fce1f883f91c8d4fc67d483f31c994fbe11b8eeaa7db1acc28a53eb87be3e929d9ce0b27653056776848718293bb66058c0f090a301a705ce0b1dd94fa62c883d09ef73cdc7bd8e8c9c1708e411782351c153bb67768e0f045638b2776c2371dd94f9e899845708923b4a9f2cf131cb608a47b453dfa7be3bec1168e1ea7bf08cc1138e3c9ddf38241168ee29c5f38bc777502fa05e114476f4e2f844e08cc71753cfa79e3a728ced19d27bd456695b82d7003244348ac53e38aa2013c02f53e19e1639341148f609ddb08c411c8eeca79b4f849e6519da33a3bcc1188e16a7c308c411b8db2a7bf3dd474282291e5d39d61fc83df1ce94f765528c43159d4f6e225845520553bbe777822d1c214f6611982271c414f5e72b8f0f04523d926cdc2271b354f568ac82d6a7a708b46d951b98ab24d22642cc850aae00e48dc4c91818632429e8c551207937a61ed83f11bd143ae2a9854f1e6d073e2a885550aae3ff2038cfab08a23eca028c051039e01c48754df19b6237842288df0a79f11447964c15890630528f7d1ef093d4f366cd822b1b313dee1148f7a8bef36942fb8dbaa797013402f519d8456467202fc02b00bd4f26836811ea78f089c7ee53c5a00240d4224903081af17c406b4daf806a36ba9e1c55503c928a65148a3115420c8c5d753c1884a2f429dfc49321794ef65e4841b17a528a6514832f06322a4a514ca05062e28a29ddc47f07854ee608b811d0202127a9dbce4d07c23ec29dace5b046e3c4a9d9ce5d1ed608a478a53b181a210fa9bac5fb26e94ebe2fe82aea75b075c0ea820a8f571eac2ee53ab8d7217729d4c38307020eea515d3a906360ccc51553a9978a0c6453253a7995a13d29d2d39b136d49860d081a9010a41b22fcc5f9259d1d0e1a985fd05a209b43ea87350e86489e9678fef831a0bda73cc48709b6489a3ebce7924c21f5c20083fd1fdd4e8e4db833912e14e6e9cd8929064e265a2fcc5f90e5d4e8618f832114794e7e277918aa73b3e6c7d083e51f391bbe37787a0a71b1ad49c6539b86360ccc4935399883a30e2983c6a903720b5494290e3a1c6498a5c5cb4f05a22e2a5d9c63717654bfe26e9306a4371e9432a5165884a26ca350c6a30d424e0c8b28200936b124c90d40d781ae110a4c9c4ed0cdd25b64b692ff136925b64c982d505a625b24c9c99313014e5e9cb832d066624929cbc93b0656260a9cac1c321094e4e2fd898aa723003400d809880bb0e9c02e538f91aa1064466538d8d522fda9c5c6b506cd4e2651b8bb5064e2fda9c3c56b07694e1635986b517e54e0e02b9360a70315ac1d653778a5a4dda9bfc28f1f0928be18a832b065a28ba9bed22104da2ed25c9c2d517254dee35a86b918554de65e68bd509062f2a9bbc52f0ba54dd62fe8b9e966317ec59852e7865a4b9a9b0c6a30d2a1a843469360a6e716441ea5341836a4d029b8c07500e606c29b7c03f012d4db60038009016d4dae06982fd04f94da602a83b0a6cf164c1105365877a0f0c24983b4a6c701fc0d85361a22e08029a6c5fb2699230e461841911754d7e2d3930aa6531acc994535d8b26087a37ac12901c6432c37a8152a63b025498e535b807a421a9acc32b247942d626d90b4a60f0b549835357836a0ccc3dc90e325e54d5629c853f0ba54d2e28391b50c764d2a500ca0113fe0c645394a0186560c54500415589d205529a7c6a9036e4d3a86ec129063e43729a9c1d703b60b129a8c5931a794d3e19c84e326534ca428a534da50618e419387c30cb14d2e3bf87d0a69316242d950a58056429492c4d958b9a36529a3ca0b06662baa971cfd325c63f229a2c00f003a027a9a1c33914054d0627386b10b3e0ccc32f91c506cd4cfe071808f1c0d4cf60fc805ca4d749ac3d9533b85da1a3434d849d0c5d4ce62428aa6a66f076c1c385f10a91217e42e885f0a91216642b88590a91)) (q (ReplayFast.packedGroup 6 0x23dc2ff897b0ea519d635e85450042181c8aa82830c8647ac33a920325d64932814cff3232640a2a56c5ed087952ae8dd898d02fd52a60df925aa66306fc99854a7863639e2a52d4811d3a0a3c78154a38d4a12c4a4354a18cce1984352549f8cc629caa4ec5b30fad526e16e913aa2f304a42708323012a45e2a4cc4dd22f14e562478120a4f30c6c93c532d8b12162c35250eba6e24cb236fc5570dbd3c7e1498fde958b254c5628ae29e3b1b1c9ca43cf815e0f3a0e7c1cf21d63c7c2a68f1c8dbf00e436f4b7b96f6109c4bf46df8dbe0e3aa4bcfdf1d92115c7e544378d8610da7fed25f1d0d3bfe36c8d429cd73ff47468ffd07e239aa74cce99051e3bfa589c41d17b5257e589895e879f0f3c83d4c818aae3202a4ac5c7270d00161ca80050725524e0808605092a11e2083c611020d4aa69548f20a92312a406b548f838a0792a39cfbf28e6393a325c64b0621345e2b38d16a91b15cc10390950401485690a8946a917165425683d6a913020c2cc8220a90f506c22154858daa32caa41c4a908855206a40829105323e2aa40cec9051a3ac2a3fc49d0239511e0e380ff05c2047aa04c60728114e8619c865e82af04a41938156a58b1b24a235295843a02bc9624a2fa52a28bc9d08a2696832d045a78317150551f60d5819d0412047aa3dc53f0885479628691e4a8f34784142547789ce4372a3ac09504e545a606380f1021645a217ec2fd05091dae0ce81ab0231117e28a845f0ed61e2aa39c2311ec551c67f482311ed904b6190812ca6c7087403d9362a8df181c317546d80e23b02a35d4651d220fc47375469870216bc96e546787ee0fd4736546587e60fe48004ffd87e60fe47fe53f58b1a0f5a990c5430a6a16da70ece1d044e38ea3dcc3f10f714b3e11c8e0ca5533e341488ecc8aa7154c2a7903ca53f153c79c525f88923a0280cc3e1204139d673a8e8507c24062913c5a30b4e316a8dfd25f15d2169c63a45af8a8214cc2d750cb83b24aa284dd1ed02f9355624c811c8e4f1c9c38987011aa933fe1ad8359253d1ee61f983ef1d111d0e251820922411ca602293f485eb1094561429d82ea027a0c8c6af05aa1ee43a593210e91062e3568cfe825b0b4413685fd0c721aa491387290f661f0c865829d25e6187c32c865708aa15340c5873d237e0bdc17a812d04560642294c1c30a45064601a90570a521c220c5c6390d5209b416892270f86195c32c84c30bfa1ecc30f854d0e52432c979845508fe0a7401a80d912f6062c3dc8731055e4b3c2b380f3032203d43a185d728ca14745f182e72135519622a84e301ce1bbc2bc418b85a209b40c552278e5a1ce491354638cae1a042ee477f899e1f623bac77f0ee945e60db9178a8c313bc964545f8d8213b428d545d892643b209dc13f0275516e0809459837e0462a2bc7cf0cad515632c91c52715514e207943720f5514627691bca89f1edc979535785a64d5aa24c1411ade1104a24544d8ebe4b72a25c14128931934186544785d651160e283768f9f1f3ca21c75106d151063028491219d50e63af83b8a80f1a343459406827704ec0115437834610242605431838e148a8e3d1c706cd019e0338548a8531b046c95369874a173420a51b1811e09ca6c9c1c72109363620784110d3606a423e4d85834613026bec641098135d634986890c551c5620784110d2a1c526b7c1412361191632286490a9135762e3907a9a9b162c2c684b89a03177c3524ce38b8e333636285e299471814314477b8e121b940004765817200023b1c40926d11d6601d94308db701e401d809a8da701e404d455d8cda16d2244c145013910d63698ce30a0614142448d4d006e0fcc1f783f107b633346c28d931ade16349558d750186114421a86db0eb20e3c2ab929b1a01122624483930ab2364c1fc91bb199912266518d8d0da6338ca208d75091235f41db94371aba1d8c2ae804f0dce1d7c01f8ccd017250aa2aec54b0aba156468094291b251226282850108961224a1c87650ef55106a20852f0ab2364c1fc83f507be33346c292ab1add5106a209043199951061fc83e107ee364c6b78d850b1a4b54a1fc0090ebd50f6039807920f550ee0148212a873140c28280c3086950de28283b719464a446ae54358daa4a42a19c6cb21a11b4e36994331add1b4e3698d4d07be50d2a19d43728663332a1bc6d31a9a0fe4a1a54338da6353403c943302ee36141fa9435a392364aa19c6d31a9a010c04f543182ea45d2369c3f307de333496f8d8480df1c4c0378219025a1b4aa17c61b0afd50b600981fd04f950ae0138060a8531d8c36a870b0f3649642d18cfaa207171c8819248a84f10ac2118b62a58b4d74962907aa84b13b43df41478106051aa0fc05b283d14760e3851ca84718143155421801a006c04d5047a08e080290ac0912429507e2b983b0a46f0c0c91b541da3c209faa0dc5ed0bd21a92871c6090d4a17b423e5069a0d20be21b5c1b90d6a438c1b5541983660cec0468156a82f190c1885415a16e192c2cc830ea82718dc2678654a82306e4a07c33106d1451e0559146a81b1bcc3a483628c07180c3008548a8171b148ad86010c5550261729194a80f0e8c86781a9082909be13782b0a80b122c1d183c0a80709a490ec0b50ba248726c4c6b305aa36245275401879a105a9ffc3a324ad) (ReplayFast.packedGroup 6 0x1df443687c3265e22ea3bfc4e50c720e041c28387085e1dfc7fa90170efa0f943e18654903f16742f1481b901a20540e18837105a4bac3548639103e206c1928e790cb206260c49068903f203440a81c3106e20b43ee88bb103e083c40d483381fe0b7491647dd8c7206f4a53478192161dd43bf41c38f0a0e0c1c381c319162414282880d107a234440a8d7d11fa0d4c1c282cb0f02243c3ee87d912361d14419891f0d62214c3cc93a911e11e063c2880d107a10cc47194ae8597130c4bd88fa838720343c2883d11fa237448d843311f61e14406883d11ba246c219890f102a0d4c47e88d1113e21dc47881c31afa0ee48da87810eee242c4828853123e0b2c470485386a61ac442948778a0635f41dc8383070a0e1c66894bd10ee247c46386b10f321de44858d8d120923763c2881511fa23cc46e890e91e71e14471841911e1238e3c2880d107a0e141c38cad0d2a0e0c20748dd8fba241482988e091a30e141c386330c7632b448748c78b8216fc47894bd123d230e34485209113013c9874833a4262382415c4eb09ce23f2406c1450f0a52fa3f5ce5107c639523f1c50526991e163c2838720d652ec3f58837084e1f8a36bc6d700c51ff6a49880d08321ff23f5c785297620543f586b5118e52c23f5c82b003a1e14007838720d6026446181232976205401080f1106620343f5831f228920ce1dc933f111245e4421482b8f0a52ec47988f690230e041c283871fda3fcc1e3842f11c91e1646e86c1237a1e1466888e3098623748c6801d0702003c1c2809925ba19b4408881511761ad40da831912061d3c1b44785922e23748c68785107252f4408c82b083a1f8a3c2c8e3122e130c00e82ef004223748c681431066205448e87f3036a0c6440888d30f0a484c46847858d6a1f64a21878490231fcc18c86b5025e1fcc8d88810923b4634299854107020e14090934525ba16cc33690d903920d642848545002e007429d94bd0bbe02dca5081b1057611c430948e3922e23e4400d4bd11c6107440045bd87060e142dd85bd081e20aa48bc5d511ba4634299854107020e149a294b692070c641c083870dee3f648a548538b7a4d2a419c8dd003a0e040078385231a20cc04f92dc906720cc29985410b6520ce46e8853297a239c1c18385231a20cc9a280952209237646e8909084e201246ec91711ba240c4634919a7b23bba481c4c70772454c3c4877d236a52f440a83b911c61f74481491791ba5354406490b885e4c6a481c89305a6310a477c38107060ef246ec81507060e141c388ef11ba246447c891712161f746c6890292331094214880c91df106c47748ff87060e1c2fd85fd11fd23be20c891691bb23ac21288ee902b205446e84271231237e1c283870982334c25c48dd91ba484c46f48dd923a10a440a48cd870a0e1c93d47f98ff2108421588cd297a23726bec383070e17ec6be54dd867a5322a6dc32d05aa1d4aa6cc68905020b7464c54d5a97a524aa5ac383070e17ec2fe94b4a97f14cc2a08381070a16dca5f5149864e4522449c383070e224c64588e49afb17f46be482387060e1c2fd85fd104523fe47f8c8b1131486e90d878aa62b4c5488754cf9f5611247d9547f837e05f40d0811aa75316ec20748cf85da51fa1dcc8cf08fe0e041c193a9077223529d4d4cf09025352467c47f2752533c46784832712237aa34c38528d1533e23f94cf08fe4ea446854d787ce3f52a6ac8cf08fe4ea2a69cf0d1ec608a472754d18c6e1abc32c54cf87060e1c6534273811a09caa66c1a70d493ff611b8f0e9ccf3ff473354cb8c0e0b12a64c1350611531e007801d0135530e1c0838529863fdaa62c2991dad530e74383e72035530676b8451204d4f9e34986709afb227c6458904918f099c3f948c3870a0e1c6be48b788fe4f9a3f9c7f3118e22dc46151f78b6e4b720c9c325032522de8fb9213116d47de46387f388521fca469c10111a545be27181b70d5a12048b791f70a29230e1c18385117a230aa5fd34525b952f61c18385117952ee2768460a9730d0c96254b78b664b72469c383070e123c23b48a3870a0e1c4518d6f11a552d644d8c8b120152ce79a82911f2952c6a5889190d6e2472a58c6b10d66245aa57c8f10832246aa4ec1c10686443a45dc2631175208e4118c8b105d366e6cf8d9b1b3111861c2838708c1524e213841d11d54bae97584e909c623da975c82d09b620da0abc08f02ad480e299854120fb16dc2f148bb84ca22ea0aac0e302a922ee3f98cd11176108c463443389de25ea07bc0f70866118a829c383070e0404249847699a317441c18385016a105a33cc6791fc23d9c1158f108cf3334433c8f3299a3089c11a8f7692f704dc91248fb89ca1334487451f8a3e20b2479c427100121fe299854107020e14a4e451f8a3e23dc1c18385100221fc21088e3117b171c207487f9002147c47b842b11f1147e28f81351152213443f87bf117921fe1c08385062e414228fc51f10fd225605a907c8a3f147c47e9053066e213233ac2650441147e29985410cee147c32186730d7e16ca28fc5450a3e19dc47d802107060e1c4548283037e06040c1929b209a044c0848cd108ee23dc479848505c222541368f928a3f489447a8545004219d444a8281183222a431d826d070e4b140df9493117a147c47982cf062a)))) (q (q (q (ReplayFast.packedGroup 6 0x222a41fc2e7107b076c0ea904c907343643f4842b110d20de107885c9067076c0eb82db105f0b14161868b03320dda416c12902a920ae0e2910e905320a44158847066a2092415c31d063e2062414c84110f60c8c41048239d360a2c780481d83aa075c37e42a985e60a9c15490d68fff13643ff47f9a4f2325c3fc481b890e4c4a40ad0f71023505c1a2480d8d5e5042402c8ad0a76241a400c7f10fde0c643f047afa7561ebc6c847fd8636211a3f9c7f310320c6442347f3862e0cbc41247a79092232419288a0803f007c13287a70fe51fe6401853b0fdd1fce2a185350b66508400d83d5001a51323f3c41b08521fea3d3c0b50ba2432a3bac7750fb11e062ff8780803f007c13488690f4e484c43747a7884e1f9a3c2c6bf21a11dfe1148dc08e7f190433946fd85da082a32fc46d0765007e0ed81d7003e526c432401f803e218a32ec6ab0b42195a00fc65d05d64b1400f886704da076c0ea82671e0621c441f81db0a6a006c2a181d9001a197c14b873f0dfa16c4a4e8f5d012e08a4721473f907e076c00d81d90456168411b8ea110ea38a4a4e91a68dfb076c00d81d91d5e3d6c11492751c81197e0ed8f848cbb007c43381db10e60b9c43185f784da0b447c2401f83b6076400f83090616065c34491f8803f218c0ed81d929ba207400f800d10d603c4071836d03b63ac40eb8e9f227621941518ec08a77050429d45cb8b9609822eec65f0cf619720c7c20f0b7e063c2ee45e78ba24dca17cc12f0c760be411f871b0e7d16f618683090b2e34f22d7c13529ba0c3c2f794d8871f0d040c040c3806e030c6b9838e8b0f44cc45b94c08ad31abc69b83648a8b40a473e83ed2025111e22984471fe9134626884e909ba31a22a0c1b7036a06cc4d8453b83b6076432683108a6706d40d987f08a3f138c32d4515a80e4342282c5ff1215118626e90dc801f23bc00787f927122352219c6c50c550ee69e685f687171a5433943878d921b1413441538de2054a1c2c6ad0a290e0e05286fd28310e0619e8c9885970b541b54021838a0b740104099838a0086361833f06ed00762fe82d125e5005e3469172801f005c1c583b9001e128490988a2801f00841c5838305960ee40078385070e13f400e809907e6405c28f8e7a81330e041c28ff0803b0e0c299854107020f6c1ef85b72001003e00e8381001e0e14878850524320f6c04c8e68877300841c182cb071652f400b8381070a0e1c1dc8d6f09ea14141ed8ffa87070e2ca5e83830ff90ee6457841911490e0e1c2838308c20fcc73d8433077111861c283811fe20e0ea5d83b9071652f4010838107060e1c1ed83e108663984732840511ce10bc46988e487730ee400e8381001e0e148788461231a026473b83db1cd1118623083b9071652f4010938f0a761064473854507b6414c408454588c20e2ca5e853b0832239c9c783b900420e141c39013085e414c472453b871652f49c784610042242447588cd20a624021dcc0210986136426683b908c2242228fc45102ee3b42282c385203d10ce279934487730e2c2618b7c871b17f416986208717531c299854107020e14a5b42cb90561394165883c86f31b04290422587b640720e1c6930ce5008640088f9004223f400b88a903860d040a2851f09e6109447b41c3902a200447c86b1004223f41c38385002e22a46b7882d044a070c27b934510fd08961c383851ade23d419f87f3018a21320e1c02111fa1b0440080171152190c29985410b6619c2062c12b09aa0cbca3a4021870a00741c0800f0ca20e2c04d92dc802f005c0e187850041014693c913522a500861c0802100a20e2c800402187b60084028c5a7109900861c2838b2049005e0e1854505de20540108017003a15041bc83810a760e0c1c2838709ca141414280c5077222ec1128201071a01421dcc7dd296a1aa41dc87dd265e226c3e482d3289d0e36062878509fe1dfc0e1438b8a6615042db40c5902a1e140e18505297e10cc17780210a8a0a142728017003a15041bc83810a760e0c1c283870b7a16bc45d822504021dfc028d01f20563fec8068f951ef23d4c2f380c507160e342b4858700a11dfe299854107020e148fb802107020e1c0bd904122560c8419288428b7b1394354863907020e0c1c283870bf617f447f8897025e1e9c7f58d8d112516be27286a907724cbc3e487b725e60b4c44c88d30efe225a282c1c309ca20341dc8381070e16bc282897b226240cc91281a10226206c8ae88288a0b20142d78383070e322c0e184e5102a1aa431c880d0f0a0d4c1dc801d001e208c219882f0a0a214c3ca85bd013e530a2dec5bb0a2e16f49018838904716bc1c183871916070c27288150d521e141dc802111be03fc41987f30fba4cbc48087c90f6e498c166922c900b16bc1c381c3102a20340108385104610cc65694b50fba20cc3f945af8542070c27288150d5218e43c28381070a20142fd88ff025e1e9c7f883c7112652f41ef85af20011e9e1ed87a70efa1f0c1f88654900b070c27285330f0a15041c08385100a407c7fd83e50b6e40ea402c383070e322c0e188150d521e141c084fd100a51a40bd817722560c84440877f11092016a5e883711ce107440248538d5218e41dc87b30f86498c9978659059a1fcc18990d8906f139435483530efe23948da934b0b82) (ReplayFast.packedGroup 6 0x219634491fc871f04d41c74863837e448c0be485d8166008a429c1bb1cf120b631c882c909f01e437dc03f01350e7e37d839e8aff1904338457d8d361a3431545258afe14942be456b8ad64fe23bac7750a09191619b90fa801f003c322413b801e04ea426c00f2135212600791ec9087003ca054603801e180a41ec00f271920ee00791b29073003c9e44837801e498241ac00f1b2920ce00791989063003c8584829801e43e2413c00f22b5028600780a0904b003c8374801801e41b2011c00f0045152600785488ffb136c32c47f3845608dc71047e19c1208c477147df9e7e08a471246ff834a5332028c6af00a111860db84608deb0c4ca52426f80b6523207ac0f504dd1b76058933c8d434b64033467d8932511a17ec0d305f914ce2ab929e8a470b74a4743a18aa20e821e7c5c9079d02b60078243003e02b228fc2d10de9128635493168707135c99142a98ada1a8202ec0b300b90a9e0da9358820f49cc3a5406f803e21ec107884080cf007c15484a1041e041c033806f03b24634153880928420e0a153c51f003e0aa4250820f03b2041c153806700de50841338e2d0fe20fdc8bd8f6709e2200a28fc01f0552128410781d9020e508471680b91b811286033806f231a215c21387e48553076c0ec806f22821fbc033918d084e22b2083c10705520c5c18a8840855320e40838849063a21f2083c1db03b201bc8a08839020e2282153c06700de493c32d410790f60ca442340678a66019c3f081db03b201bc8a08825003e006c0068819012e083c28f406780ce076c0ec806f2282007c00d800d020e1f9440087ef012e083c04a8e2c820f0d8403381db03b201bc8a0801f003600343f287ef012e0a9a033c10723d2003c29981db03b201bc8a0854703aa14d400d85430a7a00343ef84a1012e0aa4423808d2766019c72a839b07b63942154c65b0fbe0aa429981070fe604ac281801f036602940ed81d900de45041ab85230dba065437f87470e461d044228fef06c642b433e82a30f89148e0ed81d701e6148c42282c3059a0d8c3a786f710964d64420452381f2213c0e3848f0a451fce00d800d012e1fca3efc2a9020e006c006809700de1b043ef87f328a221423f9c1b3003e02940ea81d9011a382c92347df80de1b040ed81d92282514445546ff803e02941ab81db03ae1b740ca87470e463fbc1b1867d0d6a0b3412594cb106e22ca179c3db1ca90aa60ed81d900de4504450801f0036003404b8849054f083c1534245a336430c12641078a66041a0e5ce231e960ffc7a441078fbe215c40c81b703b607640379141108e04a40e5801b001a1f9404b86ff0fe6041c0478e3e820f007c12287e5014a14041ab82f3020e211415486bb04ce2122083c501003e0d5c0ed81d7020e213c13388490d76466c1718747109a21723f9c00d0036025c3f2881903ae023c71147df8396076c0ec806f2282007c3d3c20f115a109c3f7453383b6076403791411051072e29981cb04ce1bfe3f288570856216a299c1cb10ae14cc0e581db03b201bc8a0801f109220643f287f3025202948cd91830e8d196e00f824304d114ce0e581db03b201bc8a088468397076c0ec806f228214cc456865b0396228232dc1db03b201bc8a087ef0856099c458453383b6076403791410036003404b81cb054e1f84414851f83b20e0e0488e2c854f076c0ec83231eb238b404687f110661fb413687e88397003400d809703b6076403791410fe638b404a8835084e1f820c4c8c10fe2108445c406f803e01bc0c4820f0f4e076415341898312072c37f84e5114d062637f806f0b4e01bc0e5838303121e9c0ed81d503b24c849d98f151f123f840bb8ec7052221ea1c1c7a700de007c0ec820f054f0a9c03785a70dfd06260e587a70dfe01bc41c801f03aa006c0ec800d0706209c412820f0312025c70541898c721abc93c818923950e0e0e586ff00de20e400f8383114204a48e987410dee50643f8438380de07540ec83832722382a1c1c6ff0fa61d243d287a70bb90a9e9908f6a839701bc15386ff0d5e076c0ec8309032e0c2c3448633026a14ec3d381d50036003404b81cb1c161d243d2865b098614841c18831099220d21c1c65b0a3e135c48342a783b607641848123026a210c29d87a70dfe01bc41c801f06ae006c0eb800d117e2244413850309ae1fc404b8533011a0e0c71182a71c7d1e9e37f806f1072076c0ec833106761e9ca6488268dff205c00f806f1072076446486ff116a0c5c1078f6c8dff20e446481b9003e0294037835703b6006c0eb81d9001a14ec1848843026a2434091889d012e20ec281832f011a388c71f82a3054e1bfc1b142f7911e0b8c45942ab8e8e1c743a78357014a06e43e282ab0329072e3578fef0fa61f82037c8411072212443087fd0396206441e87d30e8e1ce43a786f7036a210403788470a76214491e884a839720e443087fd10921abc429884710c60b341b287470e722104037c6390fbe01bc170884480df007c0ed81d50396075c0ec826d1eb23bf47a08f8705ee371c10a81ef24b200ac037870090c720f4420485383b60764a6447fd9092076c0ec87fd06660c2409a881885c7076c0eb82e329951ff63fe8848909b17ec3ca484383b6075c0ec830b06121a4c988483f90822174096884690730b9c133883f1072)) (q (ReplayFast.packedGroup 6 0xac8d187570d2d069e2fb8d03034e34ea34ec4490dbd069e14c81a71a4e3394065853b1b0e27348208cce8d2f00ac109463b885a34b43f345f7841202fa147c0cb25a5069e0d3828f051a128e29d8d870a12142c34e8ca9139a46a465541a7834e02fe05f8d2a834f069c06c826b041217da0d3c4a3195202fc69589cd04d6333c29d8d87007605e434b81a706da0d1484383108947335429d8d870a12142c4e691a9196d02fe3f48d8f0d3a128c05f89cb1a9e459c3ae86e70c763292251c7e90d3a0a2c2518d8f0a1a142c6938d21139644b46a78ca519d20dea3f4cd030fd20a4c69d853b1b0e1fb60bc900e8fd3340c14b8ce48c7700a403192b10c751f9e285850d0bee34846bb47e5927624cc2648934825f04bc61847a794a2294c215892e8e4f1c9c5b6474188422f62393cb5f084225da350c48518b91a1656a84c91599196e26d84c515c119664ec84db13e118fe13383468c7701346b245f799ca349c1488d028a7b14fc29885b28a7714ec1ee853c8a77344c29d453d8a7a0fbc69f453d8a7a0fdc90b8cc08a8f01340278d648a87001c57e453d87ea0f746b5453b8a16143c8638edd0a7635242008cba8a770fec1fe8cc88a07121c89b450186b6142436086430ad50e0e1ca8393000e14b41d8437989d2196217bc9191e7a388c1148ee485c717fc98d42a58d5a140487787c90f861edc3ca85d90c3906262f08d0082ab3a441148f7e825f10842118c52824705bc843406f8282193465c830d2912061c6b7401b825e1fa40aa812f0312007c1ab806703b6006c0eb81d9001a0294420888d024621f419f834300de21ec4108097025206cc04682e31c5232bc1b681951c5603cc15282c310f1048e03380150036150c29e836102461ae435a86bb1116260444385c7231a0d143fa853b07ad048e1b0884100ce0c4c0ed81d91fde1d3c37b82f710420d14046853b282e220c0918197192609cc44384c306f10bde8c68427110d0bbe26191bc85c7007c107806706261c8c3a0829d84961a048e1415582aa04bc3f441558ca20624a108155053a196c9909432853b194499080670626007c0ec842710ae0bbc46085a71c7606e492e820f100905561338429111604be3f6812f04ce04bc17181550312171c2a385350a8614f414e87e50bc616dc8c6842710b10a7609782e302aa06242e380670a6a150c14e834120f90a7600f815500ce0d1c8c687a7025e0b8c14e942103b238f2171c6cd05c50a76097818921a20a740aa9321231a109c177c09110ad0a760aa812f00ce007c0ec87e504ce0b8c14e93210682463433687ef1012083c3ff8f7885c71a2435f86a0853b1fc40978189053a06f4a198808853b1fc43f28189025e171c033831306c61d1c39c829d102e0d1c29d87f910050a7600f824300ce0d043f79255100618fc278866e82ab019c0978267069e0d142a1801b031214ec0ec81db282e068c2e387e6825f0554097806703b6075432d837306da0b8c1c08f851e1a0bbc148829d10e10b8e033836d02aa04bc00d800d012e0b8c19f82ef83b607540ec8f8529a62114136884685c7006c0068097025e140c03381d50a6a150c2d8834d05de3c347df87271c9d0aae34282aa82ab0a840978383003e090c033854703b614d42a181d70a7a076413482e306da217c28182c50586083c34981a106220bda097c383025e207400f85470a6a150c29e885f041e17da097c63b003e04bc0338313048609a442d884710a20cf419f881910c206cc09586ab02a918ee1668383003e090c033826906e618ec1c0881d116518ee29a801b0a86003404b85b303aa17dc31d8229101f08c479d463b83b618ec721438387061fb616693ac8c77075414582891d3a0a7470f45f783b607540ec8f5d05123bea1c1c01f0486019c3fd8382853b019c00d800d05390e0e2fb812f003e090c0ed81d51f0a3c34148826903b6075c31d913b00ce0c4c42d884510321ac413681b3108e21441c1833f10c118ee30a81db03ae44ec40f45f7803e090c03381db03aa006c0ec800d04d20db47c28f0d29a60a4404b81751d81140e0ec8f62825f019c189801f06ae076c0eb81d9101e16fc41f881d10261ac42fb88030a0621cc3f682c5058617d434981a106221fbc31d812f0fca49a48e148738bee200c407881d10261ac441f801f0b7e019c189824303aa006c0ec800d05a217f46e287ef04d21f9419e809729a517de40e8813107e076c0eb853b0fde44ec2fb87ec90970e04134483f80ce007c12187fa903f019c1a1833d107d1fee1b682688feb1b1c83d840f0336421424b848d07651f9e1eb907a83131fd43fd87e7103e212c133818890e3076c0ea80671d3a3ac4144836d1d81212e909841d1195207e47688d9118a108490789128ff71fd43f387fb083a23b23fdc7fb06c21fd440f86cb231a4c848fe86a08ff71fd400d800d012e07640ed836100ce0d3c1a29417032e006c2a1853b07b21afc3fd881f883a109c47447fb80ce14d400685210ebe19b496e4157836613ac0ab47f98ff2130c264921910111fe63f886af00ce0c4c1b487490f4a207c3fc47f58ff61f9c40784191012484c3fa41558c6e05544254851908e14ec428483f90c220fc422486f84ce0d3a032c1a5033a0192436c059257d21ae26b899c90d30504326927108820c32433c84902fd) (ReplayFast.packedGroup 6 0x18ba57ec1630e862064003809a95c315ac1d98609104d2b36181821e94e31a948864a57822a044c0bf490197762e3c4808b56946b087410f80090a5e41c223ac475081206c216fc6c905bd27662048818939b017c1d9499d803202da4cdc48d0b8525ee40f87d6926717f49ab460f8cca183a48fc5ab0d7e16b4331891d84360eea48dc69305fe0b1a48cc49328b523a678588e91d7d245e22c88469227162c487c6470a9124368f2860d0a91226644c8bf49217263c16989b0910b22147984909875215d2483c4cf17dd24168468062920700f49704901825a309a47fc9e112ee277c4c4812d133523f626284db17e1196632c84c50992278213dc27b0622193421e48fb838a159247cc22311cf14dc47348f79392107c4ed415182a240d247ac4511d0123ce35288f181a24432307c66b0775115622b84551ff5086e307860b0a91007e121801f06be086c1808801036112fe09d84be91df11b48ab48eb884a23aa476c595077523ae21389d091d30a447c148e78a7e184a472c6130775238e336834e91c314ec83348df86020d1246ec30100fe354246cc3010361235633186690775189631286270775234e5c282d117a911d602c847491a301ec05b48cd9f463f9c30d8fde919706fc0be463d8b6e18f42a446e38dc63e82464c6030c55231e04a80911255231608581110361230633986930aea028245fc817100616da237c3bd08de0f0a45dc613100522e603a8096916f127431648b583da012429d82bf102e1522371c6e31fc9229e45a88a7146122d6198832f149122ce0b88165036111c623885710582127430948b18a8e42a427a48af915e0cc41978a56915f2fa419d8a34915b06fc3b348ab90022012454c92b0676271a453c33b17ad229623783ae914701342b38d2891431d0c04d489f891a0802421c6c50c8616b430183bb0b8a210a44ec8490361226e065802291330b445c44897951e29c453a82d31301224e4a2894105a62552448c53b0501220e44188911ce208a47b74891845608dc71844b5896a1bfa447c235111b08cc742488b8a2634d209ec13d0045221676b82911f25220e7098f2304623bc2440cef51c3208c4799487f827a04e4011447588ea2d6a43ec08107ad21ee0cd91b690f30d7407f81b0827f006409f9091098121de176849b0d8e51ba43ac0b91bb521cea408f16882f0f2c3248d85082d21c627490fa90db13a42ee4861815a098242fc2512911216e02b805303611e460d190c520be172420a46e39d8e37647e6804f25621b8437386e30daa1e84381879107423c5442d89cb1f91216e2a7841b19f5216689d870508810bd620d82f490af1594428c15d0361211e76d8ed3089a3b32422c643067e19ca420c07f03610b7e30382de907f070409a833d02f920f64188abb0b3e2afa418c5a30b4e30b2410c2ed0239207e1ea83d30b2a12f2317c605092218ba02fc05f10d915ae02f856a8313017c0c4481d80be507240cc05f21d5205e02f932c9027017ca51480980be521a402c05f2951200e02f94a08fff017c8b447f980be335a3fac05f26c51fc602f94788fcf017c9d847b180be438a3b7c05f23e91d5e02f883c8e87017c9b846a580be506a318c05f27f5170e02f90468acb017c968454780be18c229dc05f23c1143e02f925a8a1b017c41840d180be0342285c05f23c5142602f87b08947017c2e1448d80be445a22dc05f21550f2602f9082818f017c06343bb80be1a920d8c05f03610bc60da832b281a0a9a0d6c4f32249067e02f886d076102fe363848d1945017e05f805f0a1a322202fc0bf00be0b3429d8d8724860f2463c40bf80be0b3429d8d870a12142c27a84f7017e379489040bf833e00ac05f8d4f05e21c2437290a10fcd067e02f82cd035a067c08b874301b227342518caa80bf1d0c68183bb07e6017c66743bb877634ac8ef805f077603642878547017e116c65d8cc90eae363c65e924123b2351222dc0bf0aca35243ab8d8f08b635622b2c0bf213a1c0c36c8d8f0aca35fa287c05f0a1e03642868c891dba323c2a383df193d151e29d91891b0d143602f850d18f1143e1dd8d2b022631ea286c3e707fe323c6898c9e894714ec5d18d8680bf34c429d8d8724861d0c05f84a3191e34fc67885571b1e15942a392410a1a017a251c53b1b0e490c6c7874309460f6c67544a387b615442b280bf1912128c920850d8e061b64214857889471d0c05f8c8919d6151c02f43bb894614341dd8d410a76361c28792431985143e285850f07f20f846bc8d111ac50eee64a874319ea02fc1c4855707760e7468293cb01721dbc66147ed8e061b6467d450d8e8633d464a850d1b1d1dbe285850f07b61dba286c0bf0a12143c2b292410aa21c0c36c90490af1128e65284a3017e26043f680bf0a1214343f7c48709062dca3f6c0bf0a1214343f4cb6d090a2da23f3c0bf1aca353c2ab8cda8947185405f81ad033e363c2b287e722ee128a3f3c02b23b518ee242898088b702e49f141a79a7a14bc0f54045808a0e6a05fc0bf041202fc0d381131a0614ec6c3845b1dba35c49218ccf0fd21f9c28792871949116e67280350fd218ec6a7912d0aae116c65247e9834e18ec286850f1a06357c8ab8d0b194a1d5c6a7912d0bed1d5e286850f24ca0edc2968d0c834f069c29d8d87035a067c3f681188bef))) (q (q (ReplayFast.packedGroup 6 0x2f2a375d2810dd62d72446c88d19d6223a734c7b91cd13bf6214939896272c4c213841913512c4e58989b09cd3519c7fc83f91cd13be69e78f209deb1544778c5672531310620d8429139130f641482608e8326ac3a08be293ab31044ea89f7084630f24eac41f08562752675c2391ff92a967058cea940f11044234873a92a178a37ac6f510e522be4578ad5154a0ccc5034eef9c323c4a771cfc107c2394276ed0df0ad53b4e2e893869d8f051c2094ec59aa20982551c095047d20b62108aa282e70684416416782e6059c0d84ead8d3e1a443144ea182de058c0d84e9b85064d543b74c4193f631c42108c409bbb008c48bc0cf1bb9242648480a0908f44c448b88469d0b23b41e84e83a5aa14fca4144b5896a0342690c0d3019e348413f4e7d91da0f5a73bc6bd0c5523b62c888ec9ce351ec1ec4e6596da310c5a245958b2216543124e639cc610a420d89749cc725fc20e8b649cc34c04a138975083e25f272ac33b065e2d3a720ce411295392672494889c0300e47004e4d8d7a232248ec35d1239392e741814b1da933e6a4583ba850b0c1467c82849c93495c8404d2b806634aa700c031006a3802723c6930d1218a2720cacf08562b422f9c69b0d2a17cc41a444d889a409a71fc6bd17e138ee4d58c4313b516c629885b0949b293449b842114c138de41a84149c33386414c828d1d5938667c382911d89385670a8e191e360fac7084e1987c60f9c70c4e159c2a3c641fe8f2694bb2b3c4a58421158120b60cc817c88a3144452e4321864220b2165c48305950de619c83788187114406147fd8d5a1ff2558c19b22852136033884c8eaf06fc3ab4a178b464bc2273c4e109cd280650b8a00947b28f45584d958ade41e250bc329142d2df60d58b7c871b1ad41c64c798bde36522e4c6b118f1105e0db90a684ef172420b4103820609da422c6c31089140e35985028dbb03f436e4e35895214bc1eb80190a62110a718c01b0a9112360f6848c8a3f0c7c28f45af867a16ba139c32f04e538b635493a09b1306f46c44e2b837e4fda714c4e514c9388692584e714a1387614c8ec09bcb0fc41ed8fb09477114c51d44559fee11547664dc79b8e379270bd3850d5a2ff2412c2c726a6209269dc0671066232a5eccd3b17b1245e22789171fe9371e1f783f51f5117c62f8930520fd2e4e35494548983444c260483ba6a620ea469c8d3059e2e4a691cd231b8e0fdc7234e1387ca3eba6fecfa107e23e6a6f2cfb907e23e9a6eec0d30361371e6918fa689cf139c2758c569b871abc8e34dc1a3e205622bfc57f09ed24064808c289ad7286c5a1833316b90346068880897b335ac8788bd89b672a8455e82d514ed361e55e8aa105a62a1a413c5ad0d7e209c05091e499531afc0f6804903ae32a2486c90d077535e65418d8714e927b654f89ec956335e49a18ab083230cb40c84d9585fe09fa6c8c3df1bb92d6e09b8b5a9b1f12ac27a4d8d956a2ae42438abc9b0f0ccc4ff4d858c8632925adc1a50dfe04d45ad4d79865a0cac5064adb8d6a0d92565cacb15b62b942418ad695b735e42408ada95972b4c5658ace9afb0fc41fc8e50902320441a74575843615d253ed27108822da2246c049091918ee53f863b14f935e62438acb890a2b2a22dc5370a7e184c22d4d778ad627326b9c3c100b204626b8c4d926112b762678adc9ad743c4734413b827612ea6b2ce19045a3bd26b1c233044e38da510c1a1010a209250cca3d14320cc45104d5f864628626acd43d0769285e18b832f142d04e6187813911220c2a6a7cf671cb208a47884d498c9a4c926a0d3d71a8238d41138e169a8308b41198ef28a0f006416b40ab8156141a69fc28125ad34ee1fb83dd07de398a69bc3bd0ad64d9269ad103249234c600883b49a5b138c0c54d2b806e37f2306c60d0ae9242630689089a4f12b40c44d2387de0fcc7254d2186b606c24f7c9ef046a27bc1158f689a271afc2f18d0d8d2a19c2674cce91b75342e34886a30bc5297e2628a5e80b3016408083b4999f333c773470d8ace1c340fa4cd599aa08ac11a8f3c9a0f15444514ce999d2370a682cf5f1e0a08ac7d047df8fbe3b9a253c68b094d340e29b83b49a0308ac11b8e3899e315446784cf599ea36cc1178db499eb08ac11a8dc093df27bc77b4cf180564bb2675d3b31c3a08b41198ef8911f385c4478e5698f731ec41c4ce9844e3762672d3c71ee9335e0bd917499ab3b8c1178ee499a33d841138fa0999f3cfc1138f4a9993165c10f488d9fba22347974cc39c924eda660c2331c9932f611a82371c8932ee65d92e48463386c1188ef6914b017c45281b099770fb482e4cb79f4239141ff8f9a995f4f84657823127dd32be706822b1c5532ae0808612945f28bc197833b06462eda654c1ff19452efe5df8bd7064a2eba652c6bf0ce12efe1988317177d28f61948335066e28f2651c5ab0b5a028448e4c9f8cc6162c2db4c979a46000264ac21b23550e660218398991f0bec13f853f1ac1322603f822298f700ec08e46238d62188a63cc6b30d5231c251dc4551db5288e51d8a1905a2288a52ecd0709c6132452e490f88b6243a323c6470621236646c87f497e3180c3144ae18d7e2b841dd4bd987b639da5d1d15f0c56181c1004acd8b2e2b325bec0cf11212da632692e896b7205c32746c98d92) (ReplayFast.packedGroup 6 0xe041058d1f0ab644544648d7501f614fc2c78d3e8c571114362862a8dc70d6c222801b0dc6240c421c5ab1085240e371844506b61b14a04857d1aea04e42c78c6c8dc7111465284450c5a126ca04820b04ca01bc27a86e3037e43fc01e89031aea4af2371c4450c5a126ca04826500de13d404e8e688aff294404689da89e705e48974445888a365422286e30afe06fc89184f327fa218a279c8f5088b15fc37184450d7e371c0bc8d2f0bc51116371857f0d7e06fc08e912310f64a943b3844502fe13cc660849e888b15fc88a80fb254a06fc891887b0ece0794371949d00363564105803d03d6200429880791dda11146e3817b1a4d371e68986e29ab3006c2bf911501f64a940df912310f61d9c371820b007a07ac48188010a62479c03c90171ab205ec1f44d598afe1b8ca4e8b3d1f4d349e4238b87970e2cbc16a82cf17391b8e6938d950afe06fc8918d270dc623d40bf4d278dc615fc6ac8d271b8e3b8c1338db3213602447488e8b07f639ba771c0ef01da06fc0ae90a301363d6403988790a91371e6ac86e30afe06fc0778d0b0786042c4508e689ab31b8c2bf81bf03ca349c6ac82670a9135662bf9115037e448c0bf80fd254a21ec3b383bd292a082c01e90710a5a3562693cdc70dc71b8c6938d959a3e082a693c6e304ce15fc0df81e51dc615242bf911501fa4a940df887b03ca484c1de834919ce13d46ca93651a4e35725fecb8b17f93b8e37188f51a61379662a8c57177f4c1c62248f5a536082a452c8f51c0d1b8e371857f114a1b2c8c785e321a24fa496e48a5894e465445282671fd92e1e5978b8705a22f9a47ac8f51cdd22969f886e38416099c2bf801b02ee05940bd803d222a200403c80771bca445407e80fb254a06fc43d876703ca04744328d5d23d63b8c90988a51b0e2efc37183f107be3f02771cc0126ca13d429c93249bcb006c2bf8177222a082c01e880100f23792453c0ed01de058405688c48aff15fc1338ee3114e006c82e90aa9ff33fe45ab50ab914e15fc04e8e690d7e178c86892dd27d213b4600505d8b5a16ac84285488aff006c453857f0b5a16ac842921304ce3b8c7f6c96d084e22622bfc267114e15fc7f6905d094e465282ec3c308fe130c2bf8313114e1afc868921304ce3b8c44c9129162515fe45386bf23fe484c45386bf0afd3fe661382d517a13e9602685671f493b8e04e8d3098db41742db48a784ce229c2f0809d18da484c8de88c709fa082c2ad85b70b1e16341a78cb914520bca636c8a7013a082c2ad8ff885e70bcc77148a5a24621ec6ae88a4914f31b48559213114e099c6d948a7813a42ac90988c704ce229c1a78d7d1cb942ae04e8d049fc3186c7474c6d9fc2082a40fc1b114e201f440f4b3389b613146364899913226045a582d31665429e4be89b105aa27d284ec6b30c39426e4e2897305aa269a597c981168a0b4c59747b182021ec2848cec905163e2a846c07b11892fb60e381e497432e841678bec833f017c0d8819f015e008a843c05f036201ec011489991320b3c16a8ba6a10b086c8ca50838372064283ec8012229234e26e8c428a93234c2a4484180f621022a4c981165a0b4c5a1450b8a16152283cd32711b141be085906d8e86469a834c0cb0edd41965b494891add41762ad820a9ab300f46ac5053801629c2824c46d1dd534c672783f31f550f3e1e78d30918f231c90a5047888251b2409c469102540a651789eca03f42dc1f4462b894e18aa80bd10d28d932966ba8ca48ca7194c7df500f8d5e515a5efc42117bd33d6356921b070933a667a8ce8a01b06ec1c24edda72e4e8c4944d6b9dba35aa7fec07d07ad3fe62db8ff58b1a13fc5ec4ff3a0f606a41614a21835228826acc09b002235627f8c07d03613fb684f8feb8c860d127dcc1791a5d3ec68f58cb90bf1384e23493a69a0b13fc73443e99a0a0fa41fd8e129a0b3ea47dc83e31f6133062f183bd00be525265eccbd198234127f0d3f11bca3f6601e86d29f4f4e743698cb69f4b44242bc43e99f4e0fa47d24fafa99e3eda7c4c0b91c9d3e1e3af800b10113e0e352843c8fdf41943f789e3090627d27b7cdc9051236f27b6c00707653dae4dd8c0b08422ffa3f7c4870902279a3f4c9810fde1fa22d4c5a920ad37966f293eb1f51050e0098142925f0254048892e9ed3245c1404f678086159278fcf1f1f6d3d9600f83449ec7071436683769ec33a2c79a8f3d84523de2284c1d9007601dc95188010a113cbe1b98acd07751fa63f48980958f2b945638954896b12d40d84efb82ea0272779c5d11df533967798ce5046a08ac7b24ef39de63cba77dc0b504c115268eb85489dd70eec2b58612828700440a1885a99a3086c162480f9c3e203c77d4cc1845e08d47754cbd99a23c2a554ccbd1e7a330478541d386e60dc456681d326ba2aa41dd82c111b132f679e8cbd259d21ae2d086ab10d52b1e2108ac69e1f09549b34ef39de608bc78744d789ae27aa387c6050e1d3d6e069830e9e3f3c7c7984f598d9a326279fc91705053cf67228f05046e3e82799c429084a25f241ac835081d297e98f8c6e89a3134426d8a5e9e370fcc7e44edd9dba2f5c19c8a30911f223c6054f199d523bec1488f5c947728ec22a4f1384663a32780d3b51fc916c629f85b09dbb0cb41958a4899d73b741d9488f9886)) (q (ReplayFast.packedGroup 6 0xa1603f828484f7110413d4a9f976e2a7a44dc0b324210eae2e683aa8b9314442e445938d5e503a21bc33f086d097e2c9825e8983076c44d400f801e13021cfc37d073d296e35f8ca2916b076c45a48fb828235222f2c35911f511d634f847484f7035413d44d18bca134452d48f79dc62cba264c4c916d90816304911a825f081409788f6a363082c6b2d2b50781358e8e68845252d353e719904c958b3874833904c9227244c8f543a7874e43ba526c4e3159d0bd617a8ac49497358c6b28d4e925b2934525842b149a24b4525412f885604ba8d4d3d31b69468e4248182a33307ec1304a27866a280418e8a2695072a0c4ff84e314fd46261038ef304d145e678783ba976f0ca418e8337176d3d6e1408f5b04fd459e540893f085629fa719c0cb20ce371c13e4a2194420b1a717c2331c5e089c1f18e32a2cb023c4a54ec79d8e3bca762cec52297109c21289529ed3109c8b24a1d8cce198482488028ed702d413440d381a648342da435fa39242ea069c6e30b6a034c0d6c2e71055034e06981ad239242ec06941ad9a3e14f48268d5f20cd034e1af811d04120d7c08e82e70ed6411487481ad190e14f42da859d01a628742ac85b30dc61b045958cab102d287650e8587292e061c8888a9681a70d7c822853d0b6a1bd4069915b04213b8e77c8ee31be10d7e1af84990dc50d7e24c853d22960b9c170811504d208241af86f511d602d47b4514b8932387443d855b0b664d242c691669fe310f442340d3850209fc06991009abf082c69cc1f704d12a5e5008b391abe29d239fc6c109da1cfa50ec09d143a29ec4bb8b6f168a24bc0d986b9065e45f46408e50924b287453d8b6f168a2dac35c80c4914f0244492425f84be4c9a12dc25b04d1215e43e8ff127e906b629e85b5114e4a6c8bc803b0da64b8477691e7035a493c42b86e2889b33042268b6c90af4a2c01d809b00e605a40bb914b16f6042454b8d3910ad45e64538d57253614f42da81ad22f21b8a597cb2f1cc9460e17081e4a2f31bd470e82e1050145d68ba89769d8b25442148ae2914f45e407680ef037e14f42da801b249e09a4056917b1832229c831838b03061d5c09981f91d89229e8bc835f2392229c1e1517ba516419c07f8804a2f343140b98805119604cc6a881bf0b6a06b492792bb04d23bcc4754d639ac6353a8bbc1f70e0945d62138b6ca29706fc00d904d1c3a4a2c065906701de04d443c885d11d5387670e914b1e2e0a5474e4e1d9f46387478649038d16240a5d0c481174145a60dd8970a2cf41ec475515f83fa041402e515d83764caa8adc5590785454e489830ea2970a5c1498ec8a28708041055091a1223e8a89ac0410ac944ce768913187c2381a896c3bd256a082a892c91704f944867ef94c51e61438e27590e286334e949cd89a5063224ea3d7c6830f5d445e864915704c1444e796844b1d39443e1d285cd081d0216099808490eb21d472f5109a0f610442e683b2a20b52cc76d50f98ebe123499a50f198f24dac4cd4d75a5f205fa5a3c40f0822014c9b04b2b838e126408c477596722d245958775168d27ae80d83e11d0d196632c89ea8a6735d42998f20896b11ac23484b4a1df217420a49b386b609f22f5c56f0bd5107e20f89b2a1d713c4957436f86de1b42598c5fd166130ce62089dd083a30ca871c4d518d1107e20f89b098cf01ec05bc055016d27ae4f589da96672ccc63984cf18cd27ae4fb84cf13d5435e7e283e71fa1432e82590c7885210944e0490992122432847c6b30c41267681f8565133a03c27f6cfed1f952fc63638bf099f3145c67c4da9805a00dc6d4505da0ba2d624e7c7ad211e4ad2475c8eb139d43160d1819b02f9430e03e82d69dfb0adc15c83070dfe06c220fc41f085626a24e8c42317b5273e77e89cf08362742228c42b08a11ab620383bc8b93172435686b718e93d667ac83ba90bb02bc42e50b180a61052855c415015e4fd21c5c68d07151fc648b87f083871a2c0e1492d883e24b2851c5fd1b1518369ea8d1087570eac3064507887a443428392b699a713fc6699016a0bb25cc2158b56a05705b408c50178226232a7fac10903613fb6a6b8e5e82db05b40b081b09f832d6421489729f4f0a647664f59891a174a16cc2d91b4d0c6e18d85689dc7336c7a8445388a63f8a6e3c5ef23d50c1e0d883071e7d365632094ac9aeb14cc2a88ffe96f3271c2148c2c92131a5448444498d4a444a223c447089113265b884c916d511362638b6a87fb0fac1fe8fc0888f111c2268ff68bdb131426d8b7888a73f7c2298fca861732e406b830a889340cc7fd844920550c2e18583090bda4c126acc99f131e27ac3ba89e298d710ac6354d27826e12ea483c90717ed296e53284cf14b534862158be2998313642668b76994b419c14080fb0231312662480d698db061487f928a96fb419c5be8118989332e483f4b7b9fc63cd41468f9494a33f7c7c9828d1e61292e52689350846292a481c6930d361a7c486487d8b1a21f2421cd2105011a8662486a118ad20662158c5a8dc73ccc5bd463fa45a32b2315c169114105960b881651031111600d84450d8a18fc31585ad0b56232231fc6e30c7e18ac421820b2536347c4314843888a1b14316862b0936006c04e820b0ab63fd446446e386b61114362940900361b8c315884310de) (q (ReplayFast.packedGroup 6 0x2d4420e89729ccf0e4c1ca852d1ed9366e2368d76987b09a412b820a83ab0754134820318792cee23581b0862f0c5c59d4c5da46e097c1dd4c4fa97209a252acd9b1ccd21ae52a8c5d10d6313a7cdd10d088d3bf6402834694170dec4664a099dfa210a0a6c185029a2482502c18724e248ba1f1cf9d1f3e0f8c7cd40d189560342490d153141224845059213140924862148920a2a7109c490514d984a310c5e950b1844220422c1c27d04fe00642c1508da46e45e210cc585043134ae7008d2a9003103c20a81a910ad078e01581e2844707644008222a0c703bc07681d90046212484640c7821603bc07681bf03b2088c008807b0eae031a111c223044202b44024fdb84061112761d2b521620802737cabb1c97251c2158ab89493290452443ab8756209a6f6cded01d2368a6cdd25f1cdd1dfe6cd91a904661dfa54bc5a7152d165e2cb8220948313ac2698a4097f7418c87f87f4829f167c81a414d829a053c725414d9d86395c0a68fda970301dc5c04ac195a2106c5604abf8bb6228a54bc5a317f52a1e0b987f502e6143a15bc2b71dde06c2501d347155928061488f3a91e328045138a03152d222653b8abf150e04b4549446b88d623c21bec37d1111450e239856f0bd2184a7fac15f1fe92e8644c8b870fd2121c5d04d0d8d1a34328a0c2fb224922ee29e8c871175352e78c8d4b101d3fc656593dc8dff19fc30f44b78ad60eca040c081096e1bfa506cff109ba136c50650bb97962e341698c0e9ef70dec37a8f7a9fe32b9c2748a089ef7450454b4f1b997210dc27c4a7580ce454a334c6691e3527fe54b8a7b14fe27fc8a68a74827b156c10840c78216076406388c5027a1fd22a9c5530a9a3ffa6dac2391b693d660f6804903ca448c2e14f1b83da012440b8f1a9e7b156c2d944b7896e0f5a78dc6690cc6235412c8f5887ab14fc1ea4a8386f629fc541912914e93bbe03f83050b063cfa74cc6f514ed11f6481847c9cab154c7ff854d200138666da8de59b7a0a346e4437b947a0dea6e1cd79140a0cac5504d95945244446b54d7986520cd4518437b86f635e26bec53123ba35f2548ce191d323bba501ca91063e280a681c21d043e00446814d918f5a09847799380997732ec9714a27944e2a5a6bec5392285352e114822b1d2119262a8854d1e7512e693890fd0446192425c4d01948a13ac61648819d163cf44404cd38472386a118cf7b19a608c2551c5a71545334e6808f7a800348d40004bdda78640f2338c6990ce10a160d8891705092b26099905f11ce39f2542c5fd2725295e1158e3c93b3150c0b789d91d412876129801e943315bc1da49d1950a310c54548b19afa22c24d9c3f11b4923de6c88dde91633c6c72e481d95ce2b244ab475d813a05c445045758b5a16ac2ba8a5a80cb0bb41e1849900c9141e283860c80cb0f0c3ae8065040e4a2417380d304d20ef433486630cda15ac2498115021a044c86481b111ba3bcc09788470a7a23c23aec3c300ca29cc173875d068e0d3c1ad813504d20ef424990c90ff11d7603280d2883f461c88d437b9caa2862159c41f17ba10ac4e840658786124c17082ed04ce0f0c24c82b311620ef42f085df0412081c16690bb0baa0dec3ae86630cda0194423475d8dea17ac0c388910a8e355c40e88a50e4f0fcc6a5437b91ee36541bd867300cb46041ad806486f711fc2618ad3152a024403486a514390ace17082ed05650196032834485670f0c23f88b104ce12648ba82cd077a0e744d98dc3037217842ef90bb04121c9c189866d06c61d2c3bb8731056617ac448936b0a8e355c52b834485674acc954815b005a02e41bd80690eba235437385f500c6013402582b308ca2e62393c5e10dea17ac3938d4b07e601a2625c2cb18c123de77c8df10056312a458c2ed078612647f88209069214cc67383bd073a0f0c23f85e10bbe09941038267059a42ec1708493022a184c69a88b111ee13948d984e519ce0d243098e2119a62d6c0c08de5098d23de62188f719a646ce4238187087a1bd46f2ca7d068d334e6f289b291ef310c4c08a9506d62dca458c49308fe130c458834704fe334c37a8d57221a23da7f8c3c309320f0c1de849304ce09946e1834919ce17842ef82091a6a42ec1708613236622c453e8ff0a3670d1c13f86f51de32d2c21389709b8726ac2138be2989714cc77849d78662370a4d9c9d7135522464d988909877315c2698c4a8c57027401d862a8e4f006c2d681890bbe028432183a5103a1bd43934ad394ea310c53f4a9592e2310c4be4a8995122b4c56a8a7b025a2a52416c82d1555275e4ed898913ae30ec8594ef19df2343c7788f50a093162c8248816a3031a947754e379c6e26028b4c41d084e2d8a26fc93509be24ea871c48d04013ec61db84109dc71aa432a4bb7a2d22d2a268cbb709a130c60dc9181017927264e489db083a30c24e4c419084e272271bc97d090a25e2515c41912e913965158b6d09ca2dfa515c4d909be2dc212ec25d11a10c66515842706310a4e7dd8fe305263cd2635cca3158a41341ad853a98d30e9471b4c5180fa38da001c6e5000517b626284db18d5132626485ed16fe133c5bb44c7898e137c62844cd89b213342728c689a930a4c7d54a5b86ba296a651d2531c3928ee23f8a3a976f13848714b47912a2d1a597d0811f61) (ReplayFast.packedGroup 6 0x1b145d1414f8566275419882f4818f08240a7935b23ba14bc0b4807706ba00ec0638386829f0d740a7810b0c5509de4448abc829f082401d809b00f2355c94d875b02ee05d433b81690eaa477429889cb0c5a40bc85e82771f360f8c544826721b22824828814f066e2dba3aac03b0eaa4a6c0ba81770cee05a40ae847f23ba14c44e5835d007618ac6ab809b035201e4084917b10f20404316888b1f362a241f190d90d421fa419b905087c72cf45c383e295bb05dc33b488b8d7a0c221aed28906ba01240f68d0b0c53485c222435d9a121a64348869f25be044c3148cff0ce6485c6bd819d0d2214841ad835d06b20194375888b12012b0e90b80648ca7194c7d1465b8cb62b7457349eda0d646345f7494993022cdc1698b4e8d7b0d6c0cb81a3026a44d2326c1ff2109191e87488ca8bcf2a7c5a0865113da0c941988b388b2b01ec62e44198b2a254420c89488b2b10742138ac28b2345a454a418185da0602254d11b01ae191a0c0c1810c590e1e00d883884ef04d471983088303126c24e801b030203b409a835b118a03bc42e8c008303125424d849d026a0d6c0df8bff0952060413b8c1909ea19346b79065079a179c92b862508ea10cc865427797fe164492b8387093606040df8bff0b22165427a849d092a12a46b78277026a0d6c66d86bd05ca079266dc01b0a6214ec464840b0ff11af61ad849b030206fc5ff85910b2a13d4326849d092a12a46b7884325b6102c31291148b2b04d41a084f123ce05f4a0a825e8b23060424a849b093a04d41ad81bf0b2213d435e86431aed16465ff8495026a06fc1ad849d139a14e43d69409093612a43269437108506060df849d093612545ff84a9026a0d6c0bf818129563e74938833d0682336c2c887ad139a50248724591837e125424e92571a4a42dc29b85950b22079429391d69a4b150c884840f117a096a66dd27119b634940a3825e9a4b4b5c3258695216e103a66dd27106b61eb44e68ec70a5a14dc67381eb1a7a4b5c43280e4895304d41ad8441183212a47ce843f221a19345b4918b0a72273472444a988820d6c6c784f509520c44209825f139a017c29b93272211097e207825f0821335e128820a97ff126c24e8c009757082c39484449413315c62d842b13c106960d081a511b120be29d8a088fdb1fb411b82351c451fb67a582331c4901b62c6806c8ef7176c78441db83b64b1c0418ddc81bb037470e46199c3a26020c7c4350b421ac42df83250c721dec30c818e832716fc2d081928ef718e435892830f86195a34bc587181d0ae634582b9112118f64dd841d17fd15ee4dd8427181505962a181650139149e3d692571d8512268558d1087cb414c3af43a18b1618f210bd4311829078e13787ac83a31dec1d040e584d20db4105400387ca3c0c0018f431f2e15446e4802b009a039472180b928560fcc85288a30dc23e341148233046e17548398f5d1f163e6465f855d0ab2090c6b1826881cb0f947818f9700063d0c2b38dc9009a154434b81e319b61b8437390730f4248e465f8d7f0af215ec1218f990baa0b4492682691f0a3d741b682271f1501b62ac85b280073e5c07282511eba090c1f28f030aa237241038f8504c607dc0018e4300da08a494687010e061c4c36c82170a4e15ec30a91c28007039413282071f0a37241288f5d04b20f9478180031d6207441138f8b25de1fb493a8f930c5a1474a1e8d5283a303941288dc9040e3e140018eb103ee07e41318f5d0486075c1f28f031a4a49643808713112e07443168f9100f220cc3d1400387ca3c0c14b848900051fb669281750f47044483745bd8aa21fb492c43038aa2351a072cf9707ca3c0c0728e4306063ac41038f851b9204741d087090dca4ac43d18f8e860734940728e43105e16f41f28f0304663e2c1148f5d046e3e642c781e71756372410391c700f60c0c1808f851f2e2314134862d0baa0624881896d19e218448ab8f8e97570c0c180837106e641e407f899a905f372441783e51e063e5c3bd9258905f03948e38e428f470fcc13787ad076e3e322dec3e51e0608dc1148f99239a3d721fdc6071ced03961fd8f9707ca16f475886f5013a05146e4800387ca3c0c01a85512482039400187088b7b0fec04e87a300763e5c0eb83e51a4a06fc0ae885b0b7a008c0398743118a21e40848f930c5a328c7c2861b13011e8e07687a287f73bec1038f851b923e5c0eb83e51e063ac41d087090dca4ac47c78573256a3d6429191ab02de09a4345869b069e296c2f1406d80da01ac7c8885f1eb90f9641789cb1f1a2eac721803d25363e641fd83e51f2a335c7c84bab93960fcc7c6482fa3b64b141048f8523b6477c1018267105e478436185b51f32168c2d391bf17560b445c151e1841251148ed51df8412476c86c82671d89476e7cb8dc913963e3401691d90486080c7a18905809a241465f51d99396082410191d7888a09a255fc0270a9a02e455f4fdb84123f6a8e9c2090406472e4e58444a38f02e46e451c38172224a404ce7d0032202282dd37f1d8119c633b816d20b619c28dbc6bf0bc546d60df87e6a367103c83d83b7232d46a634593e6a2f306e405e4fa79f4e3f2a8bac04d03c516a62aa85a8a2a72ad455b894715420b2c55e4f9d8036002c0098d5710cd35d66ba8d57050535d66ba81849edb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1243ff47f980921fe23fac0490fe91f9e02487e68edf01243b7474380921d0a352c0490d4918c602486308b8701242e14565809215923b3c0490ecd14ee024853a8947012425143bb80920eea0d8c049036123ce129936c913b2a9417a484d809223ca3f5c04916751c9e145800288b311640f9470b95760234522443385da39da1fdc00920ed0b7e16f92c508650b7e17283fb05be1a8e1a7869f83020d1a348c19b257510ce303940905ca10cc69c46578d26243a22bc049037e22721fec45703e50d760df884c865f012434586930d360c3c834425fa4ae522412f42d7a5363872117c889256908b66e18a7716860cbc50d4221844208b478b82371fd108b611982391e75088670f8e91046a397a0d7c22f1efe08b474841ab809208820cece151496241c1fe87ea80d319ec32b4061925e4594490404d8f463cda024d28900d2012435186912326178a024cd090092485c034404999964a24684819d0e1602e40138049009a018437086d500d234242ac85d506ba06ac34f8209035e35ec393875f00120b5c8678ead0fdd1c9e05c8027009231dc683872698ef0f8467741af8e1601a402486a3035e0edc20a8d67198a228c2a88ced1b0233ba0cec069035606748e481168e1734240348c8d18ee0edc6bd8c9b254231fc94485d519061e843858c9d28fa31f264ec55104524a32641c0491a8614942a8861b18fa08246414c8d98ee06bc351841507c232346b383f91939359e0348559287e0b5a662ccc50e4f0f846b3435d8d2206748b8406980d23f6c94440698e4e01a41ae8cca9b9301b486982d69b7714fc1eb422f845e08e471e4db5890a4fb21f6c3ed27b6113c81344b388aa28ec22c9032826304c4259947b20bd0ff61fe90d6950f43145434db1a6ba0d626c8cd991b6a36ea37fc5bf049919ee33d86fe9b1f26049c4905c9aff0fe47474aa39c6a1d7c004800b1d05238642f82308f470f7c811417182e211ac4594439887223822cac1af0b2906960d181a48d330d743d14213805a084a1c1c3b7070518ae1ae862a874f0cec5514015802a0e9a263c4d9098d0c1e34c83068a1b0d742864d6d8b2e46924c9c6c113250ae634d82b89a570e246954d63815e50022a9c59d0aa50976029825c90a3163c8b041698076025c0b4835d10a1354e0de915c94431a4c709490783ba38ba409d3531441142e4098a7083b30764843435b80ce142a09cc35b02710d661ac8f2e85571a0c15543a7800e0e9a47ec8fd120d0c1e2f783069a8f0d748364d2585da22da601c429083a300a68bc31d233d264e32089929a1718dc4df4b938c6e2e4a67fc42712e533865ab8b51084225ca343c3550d5217f434342219082088266dc067037e468a628c2ed0c5916e602185b887a30f5c62883d0844b0fc41f7822499b33a2c0f9844f1d01319679a8e9d089e3cb2388ce5b1c46367c7078711197d3176904820a986f163c9509078949b4c6486c48e58d82122c47241938d56064a2e9ce1b1dee08b49f244798b12174a23bc47908ee15bc1d84a0d924228345268ad490cf06fc4334bff8ab235b25a0cb410d661ad45e84b41984e1aec5ea4b3d97a210ac5e947838d9621ca314c6cb0bc622fc29044cf824209a2097c12f13aa136c2678659186e108c63243eda7b640ca0f9c1f31d9a18a40f98ecd07da0fcc1ed83ef0b6a381c7688edb21d602720f9cdb10293052477083ed03e601b476841f383e644c20a4cedf0f06052476047839dbe15340f98e07004e0fb416680b90bb64bb408e88a31d9e3a7c1db8bff1681100e68b9107042507ce20181f31dbd100e4e58edf08062cf40a48e9d0416154401f8783076e3b3c67d879b01361b5403c8cb3080a3b4259ecedf023a0526104820702923a723c1ccd91dc2422c394852f1d3a1e0c1158ea888070fb455d8edf08063b3c1db8ed7167a3a74104811c967b49640a485510e061b64a1782071d81100e76f85bd253a3a721f6c3ed1d9a100c314c3f11dc10fb659e8e070c523aa42018ee104ca52241f68ed0967b18a4754889f807e4b82314c4031dc236c400d85d50c52080c74e8edf045616f41ef83f91d9e3b44703805b00f200fc6ab80228c5336c44e58e9d02923b7a201c89f1c0e36c476f840302923a7410486288807227c703826504ce3b7c2ef801b0406081c74e855108063b3c2b992b514b62cf4764837b037e3d6259ec01b14b60d3c0b7918288073b7c6d8889f1c0e175467d879b0daa32cc20184051679227e44f8e9d07e60114766489f9dbe36c42ea8149017233c47678573113d2ffe2ed82371575227e67083f31d9a227c0439132913f15640eb858d00da16dc2ef8827113d07ce2ed8bfe82933a7c21d81491d9a07cc01f92e11d5208ac5ffd2171dc110ee2a8802b009a42945ff843a83e7052476685510056381c89980b907f2228c77085d500d9052602685670e2207cc12183f31c0e15441f783f11db63b8492692ef1d523b241138149214a2ffe38184291dfd1c46026855100561c4483986e50f3601842148d4296df0a240014b4184063a7259ec7c11da12cde0d1905f22110eae00d83aa951312347614a099efa3a3c1148f38913f1afc00d915700b6447c2e3891d04ca227a445c1a3033605fa444d095116a1c123aac7ad1de646446c844d789c6135a162d1570589041608282c287c7) (ReplayFast.packedGroup 6 0x1b2c1b390d1231a129c2f1886515c205948dd83951396001c004936d21c63c3c105810d100a059c13b41658d96178c2e283ad021a059496e43ad9eb2111213bc9cb154a09da1b3c1bf0bbe46346738349019a12648c9819f04ca099c1b382071eb10d9e96680cd091e1b2c90c84c30932126c23f918d075a184c1dd8633088a0b3465085ff0ad20d9c60d836b138d0eb60cf81bf23050e0e0668499091e46340df838309de145c1d683d3133614b42b785cd0c52106c173918d019a12641c1848f037e13bc28b83ad0f5a3b1c134441b883606a40cf91148837033424c81bf091e0f4c4cd852d07260e0c28b918d09de017c64687ad075a3b1c3fc844510950f4e0668383091e13bc0df8517033e126c0d0811707a60b8456443d3833e06840df80cd09320e0c28b848f231a13bc08b87ad075a3b1c0d18d5d075f0b9c13443ad962e0eb4318813521bd0e0e0668499091e06fc1e983af070652ac1ca8393034604cc09b80070a5e0f5c88443af833e03340df810d075e4cc420d43af8a86033424c848f075e0ecc29b8b37019a126424783af021a06fc90c87bf0ed606c21e9c1bf0a421a240cf80cd0932123c08b887b224603f497d92c1258614dc29c910908d612f485b419f819a067c09b815d02c212644c6810b037e106a0cfc0cd0932263407780ed022646340df801b118a21740cf84ef02f205dc86c847707a620cc6c0807d23d61bac7f643d38022216c1e992dd088a16d223bc0cd0226067c0bb80ed01de006c462885d093226348c6817921b213bc2fc8ca11fd9106e734885717b1067e06680ed01de231405687bf243209a2066c51d019a03bc076841b02da02b40cf9213099d106e066819f0896106c0bc851c8897272c1e1441b819a042486c819f0c5a03fc0d480ef24264634134841b0ebe14c48bd8ac519ae2604a6485e71199106e1e1819e82e702b413440cd819a067c0b9836d1aa905ce8f480cd9b26067c1e1819f242604748cb868d227a2cac066889f02e503360cf9213023a465c346913d041219f4176891904d246342da81bf068e34dc00f803f1c5613bc066814720f630cc22589811cea120c5b0841b16e9112e44281f30006112c1488f2c87cf23e470342058a7e20a20cfd2c909de0f9c080819f04090f9e9c4847b07ce11dc27784c3231a40bc1b0854906ce120c60d89bd16aa304c0dc832d17250d9e4c08c21138a30bc19681b90d5e0d9c8e294d088f711dc1b084ef09864634603847b205e42ec2c3447b88ee26ec0dc918d1822060443b8bb9171a49fc5a943e787ce047417683e7037e13bc0668477231a11ea2c3cc111376302455a81b90c6e50c441889d688f7409c00285870d2e304460389bb260e2d4a1f3c47706c246340df801b01da03bc0bb8179131a11ec0848cf910ba3fdc7438fdf07ce1bac597901a88f711dc1b08e8488ef13bc8c6847708f6329c08e945b28b20b3407f85ff97962f345eb8bcf170a14143c085ff0ee62ebc3d9818125e62f52653c47708f6329c742d0611e3a3a0e2a48fb6994f03b4077801b037e042467c885d08f650c49de447788ee11ee173847a962f017c1d7447b823a05e486c40cd819a465c3f3447789de11dc58b8101040b11ec653820528b52c5e58b82ed26f111de277918d037e11dc9bc86c70302323407e805519f111de277819f8202006c0df945919f203b4077816100aa21740cf84770a72446a58bcb0727124de258ac49b28612c1e0df90bc92c32c5c58389612426109c58a4b1784d22c1c9078b17162a10ac4b04cdf83ba08ea659ccb3009e337a704c7ed1c1130d661a8c54905b20b44a24829803609a4414913c9cfb0964134466f8cee3fac3374e43923a22425eec78717b938f67868e3583e638be14880029c4b25cc9538b588b9f173c8cc4e1ba1c207ca472cc6519b208a411b88e49c2b24840da81b312890fb61f681f299bb49040158cdc91cb3a9c7bb844f1ee5012602488e48ebb01243ae4171809205c21e4c049079118a60248628875701241d543e580920f920b2c04902c92106024884095fb012457e40d180920342709c0492369366e0248d9a83a701240e9480980922022703c04921192fee0248bfa950f01245434ddd80923e1a400c0491001370e02490f0896f012425b42b780920ada417c049105d360602490629177012445d4d7b80923fd26bbc0491ddd359e0248f669a6f01248a0446b809211aa684c049226933e6024902a99df012489249d980922762676c04920912b260248ac899d701248c0428580920a1248fc049123d215e0248856896b012425a444980921122665c04919f105b6024816c933b01244ce47f180921fc2285c0490a1524260248908998b012483447b180921ec264dc0491f05207e024881e9167012445948a1809222820ecc04903b1067e024819e991b01246754c8380923baa538c04914e131fe0248f3e828701240a14c7d809239f248bc049122d059e024816698ef012474d4b3b80923a82476c04911d92b860248e84904f012441348d580922352486c0491219236602488d8943701246bb49cd809234da307c0490c1d266e02489cc918b0124462490f80922b82483c049133518960248624915b0124456485b8092216a45fc049117d017e024805e8ad701242b541898092062240bc049102d200e02488028fff)) (q (ReplayFast.packedGroup 6 0x13ac6e087d28fa30274463834f1ad6397a019c033005a00e46cc47ab8ab201b41d081888f53099403642c5a12a0ed42b782c48f3305ec0bc88a4820b07f4082429d8252083c14e47978962202211cce091dce08e477247958b5616b472647918c06200a3c0c26b289501a635587810f6e01a430f87cb0d061eaa3c0c6ab0f521f24a3146c985d61b223bac68906e60c323b5c26507591d9e8e5820a8ec336946cc82351b3d1d0e5c68b5317721bf613680028d2f00ac6d74687837e4ee232bc01b068e195c96b44cb89961f9226bd1bd093d132e26b89f1099627da227c44f03e5137e26f84e109d627da335c29703e507e60fc875682d3042c088874300361a640b480531065015e02980568ccb071c43c46318b8a1dbc00c85f9122d18a666a8cce829b22340a64047918a011a306c46d190517fe105826521c50ace73089d305aa0aca2fcc253043917ce194829e8bd3485c8e481848b9b001c00883868b8b09549ae4435886a1a1a2c8c4350f2d161e21a9282832b10d40ca4569886a1f522a2c4350fa1145e21a87988a0f10d43ca4223837e210411144c189822092279c1bf224605fa267cef903e60a6489544b7887e356c21e44b389e646a2256c0ef08ad115607f845687c705d456e42bb9476115425984591da9059e5ff80650b1a339c1a483bd0786111402d85e107c612dc2578167031212b48b984f482cf111423688ef0c26102415d81b102ce146427f43e384ca0f8a25bc01b17fe01941de844500b6099c1e88bff0b1a0f0c1de85b70ab6339c9b28409096e231482f834e896f011c433834e87a32ffc1de8065088a177c1a482670bc20f0c04e92af0f8205bc0b18409036211c4854834685fb177c2d6801b0b1a23543018663121a247c336826704ca0bf4a4483d119d64ad425b8b6925960d1225bc58d07ae0024008875f096e019422243d191aa19b42c683d10bd2183420a81a321123ff21e8c01b0b1a16b4331866d123e235417e826504ce24341e885071ac610540d1819b211211245388f9d21610bf6301890d0a7617ac22082fd097a0f4223dd21708f6099436282070a862e8a23dcfdb0df9106e41786f487231d849204383a55e4b3404e43078d260c1c16342bb85820aec22243678c722eca142c21f1b621fd429b853f01fe32aa102ce770b69067e50b8a810b4e2e0a02bc05703fa0a120becdd307f236720b2c3b308121d9a0a4c9cb0186067c0b28149131a0e4c8c9852f0a6205f43358c0121a2432a0bec1bf218a05f48b18c89154a06fc63f8e98829305940cf89cb0186052407680ef239205e4686801b236e23ac762885d20f64264552414982ca06fc1028493076e0524862817d0f223ec443182cd037e458c23f84c31396030c173918306ce1bd42c841499396365c23f81650986067c06181bf06260d0c1a0866d0cd6460c1b381490eea1b8c86891291ab210745b1414982b63c9495990a10dce1e840a480031a8a28021b3c27d23e609fa102c19f02ca272c48c90e928b2232c07f80fd0cda199433582050a620f0443988cf19063b4c9c180e4840b067c87488cb02ca1d7c0048341037e465ca2c80ff19de19ac332866d068603f448c87e7023a006c1e088730ad635cc2f991b3213208141eb41658706067c4e580c3037e0d9c4c683950726464ca5580090a5e14c469781a3026a0f5c644844320f605921b3c383033e272c06181bf06ce010c1c8817f030a38ac48c912303460d0c23f83b71c260b343c88411083511dea1a86e08837006c70d8c6519b223ac20c822901721afc20285ab0cc623742ef8e431e32113454a440590ca427a1b3c367070706fc0768f9c86cf067c3af8559225e34bc8db84330cee14c429689cb018606fc00d844328ba0d9c1db8e2b02be017c1da885d1af641ec105814721ea3b148ce88e10c3632ba1b3c0c3003643bc475419f8186033627a81bf019a47240bf8185224604d41b68346819b272c0df819f019a03b4077916d0a5a14bc111813300f60f2443c820b19ae170a066c19f028e033406184f5037e05fc0c28e2b034606947d8826511d5067e06680c309ea06fc0cf836702fe38ac1db879086cf067c06184f5139606fc8b6852d0a5e3ff482f88ad118a21e40d881090c5a082c2e1826306ce196c56588971f690d9e8ce88e1195e186c5998f60833f030c27a89cb037e006c0cf813502fe03b407788370362217406184f508321334440419f818613d40df801b033e05fc0c180ed01de0d1c41b81b110ba099c475419f818613d44e581bf033e45b40af8531154a31b432d8b7b14fe109c49f419f8346033406184f5139638ac48c8e131f6205964728418819b030c27a89cb071206fc4c68395072600148c994ab1f3a00242978531026a110c1eb8c8911ca196c2a240c382ca0e0c0cf80cd091e030c2778137231e4cc43df8689273e0d9c25e43d5a5520fbc882436780f2355c134910d24ae0f52061c165019a123c20280c3087e355c066848f02ca12641c1918d033e0d9c20280c3087a14fc21f801907ae4b72202d18d0b69030e8c680cd091e12640cf838302ca0d9c0a2883d1caa07cc81880c320010f4e92b826886cf1ca48dd8395072600148c98d970012002c29783d7087e20f473f902d1bde405480480b904ef10146594165833e06fc8c18265019a126c24c9219259a) (ReplayFast.packedGroup 6 0x10e67b190d9105610e47b190d91cdd10e621c88a90856290c19d8c28887330b419d8a4483af098c0e28377215e4b1441580ed1ec6436485f85cd182a3edc7ef81d720aa000c480828712e610ac5ac41d79afa0a020a1c263028615b423c414384c6081c10181d70286156489684388287050c10384388287098c0eb92b5040e527436184a9067e19b433188d506e212348718007028613dc2d9853d1a9a184c234943889ef2354331866d0c5e18048ac44a9840e20aa0ebc2070d8607f40ff82d703ae14bc2c588890ce6081c0ff81fd076a10e41b89183058b47241de41d788f2075c331882a83af075c36183bb123a0afc2ac82c5077a10e6526927c873310e42da835f21ee0824089839909ed10e62da85e10bbe044c00d851d021e0d7c07780ed073214241b6815f1af60d1c428885d05c210e45b48f6b0952111a284c1130b6a0d7c1cc820909ef099c1038ca11bb63f2c2298f170bee3d321f2c36d25ad0cbe047809112410b5e33680670c9a085c16b866d1056199c10885b304d234e440b85cb2276068c197887a85af19b441585ad0ab6357a10bc5df14b5052e16b8535042e18b40a587f285af085c3168fb7029619b4069918d160e305210bc14b098611fc10b918d293a0b5c863914c85af052c336849d01a5085e2a5814b0cda199c10b942305ae199c10b9423231a052c33680d32195085e0a5821707ca463424e90ca87cb085c24e88c6842f052c336821705af034c46342178cda034c284414b8cda019c33085ad0f2a16ac0c4890305ae052c8c6821b1f6e189c10b421b959602443f74217829652748c682d70b5616b433680670cc2062410d85df0cce130c23f8c6b15a6024454a414b85ae085c2d585ad0cda019c33081891206086c3ca866707ca052a257c60d0779052e2ef814b1f6e02fc25791d318d512be71b80910c75052e2ef86270296472481f91730216044427b83bd139a50dca2984af0361052e3698e1d0b7a052c7d145bd914e24821f2c2170b5616b433680670cc20624481821b0bbe1e54333914307ca0ef216bc54b0b7a0b5c7274627808a3f6a16bc5ab0b5a19b403386610312240c33385df09e2326ca4e918d08fe130c00f92df05ae51b473245bd842e16ac2d6866d00ce19840c489030f2a3edc05f8e4f25be0b5c3f4454b813a393a10bc5ab0b5a19b403386610312240c3ca854b042e3eda2a5c5ab0b5a19b403386610312240c3ca85090a6b02744638e4e8a13463424f44d59aa6150451b44d396de3cd225cc68b0d261a6c8f5876e889f0a540f9444d995e05d465e412b989a04ac1394037807236a201ac037006a4bd21e3c6b50d5e31d21c8cbc9083a269a1b7c18509a2292a115c06d2372103a0bbc62706dd035606a933282e309f46e38280803f272c00f40eb87760bfc3b7401f82ee05c48dd80052086485c29790b7013a007c0ba822b01d60e44089904c872305d40ae8e3302260cbc0b4919481d70f8c24c80ea8457458428440eb899205d433c86e3117a106200fc005242e410c0b8852f072202740b890430a5e42dc298921702ee46ec01f800502c605bc25c81a90fd63ec407583c72076007c9708f350456106490c8ac0803f12e40d4816f18ca19ac7dd801f06da08ac20c92190a421a3489e422b84563de21e3d0b707ea0f1a00fc1a902de358400f8d3c878f0f74812419f889e40c2075d0430a5e42dc2a59217007e03ac6328e1b078e3304227918d2432067c81843c780562f7438087030daa1b6426a83df0f46351480140eb828a42dc9708b6b14f62d7c22687ab078e3c9c0759012889b2dac22684d3231a2dc226ad01d201632c481b417782e246ec0bb849909ed106e20d8e1c82ef05ec0bb8171208614bc90b89cb000a0e460f990b709aa409479d8fe91bf640f48088299072232c226ac4d50f460f7c2ed8f2b200e37ac11a85bc89ab0f7c7ea417189aa00fc0b881a90eb905c642784d5013a424c0b884ef242e46ec7d88cad10ca23aa26ad1bb013a00fc0029043242e14c429a884f0a86355c38a813b23164434432848b11d512e60b788a087270e4c26a8a48872729046114005876e12e41c98005232640c22c7c29903e512e61db84671ccd0e5604184b9028d0e4e1db91bb07260e54002852d000e0ecc23383f91d0115ae70e8a0b1301146e6b78473215102fe8ad83c1078650c48dc812104d202fc2ae851b0d8216d205fc06d0826006c06986c717e202fc723856b0b1e445a418c5b50fe719b406946858062341a32dc65b0d0a2b3a3d5cea51d2e08ac76c47a98fe61f7a392c7250ad11b4e3d48dff0da63ad490b86d310623ad23d4cdad1d7a02e43698eb5275a0fe475f883d1d26082c4258cf11d6e1ea41f08eb88f5315cc2ac858d0f521eac10d92b490971b4c75a83f91d7e17541f0806d1d7120f63698eb507f2011475f46d3871220f43698ea307e637fc1c48cfd088a0f6c1f7809d0b6a3ae484c8eba8da70fcc6ff86d31d26212c1138eb325de0fbc75d484b8da60fcc6ff884b07e23afa425ce9307120f6c1f78eb91d76163497792ab28da387464246d387e637fc01e83db0da63ae241ecebf07e23ad2326c01b0a5a14dc32648319d7e0fe46ff884f07be3ae2417c2fb1c7920962f082fc82470bec6b080770a7e17e41418c7f0016048a404c1130de91f960dc87368fab))) (q (q (ReplayFast.packedGroup 6 0x6c029883300fa330a22fc7ff08ae143c0fe82031945113602a8fb70216033404280ed01de030c0df801b10ba231422b850f026e07f4869844d103223fa226cc430bda19621c3c085018627f42138c7285672dfc5fb82d518e509d65b384211305057600d80cd02ba07f441980ef08aa01f4830816907f209d20b9c97713be0b544d5415d80aa021406c80c3037e15244b68b8711324efc0dd87f31742041426d845f07120ef2082c94917fa0b3c16a8bac819b015407781bf0416317406380cd04ba474c07680ef04d2272c056843f077e068446240cda77e1c14394854927e1015607781bf00aa04049df90bd08da0574164820b18ba152439480c727e1015607680ef018606fc00d8055019a016c8ab810510ba042c07f8fb70fd205cc06381750a1a353a0b9c10502163edc061821b1c9d033602a825d010a03bc1058c5d23a60334085844a819b03b407780c3037e047c23381730ffe05b432989d480ab0974066810b056619340828467227646541da860b00aa45ea082c0ed01de006c02d810522ad0ace066810b056607e495a42b38186097406683b70216119c22282b2819b021407781bf003640bc41c8b87070e03344e5820a819b030c8ab92b5082601e41e680cc870f0f0c12ec0c3093e30548178e8282bb1eb408080ed01de006c02d941f020b217425640858036021407f815d03fa0414256415d81de31742599194820b006c07680ef10ba02b4042864d04ba09a48f386bf042e03b425991ab0ede3ee4686408581da03bc0df808502ba042c082820b18ba474c33841058186127c08581f9256a0e1c0d1816102be070c08291ee870f4ad408581bf0036231442d85c3106614b429b853900fa11f4776911a82bb021406181bf217a305474140858dba11fc22586dd08fe030c0df93bf1742082c375847f037e4efc0618acb04d2335c2268ab1037e03bc1c3815d0be2021236ec1bf01861b740858757041605a40fc8269256a20bc2d6916d077920be13486bf0bf243443fa882502f21012412caa5083107e600d81f88eaf1b7408581bf01da03bc8e9820318ba19c613480ad0ffe19c236ec44b04161bac7db86dd112d1bae1328d648dbb06fc08f8ab101de09a466b86dd02ea057467246dd8036467441b85f180da0f0a233c0ed01de006c42e805d08ad10fe00d86dd0ead04160df801b01de04cc41c8849026e04d40af80ed018617c421f8105092a119c29a8e71082a0e2c2a486eb1f4505760ae8175118a18b4069481788fe04723f9c6bb1c2d1f3e18991eb153d1c56195832912411ae65b78fb68d2306a434840fd81fa045a068c68901a11a96349871483a709440e94697889e416a040c8ed010119ce29686a48033002400c45f986823612017cd2b005d0f1e35c83c680f701ec2fc403980721a5a0d2c197034911ae0d18672802b06a4235401380260052326c2e10c991f061c588c08f570c4c7bd449782c62762024c49700911e560b78afc8ef722ec2da453b8a762df23b0c48b14411d761898d948eb314fc676469596de3eaa068c69501a11c563458d9a80cf019c48946a58a7231a225ac4b5109919e60878d7a8ce7065c6bb446b833211aa25cc171097249ba337c82f1c3912ae2f085df0d4a110c2558a7081d7224415f80ea851707cc001828b1c7912ae255866788d2062232fc77b1e15136628884d90af5192e1b6863b9c9e2dbc70f45bd8b7a0cbc04a893e8c5f255416889408c4f000c91481f28c3305ec502460da51635d2300c3c10a6917de13182008b273bd471145718ab2327c0c485e10bbe099c1328571123e43e22b8c5710ab2327c1bf875f000e080415f92d68a8f432461f451b80ee4dba119c7611b2208dc1198dd88033006403b8860878b25f4048859d0bbe17841338b4b0372151c5bf859306621d2492e871916ee08fc106916904ca2bd410783c5167e103c5b48d6f0a3611022a3c2670bc2177c2ce85ad0b5609944be8b4b037202444438af5014a491c59f86430a8e243448e860316e61fa44c0889906d504e6321891d02710f161e2897d012219442ce80a50372491c6798b3f16ee2d5c0b38cb88ba74df45a5450ba276182c94544e786d2461452f44d389ce38a471043d78c962da41eb44b18d26246c66282c688e34db44ce4033806628546db80271c21101e00d8795189d0f46337834e805f3804708802f1d290e3e2108a78853b1c7439c829c8707134c7dd42bba5de1d64427838f0bc20bf41e88383080e0aec2bd4407871e178417e8ce7013a0f44203876325f62cea203c38f013a178417e8d5707060f442ef847b255e4bbc2038189096247ba203c6930a164b2a1c7c84f0ba60ef42c685b30ba6456c29e85b50eb21f049778409080e235404e816f071e2cec1a184712805174e2da884f0eb24abc97785d30576517c60584251819174e2da8c870f82174c1e983430139174e3e0876325f6101c59d88d5255a197a2e6c58d0b6e20942d9456d87de3742248c3b109220ed229ad0cb117a3002284ce6f27fe0bd227bc6af0f9e5342113d3e50ba6089c1198e3889533924552448d919a18b430c44799e0211e47898f3688f308d466941d7838a0ddc03381d7091a1a347b190d908f220e2246c00918f510e6020811c83af10e40eb947e88f350f493e443988f210e47ef4479838a42f486c92c51829) (ReplayFast.packedGroup 6 0xb9c17083af2912219469f83e50a7e28141ec40578036014433c805501da03bc42e80ad02f24944861840480ab014408980c30c010146028826300ae0154028806303ae40bc8d8406380ae01540df8063205e082c02992b50a5a3452031c051067a05e402b805501da06fc81790bd041648a402992b50a720efc7cd874280af015402880ed037e47744e5853100ae05e419e928b205e42f47cd83c30e85015e02889cb0786075a02ac05104ce03bc06c80c3037e015c1bb806300aa082c62e80c71a3a272c82a80ab0c4e4fc4458828722cd02ae028810b037e015c1bb806300aa082c68e90550fea272c06380ef18ba06bc458405580ae018c02881bf06ee1a2c085924f00aa099c0618169256a080c0559067158a41543fa9167154a29cc06985c301aa47ba055c05700a2080c03181690216493c13380c3037e14e429f85b10b8606ac552816104ba459a031c1bf00a20ddc345924f04ce03b407780c30036465493791ab02d2080c6c084550b5e217494585b11139015e0858051067a015c03180858a160b22031c057003603b407781bf0ffe2174028810b067a1fd40af817502f2493c13380c310b620cc03e820306e631dc40992311cc204bc1c1405780a20cf400d80ed01de06fc3ff885d0216057c0bc924f00aa099c061927d277e015c8ee852d0a5e14c49bb910d0c260dcc1dd864f103e12ea02bc0ef037e1ffc028833d02be05e4927801b04160dcc2e1885b0552241c419844921be01f409d405580a2099c07680ef018606fc00d92c518a212743ff885d24f90146028805700a2018c02a818105be0d1c8ec8ca280c739dc20384b280af314407680ef0216127424a81f9087e1d541058d19044501560288055093a18546c7805700a2015424a849d030203b407780c300361b143b7915500c614b429b88c880c73384666852718b9015e0288055093a18540618d8f0b8e338202acc5100a1014e87385c280a303b407780c3037e006c0428055019a07b4083811f08fe042c21f815d270a015c031805116ae25f45a58af5277e2dcc2fd836b113207f422a88491066360442e807d16c602ac31986370c722ddc59f8b6904f24c92028c47f03da030c0288b4512e22edc57884db262602940c58cf50f120c4c31986810c6e18e438e8b491672093c09b920080a311fc061805109ca310a028c1bd08fe07b407680ef00360b4c02881a310ba014c468810502e6136c3ee818b19ea25bc189920a820b04142108b5e820b06f426d87dd2626062c67a8789062618cc340871d23d61f145774051821611fc07780c3037e006c46284570a1e04dc0fe8b2909920142031c0570186021408f810b08fe033407680ef00362dfc5a7827510ba113422b81fd0209015e061808502ba015408f810b087e03340b4847f020e07b407680ef037e006c16293bf00ae04fc03189b708be2e2c0fe845510ba2f7a031c0c3010a047c23f80cd02d205740df81ed020e0154085843f058a4efc02b813f05aa3eb46ea8fbd1c9e013c01380630dc21b546c49290827f2fdc4fb82b306d6318202bc1bf0186021406681ed020e047c23f816900aa042c21f815d058a4efc02b813f05aa06449738fbf0372347c61b94d312a104fe08f847f095a030c042815d270a0154085843f020e03340f680ed01de006c5818beb0bf604fc0fe8455109220cc6c0885d00fa2f6c2e083870f86504c5f7863f245a4c94220853f0a6232521c3cb0306ae141c2c38637176a2fbc5b4904f11f504fe2fd8899171249ac979405782ba06fc0618085019a07b4083811f08fe05a402a810b087e0b149df9385070e119c26d8057135a17ec09f898512da49ac00e413f92b60d5c07680ef003607f422a88491066360442e807d1352170409f86550f4a151209fc6330c6e18e44d78477132d015e0618085019a041c08f847f00aa042c21f815d070e119c26d938501da03bc06c801b037640340c58cf50f1a0c4c33f86330eda1edc310845d050e10b4001805702e212e48f5845510660d9c03e813e88cf030c08f80cd02d203b4077801b08ce2e1c0fe845510ba1d0223bd325209e2da2162c47d058a11dc1c38bca88fb2f5c4e382d508bd11de16284db070e269c580900d03761e2467a871d0d021f121c3c1bd03210b165e890831381057608f847f010a030c4c0815d181e2f546138c2f065a45aa0aec055058a057212ec0ef037e413466d90ff2859057608f815d01da03bc06181bf00361ffc42e915082bb0334101898100aa047c085843f019a041c042904d04d2219402b87cf1fd1015e0df80571b01047e02a81bf217a0f0412e4107819a07b402a80c3037e05741c3847d205e047c85e8fb701e61fa43f784770b3a06ec2868c4717c22e64a6d85fd020d14362428be70a1a2e722cecbe3173631140dc850da5ee4a1223bcfad1baa3ef42a684770056009c78680c71c9d11de027910b00c6120c23b44ad818606fc6058b6d18aa2f8c4ed93bf177d11f6066816902ba01547d68dd51f7a393c027802700c61b9c3d08d4488cf26ac22fcf891ba90e1e0ae80cd010a030c1c3845f17d226dc5fb84871f6e37540b48f8888bf0e1c04280c3037e117c5bf8c2918ae27dc9df8c4a88bf0e1c04280c3037e117c23f8487217a1a8222fc08502ba167406680ef037e006c7db810b089a09d422f8fb702d2)) (q (ReplayFast.packedGroup 6 0x2352127c64b1cbd088e028912683fb04a4a4c41f98a5e14fc2c6883483b30144a2c41d7901e08dc52b419d8aaa4f420c5ce5907c23f420c1c439241105fe249844082e7032c02880f082db26cc6d04169a18245220b0c63906350406568914b15c64e24574810115b2120c0618953065e027455d84991d0d0406568810115c64e540b0938915d105865568953018624840d9811b15d6280c27487d30e9613dc3958adf02d22a041a780e305aa1e0414f411b891e50a2080cad10236248426e8101155a05840b68ae905aa2a020b6c2df151a0b3c540410182da04040b9843315d105ce0808a8109ba254c0dd85030f161bcc86e8a9b02e30cfc0d6416d8bea18443028a8d15d2140c243878d0f6e2a04168908e82371444080850924a10406575810109b62b42080cad115d6046c0b6892102e20404574848702e50406288810128820bd20b9c493059a105c3c987510fa642fc556416d92422bac568817102da2ab43648ae9090e4d3c54041718a2239ba08dc9530376046c1668161155a0bac16e8ae9151a1cdc568411b837e014428881010236124c737416d89c605820b4c92115d62ab435781b515360c8454041619886058456c848115a10586621816115d2121c56841618a22181455d89b505e9057e8b48a2a82bb0dc4134413f813a2f6209dc22b077904ce34b90908263492c269412da44e2b44913859f15a90496061809d024212643948267024a50942da946a824b049443d80c3013a048424c8729091e099c0e487e7118e2294082412582421264394849b091e030c0e491dd1a3e010434c810b20ea179413182030a5a14c416184710c261efc96e80af0816332a082c9bb0852303206ac051240d03468738ab10cc9018e3e28125049500760618aab01a2018c10680c301aa2fd40df805123062e242fe8087003a2d2c44c8105041204b460c8bb521fa4a4c18e8eed04ca2fbc5f9931f1a2e0be46e2873d0bae1edc30f412d969601dc0c38c8f01362f8c01f84ce820b030c06a81bf00a2460c068806300ee007444c8b4b17ea2e242fe801b023a445483e847f020200f45f5866f16962ed418e8104803b030c031820d037e01448c180d517ea03440438be302622d2c5fa8bf7171200743da8719025904c623f9277227d04b65a583370b4e08fa031c0c301aa2fd40df805123062e242fe80d100c621ec8cb82cd08fe2d2c09691e717ee4bcc3da87a515562f8c0988cb90c322da2098cbf717de23f431b8644825b030c55580c300a2018c43d80d517ea06fc8c18b8916962ed40968bf7232e11fc16685fd063a04145f5849317a104165da8b4b01f2174c399872f0ef21cec231922b085a27b2031c0c317a2030c06889b100c62c4c2148bf3020a3572031c0c31696034400f81bf00a2460c4d8801b162610a43398bf304ca474c1d6810d1166018c1ea412f803e0ef206ac0c317a2014446740d181862f8c06880d517ee04bc278866d029251aa06ac0d10ca21a7c0618be3169603540688313136201445fa8aab0122169c727930b0cd6436c3e5412f81aa035e02884f281ab030c5f180d1062601440df8b4b01ae2fdc097817f266204d45f788fd06ce2ed40f980d505ca2fd487d87cd0f861d1439c87d9094a42b45f5842d0522322c42383ed0d1e319206ac0d5169504be0618b4b00a207cc0978003052226c4104815b0172387a097c0d101862f8c06b805105c22aac4d8818718f204bc04888a4825f030c5558bf71362331c04885a717fe3a4208fc6491f49035e0618b4b17c603444d880511556047c278866d029202443cc80d725ba051c1048d4a823f06fc028817f018603441a08bb516960b8406acb8926d61bf2068c0c3136203440488aaa81a301444658137037e030c5f1814917c604dc8628185114a035409880d10fce14fc298860925ba06242d9410780a238aa082c84f078503be29b83ce81db397c43a8f4d1bb63c5c3428fe681573f1c7a4843b1bad00be16680c30412081c017918924f900be02881bf02fe464c299802f0986030c2ea85df0bc202ac0c3853b08fe223c7a88d0f1f4a37c2055c051037e05fc336834701862da427a407d890a498c89c8db480c7143c677405596de203a028c0ed01de030c02882cd05da044c170810905ce015403184c3208205b4056807d02e202ac1cd8d1f00ca14cc01981050efe089c103826905ee17547d241059b1a2944569407d81da03bc028810900c605b405681bf1082165c03e40ab80a20b9c07680ef0212018c0b680ad04d2006c42e904100aa030c432807d019a1062031c05500a20b9c08480ed01de030c0df862b21fe41640c18133026e04140fc820904ca041c03185e701562a9411190fd0a5e45b465d41079aa216d41c58260820b06fc02a8051021218ac0c181370266416487f82e70226030c5fd81050bd24fd468f8107033a02aa083c0c324a2357402b410580aa06fc02881090c562fec0c1813721fe0b9c06180cd0cee02ae2f380aa819b082455240ab8cb63f8a03ec05500a20424170811301da03bc0df82230fea14fc09a8ca50619018e33b80558186014408982e702f2006c07680ef0cf221740af81bf00aa015c08481d9015a0b848e4875f0a623294031826910ca4b5a031c40524a1015e1e18c0080ab01440bc80ed01de19e405680570732015403e801b10ba) (ReplayFast.packedGroup 6 0x3405f85df02be0f041d2820b04ca085c761415f8832057c1e242ff804a0472033c5b5232600942ac85e1001a0f04316820b0ae6099c132826f1a6a195c246856b00ce179a17ecafb228e2e5a17cc02504150b9601291c905150b7e17688b70c5a0b7c4c6887b0afa001420a42df893630020cac12903290b6e2fe851685b3444c798420184023cc216bc37b026a179a169c44307d90a3e3ef87a90fc109f6245878284b71af4186416b80a21a6203dc36d019637dc17d816b00f60adc13e422b80860a3a114c04302e5089e56d874b0f6e0e32100c3fd1e41079e554861b08f103a64118f0a808b0a5c1448eae801b007c8e4800d04020e6c022825b1b4e00240f383e101d2379a100c00d003e08041fb8da68403007c2ac875f001a096c6f6400d9396003400f8e1f04020fdc79a4201803e003470f800d0ab21d7c00491c907c23cac0f3c559004a2a8c5ff93f50b9a41ac70e85bc801b096c11591c9000a007c2ac875f001a00240ee80250416079c16982290402089c2b8855c840315643af800723260b5c16f85b519ce162c13282010cfa331a16bc02502960b5c335893f168e107453c42d3804a15643af800910f63722115d1c9000a007c012919305a6175411585d5093223aa169c55100560b247d68e73017207440f942c999f64bb43cd841d2909096e2ac875f0016003412d82c90692339c88683a10ccd0b2612d85590ebe003400586bf0b56177c6ee8a710c82243212dd1930ab21d7c005853d09264432114d03920460fac747421b8b32172a0c2c051102105260dc81bd12a104ee6729293111904e60d1819b118612f201ac0351d29013e02786d6826f2cec4598676825737a447b40fda07e03f2032c137271204ac0328be4825704ac09c8a5309d604ac4ee8101101a1d243d2813914a60cec32892270bb904ae62d8137020231640328be50d6a47ec09c8a5313ba130c276812a8273030c09b40ed80a2191a032c9dd00ca03b209bc9dd01db109c6294065a41e3032017c0512229009609d802500ca00ba012c0250276052404e82090452081c13385d506f603b2012c2070276006c10d8137076e177c2ba85ab0736002433a8149013a08a410485e1001600948e482670baa0b4c44885bd0f56061209bc137027204ec2d5839b001219d400591c90ab2006c10385e10436177c48482290292027410480bf1a820b8416987e8826f04ec2d582290436156410385df0bc2006c09b8e3f076e1f0209cc13b04ce05242d5839b001219d400591c90ab2006c10385e10436177c48482290412006c170921305a604e456589fe8453086c09d85df0bc20b24114825b05fa484c8d98418845304ec1328229249200241cd42c986be086a114c149013a08242ac85cd04b619b41148e7b07ba3a2a12dc13b029221ba10dc02f0275061670785931cb5052609d802f0ab2081c09d85df0bc2082400d85d5030a46342d5890915860b24004800b0cea29c483593f504360edc45e81491391086e8b6801b1c7e365c8c689eb05b22b2c10d8e1f1412389c2a88fa4830b061409d8ce70ab2006c1d085e10bbe22fc1a48bff04b60f043b0862505c2184a12dc1850276339c2ac801b074217842ef88bf17fe0edc29482c9198e002c2398a70830b2b0c09d835f04ce0614960888b1df90846028835c827704ec17280650ab2006c12d853d190e46e44758211074208ac8c4837505d20b6c641413b85ca096c09d88ea85ef01442dc413b874604ea175c0510eb50b96865825b85ca16d4175873f0ab20b9c8c686c10ab614c417681c705c246f46c9848f02261dec21e82f71012096c42142f7813a16f4452892485d716d433691fa85cb16d48c68211190e14f41758209040e0bdc03282e704d220a412181a305ca29d451442f7a3260bd624c80be85d716d429e82110d8219b43df8521033620a2172c09d118e1c4216fc5590b6d08a61f083f71ee208a479342dd997221f418442c391e2190c1bd427f80a2218a12ecc65046e33620b2d18d2196463400d8c010b8e0594202825d08f601440c24165a31a30042e3801b236e04de2d685ab0f2104be09783c080bf014448c405785fe0d1a019c05f02c900be09b803301860bb402b85e10bbe0b7416f849f05ba177c01981bf05ca200413291030bc2081c104813701860b8402b82670756464c3d882c304fe22440378d57005d0b9602b8033026e17842ef82dd05be081c10480c3037e0bb417080050d4a062424f83ab06920b0c13f889105fe355c8b142df837e465c0ec945b1aba10544cd8475143614b46738803193e447216ec0330186300209bc033018606fc0d081a3026e215c6ae8c00858707cc17682e104ce17541668003058626045a18973165a2d745ab87e516a50b0e01a85332566056c14882071f4a3ba2019c2c32326027435f82670baa08b44638209040e00cc17e88e317b10b0e1338209040e175404e810986f60d3c0764057858616b41cb8d1f0226043c02881091a8e099c81f8207045a231c35f94310baa006c2ef80330cda0d1433182fd230e243c4008056806700cc6cf8e0f1cb6394471185571f490b0e02882670fa106be16181af1cbd0b4e44886f4859f1fd422d81aa85930e6c03242c58d9a4342161c1af28e10ace0288820853f030c04e42878e0a4654345860709ad09762d685ab0c06)))) (q (q (q (ReplayFast.packedGroup 6 0x30940dd8065065a1ff440d8639185606045de428596b20a1419a8100850b05144e1870b16b2051403280e303e6009455d875b1cba367c10483af1c16383c12881e103be388c7d28fe684f70d0433b427588da2862137c54d004e100a122ce5707f23f72117c92b0856291210bd1871ada332490f41a9800a3f940d480051fca07fe6bf884f0f45070e0028025038639dc0694049800a01220fccfe507f2396a0d4c3f11f8d062e00291b6831309d45bf4157800a14520a0c82d158e297440e8d830e961d3c3db878f10360e3454540ef838a0a1206fc2fb212e0bec31840db800a2192062c00521a23002047c00521a1022e00d84bf23164ab2040c0c501dd018e00285b48067432c61589c3011e06d41b0814511b6235c0408c031b0600cc3a787470e922c3437b86e90e3a1e94052917916b20cac0a08c2d1a02055c3ea90fb01b638b404580df0d0218d42d380628283270ca148065091e0b2c60b40338a220d840778c2b036a360c3a4871924ae00cc3d682070f3900ce20981c71de63b1c106810121fa05041d380330a0230b20b3c9c512e627044e389bb065a06f424384db265103f631c887081df3fe4166854922ee071c06180fd01de07dc89d813f02ce06249de82d5180a0b544e284231855062605a8ef308d621e20b3c13f24ae3892062c13f018a144459e89a6827f426c01680c5027100b60169433018a0e4209cc42717a103be3d683b30ade4652062c081219609942a480ff059a00bc01684a7232a07b40408b41045a03144c08c27138a49145878a47233602942e38749048a46dc3d28681185e0de460740c581020b5467f8b568103020406289c48103152404080ef018624ac4e387d30e921e9419989bb26be251a077c0c3059a02fc07780c3038e03fc2618393237a473c28e82870d161a34601848f0f5a0b1c20a8441027102fe214841d148a02fc51f40ef818635ac0dc86b501860b341b4874f0dee231c0ac80d917d90316214841d1856301405fc02d28650206040918d0d8246f44e2892b09da1ad44df80c5128d02068c686c1010246f4276842926f6291460f80c502010206360802d21a2107460282d516a100160168005078200341de402d810217840168d928143342c4e3402d8102099c36591bd0186231c04e802d0bbe028427683491ad602fc1a58e5e8143020436591bd018613f43368661004a052c2d585ad001a001401688bd0c7a027400d88c7091e071c9c482670bbe326c48e88a51b0e042c13291d31fda0b3c9ef402d805a0284688402d81021b2c8de80051c92030c04e800d118e099c2ea84ed1ad60d3c0168e52817f1b2c8c38141215235bc28c84690fd612ac428827a805b32e45148e5b1b3e3944016854f0591028600285c7091222f2040c081000a30042e384150352009401740818102027446384ff02623a2a040c0051802171c29a8489004a1afc3b3800524ae006c0fc85c70b5a190448e8a8880cf14e40ff906680c3030c02dc0510d0d015e05280a7160900160028067004a018402b8ce7076e111402d936480cf015c0308025283e019a036c49322ad015e030802500ae019e222868f0415015e101806100da1eb42368005004a09942f0826700ce062495a855900ae02042b992fb1c3a1a4418381bf013a0dec2de8e5e810315cc97d85c7096218ac040805106f6231c17940818ae61eb423685c70ec60204462406d8bc2009403083b7088a099c002847f04ca080c881806d013a484c1a7813109fe292c1498a8280db00940368d5d035200ba036c5c7000a0d24036869316b6009403083b7088a080c0b384090142231470e40a18b161a4c1018267000a009405085e7215242dc13f40a18d263f2c78b8c8107e61e5c72f86db225501b60128061076e111413292b50b8e440c133800507760afc160806d02ce102416e85e71f960fcc1f78e5f013a22cc7f1406d9aba068c18885e725ae3f2c1ed8fd4800b018401280050142171c2228ca900d902860308005004a111403085ad11de447c0c44061804a018409f80bf0bbe16b4117801b014102fe117826f017e018410b915b078616dc5ff80ef1aba1bec8e490c4817f0184012813f045e0c24673809d0bbe02fc10b801b0bc2456c1e1826706fe0e845ff8d5d03460d6c8d7902909f613440c54309845e177c00d85ad04de028690283a514b6028435f802523a617fa137c061004a04fe8ab876680c308bc00d83a900c2177c4134061845e0e8c012870f017e085c137809d09fe04c409f806104ce15aa030c3492392099c03088af20520c2422390810615018622980611cb10c264579029083e111a09fc22f017e13fc2ad85b70b1a272c09f426f804a2c1a117c22f004a2eaa117c265042e507c4e781e32206312210bc22f04de1ca4132822f004a085c105426f84ca08bc0128445042f1eb410b89ce845f0f0c0128767003615c210bc473004a507c2e388d504ce2c1c1a74057a83e171c13382650776015c0f1406d84ca4ad2033c573004a177c2f08265045d012603385b50092432a033c06d0b6a01242ac802511d64d2429e875f139645b483d800b00ce066c98a8c3c8093156401286c1232602fc9a4853d0b66321c8e489cb0b16012403388b50415057e137915680cf0034033414384d2050c072406780ce0b9405f86e280cf006c033802505ca) (ReplayFast.packedGroup 6 0x171c009808f0d961afc0de81b5000a1b340b7817700a21a2409889cb02720c640b38173061906d6002808f0d961afc0bb80510b8e06f40da809fa87a027a0dec05109fd06d60028e6882ef014401d80431a0905be04786cd0d7e01441a7416d82de05b41fc8dde82df0fcc0b6408b82de022c0e6416f82ee1ef44ca816f13fa27dc0de81b483a3071417390bc836b1acc0da41cd835227dc4fe81bd136e27f435a81770f7a26540b781b58bfa18820d4c0c3069d05de4ca816f13fa0c4c3a88177136e4e2c3a981b513ee030c49d4177811627dc39a899502de27f40d489c7092627a44f09221149e05dc3dd893b0f1e140a0d4c1a9037b121c4f041a986da3eda0bbc33d130609b44d2416f93fa0b444c1408ba41e271a01cc03901163c1c14a8f1081170a6414b8f9e80733a5c33586d2806f06e449a4035806e00e401a40198022081c04e802502f6006413d836d280646344754019813a030c00c801102ee00443fd836d013a05ec0b7808b11d5065659d85cf08de0ed2045c5d1231202d420984b50729006604583c300221fec103836d013a05ec01f86fb25c200648c4868d24da23aa045c011053e432a008c02510ca02740bd816f239e0144008801f0df6213c0398d5d007e213c0458d572086272429882d280230044097809d02f6099401283c30352065411241a9813a05ec0128ffb07ea40020cac10d092d004610480108037006c4554181803641f20b3c01b10fd058600d8cd0801f006c00740238036008a074c35303290116474804501d1055626684c7187504fe05c81d082733c5c7f380871cb103d6020817281cf1684054c0570065021e1fc80490aa2376405c8d330092376405c8031010e077405483b71f9a09dc2548fd28153021c0ee804901ea1b9c3d086e120e62a946ec80b907820914054820b03ce335c0738269215e4ad2054c08703ba00c410387ed015232fc12183ae81eb01243b28dd881cf175429281a8818b203c0eb8154817f027405f817b000a344a05fc005080902f635a822715b61d2c3db9263173e262c2108b94816703fc017406b8bf6120c0604057a3a60046132801100ae01ac18980c302721ad40c08361027e02cc3a786e90f1e1d2c3db85d5018a1afc14280bf0372039c5858b571572029404885a7017a45f480781e103be1a0433d8fa52571039e14280bf0372206c2bd40bf8ca2059a035c181138a030c2138c2680af00440c0813906c204fc1898005069e1afc86880c50c7a015c05f892a80af231c059874f0dee015c0718f6c80af0bbc0ac401182720d840028011194208b410f85f906520c5a008c011030204e41b0813f000a17547f3806b00ae32f4175820719d207cc31480291f4a028e2a880a2815300142ea88a31a0e028e2a68f1480af060409c8361027e02cc3a487190e8e1c740358fe70022021c10694891a7a4a4c2c080a9047e08ec2a6805712ba37cc4dc80e701463572073c139000a06041b0813f01661d1c38e895d1be626e4a1989c1037a1d2438c823b12e6077c4e287f7039a3f9c11f854d0e9e1bdc3a587310e561754123824b0ace350c341879b0f3e14ac3768d8b090e0b840378987137e03d41388c9301ce17ca02bc20d030204e41b0813f01661d1c38e874f0dd23f9c04385d50372015c05280bd043a091a02bc08702c2028c5c0805682c304e40c08b0f0d6a3f9c1b0813f0baa30c497e82071e9902a60089351041a060409c8361027e02cc3a3871d000a3f9c2ea8f050416372c2a8802b03da02a45878af3236e4b9c58840a9848e092405280a90ac634a2059cadb06c606e44e2406b8022021c0c0813906c204fc4a38abd14d606e435a8d83014a1d1c618871d1fce175478b855124b210ec381824d0db2158c2bc4011830204e41b0813f000a17540088aa50166087c7f38e451e0a3e847af8031193a01ac2c287010b521c4c20081610431087e53b8361000a3284143822c816700140088aa514ee04e41b080b3043e3284143c3150bf22a4a10fc139000a00445528947037206041b0813f157a360c3a3871d14d602942ea8fe71e2e154410f928d0e061b642bc8d430ac60932059c13906c208b4143401182720d84008822d01660a1e78b88c7043f3f9c2a885d5040e367c711821d80563e92059c13906c208b40c0813f118e3912008c011018604d4a448c011aba02cc0578d3a80230014a4485c5043e087494a85e30a6e00441d886cb0a690a164e38427185104e613389a70272099c0029433072106063628b150189059600284a680b7081c7df403380664e24865403380b629140b2803317a5059602d8a45185605940328181050a43641898abb138606cc5ac82d11722098c58680a5050e00845de829d0de251da143cc2b16b2019402d8a4501c62aec98e8c2c850b30945ac89c300ca30ac02d8a450a061e2c37984dd0302038c168846117222ef40108c2d06721c2c0ac418180b629140b28abb012a152a02dc0c300b6059603282cd050a30941438bd3216606f43a7878f02ca30ac26c87da82cb2d641658a45059a0a14612828717a642cc3a487a50e9e1e3c0c0816518590b2e1668285184a0a1c5e990b30e9e1e3c032850305da30aa142c0c3148a0a141b68bd3004a0b340328b59069e0bc44c98c1e8583030c87b428786da0a161428a450186412a0c0c9c30186)) (q (ReplayFast.packedGroup 6 0x1ad405f820d22c24d7433a819500fe00dc68686490626037c1b487470e3a09246f9824b03da159c052876712ea325c1e4815a817f02fc00280c4809b015c0a5804d0206150c01c8005083209f4097410382060f0c02b4103809a052c04e80570072007c2948418809b052c00281030032015c01c903d1fce474c00289ef046a42040264161a42610620a5c057007200140b581612102052a0b5c005029605f402b8039083205ac90c417d80ae00e4081800504ce05f474683e1065e40848408161124225140e8916482fb07fc735416b8d960614277816515c1040e2ea80a900721d9c0b5809d0206017c8ab416ba42600e40028e8f23a60fe420c83e111c240820b0c00523a608c20a5c7a320323a3a082c4932619040e2ea812f015103460808ab30846251a019c0331b9a01246e983df02fa213c6e740338066374c2b6814b00c500ce1c483f11b9900b60168113285200cc160802c8067263401682e7005a0bac08980c3006650a46b54033804a22c2016d389018602740198005131a00b49f8403381864e2401980d1001a0484a14851d131a15246b593f125de37f2019c98d02d600cc8de86c100c639a2019c16b131a11fc3ce80d90186130c082810309da00860198fc1085224ac4de89bf085e11743b487710ee61df437c85050fb20a9c4c389990042269a081c06328d500b6133802c810707845a6842912e1008e8af85d1016a07dc61f841326d2500c10d80830206008c0b081e919ad0586718827902c1078677892131685075e0288019023907564948a37084210ac5188a33007228e20e8c2cd03aa07449098429020107560e89213020245cc36086c712ae4d044aa41d19d8a00e420c419f84ba067c81d41cd85be0f0a03ec6b300f9066e0cd847081fb0c9c07e4137830204da066c0250199071e24981d083870bd400541bd83020f8a0dac18104f5065600285f8830b0014a19414b804a052a0c1c18106861b0c85c4181a31a002a06ec0dd051505fe191829c82ef3dbc6ea416f8f2a02720abc0510301053629c8d3e828f0adc15a82608287014408e413d86aa0b6a084ca43011a270201bc541006d02c635a86bb18dd00de6a9803709a9014e22884ca808f460c44b400d82120034058800504d2048482e400d808e02c4012800d000a4134134820b02ba0dcc029411f8d723cc2029c025000a439c8578907293e014a058c109004a011c66b8263004a0034058904d0516034e8738184816318b44c090e7023a01443ae8811119900360068047804a060a006c005001a011c14085b100160be40068047050214e401286c11122071c12c8052808f032c17f400d804a001410590af1a71002e0a3811f093a047c0068063028e011c0ab86930d16001429e80250016527413480b1187a335c61f84ae801700140a3883101a6047c0068063008e055c29e81430ab63cf42e6813d04d22114904800700160a0c101868b004a0ef43ac8ff304e904f613180b1800a04f42ad853d023e075405880b504ea0ef20a1c147000a047c0068063008e055c349868b0a7a0094105816f00c6051c00280d304d205dc0a6804702ae0094105831302861a4c34586e315120afc1274177804a082c00281471062034c08f800d00c6011c0ab86930d1614f40bb81430b7a2a2415f83f7070505de10586930d1605be0fb84ae82af0014012820511aa034a023c147000a46e434d80250b12018c2be80d31e7a082c33486ad106239f442287c706e209640a6853d023e0ef4896840d18fe0b1c40981a1008d05360a38063013a05342c682bb216e13c40e1414d828e00140318025013a5274134814d04ae33f408f801f0a86321c097841309220654069414d804a23d20a3c005219504c67278fe11d0d047e00290cb021301241e141078fde3eda079c97d13ee0cdc079810704ce26c41a786a30d5e0d9402889f50e961edc170898f071a11fca2d87ee820f041c079897d13ee0cdc4fa86a904ce26c41a78365016601443a5898f0f6e205c1c6410781e6099c35140f392fa27dc19b80050baa3fa47d185a504123c5c0ef82070211027ea4482168073027c01c849302ad027e00287848073484c04f80050b8e129c43282c501e6047443d912321a64da41db84450ed606fc27f826523a63b0c0e7834f23560dec0bf81f3097a13447e28fd700723242079c0f3000a0b14909809f0baa0b8413291d3040e041c0e7811f028e04c42f382d700de13d406a41478baa027c00282c5039e047c1de810d068e2014204801925b904c601a8108823f00d41a7837b02133f9c6ed8fa51e99041e10391d3000a0b1404f85c70baa46cc4278109028e474c10380f30b8e027c8d9884f000a0994a448d97023e0edc86981a305c20b34162921319c604c480b84c30626041a08fc0050baa0ee4118811f051d041e4e8816f044e0074213894481e70b3400285c70bc61a9c1628865028e484c04f8ce3232e0f0c1e08d5d0412213c1ce82e104ca52248ce814d03b2041c07680f309860c4c96b89d102de09ac2fe82b10e661cb43bc8747235a0d94553414d800a0d3c27f814c82df25542138ae4828f11fc04f91971aba04741339213000a338c56593bb0412213c0a383cb079a19d4062414789ea051c083834f06dd04c604f83b721a622f4427888a813f023c35f86cb000a171c0288177013e) (ReplayFast.packedGroup 6 0x1b3c8b980a8820708c40ed823502ca08c408181eb029a501420e8194820709a411a8231004207ac081806503c2120c499867d03b109a606182308433105c24080648423004c776416583d60592074c1b301d107ae79981bd837a076e9c48980837b10a40de8979046200844c180630b3e25cc24c8977090640d20dec23108520864a028972836b1ecc3e1909d0bb63b8a0d0c36103d10666897919480430084a14411b815210a44e240218d8246f427684c322e6046c0cc847f231a02a421482351256038c010419980ca1b0421491731375060ea3288a4830302a42148946828f01fc04681408047310403240138302008c1a186c3030646a46868ae118fa004c00480790421008e09b8023231a086a09bd099036a43f2011c02303d2174413483a527fe09342a38143026e035c24e85eb0c1e09fa09bc1e91de6080c126918d00a209f2011c1e90ba2004c011884f03d202d40c081370abe0664101803d040a3bcc0ed8c18804707a405a81370332174442781eb037a0f0c0d08147004506860cc81a1016a33bc3fc8cd723cd06f60f581bd231a0a0c97786f504610a0e0de918d030219dc00c827d851608c205ed15116260b3417080bc81cf039c116427b8b46019213cc24303d108be080893d085629b210fc21709d2087a068c22f1485001600280d0804300140104053800a014a058c0050161008e0028022845f00141174065800a0192096c00502590576002815c84ef00143fd4101800a04020a7c005029d09d600284e684e300141e3426d800a0eba135c00524a109a600283d284cf001473e4265800a39ba12ec0051a71039600280e484b3001461e4257800a489a126c0052311092e0028ec4849300147204247800a3da2122c005219508d60028fc084630014371422d800a2de2113c0050b9108960028a96843f00144ea421d800a1e9a10dc00511d508660028e62842f00144964205800a500a0ffc0051c0507b6002923e83d3001413441e7800a1b420f0c005143d07660028b3483a300144d041ab800a28b20cac00516c9062e0028c388313001462f4185800a29820bec005174905be0028b1882db00144f2416b800a27ca0b2c00512fd05860028936829b00145ba414b800a2fe20a4c00517e505160028b22828300144fc4139800a2642097c00513f504ae0028966820b001457f4103800a2e0a07dc00518c503ce0028bc081db001458e40db800a284a066c005144902fe0028af88177001448a40b7800a2442051c00518dd025e0028a58810f0014534407f800a299a037c00518e101b60028bc680b300145924057800a31d2026c71512422abc18f8339153a10dc5764039851a000a018c66b1e75006e6f28dda8023055c04b400584ce015c90991d300ae00c41e1801100fe059400d805f28ba0d3c01c851b06f6474c02680050baa028c78b802b010e3e94711820705ee047201cd1d300fe015c00d805f069e027401c91d3000a209200dd1d300ae00c41e083c3002200e403f80db02ca013400291570ece1c1c00d806d00de0764076805901f60532037c37b069e028c78b80cd010e45d4711406d80ae00e401883c1078602740ec80590a5a410a00dc057007200c41e09157078609946818c6700da146c03b803f003501b60b287070062474c02b83c300fe099403680ed00de13441bd84f9027101b68e980570072001413280310782319c3b3801100fe01342ea81a5069e0f240ec8d9700b219242b08c971f4a02e471340318062015c01c8767020a007c8e98011009a175405b855100560b2405d806d1ce502ee02680b70aa2474c036800504ca175405c83f919e202eca4488831a6502ee00283e1200902de8e9806d000a387c05b83f91e4502de00291d31c3e02e4013804d0baa1924976406d80621d9c02b803900d900c602b849d23a60044166847f00ae00e403f800504ca01342ea9213092602dc17080310c9209ac08180bf065204ac3a98363017603ca095c74b0e8e1cac38e812b025e3e94014802b053504be3a5873124420ab49d782af031a2c6c15589e682571c3417e80bd186a42d45d340bf8292050205bc47f23a6015c01c807f01b60994909849d092600c405f82cd02260454170810d02061bd496b88d9108206ac47980b70a5e1d7c1de41038312260459880bd1b160cc40a440bf800a474c026864900ae004401c807f04ca17543b3815f017e0d3c1bd8f17209a33747e740bf828a01440df828b1eb215840f98579000600a43778d1a8063015c01c8b128023004405f8057007201fc00280311bb608cc40e882d065a04aa018c011020602fc02b803900fe00141a3841907720bec018805102b500c61328039009a00143248031196904ae53f838f127d0046008803f25c202fc02b8039000a04ac67484188257036c03f80570072099496b834702de00648e08766820702fc02b803900fe036c0028265020500c602680050baa369c01883f90f0e3bd43818dbf0db2057c67d8de28207027420c83b9046652240d291af09a213ec6d18df5046e36e205fd21300ad023e1a7837b1bb5004602b921300ae00e4002808f017e040c3b38419002233a2081c057078600e408240bf800a0994a44812a811f00140b6407f8baa02a435f808f02c2062c99d818b0b761afc047816509460014132804d0baa484c4af8b1322a2))) (q (q (ReplayFast.packedGroup 6 0x7fc894831304fd00760098015098602b410481dd037e09fc00e81e5062609c411e871b0e9a0d947f7890b13e902b600a820908fe09fc1899129048d00561318015015a04d40578aa50382014454340af815a0054104827e815b0cf4056816304c628d2056c015026a031409a808306da00540568179015e51cc058c72703e502be0568179067a148c6b440ad802a0db406b401584c60054136809a802b082400a401384d6000400984130042086a053c00f2439013e0f4800108fe013c16680a7015a12742498c5513b62f8c1b58c44815b019423f82cd09c210ac71d40a7809e044c04180a181c607ca027c037010207a4000847f015a013c4d8849d092627d44f185fb214e0302027c429010200dc056809103d2000423f8135001e02ec0b58149016e127424982750162028c0c4874b0e9e1d242fd87770f6e1bdc38c80a10316029c5d8804f0986087c1c6819902f9013e07b827302b2063409380e1009e1192056c09103d2000423f914f09ba02bc24e814b015a4fb2057c47f229e1adc89b80ad8f161c640508b128123019404889c9014307a40078ef3041a337c66b40918e361d348c28d211355020604a808080971b5c1be804b08c902060f480010102024424c893481030244212816080c3094c02081111ec9009e7f3803d1bb601840138243120a003c7a64061848604d40078e5d1c4615342ed92fc802f000400b808109fe0182040c0210ba2086a030c255007a04d4697834f035d00f67ec841300c200f400f80011aae4b842a180ad0b9e4d9203bc44f1fce376c0f9802900d324147a640618412031c08e400184c604b403080010236185404080a9134e02bc4e08021045a0cc403b806915b61d243d28751004208b41a880a90d62185c2ec856901425184495886d137501de08d89a706622b6c3a487a50e961edc250406181ce0084122400182361854040847f00c2000403b8390800302a42ed811b0c2a020423f806100020e44010822d023602a41988adb0e961d243db87a501a24bca03bc0a90236300401080e7045a0cc403b4061801e3bcc03080af8a220912000c00f015e300477980b50002081418087f8815f003c057811b0c2a0204054820d0002335c18981dd047a1c6c3a68adb2781034633f865c80ef1ac41b2874b0f6e1ebc31140618236185413180810002018403b808304c611fc08d8bd1138206e406880e7032208b2068c11b0c2a098c04080a90d620c4c5e883650e8e1ce4041831302be0b841a081371dda2e3c5dd922b18390186007820b062608340308077804206a2030c1dd023602a4358861517a20d943a4871904760184084400182361854000826301010006129824304c6000410487f9021a0454089846b01062a440078011003e00d403b8ddb03e624147a082911dc901de6bc831d0652143c5d74011826a003c1198d97120a1fb411c400184c6090c09a800f041600cc041801104fe35e47d080010042039a008c03d00ee0042000c00f1fce3d1472280d1011a00020b2c6951e41058e1b6809a826704cc041415f83d2094c46f87f882bb4134041415580ea20fa08dc2452712046a096c429015103ae5b78fbe819f01e443d8cee815f3bcc600405580aa32ba018c0311f7d000e370907303ea0a841518d1d0005026e007820a80c7083c11f817f0e2d016e032886b13bd003e10382030136018c062800f010602bc0678063040600840738f3b16de016a031c063001d033e06781c30259033e007825103d21b3c0e490d9159a069433e8906815f003c12880af21b207a2057c00f00420bec0e98e0480e71344440400f815e03ac0aa8251040e07a495a81d305f6003c34d91aa801f02bc075815504a207a40e982fb02be4ad4103909501060cfc19e81a504060c4c2b9809b00e60d6483d860b22c214bc12780dd02ee02e400784df019d0556005812d8136080c06240eb8136080c0058220815f02bc12f821a815f02bc005809b04062a92057c073043614d444a8b470822103c887889b040e0574057869b1eb20ef402184c0819f13ec1c1409b840e080c04d82eb0299026e103820300e6026c0f4826704b207ec128809d02ea05ec59d8079019e03ac344811d003e04d403c859b0abe4cdc423827b07d23ca480080311901026e10382eb10f6080c10382eb00f20dc41b9807504c6026c0d882bd05521fc204dc20705d6448a03cc28b010501ce101820702aa01e404d803b029a01cc12e812d010501ce0aa8079013600ec04e8073023904b603c809b0076355c97780190259055e09a80c482ab04d442f80c4826b002c031c02100c504b61458281140a36ea075c08301d60a2a039c01500e605eca4e8083003e0bac03a828b20fe211c09a8063025a00c209ac01f00e605ec1758075010600541458163293a07046ab80630c1a48cc29f901e802b0bac00f807302f600f48388531253652740ab8125005e01e400a8d27108e0554096903a80e7070404182eb00ea32643458689029a00f4838820304c614c409981a718fe3d6c039883a80eb01d419e809c80eb0b9c03a813507021a24187807702ca00f40ab416580ea04d41c08689061e088c0a6407585ce06548d3912700ea05920cac2e7032a4d6c01e88b902cb0594187419585ce05320b2c6892889053670e8082820729942158086810708c40818083037a) (ReplayFast.packedGroup 6 0x20c536808d09d2038c0ac91a124cd01ce0448b1e80b30164590404b809601cc9c4822e80e7012c039805914da483c5354073804208ba025c2e7038a012c00780ff010a045a025c04b0042029c032807312ca2c7c9278a11011a06cc0418af70a3e2582039c0870111019630a80948097012c00a82e70285012e02580650236349403e8b1e80cb012c0538615010e01cc590896501da28440d9808d0b420194866404b81861444053812100962c44288804b12c202b408d812901fa13a43e686f728322572058c61527120ba4536811b009618b2056c5111242012c50740a792b210a408240959a4a046a03ec07d164d022604a814480b3022403e8058812b10ac0444087811201f4043805988560162043c087010502467db802d0da5021e044809104d6021a048c08905ce20ac04c831312c24c0c2158104811325a403e896b12c2020c243808912b60b54048892318862574262821112c5024624392fe811324f40418171090e14440058959063a4c0c491949d06860054104813a80fb01f4212812a80fb01f404481e905ce29bc00a8142811307a403e81bb00a205542158101020a18e41928e7912c101f603e80878856036a03ec1e9010610ac27181bb028a02a40e3816f00fa0b4405f80818a4600b485740738d621aa402c406f805a0532036c0830dea061c267406589d22582002c001000901860ce905680bb126c132402d80ba00b4122405d8026013e24c824a800300040f4404183d20004132403d8856255a014c58f1e71007657281bb12a9005e01082c08027016c0f48013003a005c07a8041022200f401480610ffe068c408403d8026005c07a801d00b60c4c51382c304b500a601381e8802f016c0f48013003a005c007820910f609841068499006e00f40ee849d0106272c02e80290102024472788a510b2288c8bf88988053020c19481d4803b016c00981e9007a0072009c499093a016c0f48243026a003c032801303ce013c02881bf01060d1c2f381f31fce1bd47f48ddb005224143188cd4809f004c02d81e900ca029c24c8a2f009e085a009c05b03d2019405384990026020c02e821680cb003c10584930932127402d81e908fe043408a80650026143c05a814f0179019602d80830932017410b8083022607a40078ef3016a057c3fc83050de9017619a804e80b704d40368075038a016c02e8065154a2aa41ba826d0226094c12a841b0105019602e81ad00ba016c03680750096124c00a89cb0a2204d492584ff10d212dc6918113010e095c4978e8880bb016c03680750096144400a836d067e020c02e806501ba272c27f8d2280cb04d4a39405d80da0dcc1b6805b00ea04d402e80df01ea32ba02ec06d067e0dcc1b6849d009614442498015001e44ec04488c5012a2da427c806e80b7012c288801500da0b3404c84ff00da0b3404c805d01060dcc24e80750096124c00a80730a4602c404180df140a055c4e58a0700ca02dc02d407380da01741b982cd013201d402585110926005409a80ad01be03d453e8072815b01b4166805d06e612742498015001e44ec04488c500de02562ca88e722c101be04483fb010601d409a806f13960f5c3eb408981061af4180806e80bb01b416681c50096144400783770112025408580ad02ba1dd4020816700ba086a056c095002a012c288806d0132124c43484d1001e07141bb868b232a34741498082812b05340368075026a272c734408980da0b3404c804b0a22124c00a82630111021e09a8209033d01e6014890480db01b424e81c50d86124c173882b012a0b9c03c81c5002a272c04382eb015a342205bc42b05a22622056c135077a102496e40879396020c2918d69010d01e6036849d038a1b0c249882b00f2025604a8523019d02560418015001e0fec085808524520f9c0374079838a005404a826300f102562918d691396020c00a8087813a02c4698407983363422037c13500f20bac02a406d8096124c00a847f093a089c0378095010e04bc032806d011a0c8c0fe40958926012c24e806f012a10ac4fe89a513c20c8c094914501050256288801500c501be288801508fe01bc04a821d0856136c493893912620d4c31c83250bf60a9204ac5a1067606dc696406f80ca01bc20b878b0f4a109c0a080fd03a101be0d5807f02c218e4192885280c7040c49d404b8932349405b804b04c6124c23f80c1064602545908c6113ee01bc63985fb011a0294358817f00c61ecc2ed861c812b02dc06081290646098c00a8083012a2c7c88c80ad21e631540bf80e302a5025613182e7105602ec07780b7002a027404a8083026a003ca3980c51c4e3a446d382d11396168c2a9870d1d1d030605d80f30852267a05dc2e70132012c4fb842900dd022609a84f901123c6a025c04b093202de00a893508520612057c5bf06ae1aac31c87252445012e24c804a812732e4044d4892891012e2d3804b02d6098c07680a5011a0cec09a806301e601d4748404b84c609b4007928f015e124c21489e30bf6201c40585a10676005409a847f016e0224049857f10da1f243bb80f7009637ea05bc4290b420cec120871b0f9621b44ed40af9a4a10a44fa40ad836612744fa401d8412035c00a81e900023494061801503d2003c00e8ef30435007610484c3015a0834028801c815b0054009847f044a)) (q (ReplayFast.packedGroup 6 0xa443694019800a3aac14b8f80802f00841a7400180260002004c207004a020c00281dd002e00241b6801b0dea3d341758053033a45d2004c00905d6020c002801929010026004802528d500260418009000a38bc17581f28013020c00b8025040e00140ee800903f2006c7a682210875005e00280388013001c0f4802d008600140878051069e0d1450e8055282d001e0418e35000b001c0ee82eb000a05341738008800b001c00482eb000a007c1b6811c80130014003803f03ba002400b81730299005e0048005000e00fc10381730106163c6ed8fe7005601947a64009800a001c00f803f001205cc08e400985c2001400392ef002e048c12682eb003e061c1f689c8800f00140ee80070012001c0418005004a08a401a4007800e098c0ee837106e603940408dc2800f00c40028007040e08a401280830b1e397c6ed8fe71fd208dc21d8f4c806b163c72f83f91fd100c60038025000a081c0f480310086032c115807b10c21a3402883d08063001c10381e904860b840ee8d97004a00d4062810100c21c24372803103ba365c01280c500c21c0483985db1bf632fc7ab403585f6160a018c1f31bf250ec7aa400984520532003c083000a012411481dd006219ac1fc8e4e800b00241218005000e081c01a808303be009402982eb0b1e376c0348fe680a707741104035806a061c0038207000a016c01281dd00da00b417593c500a6295202dc0350106001c01282070012098c002805b2452419c028853f0bde48ec1e4830504c2343436f837b015500d617080078012098c00281dd0416003c0fb8083000e061c0168f1f0c5a00d434e88971f65016e36f8fa680a70ffc7ff8de108763d3a004c26d000a07a486c81dd0416003c00440359a923f2a004c10100a6392a003c1dd0299001600280cb006a0ae4175802d001a081c03190672452061c9b5853905f6016c7798173000e0024033817912f5019e1b6802d010643dc67b90ed076a0efc000915280c70b8401a405b84ee00d6002802d078600140ee820b00ce00b40b98007006a42bc2fb4035800a00b40ee820b001e00d402d81870a923ebc55a405b83ba09741054035800a00b43164005806a018c02d836d024609341e1800480c7047402dc03500320774105800f009f013c0c0403580c60f0c031805b006a004c103802500e607740e786df25ba45d422c8f5129223d4a039cdfb07fe369a031c05b06da000402d802500c600d602d836d1bc2077401a8fff040e3d3c032c1e904862412031c0630dbd016e02d946b1aaa002a02dc1dd00b619ac09a93f30061016e09a81dd0136016c64280638f724b74a48818280b73ffc05485db1f523b2c736813f1bbd0166061804080af098c00e4055832e068c6b390e880a700740f4402f805e2aaa01ec94512a2224c469894a805f2b948518a8a803b0074173809904d634940d6920f001603bc125808301020b9c0e28013023a2ac417592291a12015200ecd2505ce00740808013215e050c0e3920f005e061403f809700b20332017c2e7003a0404009811d05d600f40298057005e04ba029c2e70202004c08e80d90286071c19d84e300a6051c07d81590de61e2c10c405382020b9c009811d05d642bc0e3805302da04e402cc4851f6e0b44041403d85ce00740808013023a0bac907816b014600be0468130803b0b9c907801d00ea00bc042803d14ca27dc6398ae700a702340098130807b0b9c01e81ed0b42004c0058150807b02144908ae5038e0b9c565808301022a2c168809101c62b3a017c01d038e483c017803d00a610ac4aa84851299014e2158075038e0b9c029894b00b20cf4041802d0142248202cc94b129a09fc049892122de253a029c2e7215e3edc3178082807b071c00580130b4240d421587ee805f071c17381c5001600f4009811d215e439c017842b13d212144fe402f80ea10ac0458377111a34743ba401d8096483c02c801d007a00bc1738013028642bc029842b00c6022c19188cc80a710ac4fe402f8856269200ec04b241e016400e802f0856250a017c01d05ce002c00985a1085605444d1401d85ce002c025801d002616840c9820f0286130c2898053013e3dd200ec02f038e35c456586390d6e16fc03281bb003a016c2c381b480cb1adc2df83850f12161c215805b950a2552017c2e7038a03fc8c190af005e036423f805b1242283420b81b702d101662df81c705ce016407f90af005e016c4908a0d15ce2b9454c8ad70d561f8a02cc1c705ce002c032805915322f0c00985a102a10166032807300b22a2c5d39375015d016605286390d5616fc1ab805915ca215456b9375027a10d43bc87210dfe43545678acb03e207bc10a8591235a0b8c2bb843108460e7a02cc013041e02bc0a180590bfa298a039c06513ea2544009818f020d01964fb8c6117522f1457380a501f2488c0098723028603a45324059a1aa1c7c8e8404b80b207a4907811b03d2012c23f896109062c2413690be809729ac02c81e9009604d404180750042030c13690d9024a031417d80dd005a047a02cc1e900ca0164043807280b30684581807d011202c40d6805881130684581804b14da025419d8088812b01f40d08b0300962594076800b0b4201d472e808d01132844042c05102a901f64b081a11606012c4b280ed06260cf419f8a111642) (q (ReplayFast.packedGroup 5 0xe000824b009e0482000c001018600841a7801f001a002408e80050406000a002c0830002030c0108a3d069e004a000c00b0012000413c8083008200448738143023a001410189cb018e349400191a90e0e347488888f1196e00645474003818e020c4e58a3d011e3f9c65b81cb002e006c0018212800b00240a190e7002209e4041820b000e003c12e81cd151e001451e910111e1000613c800b0046004403782031396124c0008083005a007200fc01f09320004125401f803e00040118021091e030c70a8db315422af455a8ab71ad601aa011c00104c9007e000805c803b01dc12490470265006e7e4826f1ca10066013804a800b001478240179cae3f0c1ff8fdc8027001478b40118012005c00882030032004c01689cb003607a445b887b008e225c0df913b232a37dc8ea401b805a020c23f809100260084249887b0492038c49082111c2601c200cc44b002300240f4820b001e07dc08080110106006424e8a8e80330014004865e80230024105800f03d207dc316889719ae04740698011007605ca00bcd25002e00640f48083069e090c1018009002600b40598a8f03e63d1c01980791f79006622580178106002410586a3000a07a400781f702020024547865e8023001478583f91c190026173801100120162008c0090022010401080051ad6082478b4011802e0104004c2e700120044061801304950026008800900a2082404182cd018606fc02f90e903ae035426182b300360014100801904f63fc200dc11901fe424c65286f4801300141048207001235fc79b401185ce004200cc0051e750046008801308fe0b3424c849d006e0b840808921005e10ac01e401185ce004417583c30022010c0b982090032004404180051e2e043c00d8d6703464444478401b800a3c5c76e8e1f0172386200cc011003208a41e1401987860044021810f01e21594064881504a607a2008c26d000a08244109045040e020c121809d00323c5c37a91210e2a00a41bd8187002200848d490ed009a4ce45554019800a02746cb8243003637dc00c401b800a43a44088ef3030e0b640114019a566056c4828ee88013001470f8dbd1dd22afc79d400799ae012a002c083001200940ee80090416001c1318083003e0014006811d05d600d2002c083005a00ac00d800f000a007418181e30031007e0078101010600c408e82eb003d00c604181dd000a0b940168030806b00140ee863b01d60ffc0b240318bb60112015c01b000a00cc14b8daa804b00145b78fbc800f00240038083000a0774826400783ba00240028007005a07a466b80d2803f077400282e50c760fe4075401b8512) (ReplayFast.packedGroup 1 0x1350012001c000800302420912001c2450002000c00a8021010643641a68075005a0012003c0570001001609280dd02ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30046 : (runProg 6 (evenMask 217) (s30046,get4 s30046 0) p30046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h58 h68 h72 h76 h84 h86 h88 h90 h102 h104 h106 h116 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4024 u72 72) u106 106),(R (R Z7768 u58 58) u122 122),(R u1 Z3 1)⟩,⟨Z969,(R Z5076 u86 86),Z969,Z969⟩,⟨(R u38 Z1944 38),(R Z5764 u36 36),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4400 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),(R (R Z5337 u86 86) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2243,(R Z5978 u68 68),Z2243,Z2243⟩,⟨(R u63 Z3238 63),(R (R Z7026 u58 58) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4680,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R Z5454 u36 36),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6231 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z7225,Z3488,Z3488⟩⟩,⟨⟨Z720,(R (R Z4824 u72 72) u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5584 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6696,Z2700,Z2700⟩,⟨Z3737,Z7569,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4134 u90 90),(R Z7815 u116 116),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z5114 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2039 40),(R Z5781 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3094 u58 58),Z6917,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4470,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1341,(R (R Z5363 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2295,(R (R (R Z6026 u58 58) u68 68) u122 122),Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7069,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R Z4752 u72 72) u86 86),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1507,Z5505,Z1507,Z1507⟩,⟨(R Z2504 u104 104),Z6410,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3540,(R (R Z7256 u58 58) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z747 79),(R Z4846 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5641,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2768,(R Z6721 u68 68),Z2768,Z2768⟩,⟨Z3800,Z7641,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4258 u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u24 24),(R Z5152 u36 36),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2133 u106 106),Z5836,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),Z6969,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4538,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5390 u86 86) u106 106),Z1387,Z1387⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨(R u127 Z3293 127),(R (R Z7117 u58 58) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4786 u72 72) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5531 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6552,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,Z7321,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4864 u36 36) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5702,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6782 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3868,Z7689,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4310 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1181,Z5187,Z1181,Z1181⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z3211,Z6992,Z3211,Z3211⟩⟩,⟨⟨Z477,(R Z4588 u36 36),Z477,Z477⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5411 u86 86),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u38 Z2363 38),(R (R Z6166 u58 58) u122 122),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3351,(R (R Z7172 u58 58) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z704,(R (R Z4806 u72 72) u106 106),Z704,Z704⟩,⟨Z1606,(R Z5560 u90 90),Z1606,Z1606⟩,⟨Z2594,Z6608,Z2594,Z2594⟩,⟨Z3649,Z7432,Z3649,Z3649⟩⟩,⟨⟨Z882,(R (R Z4888 u72 72) u106 106),Z882,Z882⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5732 u106 106),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u88 Z2900 88),(R (R (R Z6847 u58 58) u68 68) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨(R Z3978 u72 72),Z7728,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u72 72),Z7785,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5084 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2016,(R (R Z5769 u36 36) u106 106),Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6901,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z255,(R Z4408 u90 90),Z255,Z255⟩,⟨Z1290,(R (R Z5345 u86 86) u106 106),Z1290,Z1290⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5992 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3248 127),Z7032,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4696,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1494,(R Z5467 u36 36),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6290 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3495,(R Z7235 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4831 u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5604,Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6702 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3758,Z7586,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4152 u36 36),Z7838,(R u1 Z37 1)⟩,⟨Z1082,(R Z5128 u36 36),Z1082,Z1082⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5785 u36 36),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6933,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4488 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,(R Z5368 u86 86),Z1356,Z1356⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R Z7081 u58 58) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4757 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5509 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2515 49),(R (R Z6490 u58 58) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3563,Z7270,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z751 79),(R Z4851 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,Z5649,Z1799,Z1799⟩,⟨Z2775,(R Z6731 u68 68),Z2775,Z2775⟩,⟨Z3828,Z7650,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R Z4270 u86 86),Z88,Z88⟩,⟨(R Z1151 u24 24),(R Z5156 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,(R Z5842 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z5396 u86 86),Z1392,Z1392⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨(R u127 Z3297 127),(R (R Z7127 u58 58) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z683,(R (R Z4791 u72 72) u86 86),Z683,Z683⟩,⟨(R Z1549 u90 90),(R Z5537 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),Z6564,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,Z7343,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4876 u72 72) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1887,(R Z5709 u36 36),Z1887,Z1887⟩,⟨(R u127 Z2846 127),(R (R (R Z6817 u58 58) u68 68) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3876,Z7695,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,(R Z4330 u36 36),Z194,Z194⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z5191,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2218,Z5865,Z2218,Z2218⟩,⟨Z3218,Z6997,Z3218,Z3218⟩⟩,⟨⟨(R Z483 u12 12),Z4634,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 Z1438 84),(R Z5415 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2367,Z6194,Z2367,Z2367⟩,⟨Z3397,(R (R Z7187 u58 58) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z708,(R Z4811 u72 72),Z708,Z708⟩,⟨(R Z1630 u24 24),(R (R Z5566 u90 90) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6622,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3707,(R Z7441 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z906 84),(R Z4893 u72 72),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u38 Z1932 38),(R Z5737 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2952 113),(R Z6861 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R (R Z3994 u72 72) u90 90),(R (R Z7732 u58 58) u122 122),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u72 72),(R (R Z7796 u58 58) u122 122),(R u65 Z24 65)⟩,⟨Z1027,Z5098,Z1027,Z1027⟩,⟨(R Z2025 u104 104),(R (R Z5773 u36 36) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),Z6907,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4426,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1296,(R Z5352 u86 86),Z1296,Z1296⟩,⟨Z2276,(R Z6006 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3252 127),(R (R Z7036 u58 58) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4709,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1499,(R Z5472 u36 36),Z1499,Z1499⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3505,Z7244,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),(R Z4835 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1754,(R Z5614 u36 36),Z1754,Z1754⟩,⟨(R u113 Z2738 113),(R (R Z6710 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3763,(R (R Z7611 u58 58) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4170,(R (R Z7842 u58 58) u122 122),(R u1 Z41 1)⟩,⟨Z1086,(R Z5138 u36 36),Z1086,Z1086⟩,⟨Z2086,(R Z5819 u106 106),Z2086,Z2086⟩,⟨(R (R Z3123 u116 116) u122 122),Z6937,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4502,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R Z5372 u86 86),Z1364,Z1364⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R (R Z7106 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4762 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z5515 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z6504,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3575,(R (R Z7286 u58 58) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z4855 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5656 u106 106),Z1814,Z1814⟩,⟨(R Z2801 u86 86),(R (R (R Z6747 u58 58) u68 68) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3854,Z7665,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4294 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R Z5174 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,(R Z5846 u106 106),Z2145,Z2145⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z4568 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5400 u86 86) u106 106),Z1398,Z1398⟩,⟨Z2355,Z6110,Z2355,Z2355⟩,⟨Z3316,(R (R Z7151 u58 58) u122 122),Z3316,Z3316⟩⟩,⟨⟨Z691,(R (R Z4795 u72 72) u86 86),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5543 u36 36) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6580,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3619,(R (R Z7387 u58 58) u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4880 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5713 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6825 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3880,Z7708,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4358,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1239,(R (R Z5327 u86 86) u90 90),Z1239,Z1239⟩,⟨Z2225,Z5870,Z2225,Z2225⟩,⟨(R Z3225 u122 122),Z7007,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4648,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1452,(R Z5420 u90 90),Z1452,Z1452⟩,⟨Z2384,Z6204,Z2384,Z2384⟩,⟨Z3451,Z7193,Z3451,Z3451⟩⟩,⟨⟨Z712,(R (R Z4815 u72 72) u90 90),Z712,Z712⟩,⟨(R u88 Z1646 88),(R (R Z5571 u90 90) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2635 113),(R (R Z6628 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3715,Z7464,Z3715,Z3715⟩⟩,⟨⟨Z935,(R Z4897 u72 72),Z935,Z935⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5746,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2958 113),(R (R (R Z6873 u58 58) u68 68) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4006 u72 72),(R (R Z7747 u58 58) u122 122),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4126 u86 86),Z7810,(R u65 Z28 65)⟩,⟨Z1048,(R Z5104 u90 90),Z1048,Z1048⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5777 u36 36),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3080,Z6913,Z3080,Z3080⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4452,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1305,(R Z5359 u86 86),Z1305,Z1305⟩,⟨(R u76 Z2286 76),(R Z6016 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3256 127),(R Z7050 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4716,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨Z2493,Z6344,Z2493,Z2493⟩,⟨Z3528,Z7249,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4839 u36 36) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),(R Z5632 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2745 113),(R Z6714 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3774,(R (R Z7632 u58 58) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,(R (R (R Z7850 u58 58) u116 116) u122 122),(R u1 Z45 1)⟩,⟨Z1096,Z5145,Z1096,Z1096⟩,⟨Z2108,Z5832,Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z6943 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4522,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1371,(R (R Z5378 u36 36) u86 86),Z1371,Z1371⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4766 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5521 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R (R Z6530 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,(R (R (R Z7291 u58 58) u116 116) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4860 u36 36) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5665 u36 36) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6760 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3861,Z7683,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4300 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),Z5180,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2154,(R Z5850 u106 106),Z2154,Z2154⟩,⟨(R Z3200 u58 58),Z6988,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z459,(R Z4578 u36 36),Z459,Z459⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5405 u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u38 Z2359 38),Z6132,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3320,Z7168,Z3320,Z3320⟩⟩,⟨⟨Z696,(R Z4801 u72 72),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5548 u36 36) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6596,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3637,Z7412,Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4884 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5725 u106 106),Z1923,Z1923⟩,⟨(R u40 Z2865 40),(R Z6837 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3884,(R (R Z7722 u58 58) u122 122),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4370 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,(R (R Z5332 u86 86) u90 90),Z1274,Z1274⟩,⟨Z2238,(R Z5956 u68 68),Z2238,Z2238⟩,⟨(R Z3229 u122 122),Z7014,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4664 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5440,Z1471,Z1471⟩,⟨(R Z2397 u106 106),(R Z6222 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3458,Z7200,Z3458,Z3458⟩⟩,⟨⟨Z716,(R (R Z4820 u72 72) u90 90),Z716,Z716⟩,⟨Z1659,(R Z5580 u90 90),Z1659,Z1659⟩,⟨(R (R Z2670 u20 20) u36 36),Z6684,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3722,(R (R Z7485 u58 58) u122 122),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z949 84),(R Z4901 u72 72),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5750,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u63 Z3023 63),(R (R (R (R Z6882 u58 58) u68 68) u116 116) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R (R Z4012 u36 36) u72 72),Z7764,(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4030 u72 72),Z7772,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1977,(R Z5765 u36 36),Z1977,Z1977⟩,⟨(R u127 Z3049 127),Z6896,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4402 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),(R (R Z5339 u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,(R Z5982 u68 68),Z2245,Z2245⟩,⟨(R u63 Z3241 63),Z7027,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4684,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5460,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6232 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R (R Z7226 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z721,(R (R Z4825 u72 72) u90 90),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6698 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3739,Z7576,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4140,(R (R (R Z7816 u58 58) u116 116) u122 122),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),Z5116,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2040 40),(R Z5782 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3096,Z6921,Z3096,Z3096⟩⟩,⟨⟨Z300,(R Z4476 u36 36),Z300,Z300⟩,⟨Z1343,(R Z5365 u86 86),Z1343,Z1343⟩,⟨Z2300,(R (R (R Z6027 u58 58) u68 68) u122 122),Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7070,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,(R Z4753 u72 72),Z618,Z618⟩,⟨Z1508,Z5506,Z1508,Z1508⟩,⟨(R Z2505 u104 104),Z6442,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3542,Z7263,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z748 79),(R Z4847 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z5646,Z1796,Z1796⟩,⟨(R u38 Z2769 38),(R Z6727 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3813,(R (R Z7642 u58 58) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4260 u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5153 u36 36),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z5838 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z6970 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4540,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z5393 u86 86),Z1388,Z1388⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,⟨(R u127 Z3294 127),Z7123,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z669,(R (R Z4787 u72 72) u86 86),Z669,Z669⟩,⟨Z1542,(R (R Z5532 u36 36) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z6556,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3596,(R (R Z7331 u58 58) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4865 u36 36) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5703,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6791 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3873,Z7692,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4314 u90 90),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5188,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2212,Z5860,Z2212,Z2212⟩,⟨Z3212,Z6993,Z3212,Z3212⟩⟩,⟨⟨Z478,(R Z4624 u106 106),Z478,Z478⟩,⟨(R u84 Z1429 84),(R Z5412 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2364,(R (R Z6167 u58 58) u122 122),Z2364,Z2364⟩,⟨Z3352,Z7173,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4808 u72 72),Z705,Z705⟩,⟨(R Z1627 u24 24),(R Z5562 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),Z6612,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3651,(R (R Z7433 u58 58) u122 122),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),(R Z4890 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1929 38),(R Z5734 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6854 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨(R Z3980 u72 72),(R (R Z7729 u58 58) u122 122),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u72 72),Z7792,(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5085 u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2019,(R (R Z5770 u36 36) u106 106),Z2019,Z2019⟩,⟨(R u127 Z3057 127),Z6902,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4410 u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1291,(R Z5348 u86 86),Z1291,Z1291⟩,⟨Z2273,(R Z5994 u68 68),Z2273,Z2273⟩,⟨(R u127 Z3249 127),(R (R Z7033 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4700,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1495,(R Z5469 u36 36),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6292 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,Z7236,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),(R Z4832 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1729 38),Z5607,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2731 113),(R (R (R Z6706 u58 58) u116 116) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3759,(R (R Z7587 u58 58) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R (R Z7839 u58 58) u122 122),(R u1 Z38 1)⟩,⟨Z1083,Z5134,Z1083,Z1083⟩,⟨(R u40 Z2050 40),(R Z5786 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6934,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4494,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,(R Z5369 u86 86),Z1361,Z1361⟩,⟨Z2327,Z6036,Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7098,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4758 u36 36) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5510 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R (R Z6492 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R (R Z7271 u58 58) u122 122),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4852 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,Z5651,Z1808,Z1808⟩,⟨Z2781,(R Z6735 u68 68),Z2781,Z2781⟩,⟨Z3829,(R (R Z7651 u58 58) u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4286 u86 86) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z5843 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3165 127),Z6978,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4558 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5397 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2352,(R (R Z6098 u58 58) u122 122),Z2352,Z2352⟩,⟨(R u127 Z3298 127),Z7135,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R (R (R Z4792 u72 72) u86 86) u106 106),Z688,Z688⟩,⟨(R Z1550 u86 86),(R Z5538 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R (R Z6566 u58 58) u122 122),Z2541,Z2541⟩,⟨Z3616,Z7351,Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z4877 u72 72),Z811,Z811⟩,⟨Z1911,(R (R Z5710 u36 36) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6818 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3877,(R (R Z7696 u58 58) u122 122),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4342 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5317 u36 36) u86 86),Z1235,Z1235⟩,⟨Z2219,Z5867,Z2219,Z2219⟩,⟨Z3219,(R Z6998 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z484,Z4636,Z484,Z484⟩,⟨(R u76 Z1439 76),(R Z5416 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2368 38),Z6196,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩,⟨⟨Z709,(R Z4812 u72 72),Z709,Z709⟩,⟨(R Z1631 u24 24),(R (R Z5567 u90 90) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3708,Z7442,Z3708,Z3708⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4894 u72 72),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1933 38),Z5739,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z6862 u58 58) u68 68) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z3996 u72 72) u90 90),(R (R Z7740 u58 58) u122 122),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u72 72),Z7804,(R u65 Z25 65)⟩,⟨Z1032,Z5099,Z1032,Z1032⟩,⟨(R Z2027 u104 104),(R Z5774 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,Z6908,Z3068,Z3068⟩⟩,⟨⟨Z264,Z4440,Z264,Z264⟩,⟨Z1299,(R (R Z5353 u36 36) u86 86),Z1299,Z1299⟩,⟨(R u76 Z2277 76),(R Z6008 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3253 127),Z7041,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4710,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1500,Z5484,Z1500,Z1500⟩,⟨(R u40 Z2465 40),Z6310,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3517,(R Z7245 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z738 15),(R Z4836 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5615 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),(R (R Z6711 u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3764,(R (R Z7626 u58 58) u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R (R Z7845 u58 58) u122 122),(R u1 Z42 1)⟩,⟨Z1093,Z5140,Z1093,Z1093⟩,⟨Z2087,(R Z5820 u106 106),Z2087,Z2087⟩,⟨Z3124,Z6938,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z4506,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R (R Z5374 u36 36) u86 86),Z1366,Z1366⟩,⟨Z2339,Z6054,Z2339,Z2339⟩,⟨(R u63 Z3270 63),Z7107,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4763 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5517 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6510,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,Z7288,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),(R Z4856 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5658,Z1815,Z1815⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6749 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3858,(R (R Z7677 u58 58) u122 122),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4296 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R Z5175 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2147,(R Z5847 u106 106),Z2147,Z2147⟩,⟨Z3197,Z6983,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R Z4572 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R (R Z5401 u86 86) u106 106),Z1401,Z1401⟩,⟨(R u38 Z2356 38),Z6126,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,(R (R Z7162 u58 58) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R Z4796 u72 72) u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6584,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R (R Z7394 u58 58) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4881 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5714 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6827 u68 68),Z2855,Z2855⟩,⟨Z3881,Z7710,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4362,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,(R (R Z5328 u86 86) u90 90),Z1248,Z1248⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨(R Z3226 u122 122),(R (R Z7008 u58 58) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z512,(R Z4652 u106 106),Z512,Z512⟩,⟨Z1465,(R (R Z5421 u36 36) u90 90),Z1465,Z1465⟩,⟨Z2390,Z6212,Z2390,Z2390⟩,⟨Z3452,Z7197,Z3452,Z3452⟩⟩,⟨⟨Z713,(R (R (R Z4816 u36 36) u72 72) u90 90),Z713,Z713⟩,⟨(R u88 Z1647 88),(R Z5573 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2636 113),(R (R Z6670 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3716,Z7477,Z3716,Z3716⟩⟩,⟨⟨(R Z940 u20 20),(R Z4898 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5747,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2961 u122 122),(R (R (R Z6877 u58 58) u68 68) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨(R Z4008 u72 72),Z7755,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4128 u86 86),(R (R Z7811 u58 58) u122 122),(R u65 Z29 65)⟩,⟨Z1063,(R (R Z5105 u36 36) u90 90),Z1063,Z1063⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5778 u36 36),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3091,(R Z6914 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4456,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1309,(R Z5360 u86 86),Z1309,Z1309⟩,⟨(R u76 Z2287 76),(R (R Z6018 u68 68) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3257 127),Z7051,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4720,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1504,Z5497,Z1504,Z1504⟩,⟨(R Z2501 u104 104),(R (R Z6346 u58 58) u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3531,Z7253,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4842 u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5634 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2750,(R Z6716 u68 68),Z2750,Z2750⟩,⟨Z3793,Z7633,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4186,(R (R Z7851 u58 58) u122 122),(R u65 Z66 65)⟩,⟨(R Z1097 u24 24),Z5146,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2109,Z5833,Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z6944,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4524,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1377,(R (R Z5379 u36 36) u86 86),Z1377,Z1377⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨(R u63 Z3274 63),Z7114,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4767 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R Z5522 u36 36) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2532 113),(R (R Z6532 u58 58) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,(R (R Z7292 u58 58) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4861 u36 36) u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5668 u36 36),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2806,(R Z6762 u68 68),Z2806,Z2806⟩,⟨Z3863,(R (R Z7684 u58 58) u122 122),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4302 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),Z5183,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2157 u58 58),(R Z5851 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3201,(R Z6989 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z465,(R Z4579 u36 36),Z465,Z465⟩,⟨(R u84 Z1425 84),(R Z5406 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2360,Z6140,Z2360,Z2360⟩,⟨Z3324,(R (R Z7169 u58 58) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z697,(R Z4802 u72 72),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5549 u36 36) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6598 u58 58) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3639,Z7421,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4885 u72 72) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5728,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u40 Z2871 40),(R (R (R Z6838 u58 58) u68 68) u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3885,Z7723,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4374 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1280,Z1280⟩,⟨Z2240,(R Z5960 u68 68),Z2240,Z2240⟩,⟨(R u63 Z3232 63),(R (R Z7015 u58 58) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,Z5442,Z1478,Z1478⟩,⟨(R Z2398 u102 102),Z6226,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3460,(R (R Z7201 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z717,(R (R Z4821 u72 72) u90 90),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6686 u58 58) u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3725,(R Z7486 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u84 Z950 84),(R Z4902 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u38 Z1941 38),Z5751,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3024 63),(R (R (R Z6883 u58 58) u68 68) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4018 u72 72),(R (R Z7765 u58 58) u122 122),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u72 72),Z7774,(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R (R Z5078 u36 36) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1978 40),(R Z5766 u36 36),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3050 127),(R Z6898 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,(R Z4404 u90 90),Z244,Z244⟩,⟨Z1287,(R Z5341 u86 86),Z1287,Z1287⟩,⟨Z2248,(R Z5986 u68 68),Z2248,Z2248⟩,⟨(R u63 Z3242 63),Z7029,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z5465 u36 36),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6276,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,Z7227,Z3491,Z3491⟩⟩,⟨⟨Z722,(R Z4827 u72 72),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6699 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3741,(R (R Z7577 u58 58) u122 122),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,Z4142,(R (R Z7817 u58 58) u122 122),Z35⟩,⟨Z1075,Z5124,Z1075,Z1075⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5783 u36 36),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3107,Z6930,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z308 15),Z4484,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,(R (R Z5366 u86 86) u106 106),Z1344,Z1344⟩,⟨Z2318,(R (R (R Z6028 u58 58) u68 68) u122 122),Z2318,Z2318⟩,⟨(R u127 Z3263 127),Z7078,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4754 u72 72) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,Z5507,Z1509,Z1509⟩,⟨(R u49 Z2509 49),(R (R Z6446 u58 58) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3543,(R (R Z7264 u58 58) u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z749 79),(R Z4848 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,Z5647,Z1797,Z1797⟩,⟨Z2771,(R Z6729 u68 68),Z2771,Z2771⟩,⟨Z3823,Z7644,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4262 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R Z5154 u36 36),Z1142,Z1142⟩,⟨Z2135,(R Z5839 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4542,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5394 u86 86),Z1389,Z1389⟩,⟨Z2349,(R Z6090 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3295 127),(R Z7125 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,(R (R Z4788 u72 72) u86 86),Z671,Z671⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5535 u90 90) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R Z6558 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z7332,Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4866 u36 36) u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R (R Z6792 u58 58) u68 68) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3874,Z7693,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4318,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5189,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2214,Z5863,Z2214,Z2214⟩,⟨Z3213,Z6995,Z3213,Z3213⟩⟩,⟨⟨(R Z480 u12 12),Z4628,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5413 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2365 38),(R (R Z6168 u58 58) u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩,⟨⟨Z706,(R Z4809 u72 72),Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z5563 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6616,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,Z7439,Z3697,Z3697⟩⟩,⟨⟨(R Z888 u20 20),(R Z4891 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1930 38),(R Z5735 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2912,(R (R (R Z6855 u58 58) u68 68) u122 122),Z2912,Z2912⟩,⟨(R (R Z3986 u72 72) u86 86),(R Z7730 u116 116),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u72 72),(R (R Z7793 u58 58) u122 122),(R u65 Z22 65)⟩,⟨Z1023,(R Z5087 u86 86),Z1023,Z1023⟩,⟨Z2022,(R (R Z5771 u36 36) u106 106),Z2022,Z2022⟩,⟨(R u127 Z3061 127),Z6905,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,(R Z4418 u90 90),Z261,Z261⟩,⟨Z1293,(R Z5349 u86 86),Z1293,Z1293⟩,⟨Z2274,(R Z5998 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3250 127),(R Z7034 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4706,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1496,(R Z5470 u36 36),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6298,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,(R (R Z7237 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z731 15),(R Z4833 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1730 38),(R (R Z5610 u36 36) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z6707 u58 58) u116 116) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3760,(R (R Z7596 u58 58) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4164 u106 106),(R Z7840 u116 116),(R u1 Z39 1)⟩,⟨Z1084,Z5135,Z1084,Z1084⟩,⟨Z2083,(R Z5787 u36 36),Z2083,Z2083⟩,⟨(R (R Z3121 u116 116) u122 122),Z6935,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4498,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,(R Z5370 u86 86),Z1362,Z1362⟩,⟨Z2329,Z6042,Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7104 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4760 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,(R (R Z5511 u36 36) u90 90),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z6494,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3572,(R (R Z7282 u58 58) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z753 79),(R Z4853 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5652,Z1812,Z1812⟩,⟨Z2790,(R Z6736 u68 68),Z2790,Z2790⟩,⟨Z3830,(R (R Z7659 u58 58) u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4288 u86 86) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R Z5844 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3166 127),Z6980,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4560 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5398 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u38 Z2353 38),(R (R Z6099 u58 58) u122 122),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3299 127),(R (R Z7136 u58 58) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,(R (R Z4793 u72 72) u86 86),Z689,Z689⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5539 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6567 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3617,(R (R Z7352 u58 58) u122 122),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4878 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R Z5711 u36 36),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R Z6819 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3878,Z7703,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4348,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5323 u86 86),Z1236,Z1236⟩,⟨Z2223,Z5868,Z2223,Z2223⟩,⟨Z3223,Z6999,Z3223,Z3223⟩⟩,⟨⟨(R u76 Z486 76),Z4638,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5417 u86 86),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2377,Z6198,Z2377,Z2377⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩,⟨⟨Z710,(R (R Z4813 u72 72) u90 90),Z710,Z710⟩,⟨(R u88 Z1643 88),(R (R Z5568 u90 90) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2633 113),(R (R Z6626 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3710,(R (R Z7443 u58 58) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z4895 u72 72),Z917,Z917⟩,⟨(R u38 Z1934 38),Z5741,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2955 113),(R Z6870 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z3998 u72 72),Z7744,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u72 72),Z7806,(R u65 Z26 65)⟩,⟨Z1038,(R Z5102 u90 90),Z1038,Z1038⟩,⟨(R Z2028 u104 104),(R Z5775 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u38 Z267 38),(R Z4444 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1300,(R (R Z5356 u86 86) u106 106),Z1300,Z1300⟩,⟨(R u76 Z2278 76),(R Z6012 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3254 127),Z7043,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4711,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1501,(R Z5490 u106 106),Z1501,Z1501⟩,⟨Z2477,(R Z6338 u116 116),Z2477,Z2477⟩,⟨Z3524,Z7246,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R Z4837 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5626,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R (R Z6712 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,(R (R Z7629 u58 58) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4174,(R (R Z7848 u58 58) u122 122),(R u1 Z43 1)⟩,⟨Z1094,(R Z5141 u106 106),Z1094,Z1094⟩,⟨Z2105,(R Z5821 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3126 63),Z6941,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4510,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1369,Z1369⟩,⟨Z2340,Z6058,Z2340,Z2340⟩,⟨(R u63 Z3271 63),Z7108,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4764 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z5518 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2529 113),Z6518,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3579,(R (R Z7289 u58 58) u122 122),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z761 15),(R Z4857 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6753 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3859,Z7678,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4297 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R Z5176 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2149,(R Z5848 u106 106),Z2149,Z2149⟩,⟨(R Z3198 u58 58),Z6984,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4576 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R (R Z5402 u86 86) u106 106),Z1407,Z1407⟩,⟨(R u38 Z2357 38),Z6128,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩,⟨⟨Z694,(R (R Z4797 u72 72) u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5545 u36 36) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6590 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,(R (R (R Z7396 u58 58) u116 116) u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4882 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5715 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R (R (R Z6828 u58 58) u68 68) u122 122),Z2859,Z2859⟩,⟨Z3882,(R (R Z7711 u58 58) u122 122),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4366,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R (R Z5329 u86 86) u90 90),Z1260,Z1260⟩,⟨Z2235,Z5872,Z2235,Z2235⟩,⟨Z3227,Z7011,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z524 15),(R Z4656 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,(R Z5427 u90 90),Z1469,Z1469⟩,⟨(R (R Z2395 u102 102) u106 106),Z6216,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3454,Z7198,Z3454,Z3454⟩⟩,⟨⟨Z714,(R (R Z4818 u72 72) u90 90),Z714,Z714⟩,⟨(R u88 Z1650 88),(R Z5574 u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2645 u116 116),(R (R Z6671 u58 58) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3718,Z7481,Z3718,Z3718⟩⟩,⟨⟨(R Z941 u20 20),(R Z4899 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5748,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z3018,(R Z6879 u68 68),Z3018,Z3018⟩,⟨(R (R Z4010 u36 36) u72 72),(R (R Z7758 u58 58) u122 122),(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,Z7813,(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z5108 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5779 u36 36),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z3092 u58 58),Z6915,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4466,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1310 u58 58),(R Z5361 u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u76 Z2288 76),(R Z6022 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3258 127),(R (R Z7052 u58 58) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4724,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1505,Z5503,Z1505,Z1505⟩,⟨(R Z2502 u104 104),(R (R Z6348 u58 58) u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3536,(R Z7254 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),(R Z4844 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨Z2753,(R Z6719 u68 68),Z2753,Z2753⟩,⟨Z3794,Z7635,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R (R (R Z7852 u58 58) u116 116) u122 122),(R u65 Z67 65)⟩,⟨(R Z1098 u24 24),Z5147,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2130 u106 106),Z5834,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6945 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4528 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R (R Z5380 u36 36) u86 86),Z1381,Z1381⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨(R u127 Z3291 127),(R Z7115 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4784 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,(R (R Z5525 u90 90) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2533 113),Z6534,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3593,Z7296,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4862 u36 36) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5669 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R (R (R Z6763 u58 58) u68 68) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3864,(R (R (R Z7686 u58 58) u116 116) u122 122),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4306 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1167,Z5184,Z1167,Z1167⟩,⟨(R Z2159 u58 58),(R Z5852 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3202 u58 58),Z6990,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z469,(R Z4580 u36 36),Z469,Z469⟩,⟨(R u76 Z1426 76),(R Z5408 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2361,Z6162,Z2361,Z2361⟩,⟨Z3325,(R Z7170 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z702,(R (R Z4803 u36 36) u72 72),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5550 u36 36) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R (R Z6599 u58 58) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3641,(R (R Z7422 u58 58) u122 122),Z3641,Z3641⟩⟩,⟨⟨Z864,(R (R Z4886 u72 72) u106 106),Z864,Z864⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5729,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6840 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3886,Z7725,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4378 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),(R (R Z5334 u86 86) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R Z5962 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z7023,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R Z5447 u106 106),Z1479,Z1479⟩,⟨(R (R Z2399 u102 102) u106 106),Z6228,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3462,Z7216,Z3462,Z3462⟩⟩,⟨⟨Z718,(R (R Z4822 u72 72) u90 90),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5582 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6687 u58 58) u122 122),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3733,(R (R (R Z7487 u58 58) u116 116) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z951 84),(R Z4903 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1942 38),Z5752,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4020 u72 72),(R Z7766 u116 116),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4033 u72 72),(R (R Z7775 u58 58) u122 122),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2015,(R (R Z5768 u36 36) u106 106),Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R (R Z6900 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R Z4406 u90 90),Z247,Z247⟩,⟨Z1289,(R (R Z5342 u36 36) u86 86),Z1289,Z1289⟩,⟨Z2254,(R Z5990 u68 68),Z2254,Z2254⟩,⟨(R u63 Z3247 63),(R (R Z7030 u58 58) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4694,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5466 u36 36) u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6288,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3493,Z7234,Z3493,Z3493⟩⟩,⟨⟨Z723,(R (R Z4828 u36 36) u72 72),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6700 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3756,(R Z7585 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R (R Z7836 u58 58) u122 122),(R u1 Z36 1)⟩,⟨Z1081,Z5127,Z1081,Z1081⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5784 u36 36),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3116,(R (R Z6931 u58 58) u122 122),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z309 15),(R Z4486 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z5367 u86 86),Z1355,Z1355⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3264,Z7080,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z620 15),(R Z4756 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z6448 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,Z7268,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4849 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,Z5648,Z1798,Z1798⟩,⟨(R u38 Z2773 38),(R (R (R Z6730 u58 58) u68 68) u122 122),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3826,Z7648,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4266 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1150 u24 24),(R Z5155 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,(R Z5841 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4544,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5395 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6094,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3296 127),Z7126,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z676,(R (R (R Z4789 u36 36) u72 72) u86 86),Z676,Z676⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5536 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),Z6562,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,(R (R Z7342 u58 58) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4867 u36 36) u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1873 38),Z5706,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),(R Z6807 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3875,(R Z7694 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4322,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5190,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,Z5864,Z2217,Z2217⟩,⟨Z3217,Z6996,Z3217,Z3217⟩⟩,⟨⟨(R Z481 u12 12),Z4632,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5414 u86 86),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u38 Z2366 38),Z6182,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3359,Z7186,Z3359,Z3359⟩⟩,⟨⟨Z707,(R Z4810 u72 72),Z707,Z707⟩,⟨Z1629,(R Z5565 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6618 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3703,Z7440,Z3703,Z3703⟩⟩,⟨⟨Z889,(R Z4892 u72 72),Z889,Z889⟩,⟨(R u38 Z1931 38),(R Z5736 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),(R Z6857 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3990 u72 72),(R (R (R Z7731 u58 58) u116 116) u122 122),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4038 u72 72),(R (R (R Z7795 u58 58) u116 116) u122 122),(R u65 Z23 65)⟩,⟨Z1025,(R Z5092 u36 36),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R (R Z5772 u36 36) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),Z6906,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4422,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1294,(R Z5350 u86 86),Z1294,Z1294⟩,⟨(R u76 Z2275 76),(R Z6000 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3251 127),(R (R (R Z7035 u58 58) u116 116) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4708,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1497,(R Z5471 u36 36),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6303,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,Z7243,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z732 15),(R Z4834 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z5613 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z6708 u58 58) u116 116) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3762,(R (R Z7604 u58 58) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R (R (R Z7841 u58 58) u116 116) u122 122),(R u1 Z40 1)⟩,⟨Z1085,Z5137,Z1085,Z1085⟩,⟨Z2084,(R Z5788 u36 36),Z2084,Z2084⟩,⟨(R Z3122 u116 116),Z6936,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4500,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,(R Z5371 u86 86),Z1363,Z1363⟩,⟨Z2330,Z6043,Z2330,Z2330⟩,⟨(R u63 Z3268 63),Z7105,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4761 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R (R Z5514 u90 90) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6502,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3574,Z7285,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z754 79),(R Z4854 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z5653 u36 36),Z1813,Z1813⟩,⟨(R Z2800 u102 102),(R Z6738 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3832,Z7663,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4290 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,(R Z5173 u106 106),Z1155,Z1155⟩,⟨Z2143,(R Z5845 u106 106),Z2143,Z2143⟩,⟨Z3175,(R (R Z6981 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4564 u36 36) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5399 u86 86) u106 106),Z1395,Z1395⟩,⟨Z2354,(R (R Z6100 u58 58) u122 122),Z2354,Z2354⟩,⟨(R u127 Z3300 127),(R (R Z7144 u58 58) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z690,(R (R Z4794 u72 72) u86 86),Z690,Z690⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5541 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6568 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3618,(R (R Z7361 u58 58) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4879 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R Z5712 u36 36),Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z6821 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3879,(R (R Z7704 u58 58) u122 122),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4354,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1238,(R Z5325 u86 86),Z1238,Z1238⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R Z3224 u122 122),(R (R Z7000 u58 58) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u76 Z496 76),Z4640,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,(R Z5419 u90 90),Z1447,Z1447⟩,⟨Z2378,Z6202,Z2378,Z2378⟩,⟨Z3420,Z7192,Z3420,Z3420⟩⟩,⟨⟨Z711,(R (R Z4814 u72 72) u90 90),Z711,Z711⟩,⟨Z1645,(R (R Z5569 u90 90) u106 106),Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R (R Z6627 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3713,Z7459,Z3713,Z3713⟩⟩,⟨⟨Z934,(R Z4896 u72 72),Z934,Z934⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5743,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6872 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4002 u72 72),Z7746,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u72 72),(R (R Z7807 u58 58) u122 122),(R u65 Z27 65)⟩,⟨Z1046,(R Z5103 u90 90),Z1046,Z1046⟩,⟨Z2029,(R Z5776 u36 36),Z2029,Z2029⟩,⟨Z3079,Z6912,Z3079,Z3079⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4448,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1302,(R Z5358 u86 86),Z1302,Z1302⟩,⟨Z2285,(R Z6014 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3255 127),Z7049,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4712,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1502,(R Z5491 u106 106),Z1502,Z1502⟩,⟨Z2492,Z6342,Z2492,Z2492⟩,⟨Z3527,(R (R Z7247 u58 58) u122 122),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z742 79),(R Z4838 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),Z5631,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6713 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3773,(R (R (R Z7631 u58 58) u116 116) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R Z7849 u116 116),(R u1 Z44 1)⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨Z2107,Z5828,Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z6942,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4516 u36 36),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1370,(R (R Z5376 u36 36) u86 86),Z1370,Z1370⟩,⟨Z2341,Z6060,Z2341,Z2341⟩,⟨(R u63 Z3272 63),Z7109,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4765 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5520 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2530 113),Z6526,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3585,(R Z7290 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z762 15),(R Z4858 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1846,Z5662,Z1846,Z1846⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6754 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3860,(R (R Z7681 u58 58) u122 122),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4298 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R Z5177 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2151,(R Z5849 u106 106),Z2151,Z2151⟩,⟨(R Z3199 u58 58),Z6987,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4577 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5404 u86 86),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2358,Z6130,Z2358,Z2358⟩,⟨Z3319,(R (R Z7166 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z4798 u72 72) u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5547 u36 36) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6594,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,(R (R Z7397 u58 58) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4883 u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5716 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6829 u68 68),Z2860,Z2860⟩,⟨Z3883,Z7719,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4368,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R (R (R Z5330 u36 36) u86 86) u90 90),Z1273,Z1273⟩,⟨Z2237,(R Z5954 u68 68),Z2237,Z2237⟩,⟨(R Z3228 u122 122),Z7012,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4660 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1470,Z5439,Z1470,Z1470⟩,⟨(R (R Z2396 u102 102) u106 106),Z6220,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3456,(R Z7199 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z715,(R (R (R Z4819 u72 72) u90 90) u106 106),Z715,Z715⟩,⟨Z1655,(R Z5577 u90 90),Z1655,Z1655⟩,⟨Z2658,(R (R Z6672 u58 58) u122 122),Z2658,Z2658⟩,⟨Z3719,Z7484,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z948 84),(R Z4900 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5749,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u63 Z3019 63),(R (R (R Z6880 u58 58) u68 68) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R (R Z4011 u36 36) u72 72),(R (R Z7762 u58 58) u122 122),(R (R Z4011 u36 36) u72 72),(R (R Z4011 u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R (R Z7814 u58 58) u122 122),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R Z5112 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2038 40),(R Z5780 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3093 u58 58),(R (R Z6916 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4468,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1311 u58 58),(R Z5362 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2289 u106 106),(R Z6024 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3259 127),(R (R Z7067 u58 58) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4728,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1506,Z5504,Z1506,Z1506⟩,⟨Z2503,Z6406,Z2503,Z2503⟩,⟨Z3538,Z7255,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z746 79),(R Z4845 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5639,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6720 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3799,Z7639,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4254 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1100 u24 24),(R Z5149 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2131 u106 106),Z5835,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4534,Z406,Z406⟩,⟨Z1382,(R (R Z5381 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2345,Z6070,Z2345,Z2345⟩,⟨(R u127 Z3292 127),Z7116,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R Z5528 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6540,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3594,Z7305,Z3594,Z3594⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4863 u36 36) u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5671 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6777 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3866,(R (R Z7687 u58 58) u122 122),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4308 u86 86),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1171,Z5186,Z1171,Z1171⟩,⟨(R Z2162 u58 58),Z5857,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3203 u58 58),(R (R Z6991 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z476,(R Z4584 u36 36),Z476,Z476⟩,⟨Z1427,(R Z5409 u86 86),Z1427,Z1427⟩,⟨(R u38 Z2362 38),Z6164,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3326,(R (R (R Z7171 u58 58) u116 116) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z703,(R Z4805 u72 72),Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5559 u90 90) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R Z6600 u58 58) u122 122),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩,⟨⟨Z881,(R (R Z4887 u72 72) u106 106),Z881,Z881⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5731,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u88 Z2889 88),(R Z6846 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨(R Z3911 u86 86),(R (R Z7726 u58 58) u122 122),(R Z3911 u86 86),(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4396 u90 90) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),(R (R Z5336 u86 86) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,(R Z5970 u68 68),Z2242,Z2242⟩,⟨(R u63 Z3237 63),Z7025,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4676,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,Z5451,Z1480,Z1480⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6230 u58 58) u122 122),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3465,(R Z7224 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z719,(R (R Z4823 u72 72) u90 90),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6688 u58 58) u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3735,(R (R Z7488 u58 58) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5074 u86 86) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1943 38),(R (R Z5761 u36 36) u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3037 63),Z6889,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z4022 u72 72) u106 106),(R (R (R Z7767 u58 58) u116 116) u122 122),(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30046 ok30046)
