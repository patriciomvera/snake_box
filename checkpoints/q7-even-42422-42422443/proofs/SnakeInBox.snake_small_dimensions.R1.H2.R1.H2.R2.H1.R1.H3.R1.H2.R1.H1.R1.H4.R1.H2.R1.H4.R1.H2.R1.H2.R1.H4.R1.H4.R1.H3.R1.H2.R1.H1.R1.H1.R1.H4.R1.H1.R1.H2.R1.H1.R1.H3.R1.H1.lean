import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30171 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424597) (lf 8117513249515194957880) (lf 155655)) (node (lf 129205167022219) (lf 92367030124560) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967755) (lf 7896107289032050409536) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 9002920912068589207564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 107214597963792) (lf 8707854105766852788298) (lf 7453250302387237781643)) (node (lf 7852154901) (lf 9297933718055750565916) (lf 7852154901) (lf 7852154901)) (node (lf 134704470319301) (lf 1135039055815180400) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389599349) (lf 134154378182676) (lf 8389599349) (lf 8389599349))) (node (node (lf 12349341846) (lf 900814494413422636) (lf 12349341846) (lf 12349341846)) (node (lf 9224227823600260169882) (lf 837761897721184296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 13557555274) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 8707809048879858073636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319069) (lf 105561169854499) (lf 1319069) (lf 1319069)) (node (lf 47834057990151) (lf 94566053675052) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 9395404812) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 15838576700) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3162467) (lf 1098989367538040892) (lf 1597587)) (node (lf 59927477723149) (lf 102262634922000) (lf 59927477723149) (lf 59927477723149)) (node (lf 131955422773448) (lf 9298113881832055013440) (lf 131955422773448) (lf 131955422773448)) (node (lf 7449960527) (lf 114360215437332) (lf 7449960527) (lf 7449960527))) (node (node (lf 94567463469188) (lf 13087211536) (lf 1044956066809086040) (lf 94567463469188)) (node (lf 31339772796967) (lf 8043645193033766928412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 122607492284436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 9002758795676143108132) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 95668450983982) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1080956277062467624) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 11140792358) (lf 2105567) (lf 2105567))) (node (node (lf 774711505958748292) (lf 954876383787122766) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 738667310608580620) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 120959835799626) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 9002902928456405270596) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 138546787221520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 7896161336625625464904) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723048) (lf 14764703764) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 927837190347636870) (lf 107212853313564) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076653868811560468630) (lf 1134992876326453276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 122606552842276) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 134151425392676) (lf 8389615723) (lf 8389615723))) (node (node (lf 120957017759898) (lf 954870335600754742) (lf 120957017759898) (lf 120957017759898)) (node (lf 96718788228421268288241696) (lf 7379481350381815316524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 122608834625596) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 13960036394) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707362447522) (lf 117660831383638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033081294923) (lf 9298113871936450363438) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080992019110461640) (lf 127552744914956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440961) (lf 127558113624156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490266245) (lf 3506557) (lf 8560280149878373056580) (lf 13490266245)) (node (lf 133602945163411) (lf 8043537106642709839900) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158341) (lf 981902372551442508) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 5906071572) (lf 7852679251) (lf 7852679251))) (node (node (lf 5704491029) (lf 878301994170105896) (lf 5704491029) (lf 5704491029)) (node (lf 105565532897448) (lf 8855211866882985787432) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 122606687060006) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 990882084149493796) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 864785691555921964) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 122609103208522) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 108863999754296) (lf 3326211) (lf 3326211))) (node (node (lf 12416524453) (lf 900805692213133328) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710733) (lf 864793388137316410) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187)) (node (lf 3457353) (lf 1098976173398622258) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 8707908139066776682552) (lf 1106053)) (node (lf 8633913990596238000266) (lf 94563100622864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 927847081589702720) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 1062963870664851468) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559941) (lf 107215269134352) (lf 1044956073788506204) (lf 15944059559941)) (node (lf 3825508373) (lf 819740899189112860) (lf 3825508373) (lf 3825508373)) (node (lf 134155184283858) (lf 12818939916) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664576213) (lf 1098993765584617492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959644179) (lf 954870334929666092) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 8043645199630836695080) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718491165) (lf 14094426194) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606910172) (lf 1098968476817227812) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 954857687056285740) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927751) (lf 114358604693516) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 13960249412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 115454627168316) (lf 2483134469)) (node (lf 130303739125901) (lf 963875879145439248) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 9298140903429819285568) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 11140382740) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 878294296783290396) (lf 1099008059235991640) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 900805692481929244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 122609640030228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 97867541135396) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 981880387217866798) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 8855392010868080934952) (lf 68723570745373) (lf 68723570745373)) (node (lf 193522637176864) (lf 945860937054306354) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415))) (node (node (lf 1026915284114751620) (lf 1080977173353726030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477237858288345158) (lf 864786794020339758) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 66528037642281) (lf 91268860657676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 14094565458) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3309941) (lf 8117477227315245695044) (lf 1368199)) (node (lf 131403384971407) (lf 1135023662652096528) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 963880279473832008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 97860561813524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 149535729000462) (lf 963877533110681628) (lf 149535729000462) (lf 149535729000462)) (node (lf 8120639543) (lf 954848890963263516) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388745191309338) (lf 1004413778584485924) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8255266907) (lf 801730899531415588) (lf 8255266907) (lf 8255266907))) (node (node (lf 270363) (lf 107214598504502) (lf 270363) (lf 270363)) (node (lf 140750441922744) (lf 9297942734051098345516) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1004413780731969604) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 134151828045866) (lf 8657969217) (lf 8657969217))) (node (node (lf 1384489) (lf 119859854639194) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 7822284278442500816950) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992018976014504) (lf 7231952416195958210572) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3441023) (lf 9003056050843736145988) (lf 2885787659)) (node (lf 1089971177395601554) (lf 6420241642551826022428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672078421) (lf 131949449314380) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 891820483057057812) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 927848736896958504) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 783718699239850024) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 860285396771553322) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 7453367401470543560740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 97926681115943860034904130) (lf 9298023798844391161900) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 14966980696) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 120958627840056) (lf 3244301) (lf 3244301))) (node (node (lf 1044936279962468516) (lf 1134992876326060048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59929625468941) (lf 864793391090106426) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 8117450174931155845132) (lf 1941613) (lf 1941613)) (node (lf 3375437) (lf 1098979471933276216) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 107758045659196) (lf 1597573)) (node (lf 24741897609229) (lf 94566053412880) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1080969471202000960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399415980) (lf 8560280119092047478796) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42334217707533) (lf 113260637044752) (lf 990907372917162066) (lf 42334217707533)) (node (lf 7852236837) (lf 837755297698627612) (lf 7852236837) (lf 7852236837)) (node (lf 48934106587207) (lf 122604942458892) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908754132) (lf 134148203937812) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10537361547) (lf 94568939716652) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 900812289551695912) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 14967079004) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 93469628776486) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 113262784528460) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 9298122878036193493036) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 6125057699778824273932) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 129749620555836) (lf 4630814725)) (node (lf 1062944631225090188) (lf 109956263641104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102157552558725185994768402) (lf 927851479636213832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 12348489748) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 878296495806578716) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 900805695434719260) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 1004393987374891044) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 108862657576996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280084) (lf 107214061633582) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 963862687287787560) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1098983324385181746) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 8707691956389057855526) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120685952352403462) (lf 963886874261880867) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 9298059828740921819182) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487820840) (lf 936842190377009164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 15839395948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 1062963874422947908) (lf 11208417415)) (node (lf 1071961176664260750) (lf 6420223628153316507676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1135017065582624840) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 97862440861716) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 89620667629596) (lf 5570207763) (lf 5570207763)) (node (lf 4362543145) (lf 1080949680529866780) (lf 4362543145) (lf 4362543145)) (node (lf 138003542139083) (lf 1004423674189283364) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 7453313358275015016484) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 878307492936286266) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 8855256905078282829868) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1044942878508122180) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 11945869362) (lf 17248952513) (lf 17248952513))) (node (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 900819989085880374) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 891789696731414540) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 8117396152626348228658) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10403029131) (lf 89620666875920) (lf 990906280787542090) (lf 10403029131)) (node (lf 3825623077) (lf 7379472334386467536924) (lf 3825623077) (lf 3825623077)) (node (lf 64327403610133) (lf 9298122900026426048596) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 1044942872669356052) (lf 16846315731) (lf 16846315731))) (node (node (lf 1761431) (lf 783720904101576748) (lf 1761431) (lf 1761431)) (node (lf 102816351084699) (lf 7379517376979811090472) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 14966734898) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 9002893903664964468772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 105558217089088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 8855337969871575646252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 122609640079442) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 13153894460) (lf 3457297) (lf 3457297))) (node (node (lf 90068884478223274941366282) (lf 864783491727163408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 8855392020763685584954) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722466349) (lf 7453376395475658784780) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 8707746009480191049784) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 108857557303356) (lf 1204363)) (node (lf 59926403964941) (lf 100063611633680) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 927847084408291392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 9003074034455920082956) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049483) (lf 119857706909712) (lf 8560280157574954451026) (lf 95118293049483)) (node (lf 11363716799950966112276) (lf 7379562406379015110684) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12618104419557713788950) (lf 122606686879764) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 9298059825442386935848) (lf 4362575901) (lf 4362575901)) (node (lf 1135028616763703452) (lf 16376389748) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14093889000144529899582) (lf 11140562982) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3020234789) (lf 131952334995532) (lf 3020234789) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 1135001672419835948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 7305649320498383061004) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 1099008059235991612) (lf 11074117765)) (node (lf 1433647) (lf 109959216431120) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 1080973869248512072) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 13556596756) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 963856087936237596) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900403601495457864) (lf 860285396368900132) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445950943288) (lf 11006574628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 864791194952532022) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 9298140890235679752232) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875314855) (lf 116561319755860) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 7896161322331974303790) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 111060070252556) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 14764703832) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3375485) (lf 9002956971651933814852) (lf 1646727)) (node (lf 3959873587) (lf 7379454319987958022172) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 981901273039798348) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837136) (lf 114361557778452) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 7084324435803647606824) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 12819152934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 9002839860469435924516) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 927848738104918074) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 7822257251347178405932) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1062972120894373958) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 129754318340146) (lf 3219847) (lf 3219847))) (node (node (lf 11342766245) (lf 756690501989793808) (lf 11342766245) (lf 11342766245)) (node (lf 59928551710789) (lf 954863184614424630) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 76971720015884) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 990889780730888242) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624270987) (lf 94568939094032) (lf 8707809069770579001418) (lf 13624270987)) (node (lf 4094058517) (lf 7895981168451274506268) (lf 4094058517) (lf 4094058517)) (node (lf 64327135043605) (lf 9298239993616737894484) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1044943972181000212) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 837764099630121004) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 819747499211669544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 13154902084) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 8707773020082839044132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270365) (lf 963877535526600768) (lf 270365) (lf 270365)) (node (lf 1026930679425286276) (lf 954857684640301100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 127550328864831) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 14093533244) (lf 3277077) (lf 3277077))) (node (node (lf 129204361732267) (lf 954855485616750608) (lf 129204361732267) (lf 129204361732267)) (node (lf 1504245711217672206) (lf 1135009369001230394) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 110016824868412175078228012) (lf 7748542315054057996300) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539279) (lf 8560199078488010473528) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 990893079266000952) (lf 155659)) (node (lf 6862972516324592599178) (lf 1134999473395925008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 8043681241621995257920) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 945870280353005580) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 102265520603152) (lf 9003056054142271029322) (lf 1155085)) (node (lf 4094107685) (lf 783712102170083356) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206597) (lf 1826879) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 115454627168276) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 900827139401121836) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 7379562412976084877352) (lf 4362575931) (lf 4362575931)) (node (lf 68725718556749) (lf 14966931530) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345131228) (lf 990882084149723172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329821) (lf 105564055994432) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848834) (lf 1135001672419475500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 76969840640012) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 16375513148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 120960238452796) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 900825483422728208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16107839694) (lf 8855401031261475225664) (lf 16107839694) (lf 16107839694)) (node (lf 7449731119) (lf 90165859352596) (lf 7449731119) (lf 7449731119))) (node (node (lf 94568470126730) (lf 138549404860432) (lf 1062970465587003480) (lf 94568470126730)) (node (lf 30239992635415) (lf 8855301932278463594524) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 14965768212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 93469494558756) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107214061273134) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 92367030419496) (lf 4094009373) (lf 4094009373)) (node (lf 193522637176920) (lf 891817741525762098) (lf 193522637176920) (lf 193522637176920)) (node (lf 2105535) (lf 120957419880486) (lf 2105535) (lf 2105535))) (node (node (lf 1026915284316102818) (lf 963883583041880142) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 864786791067549742) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243881) (lf 8707601870102859120652) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391789) (lf 127556905664586) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 936859786321412164) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 963886874261880848) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 8855392028460266979400) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200706664) (lf 15570108436) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 927831143905607708) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 7896161312436369653788) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 882810541331480612) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8389615707) (lf 6789203550022498926628) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084556) (lf 1080963977066709046) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 7822203208151649861676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 122609640030268) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 11409227818) (lf 1056889) (lf 1056889))) (node (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979639883) (lf 837769591349788726) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 129751768203276) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473729) (lf 129757136912476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646761) (lf 3539325) (lf 8707854102468317904964) (lf 1646761)) (node (lf 133603213598867) (lf 8855193845887406506012) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 117655797940300) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 120952453562388) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 837761900606865448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 774711502937882664) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1004411579695415334) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062939679261163556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 102265521111098) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 990902981514461258) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 111063023042616) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 85767007469584) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625468997) (lf 7600923351756606799930) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 936856484028383244) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9003056040948131495986) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 9003074058645175894072) (lf 1138821)) (node (lf 8633913991695749628042) (lf 927836086473162768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 954868679756578880) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 8707809035685718540300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42332338626565) (lf 109964249595920) (lf 1062970472298020956) (lf 42332338626565)) (node (lf 7852204069) (lf 7822239228152575868956) (lf 7852204069) (lf 7852204069)) (node (lf 134154714497220) (lf 1004410478438940684) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664461525) (lf 120952453791764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107127827) (lf 963877534184423468) (lf 6107127827) (lf 6107127827)) (node (lf 4094124077) (lf 8855301938875533361192) (lf 4094124077) (lf 4094124077)) (node (lf 139103053766869) (lf 14966997074) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054703836) (lf 8560280132286187012132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 352291) (lf 1135014321366990912) (lf 352291) (lf 352291)) (node (lf 127007486189767) (lf 9298113870836938735660) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 945832893064839180) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 13154058308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 1098993765584617532) (lf 4630618117)) (node (lf 130303739076749) (lf 1080969471201902608) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033618231379) (lf 1080969471739166784) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 91265370996756) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 774704900767768604) (lf 8707908158857985982556) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 7822320292945868685340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 14965997588) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 101166076067876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 51131384569869) (lf 981891932828155950) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 954855488033030184) (lf 532543) (lf 532543)) (node (lf 193522637144096) (lf 1004418177570586674) (lf 193522637144096) (lf 193522637144096)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383))) (node (node (lf 1368103) (lf 113262784872526) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 900815588086579246) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 8117315066942334484492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 1704024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3252619) (lf 8707773037675025088580) (lf 1630343)) (node (lf 131403384938639) (lf 117655797940240) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 9298122893429356281928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 891810587452260372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 149535729000460) (lf 981891931620196380) (lf 149535729000460) (lf 149535729000460)) (node (lf 35737953558569) (lf 9298113862040845713436) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 122609506484260) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 8560090981101837107236) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 1135007172595253302) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 7084369473998944649260) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 122609506746436) (lf 1925315) (lf 1925315)) (node (lf 1056833) (lf 7231952432688632627242) (lf 1056833) (lf 1056833))) (node (node (lf 31338833174565) (lf 1135026965952036954) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 8855301946572114755638) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 7453313345080875483148) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 134156257230956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 9003074065242245660740) (lf 5033271307)) (node (lf 1089973376418857106) (lf 6715389547731715719196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076821) (lf 138546787582028) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 945863679390810132) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237139) (lf 92369916461096) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 7822203205952626606120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 860288695306485802) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 882795692824231972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 900827140743299136) (lf 1564823) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 900814488574951468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 122610312151132) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 127555697705016) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 774711497837576208) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 9298023806540972556346) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930667) (lf 8560172032700990390284) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 7453367412465659838520) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1044942872669356092) (lf 1138823)) (node (lf 59926403964965) (lf 1135001672419213328) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 105561169952832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598572) (lf 8707854071681992327180) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217805837) (lf 113262784528400) (lf 1044950569250914386) (lf 42334217805837)) (node (lf 7852236821) (lf 7822257242551085383708) (lf 7852236821) (lf 7852236821)) (node (lf 48934106587159) (lf 990896930777956364) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706416615636) (lf 1044956066809085972) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550643867) (lf 107213927415852) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 7822320299542938452008) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553297944788) (lf 15570821224) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007735) (lf 765703200144965670) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 116561319460940) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 8855419034664868462636) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 90169349013516) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 134153572876356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3244397) (lf 134148203937852) (lf 1155205)) (node (lf 129753983303820) (lf 954873077803057168) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 954873077803089992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 491540) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 9298059818845317169180) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 1004396186398179364) (lf 5973385289) (lf 5973385289)) (node (lf 70926621024345) (lf 111061680865316) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85837127663781805736280076) (lf 1135002774548742190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9298122875837170237480) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 114360349851686) (lf 1958079) (lf 1958079))) (node (node (lf 100617059377319) (lf 963886881576763476) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 954858784151928878) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 101164465455116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 16376266868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 945863679793578052) (lf 13355901063)) (node (lf 1071961176664227982) (lf 6715371533333206204444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076883) (lf 954876376337989708) (lf 51133264076883) (lf 51133264076883)) (node (lf 9445818464107210014928) (lf 1044932977064558612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570453523) (lf 107212853674012) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 1134992876326813724) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 1044940127917113380) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 936849888569131044) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 102265520750650) (lf 188431) (lf 188431)) (node (lf 565315) (lf 819749698234925100) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1062972120760156228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157569216) (lf 13960101938) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1333122668064743462) (lf 1135039060579942512) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1053962173196812426) (lf 954863182198439990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 909804095509331980) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 9002839868166017318962) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476770955) (lf 107212852920336) (lf 1044949476316086346) (lf 11476770955)) (node (lf 3825623061) (lf 774704902915325980) (lf 3825623061) (lf 3825623061)) (node (lf 64327672045637) (lf 8855419056655101018196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 1062957271447273492) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 878297596391964716) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 819747496258879528) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 12819300408) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 891802892078989348) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 107215269232704) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 900814491527741484) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1062972121699680338) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 13288128572) (lf 3490065) (lf 3490065))) (node (node (lf 90068884532266470469812234) (lf 900812289282998288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 954865383637680186) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 936857583540027404) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408207) (lf 8117459206319666413624) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1044943972181000252) (lf 1335435)) (node (lf 33538124849165) (lf 864793387331960848) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 9298086860234290741312) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211047) (lf 11006148628) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049477) (lf 119859854393360) (lf 9003002015344788996178) (lf 95118293049477)) (node (lf 11363716799950563344404) (lf 864776895462899740) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 135804116164807) (lf 1564692) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 91270471270436) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 837765199141748782) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 927833887450169384) (lf 8389140541) (lf 8389140541)) (node (lf 138553297895580) (lf 860288695843356722) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105595) (lf 107763280150566) (lf 2105595) (lf 2105595))) (node (node (lf 88255274378863047984037892) (lf 131954482479180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 7084369475098456277038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 7453223273088327909388) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 134153707094086) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 7453376426261984362564) (lf 13221601413)) (node (lf 25841409253391) (lf 1135017065582231568) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361361107) (lf 109959216463944) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856946281) (lf 1703956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 981870486714155036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1004400584444756004) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 120957285662756) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506840682637) (lf 107214598144054) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 1080956277599633448) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 122609506648120) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 101166478721066) (lf 8658067569) (lf 8658067569))) (node (node (lf 100617059360903) (lf 1135023667417153620) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 8043735274921919152174) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 13959790604) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 15570108504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490266247) (lf 3391869) (lf 990899676335767620) (lf 13490266247)) (node (lf 7717969971) (lf 756690504405811228) (lf 7717969971) (lf 7717969971)) (node (lf 51132995625029) (lf 1080980466318344268) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731804368) (lf 101160975794196) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 7379472340983537303592) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 14966636582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 882795691481989156) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 954870335869190202) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 8855274919476792344620) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1098987173548294214) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 134152364916786) (lf 3227907) (lf 3227907))) (node (node (lf 12416524455) (lf 774704900767711248) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 990868890009960460) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 1044932977064640562) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476885643) (lf 107213926793232) (lf 990902974870650954) (lf 11476885643)) (node (lf 7852236851) (lf 8043555121041219354652) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632852) (lf 1135023662652391508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131123) (lf 111056580591636) (lf 8121131123) (lf 8121131123))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 7084387486198430908456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 14966882372) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 990906278237405220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 981891934036115520) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 963864884029259820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 129757338239064) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 720956) (lf 3326229) (lf 3326229))) (node (node (lf 102815948431499) (lf 963862685005709328) (lf 102815948431499) (lf 102815948431499)) (node (lf 1504262753983479822) (lf 900825483691229248) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 110016824881924623227781164) (lf 909804096448970764) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162451) (lf 8707773031077955321912) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 8560280143281303289912) (lf 286739)) (node (lf 8633913991695816810658) (lf 864785690750451728) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967751) (lf 900825486644019264) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 990906276626792460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559947) (lf 107214866432016) (lf 9003074068540780544074) (lf 15944059559947)) (node (lf 4094107669) (lf 7600842270470639566876) (lf 4094107669) (lf 4094107669)) (node (lf 1098999269653364932) (lf 122607492390962) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 990907372917112852) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959660571) (lf 107213927055404) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 864783492532666408) (lf 35738222026797) (lf 35738222026797)) (node (lf 51132995575837) (lf 1704127) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975724) (lf 1044925280483475492) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1581217) (lf 105561169879104) (lf 1581217) (lf 1581217)) (node (lf 98531217785703672605851654) (lf 7896161321232462676012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 882782497342128140) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3228003) (lf 127557308317756) (lf 1089541)) (node (lf 95119232770189) (lf 105558217064464) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955422773448) (lf 963875881427320896) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194347) (lf 1044925280483049492) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 138551552344080) (lf 1098999263142838360) (lf 774704907278172292)) (node (lf 65424633258023) (lf 864776898415689756) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 122608700391444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 765702100633337892) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 954870335063883822) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 1134999473396219944) (lf 8389107757) (lf 8389107757)) (node (lf 193520221224992) (lf 1004411580500721714) (lf 193520221224992) (lf 193520221224992)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439))) (node (node (lf 8412490009117514285188) (lf 981897979403911246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 7822284274044454305838) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227497) (lf 9002749775282748817420) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359023) (lf 129755928952906) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3178869) (lf 7748542345840383574084) (lf 1171591)) (node (lf 96218744414351) (lf 1080980466318344208) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 954873080219074632) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 15838576660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149534722342924) (lf 927848736091652124) (lf 149534722342924) (lf 149534722342924)) (node (lf 4362543159) (lf 8043735265026314502172) (lf 4362543159) (lf 4362543159)) (node (lf 12765561280206010400794) (lf 1004410480049553444) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8389615675) (lf 801730897652367396) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408716) (lf 1080971125167358006) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806492703664705568800) (lf 8855220876281263800364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 14965997628) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 127554758180906) (lf 8658034753) (lf 8658034753))) (node (node (lf 8486322021408760414342) (lf 1080983768276009050) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 7379562420672666271798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1049465172316979368) (lf 134149814779916) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506497) (lf 134155183489116) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438164612) (lf 3359103) (lf 9003002007648207601732) (lf 109962438164612)) (node (lf 837769598262853778) (lf 756690507358601244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158293) (lf 119854821228620) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 127550328635412) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 878304193193394216) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 9297933724652820332584) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 1099000915765919782) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 1098968476816998436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 107214866939962) (lf 1564827) (lf 1564827)) (node (lf 46734412161093) (lf 8855301941074556616748) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1062972121162809418) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 13960151096) (lf 3383707) (lf 3383707))) (node (node (lf 15637749925) (lf 954848888546885648) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 7822284280641524072506) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 7748515293456293724172) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 114361557811256) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 891820483057057852) (lf 1204357)) (node (lf 1417261) (lf 954857684640038928) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 963875879145537600) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 990868890010189836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 10939367440) (lf 1098999269317050460) (lf 24740957921293)) (node (lf 7852204053) (lf 7084387479601361141788) (lf 7852204053) (lf 7852204053)) (node (lf 134155184283844) (lf 1004413776973873164) (lf 134155184283844) (lf 134155184283844)) (node (lf 1135041812513980628) (lf 127550328864788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107389979) (lf 981879287706239020) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 864783495485456424) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 1564760) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609204256988) (lf 8707908128071660404772) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 113812943986823) (lf 8855401020266358947884) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 76971719688204) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 120959433146436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 120952453791804) (lf 2483200005)) (node (lf 95119165653132) (lf 105561169854480) (lf 95119165653132) (lf 95119165653132)) (node (lf 63228026216531) (lf 9298239982621621616704) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 990883183660941332) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 774708756574732316) (lf 9003056064037875679324) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 7896107269240841109532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 129757338238996) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 11006345252) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 1080959579020197934) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 9298113868637915480104) (lf 516155) (lf 516155)) (node (lf 876645) (lf 990896933328093234) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 7453313359374526644262) (lf 2023663) (lf 2023663))) (node (node (lf 30239724216359) (lf 1135020366734786638) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 7822320302841473335342) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 93467883945996) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 14765654108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 9002920942854914785348) (lf 11208351879)) (node (lf 855780147877691534) (lf 1135024762163740688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 981894677983346760) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507057856721) (lf 114361155076116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 8043744272225569259548) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 1004418176631062564) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 9002812838871671652388) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 1135014320695902262) (lf 270351) (lf 270351)) (node (lf 140750441922720) (lf 7379517379178834346028) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 114360618287146) (lf 17249050865) (lf 17249050865))) (node (node (lf 57727112241189) (lf 131952335061104) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 864791192066850870) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255283307) (lf 936849886958518284) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 828760191998033970) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033517067) (lf 3539327) (lf 8707773038774536716358) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 6862963500321660567580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 9298113889528636407886) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 107758045659156) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237127) (lf 1134999476013858856) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 783718702192640040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 122606955724842) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 8560172045895129923620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 105558217064483) (lf 1826967) (lf 1826967)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 129757339058284) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 129754720993336) (lf 3326221) (lf 3326221))) (node (node (lf 32438747504683) (lf 783718697226534928) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052438445024641036) (lf 9298059835337991585850) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930637) (lf 8707745985290935238668) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 936856486981173304) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1098986069003108412) (lf 1204359)) (node (lf 33538124898317) (lf 954858784151683088) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 1135012667535753280) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399366828) (lf 8707908114877520871436) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 81000834017446539126980612) (lf 116561319460880) (lf 1062964968028831826) (lf 81000834017446539126980612)) (node (lf 7852040213) (lf 8855274910680699322396) (lf 7852040213) (lf 7852040213)) (node (lf 12618104419557713788998) (lf 1062972117002059788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135041812513980628) (lf 1098999263142838292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698127515) (lf 1135001675037114412) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 7896107275837910876200) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666338460) (lf 15571083368) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007727) (lf 97867675353126) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 117660831105100) (lf 1466531) (lf 1466531)) (node (lf 8486466157489772093634) (lf 1080958476622889004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 738667308729532428) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 13960265798) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1351813) (lf 3309933) (lf 1044956066809086012) (lf 1351813)) (node (lf 1062944631225090188) (lf 963880277192015888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410953392339) (lf 963880277192048712) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 13153894420) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 927827290380402716) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 12819136548) (lf 8120901717) (lf 8120901717)) (node (lf 66527500640313) (lf 13959987236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663780156267462668) (lf 1135014320159031342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 8855419032465845207080) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 105015708975160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 990883183661121574) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 96218610196615) (lf 981901280086278228) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 1135002771931103278) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 9395732492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 120960372670546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 8117513256112264724548) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 6862945485923151052828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1135020364117164108) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731837160) (lf 1098976173398310932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 6420241649148895789096) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 1062972118612672548) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 828752497295687716) (lf 16846315739) (lf 16846315739))) (node (node (lf 10551816850932691550222) (lf 107214866579514) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 581699) (lf 7084387488397454164012) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 11946098738) (lf 3162371) (lf 3162371))) (node (node (lf 1333122668064743460) (lf 138549404860536) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 8634058124478159274122) (lf 100063611813942) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 114358605021196) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 114361155158066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624254603) (lf 92369915805712) (lf 1062963874825601098) (lf 13624254603)) (node (lf 7852204083) (lf 7600833263271384809500) (lf 7852204083) (lf 7852204083)) (node (lf 51132995510293) (lf 9298140914424935563348) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1098986069003108372) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 7896026211044618059816) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 1564732) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 8560181053094384680996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 927848738507571264) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276696404162) (lf 9298059827641410191404) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 1099000918718709842) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 13556596796) (lf 3522833) (lf 3522833))) (node (node (lf 102816082665643) (lf 92364077334544) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197556295) (lf 9298113878533520130106) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 8707754992490189996044) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457359) (lf 936859785516105784) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 945866977925742652) (lf 1597579)) (node (lf 59927477723173) (lf 954865381221548048) (lf 59927477723173) (lf 59927477723173)) (node (lf 131955422773448) (lf 8855392024062220468288) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211023) (lf 801730896981164052) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907278172292) (lf 131952334995472) (lf 9003056058540317540434) (lf 774704907278172292)) (node (lf 11363716799950965997588) (lf 7600923335263932383260) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 118211661586583) (lf 1826836) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 747687702123823140) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 864786796906020910) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 954855485617045544) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 105015306321970) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 108862791794726) (lf 2105591) (lf 2105591))) (node (node (lf 95119098552453) (lf 13087211596) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 819750797746552878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 936838891842076684) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 13960298570) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 8117459212916736180292) (lf 13221798021)) (node (lf 61026049810471) (lf 116553870311440) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410819158163) (lf 1135017065582264392) (lf 120410819158163) (lf 120410819158163)) (node (lf 1657386792662171752) (lf 14093533204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 1080949679992700956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 860288694903832612) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 127554355527716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87971467575436) (lf 927841589735833654) (lf 87971467575436) (lf 87971467575436)) (node (lf 11806208975238779568160) (lf 9298239969427482083368) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 1062954527768805432) (lf 1876163) (lf 1876163)) (node (lf 1056893) (lf 11408998442) (lf 1056893) (lf 1056893))) (node (node (lf 127005875364007) (lf 981902379597906006) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 8855392014166615818286) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388457) (lf 9395961868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 15838576728) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384581) (lf 3416479) (lf 1062957271447437380) (lf 1384581)) (node (lf 7718002739) (lf 7822176177757792567324) (lf 7718002739) (lf 7718002739)) (node (lf 64327672045651) (lf 116556286296140) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011597586640) (lf 107756703416340) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 774711499985092648) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 1004400584578973734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 114360215633956) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 963877535123947578) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 9297996777246626889772) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1099000917913403462) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 12348522552) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160359) (lf 837755296490422288) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625469003) (lf 1080963974181027894) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 1098955282677465100) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 1098976173398392882) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624369291) (lf 95668450738192) (lf 1044946171204403274) (lf 13624369291)) (node (lf 3422855189) (lf 8855211860285916020764) (lf 3422855189) (lf 3422855189)) (node (lf 121510330785989) (lf 981902374564741206) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329415253) (lf 120960238452756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1515671) (lf 864785697394393132) (lf 1515671) (lf 1515671)) (node (lf 1126004372998078618) (lf 7896044225443127574568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 13289119814) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 1062963872275464228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270353) (lf 1080969474624847936) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 981879282807177260) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 134155384815704) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 14764703804) (lf 3375389) (lf 3375389))) (node (node (lf 129205167038635) (lf 981877083783626768) (lf 129205167038635) (lf 129205167038635)) (node (lf 1504262753983447054) (lf 7600959383852160712768) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104396091627) (lf 8117477196528920117260) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195219) (lf 1062963873617641528) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 8707854095871248138296) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 900814488306286608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858267791) (lf 9298059838636526469184) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 1044949472155336716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42332338626571) (lf 105564055535632) (lf 127557308317784) (lf 42332338626571)) (node (lf 7852236857) (lf 7822203199355556839452) (lf 7852236857) (lf 7852236857)) (node (lf 120960574963908) (lf 1004392886252634124) (lf 120960574963908) (lf 120960574963908)) (node (lf 112434676557187077582389332) (lf 1062964968028782612) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107144219) (lf 927848737165393964) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 1827024) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 1062939679261392932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 303139) (lf 107215269593152) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 8855392013067104190508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 891789696731086860) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 111063828348996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 134154378182716) (lf 1409392645)) (node (lf 130303739125925) (lf 954868679756480528) (lf 130303739125925) (lf 130303739125925)) (node (lf 16107839688) (lf 981890279936835648) (lf 16107839688) (lf 16107839688)) (node (lf 16175194343) (lf 1098968476816801812) (lf 16175194343) (lf 16175194343))) (node (node (lf 94568470126724) (lf 756694358065217564) (lf 1062977062656868440) (lf 94568470126724)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 122608834625556) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 936842191987621924) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 1585337443753328672) (lf 122609506598962) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 1026913085091496068) (lf 1080977171206242382) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57730333745221) (lf 8855301942174068244526) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 6272640659568023879692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 134153975529546) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3277173) (lf 909834882774548548) (lf 1237127)) (node (lf 131403384971431) (lf 116556286296080) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 9298113886230101524552) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107217) (lf 16375513108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1224996691971784716) (lf 954870333855924252) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655849) (lf 8855392004271011168284) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388745191374874) (lf 1004411579561197604) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8255332443) (lf 936846590034198564) (lf 8255332443) (lf 8255332443))) (node (node (lf 120957017759884) (lf 100066497855542) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115624272032) (lf 783720901215895596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892515) (lf 134155384815676) (lf 1892515) (lf 1892515)) (node (lf 1056881) (lf 129753781469226) (lf 1056881) (lf 1056881))) (node (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 864791189114060854) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110232232) (lf 801717703512834060) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3383707) (lf 8707908145663846449220) (lf 1138699)) (node (lf 1089973376620322978) (lf 9297915703657241051164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076869) (lf 1135026961187029068) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 134148203708436) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691175955) (lf 107213658619944) (lf 3691175955) (lf 3691175955)) (node (lf 32439015923739) (lf 7084333443002902364200) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 12819185706) (lf 6241869901) (lf 6241869901)) (node (lf 68727329235005) (lf 7305793448880598712356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 1826971) (lf 1826971)) (node (lf 55531042086981) (lf 864785694508711980) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 122609641062482) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 12348751928) (lf 3178765) (lf 3178765))) (node (node (lf 15637881001) (lf 85769960259600) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 8855301948771138011194) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 882782498684698636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 101160975827000) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 945863679390810172) (lf 1335429)) (node (lf 33538124898341) (lf 1080958476085461008) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 981890277923455040) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152620) (lf 1062926485121859596) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42333143965709) (lf 13086851088) (lf 1099005866386817128) (lf 42333143965709)) (node (lf 4093943829) (lf 7379535384781250838556) (lf 4093943829) (lf 4093943829)) (node (lf 1761367) (lf 122609506287628) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 129749620555796) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361555) (lf 1080958479508570156) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 9298023796645367906344) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 14765514844) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 9003056033251550101540) (lf 1056891) (lf 1056891))) (node (node (lf 1351843) (lf 109964249989192) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 963864886311043116) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1044912086343385100) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 127550328864828) (lf 4630683653)) (node (lf 129753983303844) (lf 1135012667535654928) (lf 129753983303844) (lf 129753983303844)) (node (lf 50033618214931) (lf 1135012667536113728) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 11945787412) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 774704902311346204) (lf 9003074085033454960744) (lf 5301739535)) (node (lf 101717107957927) (lf 8043681221830785957916) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 134155384815636) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 95668451344430) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 8855401018067335692328) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 8117396146029278461990) (lf 2023615) (lf 2023615))) (node (node (lf 88859811120682653817520134) (lf 1135020368882270286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 900815591039369262) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 765688906493804556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506487) (lf 15570960488) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 990906280384888900) (lf 13355835527)) (node (lf 1071961176664260774) (lf 6346436651858344083484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9298140907827865796680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347153) (lf 945853783786012692) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 9298140883638609985564) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 122606553071652) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 828752495416639524) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 864793393975787578) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 819749695282135084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 122608700555332) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 1062963872678117418) (lf 17249050817) (lf 17249050817))) (node (node (lf 57728185999399) (lf 131954482544752) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 900819986133090358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 8707691942095406694412) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 936849889508655154) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597722763) (lf 107215269134371) (lf 945870284513755210) (lf 9597722763)) (node (lf 4094107699) (lf 7084324429206577840156) (lf 4094107699) (lf 4094107699)) (node (lf 48933972254741) (lf 963886876543598676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 990899676335603732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1499287) (lf 1135014319756378152) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 7084369471799921393704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 12819251250) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 8707745998485074772004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826959) (lf 105564055633984) (lf 1826959) (lf 1826959)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 134155385569396) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 134152767569976) (lf 3375377) (lf 3375377))) (node (node (lf 90067113590792198824411146) (lf 837761893560287248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153036) (lf 1135009369000869946) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 9002893890470824935436) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490125) (lf 8117450199120411656248) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 909835981346619452) (lf 1597575)) (node (lf 59927477723179) (lf 864791188308672528) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 8855365002464456196160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 9003056020057410568204) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 117660831105040) (lf 1098993765584666706) (lf 81000834017453136196747268)) (node (lf 11363716799950966112292) (lf 9297996768450533867548) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12617969311018801217558) (lf 122606552645652) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 138554908639444) (lf 1099005860212703252) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 12550627475) (lf 1135014320024813612) (lf 12550627475) (lf 12550627475)) (node (lf 4362575917) (lf 900812292504485928) (lf 4362575917) (lf 4362575917)) (node (lf 138553297944732) (lf 16376127604) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 101166210285606) (lf 974959) (lf 974959))) (node (node (lf 1351717) (lf 119859854393420) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9298239971626505338924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 7231862344203410636812) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 13288276038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3342701) (lf 1099005860212703292) (lf 1613957)) (node (lf 129753983254668) (lf 981894675969933328) (lf 129753983254668) (lf 129753983254668)) (node (lf 133605092925651) (lf 981894675969966152) (lf 133605092925651) (lf 133605092925651)) (node (lf 8855513644349823500462) (lf 13288128532) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 954848888547278876) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 14966620196) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 115459727441956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736230924) (lf 878304194132918326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 981877085797302312) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 882810542673657912) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1098969576328626214) (lf 2105473) (lf 2105473))) (node (node (lf 127005338443943) (lf 1080980471888609364) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 7822347324439237607470) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 107761535320076) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506491) (lf 134154512400466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3187075) (lf 8707809066472044118084) (lf 1384583)) (node (lf 1466419) (lf 7084306414808068325404) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 963886874261880908) (lf 64327403610195) (lf 64327403610195)) (node (lf 1085498367919587536) (lf 101159096746004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 6715389554328785485864) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407790235) (lf 1099000915631702052) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 8707691955289546227748) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 927843788759089210) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 837764093791649836) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 122609506762822) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 127555295051826) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 138551552344184) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 8855392018564662329398) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 945832893065166860) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 97862440943666) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476787339) (lf 107213658325008) (lf 8560235117180634153034) (lf 11476787339)) (node (lf 4094058533) (lf 7822194192156302082076) (lf 4094058533) (lf 4094058533)) (node (lf 64327672045589) (lf 1080980466855444564) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 108857557303316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 878301994438541356) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 8855256902879259574312) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820749) (lf 1826876) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245789) (lf 8707755005684329529380) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 954870336271843392) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 927836086473424940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 122610311200856) (lf 15906676901) (lf 15906676901)) (node (lf 3227925) (lf 1703996) (lf 3227925) (lf 3227925))) (node (node (lf 96218878664843) (lf 927833887449874448) (lf 96218878664843) (lf 96218878664843)) (node (lf 1504262753983479878) (lf 981886981401952314) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 110016824881924623630434348) (lf 936859782563315724) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3490127) (lf 8117477220718175928376) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 111056580591676) (lf 1335443)) (node (lf 59926403915789) (lf 963872580610506768) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027440328) (lf 954868682172563520) (lf 14027440328) (lf 14027440328)) (node (lf 7584210991) (lf 882795691481792532) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771370446980) (lf 131954482479120) (lf 9003074072938827055186) (lf 85771370446980)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 105015306240020) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 8707610890496253411364) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 981877083783921704) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 122607492366386) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 13960003622) (lf 2105583) (lf 2105583))) (node (node (lf 125905692598437) (lf 138551552344140) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7600896323561772761134) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 7748371178268217606156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 13556711498) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 8707755023276515573828) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 8053686288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133604958691475) (lf 9298086864632337252424) (lf 133604958691475) (lf 133604958691475)) (node (lf 1657395039200723052) (lf 720916) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 89620667269148) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 85769960652828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 105014366797860) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 927848737836482614) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 1134999473396580392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 122608700391484) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 107763548586026) (lf 8658067521) (lf 8658067521))) (node (node (lf 6715398561535624495238) (lf 1080981569252753494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 954858786567913518) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 120955675049996) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 16375513176) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1098986069003272260) (lf 1646725)) (node (lf 102816619585683) (lf 7895963154052764991516) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1135023662652096588) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 13959135252) (lf 1990771) (lf 1990771))) (node (node (lf 945853788618670227) (lf 819747502097350696) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526441) (lf 7822194198753371848744) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029609626) (lf 1004403883113906214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 90165859549220) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 981891933633462330) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 122609506795594) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 107764488110136) (lf 3293443) (lf 3293443))) (node (node (lf 15637749927) (lf 864776894657298448) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 7379562422871689527354) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 7305793435686459179020) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 1098992670234017842) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624500363) (lf 100066497314832) (lf 1062960569982320714) (lf 13624500363)) (node (lf 7852154917) (lf 774704905868115996) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206611) (lf 1080981566367072342) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 127557308317716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515681) (lf 878307491996762156) (lf 1515681) (lf 1515681)) (node (lf 1126004372998013082) (lf 8855274917277769089064) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 14966898758) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653533) (lf 1098992669294493732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 532513) (lf 1080971125838446656) (lf 532513) (lf 532513)) (node (lf 43435608825863) (lf 1080958476085723180) (lf 43435608825863) (lf 43435608825863)) (node (lf 9003074085041038983332) (lf 738667307118788620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 15570108476) (lf 3391773) (lf 3391773))) (node (node (lf 129205167055019) (lf 1080956277062172688) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 7822320312737077985344) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873069) (lf 8707773006888699510796) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277139) (lf 1098992670636671032) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p30171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd328e6c57506f5472e2fe86030aa5472608e865c84971cd41258170a38f01542ce839ca38b02ec05b802286df0d4c1b740a7802214f405351c38a8a005c0e151c18e96149a829ce411efa04946df446588ca115c238846d1cd51196829846508c239b2829ce8308f2414a225c361089546fe27d919ca34303c48d051bd88ca4152401c743236e10ac404880b10ce2174409880322c6052c24c51bb8ad617128dcc743096a13ec84d8179103e04c43c2c7c90f0946760bf919ca36f043436591b58856131a8d9c6d305f546c62c985c4a35f189c3128552a35b0cdc07782baa357205c427c851109d426e0bc84fb0a4d38061ec83e71c01419674a906508c6426a8d4c71d0e4a1c0a225c6750895469e1b0835b0915469608880990279468e3a686070e09468628f86a5071e129a8cfc51f0eca465435284a69f6f3e4c72384631f6d112e06e844aa33b1d2c293911d06853cd6083842b098938b61af85e50aa536ae7168dab024a3cd217ec33505f9466e01e837aa33306040b08140a32f46448cac0490389464e28e851f088d46462cd85970e69463e1108d92a31b1b4c17e51178e9a445a1a5c74f0695462e1b0844aa31303bc15f51878322164c0e047e3815a0cbc30f8747224e19043d2c7e30f494616056824285ff0cd417f5183866a1b4c17f51818bca01fc104517f8e721a0437742538672094a8bec33303060d1a8bdc24f1bfb18cc31785529bdb124425c436b86a60daa0f9c18b00d207ca6f4ca31155202345b54de19bc237b46f483d91c2537b66f08dfd07ae37b26fec3dd1bc337fc6fe83e31bc145e639d86eea2ef03c4252506387be0f6c8315175805645ba036c18b00da07ca8b9d16d22e31a443348486a2df15841b847d390221f4a0d3c57d007a069a8b6c57b0d1d45ae01c81a0835300e40d4477b8f761dea3b2c59d0ec945a60708130a2cf15ac2c99136a2cb1cac3938725037a0b040b48254a2c712d429351618e9e1c228afc0ad22bb20643b8c83f0ee203228adc61f066202b412051598e9e0d328abc73f068145563a38528a2a70d74290851f0739454603681f0a29f037422742ab865e0aaa8a6c571014d446e195911aa2970d7402780bf073945261578764a28f008c07b82610579451601c80a6a28701d41e75141822a04441e7513f8f7a44f643387a4825f14a4097913b902a44e642e877ea26f1b3c3668552834b13ac5be40a7831e0692051c0a30016029a0e1c191038544ae03a83d08ecb06443b250759f620f647ce5051a0ea41448959042a0eb41d41ed83d91c1141d683a83e71bed44d62f083d1079a006c36a8552869f0ccc1a751338ada170a898c151018d44be368850f0e1144b608384c8a2570f841ec8de2a253187c32051278c3e06b412144158a4202fc20a512580ea0f4a891c50f0e1544860bf911b223f14a488ec7c51037207440d511b82fe0d1288cc3350db6445e3128734a22b147419a86dd0e69444e33a80dd04d1051e3328692828b05140ab8146906314d441885f8a223162c0218386a21f0eec032510d8c561962885c033013d44263698734a20f1d34381510590661e42881c7570f95440629e853707620e62418c83110ae20823bcc18102011d763e8875d0ef2038a87fc36d0bf243f63e78833909620ca87dc6a901f60af287cc19b0b5617d2210c639084143de2b2802f08f20dc287ac64b0c8a1cd2879c6730dba09aa878c6a901f61292877c8390ef143b601d8378a1d7056c0ac82530e5a0afa874c62b04a5197636884dc8bf715c40d145f786be43a215ac59303ba0ad402881c48a5b17ec29685f68caf195c38f865ca1d3179403f83d0a1cf14bc2d944158c6a1052128c33904a11c36290863508311c2e385871b0e19439629084148fbb20443ee47e390ce20ea3ebc8570fc51d5e3ab87d6a1c7063c0d347ed907e1fb23cec8570f39438607881708fff1d743ff482d8b0a0e123acc759105914c62da85310d0d436e2b790da8fb31d643ec50df8afa436286ec7e310ae20c286dc35b076a0de2126c33904991e5e42b87968f3f212c3cf50d9831e06a286bc5870b69435606590d39032185641f877081f303d407c80228c23185429c861081ef03dc079802281db03b40758022869b0ccc1a650d18da2045426e50cf815a0322866c5f301220fba57cc6590ad6196a3b2c05503891d8e0c1834c86870cac1a146978c3e1d1c056817d0a52204c40c87650ec620243b8883d0992031c1f0863e8d231a5c29d869095df2bbc16982c505a22be2577caef179a0b1c5864aef85920b5457750cb9b5a087c7a350c99b263afc10c8ea2a18f2d8c1858be49487291c2588a42828705640b08142a18b044408a83d2a187430c7fd83e71fd5430e1f083db1fe13b3e76790c31f9e09ec7ff50c3850e09bc7ef4ecf9faa3f9413a90269d8b056c0b181428337061c0cd4ec39d863b147674dc79b8e365413f8ddc9d8b3b1477282711fb93b0e761828704de0a0c76650c1932e10ac4ca50bf8e461c6c08982fc9d8b09d41458ec49fa73ab413f8f509db312f44cb4ecf9d9e3b0e76c827b05223b0a76cced904ee3f4a767cecf1f9a09fc7f450bd8e461c84026805102e142ee0eb8236a1731c8438d811f09b942de01d837aa16b11542338e84a167085c10e8ea2a16342c470783e5214542c61f383e31c19) (ReplayFast.packedGroup 6 0x497e41c87be8fc31f8440c525d83660afc0b490e88c8702a40a88642a3cb05fc8f25203a40618fa92dc43522ed49663a391ed23c5495e3ca87d4a4ab434c2955253a27a1dba928c6cb07821322927c1f90bcd493621e865ca4971d4491c52498dba138291cc1852471483e0bc808d23c6483c40c81510c2a031a923c6050aa5491627084df086a146a921c0ef0579482630e9208a48302b491fc343242a031a91ec6d7022e098c180523b83ea094291cc2df069d48de37887858f0a218a91ac1e70cb536c610f8db0a46701240e152318e7a13f42f9922fa3da14a2898d131026548b62c981c2a45715d41ba5229a42a0d0a913c5770345489608a84dea44716741cd5221820e13d436184c88f771eec430520f82f2483a90fc181027d1dd60be80af0c3a1dd431f521d823e1b7426f521b8e5a129a321c2ef03d6094231ec6430e2218f290cc7490685485e06492158ee61f12909c74b068548460938e42a41f478c906d13b026547963a591e4a41703bc0805209815e0fea903c83d0c814816099913b0a51210e3e38842a3cf00d48f35203908214aa900d19f00c947fe08386c3236947f62948841903621023bac775019147ee3158250a3f318d4128511fa23e0d028fbc39f074e0e947578eb123eb00dc8f9c04b00c93ede2328fb6a3e315bc1ba51ef81921dd432047818266032c30a8780a3db1bc48f5c839102945768ae91e2a3d31f4c3c351e78ae2438a8f2d11f0685435686a8528a33f01140238170a32f15ac2e1518fa1aa478a8c4c155104d4616063863f0eeb1dd4421517b8712129a896c6c3225945d605780c8a2df00d40d051679d5e15947605163816e09328abc83d0c7d4546315824ea28f037433a826aa26b00d4871512190721bca125c3390495445e19b9146a1ff0d4c87f45318ab214c234bc4e70d2d43ae0c8919e90071a6c4015063866e4622436c33922f521ae0c89196825f05e409748698e86458a433c32b224121961f0906290bb0f9c8ba485b8d9e445a42bc21d231d21461989184909706448b348478656455a41fc35322dd20b62e99150903b1d4432c481182ba43aa407c35510591f261af9134886700cc887434586560d12120c331048107c60c581f0870f05ec867438386aa0e0a156c355070d06be19782ac831306240d741b1831206c2121c331048508fe198823e878b0d5c1e242a9865e0aa2153c32f054d0bae19682ea83df062c0f7434186560d0219fc32b067d0cf6195833c86db0d4c1b6436986a60da21b8c35306e10d661ac8432870b0d541c2443186b210c23bfc7c90efd1f1e3e487c68f731f243dc47b18f921ec23bac7c90ee9055640e81548f0720743c147ef903a1fba3fbc81d0fed1eee40e880e8ee720743b940078f76001a3cac7bb0f291db63dd876c8ebf20443af476b90221daa41ec83f10791fd641f87f48fc320fc3f0480190a220023d4c8510f51201642888049073217442d480b90ba202a3f5c85d0fd51e8e42e87a29047219c411476190ce1d82404c86710111fc643387f08f67219c3d947ab90ce1eaa414c839108d201e41c88068fcb212c3f2476990961da23c5c8570f151d5642b87548ff7215c3fd471990da1c62413c86b0e31209643487189047219438c4535904a14d2410c8230a691e2e41085348f1320a429a4787904e14d20aac78902a91dfe3c581548ec31e1c0aa40078ec2001a3afc75f000d1d6e3ad80068eab1d54003413182f214a440a885d0efe0414098885b0d8a1bbc40988670f660a04176c32d05d90bbe19682eea16b11bc85a51cd86b647328e4c51d239147060bf91c0a3670cd48d9465d8a3a19721a5c333069546560c89194a16f0d6c85b519b86b6466a8bbc51f22ed38b60c98e2ca31b0cd48c651498b3a45220d4c18f035145ae0c7916aa3c705f48aa51e18e96446a036c5d300d945061af9140a2870d7c8a1514f8cea453a892c35f224943de1a990f6a203012c88050f3832a43ca2fdc18f0bf544ae1af912aa2230d5488850ed86b643b2874c33921d1434628790d0849f0ce41274255867209520d0c18f0341068e0c781a28833148420c42038326080a103c193040d08160c9820486f30d6c1bc44d98a3a13621bbc35b06ed0dee1ad837a86eb0d6c1ba43d586be0f521e7c35f079d0f361af83cc8827148420944118a42104220bc521082d0afe19b82be85830cdc160444786c2111a180c33506010bee19a82fa85f30cd417c41c5832207120e0c1910381071e0c881c68413064c1044265832a0992134c19504d1113e1b0844e88930d8422441bf832206fa1cdc35d073512a628f84a8894f147c25344a58a3e129215dc33705750af619b82bc8ec70cd43b1426d832a09b2133c19504cd09ae0ca826a8417064c105439d86ba0e721ccc35d07310e561ae8394872f0d741cb43d186be0f421e9c35f07a511361b0844c8943147c25044a38a3e128a1a4c33306910d1e199834689c3147427044dd8a3a137226dc51d09b5137e28e84dea18b0d7c86251c786ba471a8c9c361232546060c99180834f063c0d351df83064562878c51f21e1444e0ca9112a1f70cdc87d50db8076436a15ac191056947762b6868ea3b700bc1b751d98ada170c8ebc5430d1d1e6e428879aa33f03c48cf47ad90a21eb28eac62b0ca9474e089813ca3a3060c1a651cf830a)) (q (ReplayFast.packedGroup 6 0x32261378cbe84bb322412e827704e234d429ac1db26ed09765e193a51a620974697853519d200c4673819a99d308349c88ce9041e3472673c3a30ae61e4c3e9836f08a21a4c34886690e0234a422d8d2c99132f0c13f8cee831b06346778bc3866a0cdc19c826704ca150c00a81c684bb0cd419b825c8f2b082c117425d9a464e3c6ad418d831a344a12dc0730415063665a8cf9031a4ddc0ed82711a79063612d8d01276e06342e88ce6831b096c680818d0cc609723c4c7590b65097612e853583924dda12ec031274a0cdc19c8049038e15049dc819b0f261f4c67e8d0907460db41f183e71a1e4e6c644418d80620d4c5e1818d066a1e243ca93770392066c138820d042609748c081db19d5096e0188353178606341df83d90b9e097412d87870f1214d43e98795106643e41b64bc3866e0ce42c093b284bb1cac19a8733066e0ce410693b90a82179c0e380130405096e19a833704ba096c5e153b9866a0ce41068213040a339a9dbc33506724ed62f2807f04154ec666c833706724ec429b93b38092071a9d8d39319b20cdc19c93b100c606fa9d8c04919b14ebe0318378a75b15041e853ab866a0cdc9c753a98ffe1f6a34bc10d0d961a5a9d3c74b09ce219a210c3f308414e9619b83392747167402a81c6a7431764892539f8026027a9cec06b0f261dac04b539b899644929ccc04b07354e5e2bc8483216d4e562ec860a876b15bc1da9393806e0de29c8c335067249829c7c66b04cd4e362bb822b03514e2e0348096a71301d404f53878ada1a4a9bfc57526fd4e162bc837481a7198c0698358a7070cd419b826704ca14ec00690e2a70300dc1dc8378a6ff00dc1bd537d82d60574080537ba1a64d3a9bcc0350af6438a9bbc33706724dd602481bea6e7187c31f53718636211a9b7c32d0d8a208a9b6c30f06362f7a91fc17b247d495e92b819aa6d7064c0c8824ea6d31114254528d8ce64a329b3c6c50de14b9601191c525c94d96344868b1bf94a4605a9290a6c745dc9b0c71d0e5a19529afc32717d549be27486c30e7a05e4937832725e54d760c28346a6b7047c36e84dca5eb1cf497a5215a42a0d129acc1050d8a0bb29abc73d09d214a29aac4e7078241c29a9c74b269d42f638f90bd04a54d460be92b6a69f05f4295534d8d3e03a40d7534b8a0204ca9a4c69b09314d1e2849236a68b15a41b75343a3d61bca91bc315246d4d0675f81d11f8d4cfe07c84a6a41b4834293533d8d3a06ba99dcdc1043e3af299ccdb3043e3aaa99bd33720121ac485753378d5a1ad48054d8d825204ac6c653359d723ef410f8dbca66703ec25453318d8648ba997c69b0d754206087813ca0933784432904907ce420206bc0db01ae05c2996c43d0a2d4cae83f8e0f07b64172994c5f10bda2e62567c4fd09fe139c56750b1a162416a993c3b725a14c961dd85c6a64713f427f84f715954c8619a811302e14b0e05e862925854c7e08982fe95f31c6c36b86db15f2154a98ec635017e105a98dcead1b6a084479e52eb81d24baa98cc073227f176c1034241a27e0902909c17f24254c5e089918c94330b1450c53158cd61a4a957c08d1b2517260ba873b011e4aba2e3c5c70a6e1722898c1750ee61e0c8985311811e4c42989c0af262305d4987d26f261b434c06352b18e8e05f4958530b81d21a7c0aa87af055506ee05d81bb04a542e638d90b8a61300cc04e5307886a1292982c07525654c0e2b9868ea5db18d49765301849a4bfe0b482c0a5fb05e493752fb8d861bc297cc50109fa2afa879c72521e60af297bc0fb094d4bd629392f3a3d61bba917c73d245d4bc68e28252a5df0d841af84daa5db02fc12952eb8d3e0aaa974c415230247e28c2c73b02ea17bc04691848ff31dfc3fc52e7823205c25fbc6c50d862fda931c2d9069e496638e871f24c51e163c28132a46f041436292370265455e2f7873d23c6496440c871522ad04c62808130a5cb07dc128517b81e245ea971c2570579498e0d9825302d20afa85cc11f24c642e2970c43521e147e605f91f8a5bf025496ec76d0fa94b6e3af87a0a5b31d643e652d78e561c228e6c03b23994a3e19a928ea5ab40cc730847920214b4e8f58526a5a300dc1bb52cf8b320e6a966c6070cb14b2e89c8132a0eb41d47c452c98a72152434952c78af6068a954c1fb25514b1601a857721b14b0e1c68416a58314a495fd0d324e14af64058814a5770d0c95cc1330f061f1295bc0af018d4ad603992b380660282958c61d015e4612957c5ed24e94ab60c0813ca5571d34303910ca4cf49a40fa834d02ae056c93352a984be008a953c1f5230549960f5810524c94a96087811100454a8e07884a6a4cb0c5493252a190161fca94fc11323054a7638e87250e1120de3b68836a53736fc6db83d71b714a660f68f3ca52f0f6c7c852958d421cd2949c3c12523188c1fd528f8dae0bf4946c66f0e694a2e0c192898ea20d32943c62304814a1608a9283830205028c7c17d231d4a068628418a4ff1f1440d852aa4fb00ac04b527ba4f60f941ef8f86a4f73e341ed8fa0a4f31b6c17f5277886a137439284a4a4eb02b430f9184a4e71d448e75271815a031a937c50124db1cf4294526b8e9e473a934c1f50e361c7c17f81632475499e91d872705fd499636282eea4c7444c17e52618bb60812870c51f21c1) (ReplayFast.packedGroup 6 0x339673e8efb052a4232671c62d0aa53376056930d23c5219e3a5886699b702bc30e83fc89a701f426983d299a301cc1044c918e3e1c9c3814c858a3a4b9a641c4e723c5318630e93e4959b041c561c17902651f963a1932e8707207c3e391e087030a541408cba81630e8c8ed403f99c60d540af81670a3a148401f93ff01620e0c6488d71193a009c3f2813f1aee049c3318ac31ac20f541e793d519da019c6bd818b04320fa404b8abb156a0e043b34ac3897a0f7c55d4383870600fc067c5790fca033a1c1cce30162057c0b384e30706124409f89b18cc61ace28f851d09fe13ac63046638a3e147455c84e715990e0e01f93ff0af2198a058c03f27fe15e467180b10706198e9fc8d66870715e49cb80cf280e147c0af81670a3a12449fc8d5f097a318427f81411599033e9fc8d6a816300fc2bc93f91ad100fe01f8c9c80831244069403f807e336ca178ccf051e351201fccfb19ca338ca10855b005e0dbc3e888070faa1dec3e587fb0eae337405884e3283e033c15684b90002010401f86b301c605e429488131a1610c40838c830ec1033e058941f19c6124468540b199f6339467194210ab600bc1b787d50ef6336c0b6851f02be1474080942f019e02c41b0914f280203340718cf119d63342058ccdb19ca33ec0178ce32842156c1b787d50ef6033c3e888070f961fec3ab835519ba147c2438d0b092203441c182ad08620d6456189b10162010433184eb1a9a32146a74b2789622c9a067c12301c6033406880cf280235f469554018a3e14748c9c669089d35f633591049a3f19ac3474cd1990e049c6684cf184fa33c2660ccc119760a3c68f4cc184fa09e46604d5583b201926a7c3a501c637b4359810702f21d8440985289a9b1c840af81db055e33fe1a682e099cb339467f8d4d1aaa11c46a74d4d88f211bc6be4cff99fe339422893df1a9a11bc6b84cff99ca118c22c8d4e99cb3394228853b232600dc1bb83b71ad211646b34ce588a20dd41db8d6908e211646b393df1add338e6718cfe99c30a3c6704ce38a42147c8e38cda99bf00cc039809e99bb1604a008c9d0b0e16142c08ce319ba504ca178ce50526350266ec27d05123374a168cdea85f07649bc4cdd8a3e148466e542d83b634e602492da9a4b05b40af810099bb34948e38cdc99bf147c2908d39238e337aa15c1db232950a62a4853b0c25504e28f85212825509e0398206a777116c1eb93ba98fb124463e5425855e099aa11c57521d950861d283a31a9d507e23f93de8bd717ac2d7541d8d0631e28cdc57d2335506e96c836ea81f503c3e654198a42108aa0bc69d104550562ed8208a827161c2c28cb1238e331aa08c17f0e960d1488e91c0a5bb4b741b647e589061f923fcc4eb157d1d563718c5e885f1fe41fd4381885e0e043aa5255815e35760be84c1a4aa032225fc4c1097e4622672c51f0a4233948e38d5ca81f1d642d7540d83c244d2a05c57b281300d486c54078a3a14848a148258d6e213c41247e5a72e057c0b3851d27b90e16021858b07091d6e3ad87e5078950168d586bca80707649e254018096454a9ffc48127bd4ff628f852127f932fe29b8cbea7fb012c1d68396a7f715d49fcc3b727254fde28f851d0a420f3c1e6801927eb152422743d58a3a148403f85e507a94fce335826aa7e3147429083cf079a002c29c837a81671c4429440b1816202cc3aa53ef8af606a29f6c51f0a3a4f6a9f5c03124ae0dc2943c3e506e1446e05a928684831d2c88d80b50c4609029f4c57527254f9e3a4861d02f6481e9038344a7cb1d1c8f193e390821902903d2070f854f860bf874b0d8613a418d937124be1bba9efc66923254f7609e8514a7b70d848a753d98aee44d29ebc57703c2068a9eac51d0a424f4e2ec83cca7a3012c1cb53cf8e7a1bca9e6c6dd023e0bfa94dc5cf1a031584680527ba4f64a6a911c05524454f2e20d8416a79313e433f8869278f46ac35d51098e9a44229e2c2dd057d4f0e96c85b2a7831ad40e785b4a77f16441cc46538e5a194a9dec6d109b14eee25e8c58a773176c30753b78bb20f429d9c6870bda16ba9d8c2070a82070a9d5c5e507a510862e783e1078a10842fa53a58a26045428d53838a26146c999c11509c10f1603585cf078907ce2e8821903e54b6e15781c4a5771b4c3825187a75210c21e2c3e1078944161578268a1f303c42514d5b87ce0db26a8c6a9266534f600983d09a6f012c1ce4d3183ce0402697c019014134b60bb92ba993f327c67a4d298e0233a62b98694996b0f642e785f8993f32d4674828f04ee327a42ac7c710a9348e3a283449a430c845ae4d178a921a32674cce91a2e32d268ec22f014120b696d882c9a2f4eac68b8d1d051a326a68ecc9b27060a4c0f08d349a1f17442fa4d0980260282680c37121fa17d2677c2c326f933a66748c9a99d7003400c809e99d30cd419b829504ce19ac68b4ce7843e066a66cd1050be9334e03583c4991316142d9476b8f421dac9c5418d99b232240c64cc3846e08b42ed820a99130cdc19c81df230d063666c8c89031932fe2a08612991307649bb418da7620634644855d0ab6330a644cd510ad2334a0c6d3b1031a33625e1c5410c1509762ec912a831b09740c645358a921a3a12ecbc304ba330c69082710a6a34da12ecbc304ba32e464485351979))) (q (q (ReplayFast.packedGroup 6 0x4b4e28092d2aa1b15cc30554a3a7e6528aa85c2bd03b60b023f0c07b29f10ea63f083a886831d141a0550989d6303aa83cdd9203e0f6c80855058b2a0e72a80d50109c1540e2f6922e97cf19ac1344a95952a2f9c1868aa2aa03137c21e851a97b71a6c34e8bdaa9fb17b460954f98bbe082aa5fc01904d53fa629b94f89caf3fa472b82811f994cfea5f933e952f0c0c18c831b152d538633594e0931b53f425b84b1131953fe1698bd0a9fb2704257898ea9f712dc2588c00a9f314e431b4c918d163242a7bc31906362b4a95cc17706324ae4a6c4a9586320c0c54a54f58bba0f42a79c66b22d953c6399873129df01c40378170809f013c1cc54ed89fe2c72a75c4af166153a603d8170a9032104a4054e78b2a50029e3c4b5278d539613582c0a9c7121c24686690d1d5386931848aa8af0d84a2b54df82c60c02a56c0e505814d2e340874329593b2e2808ecb2695537627f812ea603064c0c881952601536e69b83bca9b305dc18c8340a9af1c0430954d5a79a1452a3ec2d328f9242e1b0835d1aa2242a220c44121a129b618c830314d9534e3478ec2a9a3046c10354cf8b7e195aa66c4ff16fd532e0ab834ca99304141869168a98f177ca1354ada95a149a2c6c58d0b853a1e2ea860e99c718c46714e739d0e115473954c5864e29ba890c2c52241530e1b0835d1216354447b54c18aa652fe1b0835d0941498e0ca83610cea154a16cc2d924c606cc40854bd859a50ca764c2811d91091e12382c0a97712dc2578b8ea973169c2d68ae0a96f0ec49514437886e45daa58c73d296152d60608170a96705e44ef53c78e861a0c27b93c6a23f05fc18c911ea96313f429154af8d061a0459654ad902e205442788390d761c4c8bf54ab87d2379aa54c077040d529e6288683188d52963418c6aa54349449509292a5a74b4c9b35493909e20e43409492a78f4f1c29154a3a28e122aa50c50306ca0fc2912c50f2449527e9868528a93b1d0c295549b811e29c2a4cc019002a0302a4bc0fb0581525696993ce893303a424c4ecba276149a712c743167535ae6b58e251d963c3a6b8cd711dfe38841408ec6a9271bb438986ba9d970a0414a8ecaa9230f5c6f1548f8a020c84a20548d9cda39dc1d18e8ca91712dc843548989be136408c918aa90f0c5ca1f511f89fe447aa42c74b223d520e3a3852aa9031d1c2914e259ad63892890c319287d430e39987310e5a0b0417881709b9744843df4dc9a186373c6e483d91b9551fe18c8a7ca8fb0c64a20547b823e045c226547981f60afaa3bc71f247151d6393871f0e1151b6018946ca8e7044c13482fc835f1eac0d7547182ee0c84423546f81ae1132a36d25725ed51ae083878525f505260399308826f20249284135826a052409b5469805a066aa33c43526b546e607091b8a8cb023c56e41318e7a04c28e3d1c722960932a31c3990176093250bc2c9142d2f2e1678bcaa8c32c2c1668af6a8bf01440e2545d81fa05c277cd1470581368e7778da307b63be2a2dcc5b0bde317aa2cc743286d515e21c8022a8ab01540e154538bde17c459254518d024f1c295541d8d025072a27c2590555513639c86810d75512e024804705812d2e5a58b53058a2d9a3eed0fd107d1e663cc87dd222151261f083faa87f05fca1f47e18fc214aa5a5c2c905a62d2aa23c17f286d511634e86baa2c710042fb9162a88714440515441a38244749a1543f8e9649fc9a1543d8c6a108aa1dc6af215150e60f0916ea86f12dca1ad4050a554e060d99380a8671a7435e54318766012c9df542da35614aa774cae50bda2b725aecee906360c0c5ae4ee996aa0c3c5b44d9b9b363ba41f08d969b370f9c1ec8d9aa10b2e0c5ab830916c13866835908507b63862a10c0730141458e31b916307a1504e17f931f02360292a03cae1164217cc59e540180960e629e1d3c306d94f2e2e790fea6ef043c06f52e5a6d64b9257cc72715f1445e2a79116a1ff158487f43918d420e428a6c73922994a6e1ec929aa66313a4998533ba6763f1a9a5c179269549060bd9240900712c44014131861e04c2435d37710d53f8e2b08fe29a9f03646a74d0b82f2342a66ec17d19b92b362758acc99cf00a467340b18ab602c2884c33522114a1e0159286996b158465a50bd817642f2949c0b5252549460869250a79305ec93851ff89de47fa79ac4ef1e69449e1989126a5ef15a497b41f1843207c29e2c751069d4e0607793c4a6d318a49e553598d424da242ec31526b10d4e1a9885ca6871d2c19f4fdf806a3f7a98cc22926314b0e20d92c2a1a3147486852f780620db20f8c0690ba207c2973c4cb07a50e462a8854f01f2008c1c884a6a42f1aa497b51e78b1a163c39a51db8ade4e028a7c56f21d9453625a93c89d2f143474b42ab8d3a0aaa849c1f527994236039806f04a13a5e21a8e96a0fb1d1c2f6934325f93f8e1ec83689fbf07948a64efba0fa428425e90929d2f045426e4e818a8a14f42e0439780a60e5a729c595073135f6027817087f302bc1fc4d779aee394413b8e229aef0a3c13c8ec89ae335c413e82951fbd35c6740827f1c9935ae6b58fe3052a394a6b5c27f04fa3a5a6b0c1e523cd353e0b381651a9b4a341354d2b83220d742ce91369a1713ac29347e589621f9214cc259053133c62f2807f0a1e0f4a676c0af242d) (ReplayFast.packedGroup 6 0x1a9425355c58c5643a4ae2824eabb3150429c85c4abaf4a3413355d5838a0adc39a54a7a94e1a143408c44aba7574c4dd868313ad574e3428681137157462fb80b707a1573e7e18fa107c236faae6c6710cda1cd2ae5c6a10e6a19c425455c998be1a0462e55c78aea0de205bc0b704a1571605b8208809f4efc2c8804f00aa43a20f1c1e30bf5570e33386650e6954ce0bd87452a660d12ae0c1750652023409955bf82f656f618f8342949b05ec1828342943f29341848a1ea5e71cf427c86850d8a4bcc29155bb8ad61702a95c6012a5518fe30e863ea42b05ec90a4ef98d523be290ad215019156e63a3934ea24f0f2420c47a58b521d0405691290f4a449a78bc3b123e51ade3a0934f102e2064427883d0d6e1c5c3204bd19e2e2f440e881cf1d35569ead38b12ab6f166439a55afa3ce1702a57d4af2b5d56d60f081a6a13b4db484e55b39eda1b8c7b74d6b8b5235aaad8d36b004647140248252ab5f2cac3428b3eab5b064412a55ab82f655e258acb151631464e2469193090d564e187831b17c9559e0bd8342a13b301c1818beca107420c85684bd2139431e90a80c69a2f15cc68b860c888f19a42234b59a18e0c5c1818b58aacb564cab39564a45348a45af831b16e948a618b8325180d240e91480ca920324044818022ab53150c0275583ab063e347e284791c8154d603280450096105a78bcf6b1e2e3aaa58acb15162e27cca9a8b02ab4f2cac2d38b289f6b3e347da84631c8156962f083ccab47144438555a18e4e1c6c32a559f8b6e16ec89b55538e82554a77cc0fb242e43c477e8ef8a4ff1d140bf91e1096e49faacec7270e361962acdc0ef058156662dc85bd226d00fe01f8d14ab2b00dc03255718ad615042e1547982b643a2908c127025638ca60dd2111b812f8e1ae9594953b2a745f183151835200e2728802a8ab15a4ab84ce78ac6339a912c6d1244910de3508436a6b31aa4a3c4efd8b3a5152704c0f526b131267b58f5f07463d82579ce091dfa12ac62442cb95e60b2cab1d56318250b2e16582d717a9558e1678bc6aab7556ca414bd19e4a072c75e4af195e22f4416782d7178953aea75956297a32f441658c049ca710147294f17839a3c5aacbcf6d1ebe0f9c6d955958b2a154a6e6cffd1b9a0f9c7f6557b8e86149a83dd05b1c1a0f6c83d50cb8ff23192358d5490d621ad47e450c9a19255ec86582111b853d3e0e68f269dfb12d4704cc45096231026cecd9d1e9e38241088efcab275594236846f1c8d56460e9958f8f361f02ac6c5dd0799562e75c8fbb039a3c82ac4c56b0c1d102e2ca840b280155b6024956c9d330f5c6fb4d919b22085474c5587a06e3cdc0e68ee49b5337040e68da8a3fb47f47bf558587ca3e22ac1d5831c8e11cc71a558388ee11d47c955819d6a3ebc0e68f1ea3fb3ab40e68f189e9f36747a745978b2e07026d8c74723fa18fa578cb03162e0b345784843908655426cecd9d042636c26cecd9d04323a9aabfc86716bd55f64338b0295e72c8c58282cd15e555ee8648213219555e64219218aaef16b42d58c769087210caa5557596c629dc1838b589b4f086c1078da6aae747249db4f0f8aca3c3aab8c5610ab63c32ab7c55d0ac615a4833556d8b2e070aab5c3d91d65459e8b385670ad23e4aab4cf4304263ef2ab3cfbf08f238faab2cf931f1611c471a5557860e555aab1cb1709622c52a75c4b729d5558658b84b516254c362d685ab18d1427e986845508da427a986d0a908c242527ccc67526193e16ab08f851f320e847c74f85874a0e9c7c255619f2e3e2c1d18fbaaabb3d1caae555f9d7a3d141098fc69e7f3cfc1098eaea1673e247ca83a31f5d3d1e8598f47041e3afaaaecf3d1f02084c756555b8e8e4f8aaacc4eb18b1555e0828d2c8893035c2245555801e006c0525553a906169c9f14e859d0a118473755518e920d12a36c56928d9553e27f8dbeaa9b37043578dc4aa971d2431f4841908218f2aa4cf671f761abc7df52038e8e480aaa3c17f0e9614ac88e9212a9a346cca68918caa8b0374245554383ea4c7aa8ec7eb10292fe61818bf8a60f4c1c28b5501823254027f4cfe92a61530621d851a9b970c6c6e594d8a8a315cc68f542d886e53024eec74328a11f8627e85288f731d0c258942d0fc91ec6a8e89dd145d177e39987310bbe082c3f0807702e11c66196869d0592096438c87b10f724bd6155814f05d948162858702a097045490f504982fa48126f0c67f096a13e497a48659bc2412443283e907ca412a3ddc73f061249443dd9366a3d747ac8bf5205811e13fc9024dcb8a12372aaa0c855289954fe0c9818f045954f60218188a4cb1ecc93249dd93ba277c18a8a1aaa7717b49b35539861a0c3c553553786360c3c5f4482f8ef620ba4eec30906422772a9ac6810e7205ec16993712a67215499755318baa182aa97d4f1013d54b60bf852aa10f109c843552b8c12154aa94c8390dd5549e0f48057038d447e3a5911ea86b1d0c34d84b1286954961c49216a61b03742264b9da61a149250cc2c51739285e50c8a17145928661698a18aa47013c25455218d021a0c524551f82fa5162a23c745288d547618d831913d1546e008801d013d5466393871f0e09545e007801b013d4e7e004939eaa2b19a48b655138b7a181432b5511861a2fa2a87c30d17bd)) (q (ReplayFast.packedGroup 6 0x2254089895b022a26d41ae835f1326108c34b9682ad0f139c4c9470d817e1c3285fd0bf23a15a162119354928325046a889b2ad071c344925681a7e6451c06c865cacff0a04997567d8bda36c2b3dc76525d959e656c82d315c5368e0c093209b37366c6d15677806647cab3ac1850ea2558616d834ea04f558425b84b316553ffe1848de09dff3ffc77f8283204d3b3625b84b3183d389e91192ed27a1387670e82911ca938767668e2704f63872766c27905263b32b39c03523e559c637f86f90e694c1e983851aa76f0ffc9db566fab9a1132b36c5990d524e62b35c2db2359052e34e814aa41b041427f8311012648321d4c7470b4e12dc1d4566986124d9ab33d17727312b1627384ff09ee2b12917c50102f248ba6b1c3e507b6358ab32c4fd09ee2cb2b31c62929cd59862ea85d70e69597e038809ea96b53bca5a4bc38a6e2f0a3c4c5690f11388e7488e2304fe3942b2ec31d13d1596e38e834e8cef1c6c33b56598dea1be4246556fa5da53d4ab745358a7214d2b2bd26b05c14ece9d9965581ba43c27fac3d91fe955be2fb824ea87700cc11b52578cd21132777d56f28aa3bbc2ab8eec8f1300c492b452f8f1e14bc3c45257a4ae0dba853d43b214d4b560ad81009cbb4b54b2a8e5d08da399ab2ac46f08e24052b29d2ed0bed2cc625a84ab16614aee3a792baaca3083405055e78326012c1ae80332bcd4b7e0f0937886a70d4c01592deac9f146c28b964d8996122a996d32d0a35592ea808516a82b176ca0a4a29896228a2afec35d071e57f2b24c4b51815591e2588c0cac8b056c1295643a11a028207ac35d071e03d425284450aa55906015855b0b0e4f0ab1fd08d014958f611b8073045d58ee1129426ac731c74396865aac6f181c1175415a82a081403b8252ac6b18a4a825629820e58a2a4ec17909d614a2a4dc17d2939525e3a691d4a78303bca2f485790ae3afc10d8dc2a7671aa4a4b4845876e01923b5c76b03e520867e58dc504323d223fec58727811f66a4d8a0689a3178426883d28bd74eac8fc83ce88af01e420183ce86b3150c29d85c0855b1344ad24005892216141aa86ad08ae19841ac800500020ab43ed87570fb220a441588210bd61a1a1acc6610b0a157c24886ad06b21ff43fd8759108a4ecab19c53927f158c613f8291052a392272ace5504fa0a3c7ee4e559cce09dc72a562f8366094ab16c4fb10cd240e0bd831d011a240ab15c2df26b91bce19386810de549962849237026617a43be9265045d04ce0828315026551ae27a946aac5305e42759155257a131a8b8d1710d1d589e0a0939702794a5654b953915190bb62a1853b0b890bae28f9294854f096440b88130f5a1ecc17682eb029e07ac15381ab049d589629d860a901b15cc30747f5812634b20a6c3c10d960434928961f101a05343fa83fa89b71234973848a8233046421e84da8197120c2bc837a818b03140a680ca88d311ac2348e46ac471cfc08384f51a59588627383c12c3f14a495e84c886931d441a4561d85023b02a9dc73b2a75586e64b838119ad58661929156908321048f140e7861e039aa37c0bf2b9a51bab0bc7430a5153a6101807729d1585616b91e090a306b4056861f10a2494c06455c98e4e1cc438f91e722654f8e3a393e32b715296ae48685294925be4b9896f0045584e396956d057d58462ec83d2ac1f153429f8612a10714f42a788e7133a264c4cd899f132e16a433f868d21052fbe5f78b8306122d5a5f7c31f060a2fba857c5610ab615948574f0f8ab63c3aaf2c5f10be631e2994d329172a17cc64055ad8a8214e42e154958a8a14f42e154938a8e14fc2e154378a9614f43055395832656b2908d2171dfa4d6284ad2a5027939ce8d786549a9f0ffca184cd9804e049404b484d8ac63364673482f969e2d841668b808f6b161c2d947ab8f563a3c82e846321291eae739846f08b2415a0d7c0ef066e1cd416082f51a9d052e25b87430b5a0b3c0d69433286e21340a581ae8f4f17442fc4777a42236040948db48e332adc2808c5e807b00f4af2463b8afa4fe2155c3bb083d0aa639f82d3108e1f04a4987be85331cf4a4a42978aea4e52084c11901bd039e16482590d3a1b1439c86810f561e9c426885905320a5ca2686b90dde1bb4016846b0aae039c3da885d05da0bac08485d104261c6431d80e30eee20cc27e85f481cf1a04362873904b20b243d588590dda1bbc34e884d0d72155c3d38299289a0a5c01687ad05520aac0e6858701ce1c6431d846b0a0212dc071882f0b654bd63a886548f571eac3d992f4a23b56e488e9550ac1b46bc32d520d82f24832b05c591072957fe08e95fea4bf01e41e847858f0a1bba1a0d25f0681581608f924908965812b04c51b26b5581e08f96058dba0bf242ac8550d71580e3349176abdb0d7c2b995ecac030e249b455ff8232008aafec4370aa557ee2c89398abf31b442705249823e492236ac6d50db2154aafbc62921c957d603e83d2abe7163c3508552abe300e487155ef8bae176426c55ed8bb2154aaf5c5410c1d57a60199388abcf01cc01155e58afa0de2af1c06f00ea4392af0c74f0691437e01e90dea90b05fca424d55806a01246aa52478bfe491aaefc5db0c254eae03f93aa873301541cc4d2f801a34baaeec00f00360282a4dc09129350e662ce8398abb7) (ReplayFast.packedGroup 6 0x2702242d68f13850dfe1ae8361094504de090813706fe023c482437fa14a241c9898916826f0484852837f014e048c00e8011013a121409b88e8890b023429e854b06b60d7c6dc8db72626267c30983d91b850dfe9258121011a048c00e8011013a429429e854b0c1a12146e185ef06fd121604689a92626274a230d26b010d0fd60ad928882430484939889e82430484450416f8bde4d9a090c74709c604844398179214a224c294881b0c3a0d741b0816f110a0cb41fa88270d3a1a6c1fcc8811aa2225a1fac35f06c21afc36286cb114a226c3a794cb09c105be090887324ce21ec1b0835f2492226c083874709c605e429488152272138c1918ac30126223a090d0a51126138c2a780210242220419788a10e861a74945889f0c3a0fd440988230d7e05bca39888487eb1d0c29184b107f105be1af83610d7e1b2c999889a824322841ae83611aa2225c34d84b10e860b6443b82d52cea227c2d494050a45022e043808b24e60fd409080632929048645083f5113e04842d4806310ed04864508121112a153c29e835b06c205bc84c906108c21a4c8564121913e1d0485288930c3a0d6c1b084850cf204841fcd68f112d04861af836109621a6c77d8d79104a048444d43f5a14a2284740889f1116169c212948a82df13ec27288732d16226a045c0870116477c0b743678e861d1c4e7416f86ce05ba1bfc5f1133d0d9e2a7853d06b60d8434784848497060c1a5416fac56477c091925325165a2c852835b06be0d84a4a9083286e108cb44908b209e0f64838408b810e0074008809f0115048635f84d881170fd404590a506b60d7c2c485af0c420484211837f011e37dca488e0482431d3c00b85450c0e0fe4090836706924a2496d94788243008400b801d0a961514ae28209024207148fd815b02de05a41a782b704950fe6303801d0a961b4c10483f9251118861af8361277916be29e854b0c2650dc3a8862b24ce0ce42a780170a961514944834902ae056c0af92ef21d21b7caea458987ea17a429e854b118249ac309899f24ce25543628315245d0fd61ad835f10ca022c46088e707ea022c29e801121c608da1fac0a7120a04de0cc92ae811742941ad835f01160fd409b82d90a9e008429e801d0a96183c309826906ce0824ae291fb02b6076c9e243f982b647ea09bc08b026e0fe4925943687f342941ad835f07eb21944cd862b0ea220748ea85bf083d04de852835f2bc21d3c1a6815702b64bbc09b8607138e26a4b42899a826f0d6c1af8865217643a44cd408b86b60d7c045813707ea21944cf95e10e9e458485d834d0e4e59121fac63924d650da1bfc35f118a23049aa88ca826f18e429e854b0c1e04da1b3c74f2996463209bc35b06be21944cf810b8e9e48e2045c639214a14f42a5835b06be1b84045860d10ca24144c888c1015e18748c2408b8dc218e41ad835f24ce50dc432895502622302043c889214a25d44b9854f0a7a0d6c1ae835f06c205f47d084e3010e25ec92489510116042c4c5873d0d8a14a440a9139107204dc1fa8987055622f428689770d1a19fc37583d920810aae0478132826f3e84271888902fa042c4c5873d0a52204c1b0835f010e25ec924895126de261c1ae969282170d84043897b1f42138c444817d214a25d44b980af21a222f404789870e86527a045c08712f63e84271888902fa42944ba8973015e0074008835f06c202cc04583ed02161c4439e83fb13161fc4868850b1026027c4bb852508aa37e2085c889214a25d47d084e3015e05f4a4f808ba14a25d444480af12e605f47d084e30166021c4bd877510de0d6c1af83610106023c45e92250a1a4ccc4c589770d7e1c6c39e8529102620543f8883907f20fec2c48621011617a41559050811718e41a8835f06c20fac375836506ce118433f867d0f1641e4837882b0c9a16bc83b40879f42138c444817d214a25d44b98775015e21bc1a884bb078204dc2f480b307de0fac0488087011623fc303898b0a261cf49ab86c308a2204c40a96210fe2202441c810b07f20fec26186eb0b12188433085650f0e1f4c3af837f06dd02ce3f487ed0fe2206405983fa826f42944ba897307823e84271888902fa0d7c09b96a50a52204c40c96a30c2a23fc0488dff2d3a374ab52c743130d5a8e8528975101249444a881f5046504de444817d214a25cc3ba801d0022028404f8137221a0aae15591d49f4342944ba8973003a00441af96a1013e5a2c4bd84e707823e824bcc4b12d1e25e209bc4e7214a25d439b871b0a52550c409813712a15a861ad835f24f55a7eb45897aad3b08849a8569b896e261a566c97b064e2b32b4cc1f504590536273814cad2f023ca4f477592e62224852897512fe0d6c1af84230e8e1dd42f49074aaa712dcaa95695811e463ab49c6990d364a8c4bc50a58c6a4292b48d24912f542961ae835f017e106282dc35b06c2416a848c35d06be18a420c505ba122416c23090a4ad1f0d741b090f8ad1b18a4208568b822a4bbab44c50309da272a929d253118d5a0e1ad835f10ca264a929d283022a26d4089895b02c6040c9298977112a1d2c0bf86cb2d062684b108992ad070d741af84190c6a18a449289b70d2e264a929d28b2d05446e9a8925322355a0e9418163022a26d41ae835f2d06104c4d0935513255a0e4db928302c6)))) (q (q (q (ReplayFast.packedGroup 6 0x40ba0c3c1870f0e0624415886f0746209476a8fe7051e0a82412c35d03ce2094746828f205d21be1ae8ef320320a3c73b458b8d261192150ce5b03ce3a320c4c18706b60d747c281870f0e153c010835d1d723e5c2b48031105607240ef819b1e421e34021858b0f2e062414f82a104d23d52415c39f002e004403248259de60e8c782478786b63e2a1a8c56927d5061e75c81870f0e0d444158825205920aeb45835b06c2139c27b848713691fa60be8b9c86a3061c75c854f06b60d7c3f4828f0fda39b473d83d91d1e34a438083508fd3061c75c854f0a7a0d6c1af9011203e39841ec8295206240cc380868e8f0f1fa40c38eb9003a00443f6809f0f0d1fb6148828f1d211fa60c3854f06b60d7c3f4951b085a34a431047e9830e00741ad801106c2121c04f854f06b60d7c310870126051e1e1ad835f2a0d188699587e9208e0f846f3442da0f61fb482383df1bcd061e75c818706b6404497b87cf1066153c29e842d20661a3c1b0902906be407c1ad90110dc232d48188701205a188476c442d852a39821e1d26b01150d4629e8d771a3e469a0c3ceb906be0d440c3828f1cf50d461b0828f1d05061e75c81870a9e00841a8835b06ba0d7c1b08283051e39b46bb8e5b1cee15a497b826b04d21f2c3e992491aa20abc3ab8997132a38ac216858b070a0f0c3c34825851e3a2a3f4c3d90fd11fb61eb83e51bf51fa61f38dfa8beb173c1ec85f48f6f0b4c4c7478b8c3e187449190a513211dfe7c583d91f3d1a5e881836e8a8b162ca9e446586b60d84232905f1d22118c84b45278e4a1c12276c5a10ca90a9e04880c4816725346a889c281170a9c4c584ed0c4225ec0458083010e02cc4bf891f1112008400b801d00223374273896e89db022c04180b312fe2224043891f09c63372045c0b312fe2224043891f0116138c66e8889054e262c1b0852712f6434427645279112149c25d8087123e02cc4bf888909c6478c409913d22b607ac153898b12e6145434b929f12a1149e153898b0a2213b64b9808f1179022e444817d010e247c059897f0c3e022c2f4920312f2261a059c021002e0074008896f054e262c043891f111202b405984ed09c605f4293897521220d1c20d816302b625acb4d8525103218543ba854512ee144445e808f01851dd61af83612bf1151622893dc8a4f22240be84ed09c602cc043891f0a4e15144bd92930fe2204cb5285288a8b0a9c4c58607010e00742a5835f06c2492410582328a4f22240be8087123e0d7c1b088ff012249c488d876f03da1fc44a892932d2113b6b5080b3854e262c3a68889003a004404f80a10c0e02cc4bb85110e121b4c4a882a7131614441af922512f6021c48f84e7254225d4848845582c60fb60ad814081670d7c153898b244a25ec0418087123e02b40be80b312ea0fb41a3841b12d50fb6043891f015a0d7c153898b244a25ec0be84ed2d362e72059c4ed25260f043f987f10166202c40983ed0a52149422a870f09850a9e153873d111205f429488190c2a021c867891e854f0a9c45e84e309d25a7a1bfc17d293d0d1e1ae835f2d190aae28081790e7a12ac8ff92bd0a4d0a9e15385e912e614241af83610e7a05e4444808f246e14a44a88815249244e456642a782f21cf44b9850902461b8400e835b00220d7c1b08889013e21942948517102a492489c82ab12a104de45d88d701ce22da090c2db068d022e1ad835f10ca25ca043c087011604dc1bf85450eea0484271835f06c21dfc3c5926722fa477c8e882c30e361c7c99982a72c5623ba153c2a701ce58ac47242a7939e25945fb91e3061e0a9a3c5c54f053e0084134878b23be245c48980e7217e23ea3c5c53d00224364852801d0a961e2c98b82090846183c0508d9c8f17048427190a50a7a152c306801d06b600441af8423014241444cd9619133d1dfe14f853d0a9e0084134877f23be1a3cb188e548f0b05f48ae477f8a7a00440e490e3214a108c75a47758a8a58ac3ba477d877610923bad26b11ae22a4467854f0a7a234ca4a868f0b521a047e44545853e1514945924b1151151600b8545039207141fa90e888c31d04230437f826e021c1bf808a8cff185440c852888c302bc30e85a923dd0dfe09084e306fe118433f917c8e230adc0e2467f8a7a004438890d90cfe0b6c2a7853d129a0c9416f868f1292238434081991dc91c46933928b0e220b6c4a24711a3c6205441c82db129a24dc4a486c5061e45fa33fc2db11ed17c60be8db088c3153c010853d00220d741b088b7030a354416c82db278a232487188a908c2499c135867c88c3233c46b853d0a960d741b088b10c1a06642f78ef71e021244783437f8e9e477c45b81852ac104de043808b08c204dc9338121214a0dfc05789af12b217c407389aa86ff04dc933812109c60dfc2f8c17509c6153c010826b0be219f44a4894d126e1ce434086c5062a1e14047893a8cfb061416d80ef2cb60af22f8c02106be0d840818107020a257c49b84e10b5f0b6c07790f286ff499c1af836106fe040c083810512be138438d91ce86ff499c0ba837f103e16bc07492fd090916be2a7853d0d1e0cbc3b081550efa1ebc3db85af12d20c9c8b491a712b516be2d789d70592513a2d7c25910b90dfe197926702ea1dfc07280e906fe12122c4c72d049d0dfe1bf895d01ce) (ReplayFast.packedGroup 6 0x5c091851b10160d6c1af968310ca05e44cf83151bc1005e00b836121a2040c1a188c7029704bc2a7853d0b15040e0a580170eea040c405830d2371052e00b87750206202c1a18993112a1d0c086c30d2091029e405834306ba0d843c54017901604bc00b8187132e1d0c097889b02fa22ec295892b103e021c3e38a4c802f202c1a183670e8613b4043808b1142200c00e82e30a96082c42c810d0d960044050924b014e0fe43a18021002e0074008890511e621ec48588db02fa23dcb10814b120e0d1c48043f9a3860074171854b04160d741b083f91246265447381ed1aa2232c49d43f9a3860074171854b04160fe4b47892687f304bc0f688bb10ee0fe4465c1ad1e2623266d38d90917705f4a4d8091257d228600e82e30a96082c42c812f1326242490691df118d216600e80110c0e4a240c1809f046513b61a1886f025e4704409881910121854276925110b242944508925070e2252450c12f1016200c440812f282246741668305298513b61a1886f0d961d34196880b025e0d741b08993100626546a8893b0d3a0b3427694410c0e0c14482486f89ca5a1a42cc6cb0e9a0cb44058343025e2684401886f0d3a13b4166860728820c1448344ed8e86470440b8813109e208ca5e861709d9126621584988f171a6c34e894086cf0d9c196880b06860d741b088bb1326266c3c58997111e200c27286cb23c626546a88813282e24ea405c8a1101626741a189b909ee04bc0be8525103218540489271126242949a889aa87870d7c1b084e1274a13621a1c859078604bc0c3812f0e9654b440f87c702fe0c5c1a148c585a649fa460c2db2bc122f6166927e859f16b4167951e87070e0ca9648bb825e14f400e854b06b60d7c0c3820d0c1e4acc31040b18ab602c42c291e8916f18a432a48b18e8654b440f87c702fe0b4c1a248a98e86342a1a3c41b068d02ce1ae83610d3602ca44fcf3b1d56084c7b6489786360b4c9a14893acb6418a444c5f3030d029644080a4910b04bc440c20d030d21be1ae8361127e35444d143f986ba0d841fc480b825e061a059c69d01651fce94487f28ddf54a440a412fad1e1bbc097835b06c212ac258848713711bbe097835b06c2221424389b288a742d4737845920a910be168886687ef114c735412f825e5a3c37784b1085e0fda097c12f003a0044091809e8f773d7c7b183d91ed91bbe377951b025d1bbe444854f0a7a144440544c9830204f4262c161020110be2a7853d06b60d8446985110d1e122a1fbc4ab096226e2097c12f0a7a0044871968f00c62632097c12f091e263409784b1095621bc262853d0a96132430583f711261bba1fbc86f025e131429e854b0992182c217870109620fdc450808f04ee09ec6d244c9825e12c4255886f09c60d6c1ae87bb077a106c4408179137226ac45080af011e527c264873d0782275c28589c8910304bc43784c506b60d743dd83bd0c9e12c42558880912714444dc48818bd226e445088d302fa1444286818113ae27248e991d126621fcc4b247bb825e12c4255886f098a17a4271864d0c9626e41a388a11356220404788d30a2214340c091d113ae27248e9808b0f762592440c35d06c2380c2488df290df220409744c586b60d741b084c5112e21bc1f0889f1bc913161ae8361112613141ed8e0b092237d244fc4911bbd21be1ad835d06be0d84437489787ce0f64264489386b60d741b09057092240fa264c35d06be0d846f884911bf104beb478889138213244e18743025d132626488c907ee095c4ca86e11382153c29e835b06be1a3c19386811b8e40541ed9020825f1324464812f1329222e18c91e48993222c42c43f78a9e14f4b4783f709922324445880b1111222e28888899366221625a89c0910312c44ce44c9895612c44dc84c910b3153c29e880a8fe70c2404544c989620fdc377851109911dc640c80af0ee11bbe25888d2898b0d741af836120f2124483643f787ee12c4377442f885e1fcc1ed84c490171a3c8d346ef87ee5a3c25a87431366265409184e306be0d8409789c30a2e49244ae831510ba1b14377412f912e142c4de810709c60d6c1af9049011e04bc8d38701051e366a1fbd68f07ee2704264c4ab13710fdeb4784e306be0d841fb84c9137a4924285895d13861b1442e873d062a1bbe3d98859234e19e437744c987ee0d741b084c90fe6202c2488d99051e361a405cd9f051e362a264c80b099121be82284912075202e092854f00420d7c1b0886f04d649244e444c9885e13141ed899c898b0d6c1ae8361201e124480643f7ad1e12ec08383f7099213123f9c35d06c237442488dd689931d2c0bc84e3135642944508931133a023c96044c582f2048c043808b138224c40c28331114202b4262834b0a2d131616182db26162522249c08f19b90fdeb4784e307ed10be1ae835f06c2405c248901c87ef26740bc810707ee124c21789c087ef0f040bc81070e9614a4409880913821fc41fb4493810e24c21fbc4c9098a1c5424883f6885f0f0419892930c4602d43f9842f1016124c2624873878244b2437c35d06c2393c2488e4a9057023469647b78f6e3ae2412d5691d711ede7a182111b791e1e0b387348543044c17c4187830e14f400890e30542018c0c381e126ba022c3db8f668543061c0f2835b06ba3e120c4d0190746)) (q (ReplayFast.packedGroup 6 0x64c8a847f5825a06440c991510fe9202e34c82c090071cfcadf47f5832207240c794932b011fce08290488f1702bc90a4783910e220c18388708eef14048f247759e6240240e68ed68ebb0c2447c46f18de222b418388f88de30c1418e88b88d1b243c4be830512c119f616b85a90659162e0ca819305f20bec0b18727272905de05f8635272904b6490812d0b1624740bb91e509c613fc27388b3209624a22dac17f2af113d60c78193263504b609688f10b160c5c48e4177abba04b62c5891d031e064c27a88b302ee04b4499873f064208b42da8083125224841b09265123504b6311812c8b6b063c0c9822f045a17a4041946a89eb13d4271812d124213f4273893312521d3430386d10e1113d6375891b025a162c48e818f032621f40bd874b0a52205441c822f0bd2181cb348932825b19f4346858b123a24cc2da88b302ee0c843ae87c50f7a1e0c3d984f512520d8448d885d025a0a042d744f58b1624740bb875d0f7e20e419084f50d8645fc497412d8b1624741908177020a04b4041953e8b6b16d42c5891d05a624ba2dac933125a162c48e85b50eee4dc22dac5b50dd6246c362858b123a0c243a487bf10721dd4378468d925a19f4346477782f621f2346c58b123a24cc18d867902fe1a3445986eb12361b143ae87bf107245e43bac4fd12411d762c5891d063606540c8884705860b148d689188dd706540c982a08d1b162c48e89330636140483e89208cfb24b433e858b123a1d2443e95670f8a1dcc0c78193045a020c062467d8b1624740ca819323660c0c48d4623831e064cb1b45b58bda24822c5c1950322162cb3589188b1716d42c5891b032a24bc311825905923f32311c18505be188c944892c8c47162c48d892f04b223742da81950c7216a4a498fda8b6b162c48d830d061e24cc8ef88b282df1cec0b7458b832a064c15088b30aa214fc8d98933064e162c34785af832a063c72a8ee48b171a044974361823e0d822b2c745242914662d48518802f005c9a9454f940212c44fd454b8b26077c8ca453d8bc6509a28cc17f0c3a0cb2284c6470c9e570a283c4b5164d141691184f3acda418a278c5870aba07342da44ed8ad2156c75e4485805e121224cce3f08d23902242c75d06dd11967ce8fad07ae3e221fcc74b24290fd618d8ac087871ddc82943839baa408c0938e5e86cf3ab47a8827d1c650d860ca81930dba0c021afc17909fe5a5a1aed5172a7d0d6e18d831915950d1e52e8b07291e2cb21a1cdb91f0e0f9c7d2432d8e92481a0c3c56b0c15052e2b2836e826f3ae47de821d1ef504be0be927481671d2c1c140a78d3e1262045c4fb2991005e86983868023005c405834313260044437968f132a022c447817d10d2205c00b880b0d360d0c008886f0e86264c097854f0a7a0d84400884f0d261a0c81586bb050a11ea052c2d3290d022e00b83430116264a008c01700220d7c1b089552492265a045d0c1002e00441af836124922552010c7430a45007636991a2802f005c1a1814a802f04bc440880b00421d141a1836106be00444ad9249136a242400b88c7020e13cc18e882b1129005e1a189090042005c4dd836106be00444ad9249136a00742a5929f040e42944d083c106be0c5c7ba4087820e13cc18e87f480430d0c405812f010e249444a88851176242200bc3430022256c40587390dc2005c1b0835f249226d427886c3014e04bc1ae8513004222a44098815101220e443992fb13420c84852808b124a0cc441186170c3e10641fa89b680430d0c9294017825e2222008c0b306860044010880b014a1ce42a7853d002e1a34ae984fd118e1b1409792530a260f0c38d8137030e0d6c1af85e90bda040c4db813b0fe6405209bc4fd0d8a04bc1af8137065a17b470089b702761fcc810432d825e061e375886123a2206c8e0808a826f13f41ec86ef2961040e70c8e01209a0f846f740b38a9e14f41a180170d1a04bc2324021814a004400b82e310160d0c2a780210206231c059808b04d619f409b4103830e5a2c052834310160d741b08993132e200c4ca8d510205061e1af83610686005c2899333101602944c980b3011600842d7880b014a040e073893a81671b140bf8ffe814b005c4cf801706ba0d840818d511386202c1a189bb014a200c4e540a5802e0d0c4dd801111ae061c1b08103014a202c059832d025e0d7c99983f90e4a26bc3a185231026207c41187c70c4624d404393812c2a23ba0c3c4e32d165a22081c01710160d0c4dd8103068e272a081c80b0e86040c00b801111ae0294059832d025e5a2c1fc84e3135e148c40988230c4624d40438305030d040e00b894d0022235c052880b01660cb409783672d16138c3a183f9135e148c409881f10461f1c311810312690fe600b899f101604bc8528935114a22ec0c34367802e272c405834313760d1e40184848207021c1669342814b0d7c1b086bf0d964ccc4e5401180220c5440587390d8a0414097817925a63b2c2f480830205004600b81230686004428c80a50a9e14f41a1868d025e416c4dd40a5814a142428289ba814b267c28389928023048c00b8343025e00741ad801106be146c1e192ef0d7e1c6c0ab83f9068e0d9c052886486cf04bc29e854b06cd0fe6183834d01150d9e4408612868f202c1a1899f132605e46f041038686) (ReplayFast.packedGroup 6 0x4401144f58022154a05bc5f70bd6563405b44bf8ce2133422743fdac3a3aa21fdc7270cb50d860b2878686bb529c760412f8a7604ba195c17b0689022e0bc808a82df0c4c0b7430985ae1462167c69d059d04860c2812085d300dc42242e78642588a152c7332b910a8e3689204854305fc88e40e58aa2039212cc74b2a5908f6315962e847715a4787423582f655420aac011047203a48e2414d8e7e372a097c54329c104b616186b081cb1a8c88b409d860654e200dd1f9238d003e0748193003604bc94c809d0036003c07295dd251623f48f284e3028903960968623013b003c09691df031e064c072822f0bd208b400d80e903223cf478c823d013a22742da8886813b05f40c8801b1e32064c79e8361010602743a3874b12f90276074823b025e0ba411e82e700360cc4151814d12fa02744a1414da4ea03a2072c01b06c2053409780e9066206540c8819310f2243c47e80ad0c3e05ec3a492191e7a3c643de82e705d21d84151882301ca202c47a414d825e006c0748193253104be0ca8193025a46cc09788f90036577427a412f831e064c1178195032604b48d9800f1106006c07485e90c0e25848ef861f2b56253a00dc155060605340aa812f00360c2c47e415582aa06540c9812d236604bc4a7801b062e23e20bbcdad041e364a0aac12f2516003a097c00f025a477c097414d825a477c007412f825e0c0c0978195032604b48d980e9110625840bd861f062e23e40bb955105a6258a097c195032604b48d980e9031e253c443897d061623f4a9f822f010617a43a3812e801f0d74007401b8c4604b2007c00f032a064c09691b301d2064400d88f9115a04140bc814d06c23c64174823d0476096447a809d24d623f20a6c195032604b48d9814c813b03a4198819503221d2c90987c50f7a05541508822803706540c9812d23660534aaa84f4801f04b4935800f032a064c09691b306ba23f43788f3c801f08d41068195032604b48d9801b001e02741958dac846b08340ca8193025a46cc00d800f013a08d4438814d032636bc04888be846b0c4427a412d825a08340c781932c1e55720bbc7c3107a1f143b980e9031e064caa58177279104b6096819503260c2411a891507f60a9419082f9022622b21fdc5510a7e0ff211ac309046a15440ca818f0a7e534a11ac5510a7e0fec11a88d506320ff61fe868f1f0508d6a9f80830dd6259c181823487f70c6c1fd873f0586063c0c9822f0bd20ff425f86c50dda218c3e3833e897f54fc375808301d2490444143fd832a063c7e943fb85860c6c1fd818f032608bc0ca8fd328e21efc41c873f0bd2372c1fe86ec87f70c6c2a8853f0d1e0fec46843fd832a064c35f86c505f6254a184c309025a26242a8853f13061a3c1fdc6811f050d860ca8f50861304b447e812d13120c24187894e861354fc3759516854b1d7447e42a18d3252b211ac74b01d24904451421380564e2a096d62b025905de2f48083046904b609682130aa214fc15094930d1e05dc47688eb0d020c242d741778a7e15443478195031e05dc4ea8d6b13a105de0748195031e064470e95870d0258c41fd8946825b03a40c7853f0a9a064c096860d2aba245443c890f02fa457c8f192fd26ae138c456890d030604540a0412d8ea204b41b088d8825b04b40bb42a1832a0644b35412d825a03a40ca818f003606440c9800f05420bec17c809d0e4a058446482c1054a23b40d6894a854b03a41528329035a22d21fdc1ad1d390d860748551032a063c29f8191122a06141a789110d1e0b6c34088f5035a3cac79b82771d410cae45c808d11050a960ca819311b20ca418982a4861306540c9830f064e0a9647182a1114d084e3a891d106b905de106801b001e4a2c04e84f4829b053447c832311710536185830d115904b6096830f064a23e2096c9150616259a074c0e9025a05dc415842281d31fd409680e902ee06540c8819326d6454412688750e5a185c38f8727113a02a40b19301060248e44418747031e064c443817f029a21e41828f411d6a084cabc414d910e05fc441887f029a0cbc0ca819103263f547a682a51e65053644388831122063c0c98783061254fc11788a304ba2234912814d113103a63fa812d032a06440c9936b049a1cb4393816326020c0407488e306c2237a074c12d01d24dac39693010e3e0cac91c8938865704b49b58191032603a419581950e4e09340b18301129e0d8612c8f52865751dc9b540e982fa04b40bb819103260d84074832b242633b49b5824d0e5a185c0549301108e24f2195c361032a064c7a982e51e8103a6171874b067605dc0c781930b1620ac0748309060e1a344e888cd2a7e08bc9b5825d1332185c912814d138903a6057817d0322064c9b5824d0e5a185c393816302d24c044a180e9059a2732074c74b06564d0ca4287c509c61fdc1fe83fb06fa0efc25384df137e271434f80e9097d0d860968361032a06440c9936b22a2093439394df12c1162e0bb8191032645444d3436182fa05dc0ca858b23ca484c676895706c2269427584e911864c5c4d6458b82ee063c0c9858b12ae216447c953f045e020c2f492b090b3063c0c988592562085c10e8ea690b3063c0c9821504363a9a423c32f032a06440c9874902f63d4c7a08f1f054b0b9c151c2e905460a948c4482b8322))) (q (q (ReplayFast.packedGroup 6 0xfe39487f9199e077401f827f199a34540528d11019e120c66283a70ab63274017845906de1f2c3ab851d198e148428f8568819f1ca43fc8731197619ac0ee8c9d04fe00fc0528d111a52033c6668ccf08b2147c29088e30ad34f441d88cca83bb1ca40ee88d1199d07760ee87f9014a344439488d7198220a438088d309061144290943104fe238c016828f1a86350469f83a10a3a15a434b48e3999a331c66a8cc5074214742b088e1805e1a5a0eecd250e52235c66081dd19c232c246bc7f9014a3444469848308a21484a188d250e5209fc3988c971956329c6548ca1194a0e84018856906de1f2c3ab851d03ba3262469c7f90ada1ca4398931519823282468cd45051e32aa3fcc7290ff2335c6a3828f195d07760ee85931a7109fe0528d110852507c13f4847853e099a394c7f90e5234923fccc9d052633da398c73104f23272398cd25194609f43988cb681a70e94069473199460a04394d2df1a31033e05280ce8e4300240e146b389563092069c4910a3a4ea406945338a6643fa28ec491222109fe28e851f04fe4f6c4698ca88cc712dc2588c4a888f169c2d58a64883b156c017837087ab05fc258869b108d059e2588c7a82bf206430a88a2814b138c0af81670282029420e851d136212c486540a5814a0f54394872109c61c243038521084635a21eac41d09c6057c0b3851d028223721c0d509153502962718167070223c447588f1014a235c20e872102be14743318abb14b61fe425883d501660d3454d43d5883a1acc16b8a9a8703235c47187310a3a107446f88d109c61484479838111de331422388e1199a4f541ea914308b633546598c8704322de2223c51f0a3a4fb4223961a91df057c0b3916b027d0e06468841d09c61ca4390851d27e2466c4778cc90e064f7c6668381192d23ce47984e516fa066458f48f396f2066458e48f191c61cc446b48ef82be059c8e6813e8e63018c39887210a42107c91a8d3a91d7487c47588ed8066342403248eb89c6059c90f851d11ae1cc4390851f1a5e464c8ed83b70cb523a660784e91829239e59284e9163d2396009806491c70b0c69246b3883a492c0b6c2d514b5029620e851d09d61acc0b68c0f18ca12c428e80a516f905b628e841d09d62df435988d702da057c9258c65163e12c40cc8ccf28720402470c51d199a33149dd8cc891bf237c27c84e518cd237e62f84e918b1237646a8ac109d22aea46bd4191a0d2356275850118cd234e6ba829519990e0625e845f18b109fe1c08caf192e09fc6504381870234cc13e8cd691a3107428e877d8efa13ecaac477d9576139455b454d8a9214ec307441d8a42153446888d3083a1df46af441d91a2153429083df07ae235c20e88dd11a9235e1eb88d323b60eec6a548d391a2153468183d711a650646a548d38a9a234c46b93fd1aad235e29088de91a7234c4688d030a9a148446b88df876e107246bc3df1a2a323ca1191cd073e11446b488df1ade1ab446b8d6727da32741408d2691af147c28e88d691bf00fc64e93ff1ace12f40688491230e444246bc4bd18f9234e46988d18a3a14849ea88d10799234e2a6941911a91536469854d0a4214741e68d0291a7148428e854d079a0f7c1ee83d711ae237c470864d11a6453c6a948e18e621c8432c88dd91ba352a46fc8d707ae0f7c39887210caa148446e841f1a9523762909423083e323a46bc8d707ae0edc67d48d787ae1cc439088dd1a95153639887210a9a235c46f83df07ae352c64788dd2845237e2a685d911ae357a46ec3b90cb5235e2a685d911ae340a46dc0091a11235eb1988d691b313f45d848d787ae33ea2a6c72111a2234c46a854d11ae35941eb8d5291af0f8c1ee8d4891ab35b41ee8d5e8a9b14e42a6854921b6202a469c8d3192a0f7c6b248d387d20f7464648d18a72150428e852127ee450c1e7801322a62344271815f02ce04fc4698d7b195a35cc64a8d590922049c33148d387d24fe464748d191a2354c1f48c8a91a30f8c1f28c94919f12d484d48cd89fa219a465c6350a420ce4a3748c9aa26162c3c186590b721baa463c74d2599230e2f58844917f01ec07f945c905315b468f45318d5a0e9c1b487d10f9a20a43ac85309177444c92448b9811a4c3a45ac3e91f2122ce27e91e4915b1cec2f6937291531d2490a48a5811e553a451c17d018d22863a38640913b0f4c20c449389fe124a44dc435094522660568784912b391c717827f1c35224689c95c0911f10f4243488d80a635f2444c08f2261221e08f86dd26b6112c17e488589fa4552196c2d302f60cb2441c08d247d22063ae813e90ff01fc2f2820690fb044c0a0487ba7420f4c2f0870890f302f40114877863a479243ac17d1bc121ce286928490e3026c04c80f890df041c0bc961e90db00ec050479989fa59f22a2c7990a89218e3348481231521662ca95b690970c948bf484785a655049b84011802254aa422c01125e11b5600886d490570044af9480b802239ca3fac0112bfd1e1e00890948f070044b064761802256c23aec01125491bc600895988ddb0044acf46eb8022491a35fc01125511ac60088ce28d1b00449b2462380224b922f5c0111bf916d60088af88b5f00448e5458b802246ba2a9c01110d91546008884a8a33004489b40f7802203da076c01101d903e600880f88047) (ReplayFast.packedGroup 6 0x6445e549ad935a1cd2154c17f096e0aa25c7cb8f298a2da2154c31b0551338e3a6870899c319a406f4cd783221c94353886a99ab0b541688b66999f485c1704ccd9c3607347144ccb8b7613d2664c31516a9331e47b938696db2db425984b516e5331653f8321173133061838d2099771b4c5e24cb78da21cd25f2cb75064229c25c7c31b06322a0219fc745067d2e165c28be509562e3a5c2cb85171132ce353859e91af063446b4be5896a2e162588b8496db2db425b8b8886232f941888a9e99632c642808a588e5705943954a6189ce13fc5304caf88963eda656c11d02361b7a655c33701ee008c0b880d9058132a63fa95f4958b1404555477d958a1df2653cca714b613dc52e4ca789f653b261acc35096230ea652c9012bb613d2651c02f1afd3286352859e993b18acab64c999b52364a64bceb51c7632561448f64991f3e547c483a11f55316619a81708ca71c743294b1b81ae122a574c0f901ee3162120cb0516360904574421d9eba3aac10e8f6c991b15e41bc4c8b8346068429c800b07a10bde19b80fb0d5205c417b873499130e6490b4c87987a2aa42808c7da3ca2fea637cdb31eda08847ae4c6798964a52632cf3f1f2112fe25f848a98b3163c3554bef841a2fbc5f083131829312e18e832906222faa5fbc51109192f2e0dc8b30978b1d343824215842a3d125cece33052a3e0a5bed2e71f6d083e75a820f1e812dbe18b8323064a2a9a0bbd31b02ee086c10a8ea2966317f430185191371215e42b8ead1b6a087c7c04b2790ce302a57cc0b317f52b3e3539242959b05a496a42b582d20ad41294ac38066019255dc4272639060e0c193c4949b179c27a49e18872128a4ebc39101ea38224ead4c10a2d274e47991328db715c48a246d78e821af2180c3010dae1b6a4e8c56d11ee1a3a4e7c0750831273647b88f90915272e1eb907e9393327c06b49c7acaa43ea4d7c5912bb5234619a873511a226ba0b5c72f02d6129a4e0c74d13821cd24e2c74d0ca91a562b985090d29270e47b9302938321641cd86a10b5d26fe603868118090fee38d83fa8407080c102800b0a7243624dec8f722d900fe01f839a8ff323dc34985370d55141e28387f880a301440df49bb85661cd24dcc6a70e6925be009896e936f4bb421149b588ea116a4d9c45b08f241924d8c5d7135f1b5c27a496f801225ba4d6c2eb0d4a13d24d5c15106bd26a634e82c913b924a671189291d923c224d3c549041126964d28ee7074a3bb24d2c3a707423bd24d1c17d10ea1c4c8a649a1a47a0c0436dc6db09e9267e99b90a6933b23e406b918a933731ec2808ac88d4f1a9c35184f493331b544cbc7f509bd26562f0873493270e9c99a4991a22643e21d1cf051dd60e8c779498f8bb613d24c6d63b0a7245124c5cbc50592301224fc6f10e11014e029849e931301dc06049878e461ccc32a49839306404c1d2900c93070e841d3901a92ff184c36684f492fb024c04889e092f7023454c497980c645ba4bbc90d120e184a4b3c1810f0d1c462cd871092c7259c4b149758356063447782b9121a13d24b9c0ed02e125be00a876092a725ac4a98a9892d70c7c18e8ab292d304ec09c817092cb259418f831d1595259e18f965c92cb30841948a9e92c7277c1948a2e92c315cca6b495f8302438249ac6030e9a142437a893492a316144a8426384c613d24aec6fb11ed256e20c84228b6b003c2da4959807650824abc8f709e925560ed923292a70ca460349518ab64f0a4a7c0ff01fa23ea4a6c0ff01fa05c24a5c2951bb9252689f88bf80ee22fa2dac5b505fd251e47d80a0926b235c27a44c78eba05c224ac6e30dd23e0a0a7c817102620144048495092e1c4c0a784c687fb24d41fe494582c605a406f494385120a34760494181da1de249fc057030224f63ae81408403097c100802292771fd426e4939a546249a49bc71d0e5a1962395c72b09bd24d614a8e5492674ce47b642119b763ad41088f40926323bc134492fab220d12496d147243a4f6a495c28f0522391a494ce23052a09f47f0427192520a241388e4c9253396413e8fce924f52ec5b984b116dd249628084e9155d248e06b80229243046c08b8022893f127c967491fa9ce42ca079c0f301bd247619b80ef02e1246ea3082d717952466078810080a3014402681708c5b058c8a090c50c5a105a48bc0dd0cea4412239c55921ad1176019820d2841116e48b845b1d1211cc735445b88b6117473a49179d0a3a5248ac0bf26d1244e03d8170911b060c8e9403f807e223242cc03f10b122fe01f88be8a1300fc2844911807e575a487c03f2969243601f9660921700fcb374909807e368a483c03f2ce1241601f94e8835f00fc0d74449807e1122480c03f2b9523fe01f8d4c91fb00fcad748fb807e53ba47cc03f2b9923de01f95c291eb00fc90048f3807e479a478c03f221123be01f928c91d700fc99040d7807e035a471c03f251d237601f919e90b700fc42d48d7807e4642435c03f10d5234e01f90f491a300fc88c4735807e1cd20b8c03f02e11fe65988b2a8e630454287921e8e532b3c46e46978a8619b4160950b246515a602481df2459148601b8575275d147e1d286ad0ab212440028c6288b312bc637427f8f1e1d6464441dd844a45aa067c5430d2502962419384807f00fc67b828f1939)) (q (ReplayFast.packedGroup 6 0x2f8a33fc67f26a13bde07892172bb6071277ac08f10992b5e57182c915ad3bce2718866807f164401f4eeb85a20b546024b5385aa0b1c5a94ee7817a48b21cbd1e516c10e5647984f4857f4d641ca83970b320afa772c0930122276212ac635017e095276cc48b091a126c9834ed585223f92251d223094343c43b284a10946166ca2f4ecd81b20bfa765c0d504d53a66a29940688271044209872d25fd351e358841089ab1354244435b86b6351a229ce99180e0c9c54c43f7a16a114c23583f695a315245684ec9987a2fec1908aa89d330c6c18c8ab29cbf301c2748c029b5706f42cf4d51892215125c5cfd504fa397a1efcd511d320f7a5b1cee11b56073481a43f587ea30541938a9a87eb0c641fa496592ca2e2c5b1832114ed3ade2f589069d4f1bec37a89b89d4318d4a824e9987ca3a626d2c1611b49133e24684cf0915268608b89a09d133a242444e9d8a6e475a74ace3b05263eca739c7891c6934ee7398e1a81ab035469d49b39c663e0c1408f50934b189c2cf445f8e4a3a5a22dc9b308b611dc22f43a3934a0e8a747ccc305e208b2746cadb16e616a45b8460d8ae6243437a860c9d17122c24684db09964fd2744c33701ee32140b8810f0a2d316606c80d518b2099a4a1c9431d5638c414a8f6e9bcf379c9868b210b4e2c8a60dcc1b1f81133e267844e9c1326541e94dc3851e3822021c043036101067588eb700823aa20d8c587036122d66e18db7116a3e326e1ce8907c60f946e14e899f860f9c6df4e0984fa3d421a1ce0906853a164a481769d073ab43c48f709d033d9c7af8e7d88de38c265bc74f196d39eeb26848c932b17744ca4e7784c20b023e4d4f50f9139d671b8f9b05263dca6f7cdef005e00ac6c04de38a6a54321efcde307be410a4a1c9431c360a2c7234e7385263b0244ac8951d79396672c8eb49cdf0a5471d4e6d839a3ca2735c3a71f5d396e35f94bf19852e765ce8eac8bbf104c208931d02b605a42ef49d593aa122a72cce3b052a3eca72ac1cd1c5209f478a48959c860a547e443fd87fa2252652d21b194937e66fc8fae805b00c40164e4f89fe2aca725cbe516bd38ae1ff93ad2801388e0b589ac93730cdc4dc4e05a04638140928e7c9c3b581c9d54e099c124a5c6e147c98f921cd2704c3d91c113866b3d931c9c1b38340928e8a9c17462c7db4e0987c236da701cf8b1b7a0f9c7de4db983f236e2700d1f923021c326c2c4fb09f22aca651c02b194500b6014802d1b0937fe0898d089bfb3d3c75f4dfb8a961d941de446988d212642388fc49bf33c7c7ca8f5301a63ea26fbcf231f82073475d4dd3aae25622568c53b0c1916b66e98f8e888f111c56885ad14c504b609695491ed61ab47b74df58e3a0d326f9c6b1082d37c62f582529bdf36dc0138e348437370475e821b1efd379e5888c3b0b5230e26f2c1bb0c45377e2d48f6a9baf2af42d48abe9bab3d4c7d982811c75374e78d81cd1d5d374662e8b1d0b52316a6e5c3c302ee29ca6e3c5372bd536e60de84f49b631524b12401b9dfa167400d4caf88a232ba6d7ce431d7a09f47ab4da9855e23bc6c34da78ab6503c1b74b5782622d5a6d2c159027908060c9820091070c74441486f89d621ba5c7c0ef29c900161d280048f0f003c3c34a6d862e29b25b7cb6f171d335e38e8cd68d2f19d434b48d589fe2352447c50d111d21169b58844825f15240974553801e154a4c6c2251319233e3a188ce9b4700c49a24d9f875a47d26cec3b32bf5366630185fd001e13d246bc1ab11ad36462ec84da800b1564002476b84321daa379c7390de5213610f884c9b170c3c97946bf832a1afa6c3c605001e1bac2c5859e87b73e247ce83db1b7535fe87d81bd24c535f66628b669af73abc7c8821f1b6d2dee5c084b116f535e67fa8ffc9aef008c131c11704c535d60c091a5128135ce9e693da949b003c5264d6fac8e304a6b6cf81051e39126b5ce3f1d7235a614a8fbe9acf122c246850d089d35967c98eaf052a38d26b1c033013e239600588e499c319ac6704d5f8daa234a68acd1506320c9ca7d8c2e9aa72a5c6a94d59982a140454d4d578e861cf46174d53a6da301a1f5c3eb2a3a14a26a8d0711c0a0f6c82749b5936a0b4c1688b22936b2c1416a8c1288bf117c4da90589a9b36ec7c483e71f610f3e1e683cf0a82352e00981c29a933b4c3c48fec9a8f30841938a9e9a8b146c28b84cf0915262e4c582c529fd2f566a28bd51826448455f4d4585a60b245e34d4391f212926a0c57927f134fe1ec8ff684c7003c13182fe995332a40b84d3b81b205c269cca5916320c845814d339e32073c7bf4d2d8a0230f2694c0f125461cbc6524d278e721a0435c4d259ac208da690c68b0b1534667668c05096a2ffa131c1fd04c60bf204ec09d26bd345668a84b729ee2a9268acaad09622ac2688c0f9094929362c58a4c9a1713e460a4d0389fa340a684c07b041503d600f80f4936741944d991bd08b51c66991871889670bcc116445995e612cc25b8458897f12fc2464ac18a36133424547198e3213e427d8ac09a0f13f427f8aa69a071cf48f694b08ddf1cf43774c939ac6324a377c6ef0a5133ee27e84f7184133de5af82d316e52d365b98b5f059a2d322d7c6f10e690bae301874d0b5e14641754c8999124d62676d2c503d12f2e3a681ab031a) (q (ReplayFast.packedGroup 6 0x1ccc31a825d01fa03fc93588fb013e09342328308849b003c01981db00ae09343ae83ed0e023a5237fcaf30b2a1cb41c586010c120b0c1c8926b2546003c21388e50dfe2be21c8c20d084e3eac7c48391164f11bc71d46ff8dfe3eaa579c00f0b2a1ccc396838b0c120ef421184090c6a100431886b101fa018c07f926b00be016495181710fea1d74a9789550b2a1ccc39682c3089204bc5ed44498a2a11243be8fb5164d275e37c88e193720b82232c46507b61c041158e58861330e461d8bfb16220c2461845958b2a1804304820d001e109c7d58f891f5e38ec237839111ca379c37f822b1d6a0a3c7bb46ff9f0e0f6c38086ff25ce36445794595801e0e2c1de842307e603f407f805f00b216544cd818d19f233f46898d0d1936156c1c2846f11c11656007838b077a108c031805901fe017c07e8a8b083202a40b180b910f24f6402c805f24d603fc00786010c120b0c205808319d6050427187010df21bfc28895651ad6388c52180c50c2a1f0c8f0840f8f0a3072205c22d19861b4c7e782fc87170e2c025820d084e3ebc207840b0b2a01946f3803307b516560e481e11f3637ec232440f884e34147c4800f00961804304820d1fde3eac7d68467072201946f380331f0d0e460e481e11e990e2e3048601001e0e2c5f185950e661cb41d8804b01fa03fc02f839129e2027c4eb875d081e536a1c8c6090c020e2c031805f1d42003c5f185950e661c9c02588bf072235dca7c4ea1a7b208b21c8c72d1d4207dc07a839087170ec4682800f0762012c07e80ff00be0e2c11588fb013e1d740a08dfb8e0239621c5c06300be18243008dfb0762012c9ec800f0c021824106838b1fea56047c38f9a9bf7003c1d881db1bf63a9c89a8e589ccf1bec7334ff58df21bfc4d6885929b50e2e116838b25da14647f590e5017221e41318cc29fe30ec42134fef8df21bfc4d6885927313fb69d18553a3f2154c1cc853728c52e7e1838b9e917722ec1334d89825204ac6c449d38dea274a7f5c00f276a01fc6bb4b27a4f62c9a726c6f50df623f2316c4170c5a0fb2207c40f02e12e2e5c5828f04ee39327f0ce5120663a4413c8fe09fcf05541264fd782f214aa291cb3f0a0229920afc15f0a453946728829305023f5a728ce5104f6398258dcb1b1acd3f763a186ba9fb72c8c2498aec9fab452c1294fd3a3f24eac3864fcf8d7e0b8262bcc5d0962315a6e1c0990136008a6acc2791b863aa2683cd071ab129561818a54955f139c27f8aae9f9b1a9c5ed4553a3f20e642a995a904990be61ad809d05f2116a7d2c1452b060d6c4d94fa19b261e246db4f9b9d6a51b47c44f978a22051274ace951eed3e1e7d695851b7539de0b1815b027916262c48e769eab5144889848a9e9f05541284f4d8f123ad2798d1770e5e3cc273bc553049a05a473b815495f330d457c42f585620acc17a836102e13d161998335013938861be8cda952f09e4710409da52a2a5c04e45979dfa06fc2cb804d08313d0e8898486995321e420c4c818e861cf43a38c8090f302e443c4c7f95360c345f04a8f86062a3a5eec6b119412bce6548af297b7566c170469f97b62f7434f8c7e9e8355cc9e94ca187263282008c8d70021346e2698d1a943b289c4f2830714393cfe47991968ce719cc98f42f582e20bd476540f781ee0b022b3c23b0ace15748344f3d802a4b6a79dd59318420c0c5fa4f33a1e20b82798c0f1094a3c8638e8f2085f34f347cc82fb05f219c4a3d4f2b8b5218f2791c5a92251342e27b8d0a9e431c9439689ac9e073e649e691469dbf023c0624ec99f32424c8a3468d8ae618043468ea69ccf1a2437a88590021061eab881869b43122c88983fc995345dc638c7250e5a1cbc4d64c598bb257d25b1cc5904d12a2e19c84230e1a266e2ec840319511fb665783fc82cf0ff46578a8b0fda141c0b383272b0e2d8c340899a95172b245638a8b150e27943d28a5c82cf059c63847ed8fda398476f829520651fb63f68da102563c0a643cec9190d3356510830713cd32e666a967897b304ec09c890e84df09bc1418cb8916f22dc32b42c59cce0b4c1628bd89ccf2f241648c1e916f22dc20f4e4b97f60b4c61d4e49a0c62bba51fce4b147d22e60be88b892f747944bd42758d9621ba139c273051a09d472442739cce09cc7ee4b538a321c123eec6a720c514b63ee852c922701dc4894ad796a62b5a6f4c7d91bd134f62a08d3c9c97023455f497d9b660f947b4495392a6392a3ecc97d0fb13c6eb05839b002602f4b0890e4893f003c24f4f15815a220a789c74524813c3e2c586589a37100c0b84cbd997a09dc68d497b92f6288a2f1c2f30bc53b967728a5b011a27d2784cf831f021b8c7be49cf80de273a783c07907a53c1603c817094a3257437a88591b3107b652881ed14a9350e537808f14092fbe5f790849a7f3c146a183e31a7d3c167f8900707ae3fea775cafb061e2c3a681c5f30d8a340a76cc6890d1613d224ec48b093a3b626a1cfef07ba3faa525c8fb013d26be48e8aee905726bc27a882b1a85290e5258a429bcb18ac6f2477f8efe3ef258bceeb16060b4c58b4a4b896a12ac5254d799af23fb22d5c5ab17293ba67748ae091c738b447191809e033c04049809113c93c0655b808d1479178e2f186de857f0e6415f4efb81e226b4652872d2c06) (ReplayFast.packedGroup 6 0x6c6cf847d01be09841578d8680370ef4aa295fd0036175236fc00f0c0a17fc35383370452193c323864d08360edc1d887351b522f644e6916513621b7a204c00f00be01644b343eb82fa0faa17cc0ad0fd103ce04d80990eba008c21f80f281eb32f414b927300c617fc302820d001e017c02c91351afe36841148c9f05f20b8407e80ff0d4e23ec52580230eba050428993cd01ea16dc6af40f5873e0ef407a801b2aca3cec20442f99b4208a414b9273001e0d7417c4da19afe0a5c031805900be362407f87870a36560c1e18f87156d36263029135128535fe14b806324e6003c6bf42f98a360be26bfc5ff0c0a191c32783b10c9a44d44a182e10ace1a9c6d483fc85f30be438c8f7c9a6706545674c7598ea237a4c4c245131132f62ba805f06f532de03c8df29543139c5504ca18d121bd437d801098eb139c27e8c7492930cdc4a4491f8bfa247a638cc71285909be1378cbc97d70ec47154b5d801e37c24d0c01f13412cc65f58b5c854b013415246318c623282560c333196d263e39f95bc8327064c4c749758da22b023fcc71d0ff125263a68b30926b4e444a4491f832224d243dc39f123d06560ca897486ab01d443d40b186aa02c25f2cd331eb92a4e6bf935892d725ac5f2499f8586267a49ec05912792a362758b36860b0c14549430b864629b41858a8c97d70c5c185832517d535de1348ecd04cd0e0e1c18e0498b329bc53e82a113b5241e0478a0c8a63156423685308b13176ca68926084db34bc051929f04d9083e1078f7688170a5c308926b052e018c91389430b12102c051856705c2250c1fe82af1ad60a5c62c952525da3a145c24589852e18442a68063244e0ff44a18c591aee15d43078e872772176406c83370566549448385889aef0ff4245848d1b4255142859525089d248e4918f2881b309a413380d9230531662118e5897ef594c43f46ffa1863b2a305cc591e0a5842205c297081634bc2a686110302182c5fb8d7723be1bfa5acc0fd19551bfe98b89b30dfe2d626bbd38d0302327c697854d04d203bc655c05f128d1bfeac18fb70a1e1132305c86d239a0444288814088170a5c0c0854d1cee3694840890904d6018c91383fc84a317ac1284297852e1bfc655816708160b7c16d81a70aea182c2ed85d7263e36c413383b71ae1351e8408d1380be33f602c80229987018c9ec4c718e3a31c2143ccc31dfe0a1c1458edc86bb017c6ba429799fa4f6437f8cab02ce15d414b860b2a62176c1168ceb00760d7472c4caba6ba32aa37fccab0dfe578267ed62b1957018c9ec8caa99ab13fcb4a4cc39dfe3b547694cab8816250a654c17d2965256e4d882fe850b0a144ad427384e6395a61cc26904ce33acb4c426384d2098c13342859516391c1428f8295170a1c1468e3292b73d747b782931c6124b606a82648dff49ac2054589925a1222290c3370566243224cd31f29a911de9f4816688d311a424c8fbf08ee3ee2126c24d084d102e2908167034e102a209c01901be10f41e9440b82ce15d401b837b27d2016407f80fd0a42367c9fd895b001e0b842b3840b045a162452588fb10e61d7401193a1121e104c1308d46881714840b393e90aea00dc07f837b0ace0b8402c895b001e08a42ed88bf0c1617543538cab0046058c06e82610dfe102a4dbca4b0459260e0928dc492b714840b381a705c20abc9fd8d7092ab29942588a5e8b2f1d9438685968a4314840b349239c520a5474d46ff9d6e12221c1cd89070518de9bf816686bb003c1d58ca908450a9612281be825704ac6e041b5836a188a126c3ab12b5071e31181c6830f3354516416782ce079c126926b030d093600781670ad6079c12682a505c256b475391d8849b059c1268d610c6d09360b38d61077639620b3c24d1bc60d740b393d90c6f109c72c45d59f9a0b822b3c33705c106264c1818920211386882854325b510268fe8e8286bb0d741268de286bb1bfc7c2816703c20724126820d05ba0ff46b295651eaa1e241ae423b8ace08ec77885591dd9059e0b3871f239e1022232c00f117e26244914449801e008c45f8fe68813059c2ea87330e4e1cb400786ff049a0b0c5e18db12a1a13842328fe912aa03f407f805900be4a8c24683bd22c61024a4481710eba597c22444e1849a059c2ea950d1786003c37f80fd01fe016402f83bd09c2119431b44e18e6610240b8875d1a89119637f83bd00be016407f80fd001e2a2a225c879082d059e57c805f00c6016407f80fd0dfe0ef41268bc3001e119419982db239e108c54581c50e3a1c6c8bd899b0832058c6d893031b420ff4225826709c20bfc2898229028a059a232c24d1b624c0c02f806300b203fc07e86ff077a2f0c1cf82e1242e0ff496d8caf136e1194245914727b61afc9e64465a2ce0cdc00784651aca23ec04f80230246033412f84851e7638ca231cc391c763ea42318f8898733e241a88eb498630cd41324be383ee3f9a579c04b0762394a37fc04b049a1bfc57993031d3a1a4421b839a95e72bcc57cc57728192bce7f88e588dff09346f180631fe24f6472c45959c863f241408f5688cb08b472d83fc87db310c2d48c44872333e468683a71a250936126839f0717109c184cfab1cd63e22126c6ff04562bcc2ca872d0716109c12683912ada4a8cac094eb1f55093621382290066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d34245800f0cae196488685b70b7618942b492630c021752079c0f307a20b8490b81a9068e0ecc32b40f381e60d1c0d484cd03460f4417080ef091618e432b89370b6e10ec0d183fd27b6451c93181ff279910ee24584510ad20b04aa2812f27b639ec21d8d67014510ee42b89e920a22dea079c00f068e06a424583d105c203bc2c5871f0cae16ec49b848d08ca49a40dd914717b6207411b822f1b7210ec0798516903b06a41a38d610cad11960d483470cae0cdc2458d61045e0ecc1a386570b7616dcace805900be03fc2328feb2d19162e32b85bb05c2196488686970b150f460d48347001e0f42266c5bb09990f46246928b103a195c31286270b760f4427a4601aa3220720d4c1a9068e0eec0dec74d2b421c120d4c48b24e606f44878a0b1a5e261c227853b03521802505c48d121e102428b498780c60ec4667490f891a138c2459273037a39ec21a850d068e0b0c0518a1f16de3dea266d16f0afd10fe88a82b32c0d06f60de8347077656848d141bd87760d1c939848d09c6122c20d845105860e7cad09361130e282c041890f0246143404c809b027204ec8a18a410c564754aa190bd0c461cdc8a380cd087210fc06b80a900c606f4266837f290a28a451644cd86fe286c18184cd1441286e50d830f145d06f61708bdb037a262452685551ca2417c2428e909483123400780ed00b22f62487ca0b24e61234487862b211a442a487cd4500c64e7c1a3898708360b8407780ff121d282e204834724e6122c24684e308a20b0c28b964f086a282c50fc34310ce35ba505c347041a18e44f4cdef1f3e3ef494d8f8a93af03fc07e8033149527567c48b271f5513b62768eaf0aba3e3a4e9c019087234424c8d21713210d1e0318346936f1c04205492392461ed444a49ab814604ec4a349458c0617f46598948927709dc717493583664bb2498d5450d1923a667d8d0b181522ee47484fd12751a3661889308a2722ec2894347928a1a34380801b258e0d1c49a468d86e60d1e1a3800f128a15cc346872d0c52189c322858b0cd245dca6d468d928a0d1c00d800f0d1a25d62b994290d1d25161a3801b244e3962346c74d0cb616dc4a49656877b2e146b540b5815a02d45054347877a1a34380801b068e4b1c49ac01b0a9a15cc00d800f1b8e18049dc95ed24f605146e5468d868e102a1dec01b0c220d1e1ae800f0c8e0d1c2fe8603077a3a9c17043bd868e180c2fe864d0c8e0d7400d800f077a0ec4913860105c225243538dab12690ef61a386030bfa191c327835d001e275a1a3c01b28524c0c326835d0586006c0078945091a1a3491380ff00b2017c1d88601242e22047d282af195e0ef42838346926b0514913848d126a560c1e1817714ed251634683370036489c323864f01fe016402f86010f0e145c4ba87350d270acc1fe468d86ba0b82300c0ff193e2d621dec48d0e3237da1b9c01b0c210d76939801b24d61842123cd330fb908a64d5904881eb4be407a8c6a82bb140427f8a408213278c27e89e88037018c1238cbd0212006c123800f02ba15cc114801119421a241b9848119860d745ae88c318722512123c00f003604240ae857304520044af083390c0e091c3498aef12ba18d42118f64848f042400d800f0dea1bec114860706723cfc6508e6725da108c1de415d80c6003c00d81090452595c300860702ce15cc75386a70d1a03bc98a824702b908a6007801b021208a40088063136d004637d86f50c0215cc56787dd0cd600424dbccc3021249ac11489b195de259e75587219eba0a3c718422980c60424303816724d6006c37d86010ae6003c1149657053e0cdc4e98967262a1a4c1bd85d50a861c824b3c10900360e7c0078ca10902399c1db8f1f1f523e54ac08d511f550a5e75a8f77051e38ea114c1a702cd034e78c80d31ee505768e6919b045904260848de30035042608486910035042608483490036003c4b382970b7e16dc32586450dd623dc0b2815d2c4e08a214bc063001e17fc4b383730036120424181092606199c14b85731a3e3a74228834906ba2b3c6cf872915de46547f99003200240147e880d31e5d259e031800f003604244b385b70c961914375937d11ed259e007801b0212016422883490bfe15cc106839f26063a7468f9379159e2bbc0e28f5d17a2352413785088213018c084493b91d2139c614410980361a44007801b02124a2c2b993031a3e0b840c0805f00b203cc3c34109803624ec02f805901fa49cc2ff8573001e4c0c74e8d1f0baa0b843348667038632744dc92690c46027408485170e523b84731827d1fb124ee96f801a8fd313f427f8a668037006c303840a8dbf0d7c0a894dc8bbf05ec86344cd8962287a1e8c9d50a350a5e26e893b09b201f496183d080370a5c939801a81eb4be427f8ad2803703d414b860500c6006c02f8059226a1b7c07e80ff05c20cdc4db82e1066e03fc07e8605001e22fc01184cd27f6367c3f491db001e18142ff82e10d4e0fec2ef8d8704c217522efc337055e177a3f4c16301b63a222efc17108260bf42ef8988899b538c2458d910a2e1334b2546df852e018c6c44229866e3d145778d348037018c07a8297001e1024114809b01320164439835d030203b43ae802305c2050419b86df003616dc8ed864b0c8a2734375401b801e18142ff82e10d4e) (ReplayFast.packedGroup 6 0x1c2c391929d0e1215b4478885b0a321bb48d8859116ba06043ee93f302822bbc0b18361083e09c476949f7813225024abc0cf0af6255a109c8370425276e014939d171525769c588370f4d1c163a891d4866b109c38285fd2346107c007927312ba1cbc686830b124e2c9c49c430b866a0c2c67a495d884e1c1420f8629001e17f48d189b912621c1c285848b089e003486c83fc92970b6c0c28b62920f241c5bc492382ee22be1e1810a8f6f1edc44b445b88a2462c22d440b8e5a59b420c42f58ae60bd4205842685eb15dc17a83918ae6250a17ac2f50ae615dc1fe42f58ad615cc2bb85750c8e193c301834705ea14ec1c88269222624c47db924b01fe34bc8408b6f115e3c046da48af941a2de4085808f12950e462b585730aee15d4323864f0c060d1c16e82f58c7214ec47680ff05ea0ff44558b5d04d259d415981af027a2dbc8fe42f581fe23b41fe88ab0a7615546f79565115e3e141c89101080e0bd45b148af9246506c6b248ab8a7614dc79e9104912f0514550810a8cf71d342b686f50bfa19144ae8394809f4bb4027461b91d629322afc107236913661db9384865b0ec491142c79d96526413542a389b243e2085c10b058e29da085c2a314fe042c4fb8a6f112e29f419685a90b4e27f4527432d85a63daa151ca7f13ee29bc44b8a7d0e92276c0bd88af11561684169832d2aa2280c38b86190c361f043e287c3109e206c41e8d270d7218f454086790cf6157c2f48831054629a24fdcb6f1eb9042e53f89db13ee29bc0bd889714fa0b0caa887c510361d2408589fb0f1629e45388a7501e20e2444d8a7314d3320c53d4a038e3a27dc537889714fa1d244ed810b13f61e2c53c8a7122f629d244bc9db13ee29bc0bd8a030c2a1f0c44b91e09407276c8ba80c9015229d453f89fb021629c4b008a7893fb018c538410b8962042a4fdc4b702150f061e09208858f042c25a8a7e8217042c53e82c713f659d453742c794d627f452782c7016629bc4fbc9f714e527f60858a7d249629bc4fdc0b3112f0b4c53f484386721d3439a88f10a3206dcae2410b94fe18e40858a6f05a63162085c8970216210a44bc8430dc229fc4ed817d2906207c3e38819107a22bc4558a4f2c2a3cac2d48a6f2ab61adc4fb86190c36157c33d8830908729fc4ed817d2906207c3e38a8113f629ac340889714de210c16c8a4f0b521ada421c9db02fa520c40c8615108527ee5408a7f13b605f44d44843a19e29a23fbc8430f8a1dcc3fb9449018d27de4fd89f724d62a024fdd27314f927de4ed84fd02fa17b43cc87150dde1a0453f480d8bb220324fac7471c490ebe1d793be93e7059c30849ef80564b7493e49ed805a328a413cf5f06a23aaa3b1d0b1189a52ac82e46178c92331a062d0d301890cc6500833113f6195c9b092a30c2e1d8c57992f48ec727c41d8927f13e5185e161834905a627c2198ca01091e153c1988a030e9a49cc32a91d513e218a44f6825913ee204c3f8929113ea0efc1e089fd244a276427f947c86632804370833125ea32ba198c62b13da0cc438f86171406209c3b189d924e63282413c48f1036153ca5889f48ec7280434d8739104e1b144f78763195f0f544f84ca1940227c41698c7da8e21f1440d92fc98d3004c005910e989b0f941f18e0e987303c441549118e6a0acc4884c318b7e11625c5c02903351ba637485f8970b1054386841b1c4d113e47c89ad089d2d7e11393d696bb003400a806496b3181c0b34b55808a03025a7c393094d2c9e1c98c7096373a647744adb886a1ca233bc71d0ced261e3a1898695a737141f38f928dcf17b485486e72145252e6c1894b1b292a865508d8d1c192a867308dd9024e40b24c3c7471729173e7c48f9d1f6638ec7d890750b9e261a54bc71728b115be2b7837886530f74823431f863e30bc1948aa4951f15d40b342e79562301462682e718a12a36af2945a94db0ac403d81708bdf4ca463585ef18d103e6246896901f22c6a36cca6d06161b62526cecb0581125637384951f9519b67e186e51f89147e7bc8f7b1f023dcc7bf851f1f05178e47785e30e6916666648b688acf126c2cc866d0d550cce19985669483114c8c689e890b321641cd49e993d20c64547435986b24e1a514ca8d14c928868d586d689af3d947d781cf1e3d0d8620c807d09ae0d821f6d5a72aee0fb250fcb4f14e644845b04a1b87862aaa4d3c19100aa008a3fcc7f90e69256e007895a89af135c1e940cf8a6e033a03dc07b05e2269c76540d98cd60362505ce271fa5224e16d88928ab342bc2ac90690abe419a2acc5570ab241aa4f4d50f1531272e178892c8e471c8c96b49878abe17e487e90f68b5716ac538831916bd16ae18b832315310af61f189ca85770aec15e859b8b3648ca081cdc902060a2c6cd443b88763a34a5c85aa921f4d047b6481d98fa2aa42758c368db32d541868a6e8c4b059c118460d8a922e3a2c5c58b1bd638541f18e108b17162c83383e52155162e1f483e720c105960b281630b151806392871b0c19162e06a8be689b34f44a0086a522ed0c7e662831f063a2b4a266c909028205947654465a6b6460410486d909b110ee57194b915b50f465c58ec7152e3b721c0c857124d07fe2bc939283fb0e0427f8aa0835327d44ff85ed1405068e0fe822e81e70d1c0d494cf01e6)) (q (ReplayFast.packedGroup 6 0x549a0c6c18d0e9a181c02981c9089e018c317864b0cb6107c15686030bfa0ee431881a505ba3d0c2c4830a834b18bc029874d0392113c031864b0cb6107c0c682dd2472003c3688873034a03f407f805d00ae266c4cb430ba326003486c87b702ee249a0d2c74d0cb6107c30185fd0c0e003c3978cf90b3e0ffc593830b0e56249c50f81a51925167e30185fd0e9a181c2cf83b88c9718e4323862910f63e1c7c48dbb1f5e590478f462f83b60636b2c8607258a18bc32385fd0e9a014c00781e90356235c0c68d991db223e4244462f8e9a014c31786458cb618a443d462f889e018c7b286030e9a181c029800f0f061a247c38c3b2a9a37a49458e4a8c5b0514491444f889e4e3464f444f8c0e028c28886030bfa1d3422786270771113e30380a30a2234bc30185fd0e9a003c03194232cb2121c439844e834b042c27f81a48773003c76c83b88c2f051408544959e12125433643d79ed23d8c1eb8f5e84df18bc13744a5894a3ccc38e91ce8c1701d45f5460983721f7223ac5730cf63932233c46708ea11bc7dc44679c7e119c72045cf8302003c6a345c38302003c0a0814500e2043c0198cfc8b1b132495a931e8ad7060400791d3234a026c076455189ce239a281c92123051306281953a88b73edc2458c44882304a4a0843db98fe0c641818a9086731d0c25b84c0855b0ce42fe8603001e191c4218f211c4e193c8fc92ed14162e1470081b7023e238a107d4012165014e15681e70c9a0ab432280530b1a192c00788c911ee23bc0f28ec280a70ab40f28411055a16e42c6864d0c9619142b5800f07b6234c02986ab11de23dc6b840538b1a003c2b582ad0b720f6c46984110b7e193479085db00a6492c8ed820f191e2d347b240538b1a003c2b582ad0b720f6c469864508b616fc3268053286243940ad8d3088b715ac2ec858d0c8a192c00782ad0b7213d447b8942882310440078645055a16e44a4858d0c9a15ac1ed861311a6176c0f286a90b7e083c4938faa8823104415685b90c9619142b5800f0bfe091a208c2dd05590ee61ed87070c250ab615683b9055a006c1a38fdf0b6e16343258645082217f47ef89d11285104632586450ad6003c30984f50cf623bc76143db8bae25fa156c58d0c9a192c322856b001e116c2e18725055a164437586d511f245dc78d42ad855a192c8e742ad8aa2163422d85ff0b86181c8ed864d0c8a0ab41ed841127421b7484e8f7687b7020c8958f891eee3e741ed83d70b9e28ec61f8c070e9602bc1bf45cf86362ff4511817d0e7a19fa1edcc3d06362fea156d1db08b616342ff85c30aa2181c326864b0c8a15ac00783db055a3eac6948c3487b71634326864b0c8a15ac00784170822056c0b480790c1620ac26886dd1f0e3b146a98c351ef50ab61ed82ad1f0d15462c6845b0bfe476c326864b0c8a15ac0078c8f1872367222dcfdf0c9a15acaec86130b1a170c37c85510da61914a0a800f2376164436687250da219ec8ed864b001e2d7447288ed1a5238241ef8177091a116c5bc45c38c9615ac47985c48b1b1934682456f824a042a24fc3e30dd109fe0248ac283e7157413f9468812f01a43cf8769106607cc04b83150f4d118e193831b14ad0e564d68858850f2e744958d3a84e301ac65a883724f909be367924e833b067400d8270833b003c0ce857904de026c9cb90ed030224f2137cf9704dd0676ad193272b46466c72c403f833a00fc38582870276026404d8395001e03b4698403f872a018c01f435981da25a2143c19d1a4900fe01f82871f2e0d62143c03f050e14441ac4287801e0e5404d893e833b00fc304819d0df61bd400d84271a0a23f20cec395007e006c2138463033a09c45ac828684e309c49154463807e006c21383950ade2d640f28286872b00fc231803f23b6127c2e786170ada003cad685c70b1a170c1ca859107761bb4316912a8ddb0e7c370820d0d473e2483a8fb11c763e7401793ca8c2f15b4af88c9e8b9f00fc24f91232b5a44948ed820d0dc24c942e745278e3a149a2b8c01b046d127e01f8d2508c7006c2e343958dfa1bdc47b839484e3508c7cb426fa33608da01fc74d0c0e003c01f86ed0e1214448d185bb0b7e118c964928b0c0e1d34007826f04e22382231c03f0b7616fc89a4355a0ea118a01fc03f083e4aac6b0849e807f00fc2b881e506aa57c473b43558c520d5401f85710c0e1d3489785c52bb2164420c8cf1224a08ca01fc607046e0d5428886290e9a327c01f8cc7234500fe1aa8c9f027604e404c86290c0e003c36986cf09a2185c0b8841910e200fa30bc0bf0f290d5631486070e9a44bc007870b0e1205142b6851906aa164422a8418893f15a494586070e9a09bc0f382e104e20cdc0c080ef234a2d540b881af0e4a4a7435191a30a224e1a138c26f25161ccc31594750c520b84077823701322d544b4426f801e09bc399862b28ea18a411b813b0272026c04c8b5512e509be3a6800f04de231c32a849f0de2327c2888617234509be1388511138a1d34897928b04de14ec2dd856d19762f14392872324862d74135472395de14ec5ae844d1ece45dc22c426f84e214444e2874d2516003c391851913fa26e413749fd8e9a003c13885110e464b245a9426f8e9a003c5a984f5198e2bbc335826f1a691c8e067894284e327143a6928b001e) (ReplayFast.packedGroup 6 0xa4c7b845958e3e473c06092ed030e072401a84d700b21124ada92df0e5a2f6caa2956505c24ecca82825f228e4f64a8c890689af503429d916f01fe00d45ae80131fce1cb438f81f5171e33fa0c3c0c125da061c315842309ad061e0e4916f26f24f64060824f04a607740fa80a902c62f949ae92ad013a224c3858527152a138c831878515de377c0c343dd85ae49fa060c0c107ba0a12207c0af015a2a145cf8a9c881b109c6f943ed801e35d21eec1c926f1030619980350392003c07f940d27b245bc29d83ed00b2030493995a126c2195c20d82e117b60b1c35f892105fd0306060845a877322d419983431a363532060c33303920fb402c916f27b203fc01a800f0772008c06080d487730ccc45f83b8818302a41ee81c907da0164ada92df2aca4f641618035001e008caa280c1092a1c2c63c8c2111522922060c1c907ba00d41f68059018245bca06853927b216540eac4e3001e00d402c802301ba3cccada92df2a8a02a4a0685392aca4f64161819719d623f40ea840d22460f4c3bf8a4310ce103a206cf332aca245c199875327061034488491789a241d478b89079e76147a47ec25f05c116561198fcf04150f760e483ed00b2503429d93d925be03fc01a800f05b649ac2ca845b04ce09a44908019069a1c6c17f81dd0b9e146c1ee445ba5be116a2cac2db2b6a4b7c245911308b7165496f940d000a116c96f88fc800b001472348fd852609e47ad445ba5be26ca1f6c333281a14ec0e495b525be55949ec80ff058600d400788e523e62d7403288f51f0a011422d88fd129616541f684cf1bea4cfa47ec333039203fc01a88f516ba47cca06853b2b6a4b7c16188fd199e133a47ecc4314662eb45ff80ad1151116e7c2956524e64d8495184cf1466462c5d68bff015a159422d444986661122477c333128d08ee2aa940d0475239e4708a4a91c70ccc65548e182461212469c1810f0d232693982e086db0f94093836c918f075c45590e29127181c0de487b9e02241c0854871981630842f68c1c9093292452285ed147900ee199803b1495210eb1e910b046d20de7b28fb3051a38ea415c9c7134d1ede8b790c88eb718aca1e46ed8dda109a1abc35700d61d6a2bec57d216d1b962df91f08d0f006c9f44333993e33bc1998cf28cc31a0c34e8fdc86670784199421980ae017401142138ac208641098d0e8beb1bdc37e88d68a7f57c411945338ca219244e844f19c3a4602198c33113fd11a6258957a889f107c079842287bb05141e1849508d22b2a0eacc5b147a302c58e8dd1046a563c0ea4369873e47cc0c4433796fa560a19ac04b075a0192160ca6d16c50ac634e8b50853b59b4160429b9eba3ab41448e328517187c121414b853a0a6c16192e281f30cdc354885a802725bc03240059c7e0cd471a83a70a72155429b846d051615dc722801310921f4c0a583691fc637bc1f18e391c8238ec9cd844f1c7a001471b4013851614cc01c83dd09e20cd471a8e3f08da15542bb8e450d5a19e429f853b193638cc3728687050a198471e9113056207840ee806501fe3c0c009804501f2292a299c28b0aee391471f86ad066a38d423683a70aaa36046f783e71c661b9411085330d0d13c619a8e351c7e11b414586ad0aaa15dc72286790a7e326c71986e50d0e09ec14286611c5e38f48a3911301ba00d40f081a100b2008c35f83b9929e08ca145ce3f0d5a0cd471a846d074e386c6d187cd0eb213c41458e28866b15e42be828685170ee470d83630cf2559471f83a7051638c40ed8334877307641dc858907bb38bc13d8e3287732a2c71843358b4219e47218049066a38d41748e3a866b386c7238da30fa2201c1458e311c7e1ab41fe9149122e38dc6f68e3c85233e8c1ec83e1052237ac19a83dd0772363c14a85f51c2d0a467d183d91f1e0f741dc8291272e391c147903685230ee414a82908c77027cb1e80a285230ee41488e6488fb11f499343dd9f460f741ec9061211218ec6a090ac8c773e8c1ee8e93052a0ee61dc8fa307ba0f6483090890c763c2a1dcc3b90f6d202e288850f1f311ede7d183d91f1d0ee61dc83351cfe4e5c847829320490ee631d8ebc85470edc23e90f905462bcc20383b9049917d624184d8866b0cd47034503801e140a2afc5610be913be277855e8f4f0614449400d801a274a227c3b1089d1e7e07593768d4b1a945a7479586c627b205cc0b9224d05960ab8164809b01344c447838c0a2a3a128c1c50a86064429b8251037d1da60bf8ca882d705ac65243138626340a399c74d14a11cbe00d80a28e57054482446f98c0e1be2391c65b00a61962383c08306fd1c0e74b8a368df300fc378c74d116d1bb6314841e8dd35684007874d0e061a2440546dd89622bd459980e715f908161028209056a244a366d3fb068d1a365ae868c8d573b94085946513d50f361e98cb70799118e2318b0f0632299a11fd13d047d19fe3a1874b180919b69bd88a28c971144705464588b235aa2cfd5e325650db6013836d0faa1dec2cf89ee8c5f009c66c81250b3f000c0714589915644d2227c3ff28010ee623e936286b301d4007803306b257a219ac3e120e50c2e27e8e4e831b018c0c68603272506360c6851100c6113c3a6860700a60c2c3228de91b750c2e0c686030a221be438080630e9a0cd20d2c1e911ae))) (q (q (ReplayFast.packedGroup 6 0x18c18ecbad177e0c7493988c517490c765df8bad096e28540be8bbd063a58ac57582d503690c764588ba4854f28541538b42800316840004305867655d418e83048e771cec9a34797a83a31da337c74d0cdd11d6007847486672ffc51995331889073e0e781cb03a23ce20e7cf0d039e3a7a102c333040914ce19985328edb0ccc4a6435986660d6223ac33308e91dae199894e8ecf0ccc5ec47578666255a1cac3330729186e199861a8cf70ccc33d42c786660b1a39ac33310b11cce19987f88e3f0ccc4e5407b866601ea2f1c3330bc51c26199892c8dff0ccc4d546e386663cfa34ac3331a3519be1998cc68cbf0ccc399462f866625a230bc3331df518061998eca8bd70ccc70440d5866603522e9c3330c01174619987c88b5f0ccc4ca42eb86660baa2d6c3330d29166619989cc8b2b0ccc4e14585866626f22c0c3331381014619980508aaf0ccc48f45098666257a276c33312ed136619988be89ab0ccc28444cd86662432263c333121512e61998900894b0ccc47f449f866623ea247c33311f1112619988f6873b0ccc47a4385866632121b6c33321c10cd619988f281af0ccc06b430186662372178c33310b50b96199873482e30ccc0b842e386662672160c01b284509ee01a8012826714040bc92fd227604ca0b4c1692a4509e6199891304150976633825c84cf05ec30e80af0fee08d212ec10b047733042cc42399f0236d41f38f70843709e413d8e46840355f458c84fd162107c62ed801b0c2506de19989d6836b554c2d38a968163003c31580b08033002c00c41b18bfe1814315800f03ea48ec8a88163036e13d4468866f0601064644d8fd283170bd4309418786660604263401980322f8a0aac1b5108904a60778778818302e401140b18c0e4d8404ac3330c0e1d342d7865480db215c1e1861680d306444dc88c880870ccc01b83b727f24c9c47288f50a7215e41e984d309a901069c9857911290016002804300023af414791fc80030004021800517a2562c0368c99004e02c402085ad09da0e9c1b787d1100e01a41a380952b0203043568187045a1c0429a896081830e9c25c848f084e18e46d385810b0e16149cc8f1c812b0104002958b008600040368c99016216b427683a71bee05dc1b64069874e009c1b787cf10661f543b687cb0f3a06c403490c91bfa0db41f381f11a1e226404a40418162010c002806d1932009c00081b10392562c0948df7024e05548648dfd0182155c1f4876b076e25749c582e316ba1b8c3b381870ff64fcc72a804082ab00140aa4129866600140e48bd1006e0cd407f80c1076e0ba447a9393008a14e4269841f0dda1062058c043000a562c228847108de061c09485ac80db010c002958b00da11c4237846b030e16b49cb8df680db0ccc0028bd1129e00ccb2883330472000401981c904362d747f391f3000a08042768bd12b1616b41d38043005e0dbc3e587570f3a47f40d8818b01fe0a3c74d8eb1070a0fcc12e8eb30ba601b405882e305ca197c1638ea884730ccc0e4800517a203fc019821b11ea0804276958b0b5a0e9c021802f06de1f3c41991fd129e00040d88dfd1e8e08bc2e89309093e04e46fb421b866600145e882010b5a13b48fe894f0066003c02c8023019a08e2100c333000a2f444a782012846006c4364201866600cc0028bd1129e000468e41b19e2207347514187800a3b047368fc880030004002828680030ccc0e4800517a222fc021958b01fe003c8fe8001051e356475e866b23ee06c410080332632086c02c8187004616b4066945504730ccc00281c917a2562c021846f00660a3c75e91f701fa03fc473421b86662d7447a82f104d5080619980ff046e3a3c00d945111ba56545ac41b1866619ac45f80fd01fe081c48282c10a6a0bc4022926b05c2080402f8033255a16aa0c3c005076e56020aad3fb2b0104a626c958081830014ac04001800a47f40218d59025214ec29b800503922f44ac58043000203042d6846f09da47f407e80ff02aa0b6c1348267019a2d740fa839f11c612140928c9882ab030407e80ff05c20acc0c3825303621bf4348847f094a3f547c2821b03ea097c914805f02a9086e9f9809d019a23820d8c3330e6a0bcc37b93f3013a1a4444785e2830f0ccc12486fe82530ccc000800517a2072400781290cd6347c2f5926b0dfa1bdc4dd82e0825300148fe8d5900850306007857909064b24348931524d61752000c00503922f4407f800f000200cc0c38001000a07245e8958b008637dc23591fd025216b427680c1019a2d741cf8484818300cc07e80ff001e579c0aa8449108a03047c280590e3e1c9c29d8573069a1c246ac84cd08a50006002958b008637dc23591fd025208e464c8027047616b427683e5250e1f2c3ea87970ef61db4071862f051e356400080cd04363a6c3358269053e06c211dc1c9000a2f4407f800f006e061e2bc80c1002a0ba4ac040c1908a230c396871f0cd60d345ed4041806e0cd426c84810081010e0028ccd1c8500160e48035018208e4976818722de135c1cf80590892165412781dd03ea4b7ca068005019a14ec29b95b5047603f422d80dd094a0e744238042800b001472140439bde559445480e31cea241c1b787cb0f2e010c149898280873dfc0218f18920f36dc0928f70915343bc3e8836f1f26) (ReplayFast.packedGroup 6 0x11ac7c5419d808a106209bc2c700a607240ef819d08a2476c0f28f8b1d7204dc1a8419d8b7a16fc1ba81e503be492c1638eb91c7e06746058289016506761078629033a5592107c5bf083e083a0efc2c70b7e077c136cc35095e12dc63141df83ca0b1c925805301e234c40c0826d04de079c0ef9359108620ba194c2e50daa17aa163c2c706b20d540f285bd0b7e014c2dc800f23b6017402b826f1a9a0d0c3288649083e201c2cc84f51c5a16bc1e5823115d2008c4f08926858f0d641aa81e50b7a16fc02985b923e230c46a6834301e2194432482c704de0ca21acc5bf06aa003c0f3803304de0d640c0894112320264493435983ca014c42180a286ab16f42df805306aa43b47d5877f1f163ef420f83e308060d647dc435583ca014c7de8dbd1d72380c1f486e51f7238fc2418d68865308c45b6415d8022028a084c15d02110c365b7931f166105a6254840702d10b1e6a784b91c5909e62018b5484df07940298857041a079402987ca84db476c0f381e500a6072410e82499d02209a107c1e503ce325a0e1c7d91099067633786908283050452b830d15f5050618c8a5481ef4cd444b401591ae070a008c01523be004407b81810a2221f434481a3001e4a740a28455233200cc0c386010202512c1704011841e004407b819d02824a7c69793f28283083c0c0801101ee4b246688113028234bc0ee8be6841f060407b8da51cee24240b8810f27e606760ce803e8347067407b87010302466422a81411212043c9f9803e833b005400892c701ed005607b80150e02050a00ac015028711548cc82a6802b005405dcda51cee0a9a00ac011002a3f7c00881dd01ee00fc33592b504d900fe1b38d591276386a00ac0110302005402e80fd11dd0056019801101ee4fbc00880a100ea50840ee80f7272e1bdc37e86e12aba07a40d285f500c6525c8fc8427041e1a8a008c011033a03dc37081230302005439882371f2e05141198da523a64eac37e800f25921d5c13c875b028500560c091a5002203dc007809b01da0054117857b007e02ec0c080f70282143c28892c9224900fe07b8181007e068c0a08511019d068e07b8011002a08bc2bd800f0302469404d80ed0177058c15390e2807f00fc07b8011002a08bc2bd809b0302469400784f50cd219ac871879f00ae008a01fc0f700220054117857b001e06048d2809b01da1524367826f0bce51d43588328802b026c07b8225002a179401f80b18a224b2201fc0110346152407b92c903020504087800f234a03b422a818700224a7401f819d041a03dc8ef845127e601240028b8f054e2f6c57783d7104d0056112800f0302469404d80ed002a07240588dff04f2050498b8cf11016018c008819d041a1be421383548163003c0c091a501da004401f819d041a1b840588057030e02fc12495d108460c243514015807e08940078181234a026c0768011058e525c2268015017618bca3a8760889b003c0768187017e108c14b42c7801e06048d280ed23be37fc13c9317058e008c35f88fd13610b1e0c083008023181c00d803f084e06745ac8f6501ee003c00891df0612262a138c05d07d903de07b8284828741447ce8f771f123ec46dd822104e104fe0a18181027e058c15340f7850e078407b424f87fa0abc4a141dd81de00cc37f41d591b6003c22a91990066061a07bc0f722de0a1a07bc8d3007e234429395192b461c2c0c091a51126003c8ef82e1089a026c2208059004603dc0ea82e1055e0ff20eac0052766141c6b540f781fa18bc0c0844123be003c89a81dd0a764a7c22d80f7049e0754163445ba26a14eca12845a889b06048d291d3255a08dc2e78d550899234e4689519030246943e48da523a6420411b8233226a00d429c876104f1234601f8893033a2d6400d8427106d230e07781868407080c0ec92ec917f076475a48b182f225ec43b8c0714464bf445c881502a24b2a454c30b1a5a0c2c554488f9b0a2b14623486d8132216a224c56d089213d242dc00f076200cc076910b04ce107a1d5c3ab21d911d623a8bc32b75216613f8004908f0e2487c48458ada194419a85c4900f0ffc20f436f874e156c1b747fb86b2100c20f455f8c9a1fe21e2c3c521ba157a2b0c02b0ac2356a3b3c13b065304e41808766857b0af4194905c8ff30eec21347f790ae1f2e95a955c8f93026c1f6479d80be2502350d1db000913ae47586008667529c1998c4089af060402c805f11de234a226d40d0a724f6426b8d0904651106019813907390c7673483a51ce10a9e007805d00ae061a133c00f080e012c0c340d781e21de2060c0c101ae2e92060c26701820c745df8bb3119a219c0598bc109fe139c258874d150e2eec5dc8441234236648974267977e035c1698ba481af49cc060cbbf01822e941698bb3177a03045d28a15046a1f143b982a701822e945de831d177e285400d8267176e035c15088670962138c5d98bb909fa45ec94e8bc084cf28545de80c1174a2efc1698267176503a633c91a881af0b4c5df40c1977a0c745df8a1502fa1e7457585a90f920b0ca1a8bb901ae2edc8bd872d0181035e0be8460818301641c490f90d4206145de80e900be035c060844c81af285406b844301522eec3c284eb09c6115454347c9977e2ef43ce8aeb0b5228540be818505aa50d448c8bb88f3b)) (q (ReplayFast.packedGroup 6 0x352ca7a446b80763a0a1c1c38302d9117e9ac882b267d10c6009856886eb117c92d42978bee179434a403b86ea56d401d83b7052d00ee1ba95b5052e00ec20f43bd87f210821bac03706ea00f41bc857912850dd671983b706ea0ef2210c1ff12850fe61ba803c875f0fe47bd403b80760a8e1db829e807700f4151803b079a01b201dc2a3272615e429c803d08d60ebc0078943091203fc07e849f007610c422a887311390a8e15193930af200f401b89431c660a7c29c855508d60f3407f80fd0d2a067403281c910ae3ab4a34878d0f221f5c419829520723774210902085474e4c2bc91db075e0a7c23e83cd0ff612bc151851e88d71bb414f4431806e012ca2b81f887f33d7435a8f7e879b4fec14f43bd9dba0a247f243afa5a20edc7bb42638cd6098a027c56d009d0e060ad84b712a50dce11b8380863f1cb42b38418833b012c0ce4309801e13240198940853f0c7c0b281a7052d059614b816523360c7a0b2ce3b063e07241d7839f075a003c06888bf03b63252068cfab06123ecc18f84811f523e542488e3b01a2120c7d6845106e615e478f8df90a3a151433587db053e1ffc21884bb097a3e749d583cd02ca14d48c1938e875f0c247d981ff063d0dce8ed831f852e358471d8f89005e27541848fb31f563ebc2ad82970af650347b2831f285e3c7a184c3091cde3ad2184c679061256d441b43099c763eac2388f89005e00d46b08faf06121ab41b782810f9a3d4c3ac8373118e3c7c002847286eb018c0d341bb837655d21b9c28d1ec90cd637a846a863f0e9c3fe92d906dd0c46047809102150c16008922885ef3dd47b883d91f010b1e2a08539009d0ad6078927684f70cd4027406d846e01b2130c0150009094e2a88b1f09fa2ce2127c29121550816132867304d107e69c98537273107de30784230bb21c320ddc3050621056e18f8d7c829326dc1b9404f8b8a04dc2e04013809e04dc93980e501fe18ac4b782b500a6003c0a480130c460eec2dd85b7221a5034117823703f213d40dd815b19c2043c0db41bb84c20b820add40d0cee175412289c8829300cc01a8236809f04dc315896f23b6039402985fb009e052488689370e9a056c0dd81f7105200fa0fbc0f3077906ee09b80530c5625bc2fd804f029224dc0ad805f2c8604dc2fd885682b7476c6ce8ac31a9a056c136933482b724e47d54149826e17ec315800f0ca20eecaec814902b657142c98449049d056e0728149077604dcaec85fb02b614cc143415b8ca204dc2fd862b001e23c41fc8692829304dc46480e4809f039409b927302920eecaec8ccf0776194409b80ff0c5625bc1d78d4f0aa6013c05f859705ee08120a4c0e5026e49cc31582b500a6003c88689370e9a129ca1883b325d24bb405f8e1905da0abc484837516de26ca072c15b0ca23d9409b80e51fbe056c3a8871d00a639242c993c10ef206ec42b81492ab906ee09b80e502b61d4465c40e582b61d4438e8053026e06ec72485930b72358456691fb03ee07e4a1d80e48377056c3288f6481cb18ac0dd8137001e004c0728cca82b7014c09b862b221a056c1dd827a82b7056c029910d23b6094c09b862b18d20eec5ae8acd21d2152c87d8e27058e116449442c79d160b1c20f425380a6443409b862b0ada0eec8d8825282b7056c029910d026e18ac1dd868c82b718ac029910d026e0eec0778b5d0202056c40891fb05720b9417984a48b7318ac2a58253959a094a2d7cf7b074e3dc22d3c063083d158e1908776843f158c10f89da8acb15946a08f6e8acb0edc01e8e31052a3aaa287c3b1100d13160ae8610895f4fe429b9327076e182c9cc82a3091111ae37d82e480330064ab74461801e14dc2a0860888b704dc422444d8d32208a1fcc449108a164c36995c486c3058c1b040d39efe3de47a880d31ef50fa63a58d5685b31bdc37e82e4859b04dc0c689c519221ba20dac1370cad05b60da82cd153605b405942cda4e60b320dac1b5157212c455f42cd836a2ae455f84b1157e0b3452d8dd7157a05b40da8ab90d361b5c429881b08c2278a166c46b153605b455f81b5157212c4059416d889a2a6c55f846b02d906d60da8a9b089a2afc1f48aa9096e06d40598a9a836b278c1f48abf05b20b3454483e915522afc0be81b52cea2af2166c2cd095e0fa455488bd157d0b361f48abf0d3a2aa455e845b0b4e2a6c166944687d30fe41f444b98e961e2a257d273153512a605f923a88d72afc925806308b5118625895b885b30b64554445b95520b645548abd13c605f40da42d9830a0b0c4f18743096e4d3c40c883d278a2af42d3912915060b541648a5b05b22a22226c2d3157d0fa61f48a9a81d31a6431e86b90bd203a21fccabf030a018c52d89e300b2017c007817d24e62af46eb8461156a0e24a928ef715121f8c54180bf0e1a09541b687f527550fa60318a5b07d20b5c55f43e993c6016403183e9156a45ec1c48abf0e5a3bdc4f1817b07d22ad43a583450f8a1dcc07880b307f20e1c25a80a915062adc20c825511364eaa1f4c0af0aca2afa1f1c15709890f5e62b84b50956318a1bad1dd0ada1d3433d8f0e85df204c40c87b30c2a0bbc0a880c884a309440024359a90222821aad54716c90316062949a858f10643868ee684df2504885420f8e8a177a0f2c6070346028a0efc4671c6a) (q (ReplayFast.packedGroup 6 0x445cb4465a8fe2d920eec451172e146c5ca817d096a26a46c58b5116b607744464447886a2dfc88f926b16c910d65cb873d064e08a45bf43df864e16e2108c311011a2dfa104c0a307bd0436994810c82cb05d4047816483db0b5c2d4867d068a1c5c42a416182c20044b32816110e6094a0b0c7e9194e298427f84e3020e05840f6820904222962104c10713b2082400d84350d56255406241ed82c2138c53084ff194e181c35580a303da2964104843512aa36f20f6c1610c0e1aac2718a6109fe329c4ec81070e8605f425b866d0a5607b40a98817085210d4402934914bd05862718a610da2338c2718a6109fe329c2238a5902c210d421e89550e16218c3b195e90579111e27f8107073e084625b84470b8e421a0f6d3bd1e824d6c8e4860703ca1aac085846523f207b46d6416184121c2c9de86d109ba055c0b0810105864d6c08389d902fa19e4345968104220f1c3dc8a5f1e6649cc25e421193b205f44538f3114be1ee416182c9159e294a104d3bd26b647247a095ef00360824051810b09122034963841b042116e639e872b262105e64f5810b0d5605e43a1810682f305e427190d488f336046e284791b6d09460e482508b2f003c076805916aa061a184c181234a0c222b5c42922ed07560ea81448a9f02a43838e768a2754dc5fc8c2e88ef108ca92842688d300141e8c12d020d0996258932f235611a2102c115056902f601f8829050d01ee8be82df00f64de48be82df00f6069c16d81812512003c14f84230272081422a8e77017a100caf88dc32a8a14ec0088512840b45f416d8181040a15ac384413982723d6c7a882931c5d06a610d89b28273086c7c1821b050238ca03dd17d00f606048d292890b86173c09c80fd02e206a405f84bc83530a7c03d917d05be0b6c9ba839f041a0edc1dd83b107a206a40088265000a1e22132c45104c906a603d83b107760edc0c091a50b9e45f407e85c305be0b6c9ba813902e202a40418477251206a2132c2650d2226441fe41a98b86138c0c08011069a001439b871d25460dfc2a781a920b90f4603d83b708ee0eec7778181234a173c1d8809b001e016401180cd073e048c008834d0e3a4a8c1328eaf090a386a132c4510d221fb2102c8eb0e1101ee8be818125120b7c16d842707a22d74102826500f6223404d839c87a337549bc83d088ef0604944801b08ee45f22b7c17f02fa28b22b4c879083d159e031829f026e109a2afd337133e3d9a2a8c2210add152e05180390aa2152c00890d927de4e3429d95a125ea34bca109413166209ac4d94551a7de1c9c31594c701464c7c008928b166238cc7c1828d28723d722a5c1370db50c5e18c831702150ce60be8338862b14ec18a43e1801e152a10fc3e1043d151e303863684270f9c109451f8e823c8a11dcc4b0475141e2a3851e805b1e5401641f9875a07e2160c2c1014501ee0b18506803f058c03d400d803e0032230c2dd08c108b67f5887e831f063c3ab4217845a18b204bc217012d148e04786de839f073c3ba42bb81de0aea28fc53717b9141e0ab871e80f7055c03d43158a9219ac56741838b3a235c327841681271a0c1888a110126279a086c5ef1701041e0868ae30306041c2918b3f14ca2804183c8b925fa05444488814821b060c532810d160204140838b3f062a1cf42a88a00821b2c8c0868aed020e2cfc0c18a65140202b4988410d820e2cfc39e818314ca499c5868321140208a4591410783062994086830715c6141c5868107212628a44454107820e2cec50081831fb62992283ca01021a0c1c57181071676060c53292671fb50c1e0c18a65060e13fc5914307820e2cec0c18a65095e2802086cb011646041c500818314ca04144fa810c820f060c5328a0124e62c343a583070a0e147c9398b0d0e96181c500818314ca1b4c671850b06322cdc59181072091141e9398b0d0306299459584fb0a0e0c64a4245078a3e49cc2af850705862bbc87892111d9243ea2afc18314ca2cac9398b0d063246fa183cb01060e04142a8d0491645152ea8c86891a41147e5918ae30306299427f887724e62c320c1c5510a3e152c5718325164613f40c18b3b0a962b8c8ab8a008a6705f491841838a66060a2a5c54b0aa32c340088b3f0aa222cc591454b8a962cec0088b3f140205f42af8aed0c3e1e64591455f8a962cec0088b3f24ce2c04362830f140205f4591855589fa540a2a8cb0d06362cfa2a5c011167e2c8c9458b0d063622ca2a2c73d0fc114ce9458a0102fa004459f873d164613f4294881f0f8e0b0c9b88b0c8a3f004459f451d883e0a7a25ec423053d12ee213829e895f0c8c90743d9853e0ef61db83bc870749cc213424990ba2f820f3c145070505962f6873a80df57a424881c9032e12bc051820d097601bc0f3824903ce3d7c7b183d902ca157c7b6406f895e01bc88544bba216476c037c07100de1db47b544af897612bc885806f00e21db47b383a71ebd12ee25784910392028c885820d00de01c43b68f5f093e1e22257c491221601bc03881650eda159224fce7d1ecd11fe23f925685070a241418e328923028c88588e50036065c421448389060b4c50c448397360b245d44425884a0a7a14bc8b51a9a0a5c1a1432988020ca2240cb6f007511f61db8426805b00b46cb80271c3d11c631586270c52) (ReplayFast.packedGroup 6 0x108c0be828b1816092c1508867046a07b41eb84e30f821f0c8bd884f107a3cac07487548517473c15a82b305161d3c62f42b58ea2302c1258c5d24fe30cc38e829f016652dc1eb42b38e3a302c1258c5d0e8a28f40bd83450f8a206c62d8dd127ce314ca4d927f07ae45ec619428b947a2c7462d8c5d056603043d2851f015a2f4c41d913d051606ac3d342b3853e109c6e8829f147a316c21192ed05660f5c23b91a123290ace62e86e1294a1ada03bc07700fe1062158cacd082d0a6638d84b3094909ee4a988a92afe22c44338a9884ef058c94042659dfa1d949118a9321e1077e23381df1f19057e2bd95f0827b444c8a393591ae504d63fc829e811709ec5948135166a27fc0458b0b04ee2cf43618107063621d2045c27b165204d459a84e513fe05f40838869096a205c427808b167a578416182db0cc22bda045c27b1652022c5318135166a13944ff817d020e21a440a883900f604cc361884a826b27fc0458a6302fa060413d8b29022a004459e84f90e7a04f40418b210a8a20543f58135161601ec0838133096a057c866831301520efc57f85092c0904d64ff808b14c605f40c08011167a04545908545103e1f1c09e873d04f62ca427c800f10062b848d2809b01da153c0b8408b84f62ca44ff8175020e04d457f84fb10d2205489c808a826b041c13d8b290d06038409a8b2f095a27fc0ba812313ea13ec434947d04ca205c58582c910022bdc23d88c1085210acb048b3482971d1416992b8826b27fc0ba827b165213ec09a8b3d0296041c4fa88690d0651f440b8b0b109e1d3c0c288c1069e2bdc1619444829709ec59484b5020d04d6078810704f62ca434280e1064e13ec4ff8175134621a46f084b50592205c40a86c105322bdc3d491390d52052c77a813484f709dc59e82b1064e09dc59e82b10e7a09ea158c10705660ac4164812115ed0ac6158813304ee2cf419289ff056a2cd4361853316410ad60838277167a1a0453189ff02fa045428682b50f722cba159c2b1026609dc59e8325161622cc59042b194c6041c13b8b3d00f62c2c34082d307aa4f84597837516690aae280830684f727fc1148b2084ef49ac585801114c60c6413493430f8a004453189ff16420584444426985a6041a125cb1d05ae3172116c749120508560088a9e841730141908ab08027004c05ec0530459004e12581371192358402982c7017a58f411782b3042a004c14f820b0ca2192421f85e28497085409b82ed23ba35841fe422d826e49cc17080ef077656742dd85b71ac202f411782370026092c04d85c300b20ecc3b3822d2d19092e6b080bd036e08da10acd61017a181c0f1c011108502f605e80a303c604ae2d0812b050d02f600881e30179084610687f6825704ac108856d0e9a085437b827b04960eec32c424b9ac215b41f09315007d08566b0806c84234774332882924e604dc2188bda82570854029812b1eae4b7c1258f7e82570f347c782111f820854134812b1efd09a61f28dc103ca5142095c3cd0ae604ac5ac8d1e825708447e085730256004468f412b82da028c0954215879a0d1c2b981670ba627cc23a860f2772153437d82150a4235da10ac3cd02ce08447bf8daf27de05141e18dc116be0854085424b84ee3af2108c701079a27cc14f84d52605080e6b68ebe83a70aec9ba4027804e06a61c1829e804f074c013822500c644d49ae91cf0a760b6c38d8d7703523d6a013c39f1f9604840319135034e14ec6e28f932aca15843ea877b004e3e0a0eec6dd020d009e7238027024a038c10d80cd04d23d6a0e9cfdf28723f2c096810d04964aec14f80a322de437c2118dc51f26080c1f38821170106ce2af8106826704cc08584dd086a2e340d98b87095616f4099810b16fe283c0d98b87056207740ea413383662e1c5078435171a048c10881d306062e5c0ee82ab02662e4c4438b5a8607283c0ba81b3170e10d45c684fb0956149440b884f03a60614460834b0d3e0b0c2df8b9483a710d45c684ab024611941aa41b38606283c21a8b8d172a261c25881b305be0b6c5708b5103a60c3c3d741d3886a2e342588a0f03a6214c187c81b2935074e161934d03560004a1941b3886a2e345ca84b1130e0c0c507817d061e4d3c40b88190f361eb44278615088e2d4406480ad0f4e2d140d581b315c210ec16a81d2888f0b24718967f25d50c3e031812115ae3d9a181c303141e10d45c68b6524261f1440d8b950962526a181c30f16ca0c5c181831b03022d6c5cb851110f90c3e0c2844706960d3c5cb871b064e0c3c085858d16b5111e4c38b95141e05f421a8b8d05860b7c16d8ae116a20b3c5b88447172e0c9c340810b04ca15ae27185c2888f283c16f8ae1172a0b6c5a882cf16e2111c08585110b85111e1618447141d10d62dc8b87086a042c5ca80e10b8213ec46784b50d06205c400856b08f5170634c86a916a22e5446784b5102e213c16485bf8d063f72158c24b172a0b0c16d82b1278d10d600884348b7310d40088435141e042c2dc850b17262dfc4c3949d1032185476f45b9821616e450780a3042236fa2dcc435002216e221acb97086a138c28084f909d2042c5c38205172510d62df810b086a283a2dfca0f01e2035c161886716ca0b7c16d8ae1172a2d4416784d716e116f65b2831b06a916e6a66810a89bb))))) (q (q (q (ReplayFast.packedGroup 6 0x14c007805b0c0e181400d85ff04ca09cc1fd963900aa07a43ee8227009604f41cd85431d3a35dc767413d8612003c1a480f11e624c1c13d813d05f60274811405580a6099413996390bfe006c302800f00b6167402a922307321bac314805d06063cc422281c68607497407d869721e109ce32786470bfe006c302800f04e6167402a92230dd60e543388f3084e7193c32385ff00361814007804b072a1c9413985430ce2599a139c05b04ca014c0f48227001e08ac02e801b100e17fc32386050c9e012c1ca87dd0c0e0de41a486eb04e632b4040cacd010109ce02d85850456089c184801b276e107c31883031cba09cc49882c5056d0c0e04e83f51a2a4f3428b842c84cb016c2ff834900361814303805304ca0014083830908c60eba17ec629001e193c24784cd0dd6062a176cf611ed625447af42e983d211a2164c2e9053d010e07f8042858311f414f42bb980e3144331943e856f11647b342b58e523df2159c5151582146a154c68915a10a86a7e8c2e8517219c5b4427b95b61c6211dd56b1d5d08d61579374840f0f9c1a941b192fa3d7a0a4c149084d06b628d8494831b14fc11741779af201d46e6416b82c255f20a6c68f013a199c17e40f5802604d2073c0f504da12dc18540e580221452063c593026e4f02014c29f00520e7c00881371ac500a61cf83b50026358407280c7058e193409b86390dc2239411b9273040e432465c8f671eda36ccacb8f5f1d563dbc014846d0a59031e009874d0c920b1c00784490b22163c09b856d23621934af08d2920c62bbc89a83731ecd01460638c7702ee053456381b118f21e5c348805124ce04c45f8405182ee06140b5808b05aa014416d8f6e80a303040a68ac7064e06340b5808b17ae039c0d68bf1023e014479b41b1a4d605da0c6c17724d631cc0a68ac718f21e5c937417582ea0cf43e287731dbd05de0a68ac7036230740b5842f0115031e0a68ac7018e03a4051818c82d705acb158c1c82d705dc63b816b0f8a31dc3a2881b148a053456381750a5206c627f80e882d71d140a694d9158d0536522816b183a05ec0088c790e7e06c42718529103e1f1c4c78b87029a0caa0d8c1b102d630720d8ca4502fa1d2c074928518e6139c294881f0f8e004463c8a450e960c6cab340c789c604cc1918a45011a05d40d88151018e185440c961718ed06c65228133011a05d43c0418d914a29120b5c16b00f62e1a0bbc2d318ed05ae1068011151a184400887970d223f2a0a6c2c30611052e38787150c8101a696c85b080b72be402d801100d250a4981828680d301a4049c01b0a3901a602d829f012621b414f8093080e016c0348da5054d024e02d800f0296024c0ac91a501d9052e11a85ff00b618a413b809b2559024e11a85ff00b618a413b92ad0f06006c11a83790bfe003c14f864f02d6016c3148277002208ac2ca9283001e18bc43c86452a8a0ff2030c5db10fe52a4afb405b853e016c343806905ba08d4327805b0c0e191c2ca8061126207841fe406180b6018404982350c0e16b400d922b2ac9024e11a805b01d2181c00d82c30bd20a2c0a58093188e2aac5ff94a70299052e52489e5144e291ca90814c812708d402d86070e32018411a864f0516016c303835b01d201a416185e9031a05dc13d808f047606c40a580c1029a024a13dcacb153e4f3c0bd834084770d6c0478f1303630b0c61082dd0de62f2442f88610d3a213c3f7944d1a4e0e9c1f8418d846a016c074860700d217a45648c1f18f605d4047873f246e49045f981b1018105de11a805b01d2181c034868118422b2c3a2808f2482052c0608093820a06c45fa406180b608d430380690542078428d871919c9016e14f823500c2180c034818d0146191c154805b10f637140f08d93052a360202dc23500c2180c034818d00b648ac0518647055211e46f480931c8e03840b683651f25024e0498683147e2e02030c06905be0a7c9fd823516de016c03481370586059c13d405b80d20b7c1a383b7068e0acc11a82c10aea01a409b9639056a0eb402d8061134a07c486f81770216003c01d823b124216d215ac1db00d10ace1a382350aea01a40c6806106f50aa60a383348543151c34842998a8606e4283428b85be01a60348235853e1b3421341af8c8e0a7a034c069079a0d1a0b3c5af1efd01a628e806927d223b49398629035e0a7c17a864f02ce133427682e50316077c00896591435059e034829f05ea059c00782e10d4e0adc35485fd000a53ac58a41af8c5201a49f4927302ce0a7c7c282f50c9e0ffc203876d05c2102c0d784cd05ca34ac309406982ce006c3c186070bfe0a7c376864f046a001403493d916ba09fc14c859507f908d63c1940d046a0a7c3278783001e17fc00d86ed119226e435386070b2a107c9f488e516ba13440ce8ac305320a2c25f8b2725450a2e8138928846b0a7c327801b0dda041c303859524e617a49f49583091a2c4c58382a91659059e0298dd323b6059a074c2351866018c074424ba3f2030211ac235073e12ea11ac0e92496302c4628c5c81d32c7462e80e9046a30cc51e874302fa12dc295881f0f8e092a11ac29f077608d2125d2732c2a302a11acc5d01d20a7c3a1841b18a628f458e800500920ec492a8ef707ad07b60d5892e81d30a7c62e8c5b0e82374458e8a3d084e) (ReplayFast.packedGroup 6 0x49cc4da407380e610240c083e3159a082a039c7c900a645bc0d08033014201cc06b8f67113e2dea0d0c181278a068456e81d700b2017c3c341a1a2de0822040c0811809056e02986f081cf4bb428e40bba4e62bba034c25300a601a401a885680d3094c029885704a6083403480bb034101a6034822706920874073820d00a606f41c0815b12c5089e106940a80d30834a05822704a608fc10e80e700a618e42ac80051ee23dfc78c82391bde39747c1858706e21abc034415b841a056c0628221133d089e01e822704a708342a5805308ba5572127c48d2b060b12123c4b7018908fe10e80e7041a012411f80331586492c038824728423554029955f18ca0e9c4124247843a012411f8ac3037200cc6aa820d001e256487680a31a5e1bb47a78acd0a6e230ca93423f9aaa1084073821d1aaa014c939933b1af6264c038421d843a08347ef822780a6215a10ec137041a23b2015cc490055082e1b6826d1ecd039e10680e68413014c49940e780a608742a58c6e80ef014c09b93612546017428e8629001e2b3420c820900ee0ddc07340778a3a18a45668419001e017410495e900a604dc9b092a301ce00f49c982310af201dc9d58489087a0862104c13f139e2502073c0530a3a18a44e292f52bd206c42c5876300e20e941d380e720790806007894083e300cc3148053036a54d20f3c48707ee03a20f2d1db0371005e5b38a11002e2d1a0ebcb6b16c20f745c041bb80a608ca0c7d2c9031d06e60298656835f014c0da41a583ae16220c5c0530c21060e04792b681f728e451d8a33063605fc25a84f92695024e0088c0680e3262c1618053162e01c407d813724b24752038c0930cfe262c0778071162e02b40c1820d031605ec441805d219e185440c8195030223bc05d419595622ab42588258831719fc0c54183812602b433f80710306062e6028c01096235720c1c093015a262c0778b17026e014c1618cf726c2418c0d59403070e08bc3b781eb047d05a609b91d481f72e841698bae8127024c51140dd807a0d0a038c2c31316003c58b80dd00ba05a40418053162e04dcad0829f131603ec354800f0586485c8788c8908be10141ff8071138a4914983827b190e0b9c7dc86b5049d05a614f800f01ba03ec354813700a6485c8788c89080a0ffc4e2930704f6573c64340dda6b206e407d86a921f60174153829f02d203742b4409385a628e2040c20b0eee2ac2030c053026e525a02acd2908b100ae6d98f5f00560bb2029c29f24e6014c20d806127d2004400786070bfa180c327862900aa34a404082e509da23c419a86d12b0612343be81bb08b240b2040c0610bfa0a7c3278055001e180c02986291a52106c9f4801103ca1934303809319ae0014a758080812701842fe8603001e1a9c392829f0c9e014c20d864d00b6181c15692c5034902067c28de91b790186029862900aa018420c805b15990186029829f0836193402a93e91f0a014c14f841b0bb2062c302805b001e024c040864f0c9a18a42ca812d18a228e461d83df156247440304093a4e6014c2ec829f0316016c040841b0c9a015402e95c718920c242298f5c8103014c14f84030bb2106c327864d0c520154007805b27d223940c592730c0a34a40408c491ece0adc100826d0b32001427a827f030613440d8408180b6014c14f83e324e6100c0408181135d020614f805500a6106c9f4864d1f0a014c2ec829f0316181420d927300b6003c472864f0c522bc4643830b0fba26e46aa84d1035e3aea029c29f01260bd4a04809300b6014c0f289751285014e0ca864701260bd432784ed00a6016c04085fd0e020ba42d38cd68103024c0f3864705ea193c27687250316577c2ec841f001e016c02f80592c96145c01187f50101079e02d84c8832b024c2d3841f00be01640ca85f7260a085a0cad27327f6014c02d819503ca49ec0f385571285079e0f280110c8e0154007805b000a251435582cb1b650656327927305ea4fec3238053001e016c0c58cbf0bae26640ca800504a63aec7b481af851239020caccbf1332577c02d886b246606540948f4f2c7e268493d8bef056904f600787dc80c3262c02d8461048d01560f3801103ce06bc0308055027a106c2cf8408827b015465f813d1a6d079e09e805503ce32fc69b805b044e01840f3841b00b60d2402a8cbf03e2184c2ec95f702c6256c12e8063244e0a6a0f3c1af0e9a018402983b10cb506be09e804b2c6904f6030800f071e04f40d782ea827b016c02a9429027a33a40f3894300c21c6428d872f00aa466cac1805b10f6376c1a4896483cf016c06b413d80c20e2402a813d27a603c41d883ad09ae1cbc28b820903cd04f6030805324b60ec4b1c406180aa016c0309227027a09944a18691086e4c0a132c13d00c22d74b318d9f0096003c301874d0bfa16043689659098e3cc209ec05b00aa0184b319227273232fc32f894280ff035c051406180a6016c03f82bf0c5204f49ac86a9053243c40308bcb05f904f6911813c80c3016c03f82bf00a6015449a8061001e0a6487890fb138e19d413284f50bb257dc0b1927904d5099602d82278aee0e4203fc055001e04f42ce922307324e8c7f68629017e176c175818b2bee4ba403f8629001e0bac0c5872300a658e402d80f101ae4c1c85c83d2827b014c02d8ced00ab)) (q (ReplayFast.packedGroup 6 0x185440c867f010d0206040851c810f30147eb949d1a3253ec9708c028103018454c8a230c522fec04788a3015205440568ba10cfe41242d5923b13d10186040886709c6018419d8053010e0044a3a874d11e20b944f486d10205021e0bf874b01020d143e2881b01660184354826d223e021a040c33b00e101860408061058604a2030c74b00c22334059826d01021d2c030886709d2138c466803b242e59dc8258c3681031d2c0308563067600ec58b808110ce02cc258888f124a4b84556406180c228ea06ed2171191021e008819480c300ec19d8b1700c2313c9d38c3c80c30184628803b06762c5c05984b510ce198c62384e30409018661e830b187a00ec19d8b17156601844b5817480c330f4559808f2aae2fb40308c3d1566023c0bd803b06762c5c1a287c50ee6424c9388bb080c305ec61e803b06762c5c1a287c50ee62acc0c18c3f0c52023c3948c4f2aae021c5f68b75279212a45d8403b826e00ec02993612b42037419d8071001e02cc43384e300c21d34166910705e211642bd861680c3037419d8071026e47843e2881b10ce014c9b080610e52223c92d8453032a31f415d406181ba04dc029803b26c206e419d807110ce138c030854b027d018643384e30166067c0308c510cc612d4951813f188e0eaca71406190ce067c2718061007a45c2030c1e12b6500ee06e833b0076018407d8453022503ee029803b02d21c7403080dd067601c407d8c510166219c33184b509c64a8c8bb8c47027e154c21c95e681f7037419d807101f6233461d40fb80a600ec0b4871b0e6e037419d807101f605ec1a287c10f5a05dc054815321d208f40d5933d119a2f3a0bbc0dd00a600ec0b48737067601c490a40fb8dc21a041ea80fb27c21c0c51a4113990e0c2c8f24103955e207201dc053020604dc7bf803b1d5a06d4b1e8237041a072431c8e3303e6216c7b9410380a600ec11b822f026e568406e833b00e2040c0bb845302263bcc941417780a6078c01d410381ba0cec12d89e90162427201dc0dd02ee014c0d0955d01ba0cec03881bd0f7e1e8c0d0803b010607ac29e94270446070c05180b10205070e06e833b00e206f43e28773010605ec93894270a7a037419d807101462eac43380b111b106f619f833d02f628e20d0c03b010603745038b731e262d020bbc33b245200442d5403b81ba0cec0bb830502ee048c06e805303424324503817b067601c45b98d230f7a44f45a080ad026e072431c8f7f007615746da8b8b0f1e1d642d987b50b06090a01dc0530c723a94771803b1b2a084c76d417780a6068486480dd067616ac756813701ba0cec2d58f7f039218e42ae8db517161e3c0bb875921ce06f20d0c0dd067604dc0e48639034216ac7bf8ead0aba36d40bb8ce70a5e06f631c81c28163014c67180b11789068609180dd067600449148ead01ba0cec914887f039236d40bb821f1ee905de0298f8081bb035c9258177137e04dc02995a126c203743488d191f7d03760388a2302fa26fc60287b91802301c39c8053034205549148453263e550c74b8ba1015a0dfc0418bfb2756037411b4155980a0554361925b1805068627194671cbd05de06b924b137e301c6028a2300e204dc0298bdf213a1b144d1817d17fe568409887b91532300474b8e5f02ab47ac93641039462281c2f98a3a81af014c09b86f0818f014c9b040bb9c8a0a347e540b98aa2049c8f240958092076c04a8367050e4b6c2fa8e9c812b0694a1789b280ef0834a1c885680eb014c262405d960632c469c91e48047014c09b9361036a00349258073001e1bb404a802300ee0f647c28c868047003c029813726c206d437680950a3a5684006805d00ae01cc28d85170fea02e407680232a020f1c20980751cf600f44214075a9e6210a006d24b00e6014cb31851d00ea02ec006922303f206d497683ff018e345417b826c818f07e403980c717aa3d9a063c51d07fe014c3108f67057a020c50b82f9090502ee09b807f80a62712006c51d00a600341ff81b4801b017402b8073001e003428d85170fea496c3929244801b14741c980752cc60174034807f159a43942b28377007a492c09b805326c2549c0068155169501fe28e839300ba015c925807300fe05b409b80bb001e014cad08f69132e235205dc137001e014c03895a1132e1ca47c68fb9074e3f0203fc075026e598c02e8057249601cc0298d3f10ca028c67581c7049e45cc0f4407580a6598c09b84f3138a01cc28281d9001e271c10c80692cda58f407780a3260e22ba039c07300c6492c03a812900d209c45a5407580e604dc0dc807300ae003c02e807500c615943ae818100a62b34acb820a80eb01cc02e800f13ee01cc03180691ece01fc49340738302014c03980bb018e044c180807515865654acb4075817601cc007805301ae0edc3ce959700a601d43dd40d7817601cc007805303ca05dc3ce40c7817601cc02980c70a3a18a406b953503e200dc6e640d78176159403980c711ca02ec007805301ae00244a040d79586565a063c0d7193a0164007805f0eba01cc0c08053159a1e74080891d2782031c9ba87650a6e245489a81b9076e19542a080530e9a3a7484695d10205035e00780bb00e6014c3ce80d703ca05da06bc0bb1ece04a406b83bb002200140ee407380e602ee09480ba8143) (ReplayFast.packedGroup 6 0x2f840988c14810b28945fd8c13096e526c40c8615102e1eb40be80c90152054c0568ba300f208f48748bc7035601f4161933c80fb04dc1ec800d1f0901e65128bfb096e526c40c861502fa03240568ba30e86495460481c31821001e0318b0500be0e7c6088747026a28940be896d12e201e41f18159001e056c06880cd02da01f4294918f0f0a226440b8813102a0224042808d02a2054c05580af174620143d9913916c21d7c00387a1106a1f543ef87e7022e046c60780ed023a305428d932d08a2037c1b58257053e21741db8be103de07d412f95631e9504760b692a70a160f6c8b480e8823705f43a38529103220f4409880910de488438a86c9029617c42d285f8822f0d5c66986190be103b607680df0cba4d6c12b8249182903b6214843d088603a460684ab092e203c850407d83b205b203cc05f00b2304451280fd03aa03f407f8c110e8e28940be896d12e205b403c80cd02c607743b68385022e303c0fe8be107b652748c7878511321b2c9078089010a02ac41682ee80f301e4031805f1822003c26c807d0eda03b425e407d82da289408e811b181e07f45f0878511321b2c0578ba32c52302412a870d08521054250832c80f3304451283bf03ae0774007807d00f21db20eec16d01fa03fc608874702c61db41c28117181e09d45f0416382da289405481630f0a076627184fb1a0e07f492680e883af03f402f805903ab0554054856b0f09056614f8acd07c6018c5828c11144a05f421183b103aa05640c081d70e1a10645d1961310a22f1a0ebc16d0e8e28941df83c9181e07f4437918f11321b0c365808d174630545f092a716c1075656683e300c624741b68d6f05963d9a0c8c38901e20642075d3e329061c5c510409b89c6057404d80eb038f153c0aa41c387520df455d41bd804e08da0dac2f101c5068e483812508de36f20c9c7011085062602f8596801b018c006405780ae237a0bbc1db046905d603c827882d3014ca4b414580a647520a1c1a3225d045602995a0822305d42e840b1806605a2025c40f0f61007600e804787760a7a01ec39f003b12ec009c01d0026147407e803304ce07c2009c01d002649cc0c092ad2102474c73b8da5022a0444013817700962324b36803d008e451c1fe404783023ccc251839b0a86186a01ec47f27e6128c14e401d8a3a18a400e803d255a39dc13b9633082d00f600e803d00264e5c143401da4e600741708137020607840c48047051e0e8a00ec51d0c52004c0c0801d255a420473b811104ee10642f080b1274a14d490b8e8a803b0b7400981810881004e941814503aa1474087862902ba06740c9928308aa050c0da8013028a024c0ea809b0a3a043c6f281bd07fe431429c85490a6a4e4c00e41bd8c52043c00a8653027e57dc77e860d218906d60a188c88327060443e4187830e28120c5c063004d05261df84c2802b06f403181b5031606d40a48053002a0aa42b980110e02489c0e181930146085a0e1c0531b8d05260da922700b6250a00ac053053e05249fd81df038606f4029829f27f606d403a814900b600540e381c9077604b45238ac917120aac0468db71b7a36fc6e08dc509fe14c20e3c07500b6489c1dd812d148e2b245c48107011a4abc6d981d11b8100560da829f05ea06f402985d31a2e1bec0e381c90dc601641d8800503ee00520e3c1b500a606f41ae80510386018c4fc8b0715be08b452e41c3836a00440c541bd80a612ea0dac053003612ea0d0c0530e09067e02980291389065620d819482c30584582419583720ecc9b480f51599063603184ba830f0424a4241838146016c421417f9ce6386a0bdd5e900de08ea007c00f1a250156007805482ef003c10c4175801e0ca20b4c00f04dd05760078dc282b7003c3ce4155801e061a0a6c00f164d04fe007844a81db003c43c40e3801e3b62069c00f1101034600780ec80af13dc63a4047a91a0c741d083a71cf100d601780e321de1f4420e883f1f8d009e0138035027e502c1f6857b008e015c9ae83e31ac2355400780d12a2a1a4429a8e9d29e61144638839b029a034a068c3f902aa009c01a813f28160fb42bd804700ae4d7456683e31aaa3584002800f084a056c0ae80d10a0a0c5420640d1801e262c7ae82b7148227a406c8f4305e61bf439a842701a105769ac8631131614647ae82631481056e1fc81551ac20e2a0aac047004e04fc011940a827f009c1424047804e35546b08005027d009e6aa8d61000a00d402d81e125be5034ada80ff2ce62d7429d839d008e49cc1a69159004e1c74a5792a3099d011e002815505c100769398065008a1db407f82c3008e2d741709217099e192c22c8fe109d6180400e835b06d20cca0aad2170c96133c7c28b12827f4de41e84113807600347c24103807612ea049c01101264e7c09b8433053d024e0ad80630126014c0f1815c81f7014cad082608127014c3a6815d23aa26344e295190af60632043c2d104d1020602988b680c3018401d9273162d018603080812516024c040928b00c2301433f8a2302fa00ec37086810f723004043852b13ba204c40c87130f6618540c080612516288c0be803b053e485cb3b8af30192474c5ef909d0c863be2043ca2302fa301434087b918021aa437081811a32485c97096771cbe474c84e8154810349cc0308a990102))) (q (q (ReplayFast.packedGroup 6 0x3152012c025005100c60ba876c8053002401885f70026014c118804b008600ec1db80290026014c01b9597008b001c50484b916ed00de0148043008a012c01d83b7009a011c00281a1001a048401b403b8052003401d927319710136009800d15ba05e40d8404b808e06e2021c043008b450400992ac808700a402985f70062004c118810b001a0b0c93980432b4a563405b83cf008a01fc002830d030e01f456c4045802604aa021c031002604ac939800d00a617dc018801304620b0c0148639008618ac238800506622b543558ad9020e02d41074043822a042c009807f061a061c6da93cd06220232018c031007717dc00981ba806f070469e81be80630034645402980520834009800d00a61eda014c5f7004b0654004c01300a60214014803700120094acb9273004a00240348085004e01c4018803b16ce28146a182468077004c0298236806300340434025801a00940d489b4804b0094042816d001238c40189273000d00c613684112a8d0096042816d0012004c07880251c6204046d98185024e219c0034025804a485c006804a804b002428e8085005200dc013800d11ca014c566803b004a010c7b3804504da03a40a684db0afe00c4afb4043801a0282012c03b001a02140148009159a0f8c0348037004a009c2e58541273203c41b6818500860b2c35480f9260e1274ac180e88087014c31c80c91c6201146808ed7052a402a01dc0850052002456683e302da01a4012801300a618e401d85cb0a824e641b68185000e010c0648e312c5a219c68081271b9d010e0068009159a0f8c01d854127320db40c289b48077002428e803b001a010c29b859d0c6204f41368f67009749cc16540438012003456683e327320db40c2800700862c4408389b524fd010e0068009159a0f8c9cc836d030a239401d81b917d6010c4da8045893e0322021c00d010a00a40048acd07c60db40c2800702e601a4012802701d2038c64389b501923d9c1d380550e9607b201dc591009d002601d8008807b55940744009801a00249398007058602cc06e826c807749cc00480070586219c27192730012001c042816d0a3a03f41618029006e02ccb16826d03ce03a4352849b04f606d42464009810a00a401b801300a60d0c28e80fd01fe021401480370026014c00482c70771002601d851d001a03f407f92730586021401480370012004c02981b9080601840b5829704a100ee07a8085005200dc00688e5053e2fac7c24029801a019402491f324e600a40dc80050076147404086ed033a1d34083805d1f0a010c096403b80520034032804923e632340029273001a02043a68f8500b900a6006806524e647cc01388e50026014c8ed8029009e03d4313851d033a0ac4018845b136a134445a4029853e1944324800d00520194022876d058e476c8f988e500a614740ce836109a646a401d4029858e476c006806516ba49cc47291f3004e1474314819d027e00c403880290077004c029964f09b60cdc03c4013801a00cc00988e5013e0214009c04724e6004c03981950126020c01d8acd07c657a466f811523f60bfc26f8729007a3df201dc1b9002601cc04983b7221633ac28d8cdf0a2e4f3401d403d8f62012c1f4837e807749cc0398093001a0274a51803b235a2bbc7ae403b801a327484681d2802706540198093001a014c3b580bd00760edc88592b32516034402c85c3031205540a2873724d2232401e8005009a0abc020937901e626cc79d80130a2500f600680530c72026c198403b817a06e200bc4e30e324a1402b40138d06086c7ad400d801a004c039400d80de0e7c00980170019008e1cf80268027078403180130019005e01180a28027004c0c1400d80c6003400b81db01cd005e00b81370225005e0d783bd035e014c1db81bd002d0036055800d014a018c01d924b007a04dc0098f852cc601fc5b785ae814b04dc006806302250036055800d002f018c925801301ae1202006c063031602ac9258137018e014c00680691272005c09680a501ed02ae029818b046d01f6091874b0ac601f45a4831109fe02d41bf407d97063c545da403d80c602ac081807d026e06e4063851d0dda067c01e4041845e4aca01ec1e11f7601047c28f8f07fe390c148846f04da03a407e803d05ba36bc9838f428083078402040ab826e014c7e3407d80fa01be031803a8063159c018405580a618e402a8ed725363b4202ac0530c720d440e7929b018900c61dd80c906c60054018806f264a24cc31c86490ca214741f98db32b2e3db41e280e91ec602ac1ff82c70ada01547b340ab819202ac7b7406f826a0eec4728073221500c6018806f1d5500c6755932524e601cc31c80151266114406483630062045cacb8f6d0a5a1b844fd4117802a08da037c13500e601ba064c0c91ebd03b601380df80c64de2064c565053d03167968ed1039a3fe2055c46d1ecd02365ab8b828113134c34a925f02e101e645a80e8800f304c3a1808900f2001c0ca8c09144a0a7c0be808d076245d492a86151ade206407892170a52226c170807303f90236609874300f2001c0ca8c09144a592492a408980c601e2003c00700f10216009807280f328945fd8c13096e1d0c0428b0506720b3c062925500f202a40568bc7181218a45d1808902da004c0944089944a02345b0923b033e) (ReplayFast.packedGroup 6 0x1f4008804c80cb01f40268011009600e434d807d009a0024027817d006245340c082c32416019203ec00900961d0c01a84fb009e12d4a4d8817109e20040be82d501c21a0c3dc847b0d7600e4214869922ed01be006800480d70b5403a403582c200d452b8011000e2c3c0358b090d8601f44f8817d020e17b434086ee80d7001c587807d13e2478c40c883d00d602044568ae721263baa01ac03500d6048c0a04035802a0204042803480d7020400a807d13e205f401a808515f601bc0408015006a01ac042c08113e201f40fa8ae702c22262040c02f15b101be0088b0f0d8a1554003406b95f601f44f8874714ae0414824800680af0d7c003404580f216a403740278b9a1b0c3638830804b00941a14017802e009a01ac045046500ae0408c2f145a012c0158aa5006a2ea42e48006806b02046178a2d009600ac55282ab16ce001c0b2909317d100ae0408c2f0ade012c00a8007054213f4442881510321fac41c883d115a2ea402b850d211600d4015806b01060fbc1df81190e1a48741c68be902ba05bc5b3406b80ae14340258007145a0204617856f110a206441e88ad1752205441c84fd05420054709809116ce424c5f485132a75015e0258007145a0204617856f110a206441e88ad1752205441c87eb09fa0a843a38015183e021460c805700d60efc86683eb16ce424c5f486c509821bbc33c846d0dce132c84f406b8c6a02fc00380150e1a105403580350c420e2435940578096001c0408c2f0ade221440c883d115a2ea460f8085183218d405f88150fd613f41508057002a020ca5083f107de30141b183bf0e1a0e2461284ab214604ec17187aa810b012c0038081185e15bc4428819107a0a843a3863e810328b4025800700222a9424984ff1752020408f92a7095e2d9a040c04b0e8e28b45f495110fe501fe00b894280eb1c84755801781be25e400b8015046601d400b83f9002a559414280fd01fe0a5c074407582720fe4097954500ea003c0fd826a80eb005c00a8232805f01fc108820d00ea00bc03fc20d031645ba028c0251169002e005829e80130024028407d8012022a03cc009021901de004813280e70024438407180121892037c009163501ae004824c80d30024640406780124762032c00912350186004932480bb00242e3405780121d4a02ac009174d014e0048c16809f0024515404d80122a8a025c009185500e60048c22806b00242134031801230b2005c009084e00c4008800b0e0200e4051800d10ae001401a4039806200440c9403580c605e2018c011007200c401a403980724e2201ac7010466502a018c0310dfa4eac285818e801700c416c800b0a16002421183ff084e3f4c031859a80171bf437b88d700620b64380800b031e03940a1803500960ae4026404b80621bf437b88d7001603940a18035031e1c04025804d908613c2025c00908460ffc01886f70dfa264439940358dfa063c37b870109c61264aae822f24d6028c36c8239072d00c600484010845002e2bc80cb028e002c088401980b635341a188b50032076c02480ff01fa1c4404485dd05b214d200cc00925be016c45a84e3068600a407a82c3000a00d400c8231026617b402580310216004458d82df0515012e004805b00520d0c96f8035003208c409985ed01ea00146a6850f1c063e1411c804b0022042c5b6806315be1aac0d18d808097002458d806316e900c602d83431a9a143c96f80f508a23e140bf8fa1024a11aa00cc05b1a9a0d0c45a8bf70bca00642698030806b08345fb90c8805f005442b4023850e008c1438025001a0a147c1805b009600a47e48e471f2600bc2ad8dc515a6158411081250f9e27bc04b800300ce01ac7a48fa70bca0cdc01a404b802e50e2023c0090975011600b822e807b00cc01e40438bea038a01ec015002e004431d403b8012063200bc18b002d00de00484bc80570024211401782be005c0158285034e009c3b59545001d00ae0af8138802f03b400b8225007208ac041802b00761c2ca8c85270afa33ac9c4939f01d23d3c17b8503006e030201dc017045606b4004802b00a21d1c00b82250106292401d871906fd00ee52480ad015e03048fc8c6c802f08ac0148225010600448cd80172aca00240288849053e108c66e824a806f002427180510566337450e402ba3365592014cfbd001204d4722802b00523afa015c0370056018c1cf80251f223914076802f08de3f1c1b787cd0eb23f2c0d986ad050250342398f5911563c9a01bc02b00b2018c722803701fe0034002803b1d7e4b7c0d28fcb05023d6201dc27d1eb20abc96d8537052a3f2c5f380d5054a036468f4037801204d47b6890f01da02ea015c027040500a61478f80804b002416040139dee0012006c1350013002402380090056065401281b9076e003496f844f007a004c0298342801b00dc0dc8009076e00940098053046207ac1a18009032a003402c927300560b0c014814501f60902014d273000e0024006805900be00ac07f81950586004c3a6802910ce138c06940378372002401583b7032a49cc16180250026014c1a18077008900ae14f80250026014c00483b706860034004829f07760164939819507620edc03980130c72001c014874d02d203ec4da802a805305b42b18029164a0b5c635402982da219c63e81090972)) (q (ReplayFast.packedGroup 5 0x4d742708dae802700340cc800f0392065c002857126ba0b6c00988952856042c06785411d3a010c60d402183921a8402482c88027004400582db0025007616d926b002750ac74e8286801f065c0e4800f002601d402c800d000a124407e876b00b600cc0aa8041048a05dc01f4013839209fc037400f8392003442c81c900b200340e881cb1e4a0b0c019800f26ea0714319908d04021242007c0ef03920b0c3bc84908017001c0048ef30b86011a004c087000f00240058047000e00ac516856f183e309c27291e31026457c3f888091752003c0778013184a46dc21584ab17d2053c1be801d183202fc3868909077e3cd4552401d89ca1dc48f14013945a549490b8e211831003e01a8009008e001c0058c1f0ade1d1c516802b184e13948f1915f1752003c2d185a5103220f440988090fe2205c4028985130200bc5e6832f003a309407880131832187466d83c106fa129c31f80270899004e0158c270016011c05f917b108e004c38e831f11961b0c36593ab02ae30bc8c18be8801f28b40158c2709ca478c40c883d1026202440b880518c2052c60c80bf001e2f340098c25003b12ac0534013a2f6211c18f84290291003e0158c2701de549461291b709de2fa44848aa4800f002400580350b52001c51384b5001e008440b884f06b212d42d487470e2e0b5435e400f89f213ec517801113bd001e003800b001e13dc47484ff0429003e00480350b522104007808f05aa05f400480350b52002c07584b5042a01ca007d18f0011002e0048047005e002c5168b670e8e003c617800707be2a942e1840900b2026a007c00b001200bc5b3801d154a001c66a8a2c8017011c1518013000e0054005850b001d002e0098007002a002c007c01100a200f4051400b802600dc0238007002a012c14f80250072002c22b83cb001e00c406d848a809700f4a214039800e0054012804709a6004c0058f0700631db403f401380261d0c00480350b52001c00688bb006217b41488a2f18520efc0be878527ca054438a961e80630054014401390e61da40038009006a16a46839155103220f431e85ed145e33545534009808e013c0be804b005e01dc00480390962526c40c86150026013402c84090106057404c80c30162043c054876c803b00f47cb40138096013c00480390962526c40b884f008e1d0c00982c30fca001c11482930a45004e03580348013011c025803500d6011c01a829f0012013400e80590762004a004c04b0e86013c0048055015a015a004c04f008e00240c88053015e012c3a180568013012c3a1804f008e002403e804d00ca020401884f901e2017c02c81c68103) (q (ReplayFast.packedGroup 4 0x43ac03080048003005c00586e1003e019c0018000803f1b840118681004d004e370868100464de40338000801f4d74003400b805e0092003c017007600bc00f896700b6001c0148013001600840db802b001d000e00180448057000c05c4027800601e2012c00300ed0086001810a803f000c65c401d800627aa00dc00315c900660018a128023000c5c8400d80062e62004ca110007011c006800926ba000a004c0170ae2000c03d81b68007000c03180088007005c031829f000e006c03a801f002201a402c83b700be03f477781550152048c00d839f041a00a400c801d00264854237848500060334103815d001d007e0db85708003000475e401d80023aba00cc0011d71004e0008e1a801f364c000c001054600040ff800e8003003c0238013050600541cf802f0002065c014801d28da1e240bd845100221a42009c015032e0a0c03a80f51dde00bc000802d03361e4c3e980f50032007497b816700260a3c721401d9c6a0a3c7b8401382ce0a3c71a83a71c7d003e0cb8286800307240078001000e0b44390400f80de003c0cb801300b608da009c0490392004c26c8197276209143b6801f007d004e0e48001000e0084007819700e2002c18b806f00b602540364001832e004c000801d26b9004e0e4819700262d7402e80050092) (ReplayFast.packedGroup 1 0x1005e001c0058009007600742d4801324d60062000c0070076003c16182db02fa0054014800124d6002c017829f001a006c2d494350022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30171 : (runProg 6 (evenMask 217) (s30171,get4 s30171 0) p30171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h40 h48 h68 h72 h74 h76 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30171 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7674,(R u1 Z9 1)⟩,⟨Z1069,(R (R Z4782 u72 72) u124 124),Z1069,Z1069⟩,⟨Z2006,Z5711,Z2006,Z2006⟩,⟨Z2788,Z7015,Z2788,Z2788⟩⟩,⟨⟨Z244,(R Z4000 u72 72),Z7813,Z244⟩,⟨(R u26 Z1298 26),Z5087,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2170,(R Z5872 u124 124),Z2170,Z2170⟩,⟨(R u26 Z2978 26),(R (R Z7157 u40 40) u74 74),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4274,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1499,(R Z5256 u124 124),Z1499,Z1499⟩,⟨(R u48 Z2364 48),(R (R Z6370 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3220,Z7281,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4545 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1783,(R (R Z5388 u102 102) u124 124),Z1783,Z1783⟩,⟨Z2594,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2594,Z2594⟩,⟨Z3455,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7711 u94 94),(R u65 Z32 65)⟩,⟨Z1096,(R (R Z4847 u72 72) u124 124),Z1096,Z1096⟩,⟨(R (R Z2079 u72 72) u102 102),Z5737,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z2820 63),(R (R Z7046 u40 40) u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4044 u72 72) u124 124),(R Z7843 u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨(R Z2236 u108 108),(R Z6120 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z7187,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4334 u102 102),Z669,Z669⟩,⟨Z1516,(R Z5282 u102 102),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4624,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1820,Z5454,Z1820,Z1820⟩,⟨Z2647,(R Z6912 u108 108),Z2647,Z2647⟩,⟨Z3524,(R (R Z7542 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,Z7740,(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R Z4875 u72 72) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,Z5768,Z2121,Z2121⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4156 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1393,(R Z5164 u102 102),Z1393,Z1393⟩,⟨Z2304,(R Z6192 u94 94),Z2304,Z2304⟩,⟨(R u63 Z3126 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4444,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1629,Z5317,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6500 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z965,(R Z4688 u124 124),Z965,Z965⟩,⟨Z1873,Z5493,Z1873,Z1873⟩,⟨(R Z2694 u124 124),(R (R Z6956 u24 24) u88 88),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3616,(R (R Z7561 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3878,Z7763,(R u68 Z183 68)⟩,⟨Z1277,Z5068,Z1277,Z1277⟩,⟨Z2144,(R Z5802 u102 102),Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z478 26),Z4204,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5205,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2347,(R Z6252 u94 94),Z2347,Z2347⟩,⟨Z3177,(R Z7244 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4502,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5364 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6612 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R (R Z7503 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4758 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1934,(R Z5654 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3656,(R Z7626 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7685,(R u65 Z19 65)⟩,⟨Z1074,(R (R Z4790 u72 72) u102 102),Z1074,Z1074⟩,⟨Z2013,(R Z5717 u102 102),Z2013,Z2013⟩,⟨Z2797,(R Z7020 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z258,(R Z4008 u72 72),(R Z7827 u40 40),Z258⟩,⟨(R u26 Z1302 26),(R Z5118 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z6046 u24 24) u88 88),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2997,(R Z7162 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z630 15),Z4288,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z5263,Z1504,Z1504⟩,⟨Z2368,(R (R Z6378 u24 24) u88 88),Z2368,Z2368⟩,⟨(R Z3227 u94 94),(R Z7286 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4550,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R Z5401 u124 124),Z1796,Z1796⟩,⟨(R u49 Z2606 49),(R (R Z6894 u40 40) u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,(R (R (R Z7524 u24 24) u40 40) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R (R Z7718 u94 94) u108 108),(R u1 Z41 1)⟩,⟨Z1112,(R Z4853 u72 72),Z1112,Z1112⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨(R u127 Z2840 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z4124,(R Z7848 u108 108),Z300⟩,⟨Z1363,(R Z5148 u102 102),Z1363,Z1363⟩,⟨Z2241,(R Z6148 u74 74),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4350,Z690,Z690⟩,⟨Z1520,Z5295,Z1520,Z1520⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6426,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4640,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5462 u124 124),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2665,(R (R Z6918 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3566,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3848,Z7744,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1171,(R Z4888 u72 72),Z1171,Z1171⟩,⟨Z2131,(R Z5777 u124 124),Z2131,Z2131⟩,⟨Z2891,(R (R Z7096 u74 74) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4168,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u26 Z1398 26),(R Z5176 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2319 u47 47),Z6204,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3138 63),(R Z7222 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4464 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5326,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),Z6540,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z970,(R Z4704 u124 124),Z970,Z970⟩,⟨Z1912,Z5601,Z1912,Z1912⟩,⟨(R Z2699 u124 124),Z6972,(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3620,(R (R Z7565 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3883,Z7767,(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z5073,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2148,(R (R Z5814 u102 102) u124 124),Z2148,Z2148⟩,⟨(R u113 Z2946 113),(R Z7128 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4224,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R Z5213 u102 102),Z1465,Z1465⟩,⟨(R u48 Z2351 48),Z6298,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3197,Z7249,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1733,Z5372,Z1733,Z1733⟩,⟨(R u49 Z2551 49),(R (R Z6636 u40 40) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R (R Z7508 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z1018 u88 88),(R Z4767 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1944,(R Z5661 u124 124),Z1944,Z1944⟩,⟨Z2753,Z6997,Z2753,Z2753⟩,⟨Z3671,(R Z7642 u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7692 u94 94) u108 108),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z4797 u72 72) u124 124),Z1082,Z1082⟩,⟨Z2024,(R Z5722 u102 102),Z2024,Z2024⟩,⟨(R Z2803 u102 102),Z7031,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z263,(R Z4018 u72 72),(R Z7833 u108 108),Z263⟩,⟨(R u26 Z1306 26),(R Z5129 u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2191,(R Z6084 u108 108),Z2191,Z2191⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7166 u74 74) u108 108),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4306 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z5268 u102 102),Z1508,Z1508⟩,⟨Z2393,(R (R Z6388 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,Z5407,Z1800,Z1800⟩,⟨(R u113 Z2623 113),Z6901,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R (R Z7529 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R (R Z7725 u94 94) u108 108),(R u1 Z45 1)⟩,⟨(R Z1125 u88 88),(R (R Z4859 u72 72) u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2105,(R Z5753 u102 102),Z2105,Z2105⟩,⟨(R u127 Z2849 127),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4128,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,(R Z5155 u124 124),Z1370,Z1370⟩,⟨(R u48 Z2248 48),Z6172,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3087,(R (R Z7206 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z694,(R Z4364 u124 124),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5301 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6446,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7341,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z943,Z4649,Z943,Z943⟩,⟨(R u68 Z1851 68),Z5472,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,(R Z6939 u40 40),Z2669,Z2669⟩,⟨Z3579,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R Z7752 u40 40),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),Z5058,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z5788 u124 124),Z2136,Z2136⟩,⟨Z2902,(R (R Z7102 u74 74) u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),(R Z4182 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),(R Z5190 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z7230,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4472,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z6558,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z985,Z4726,Z985,Z985⟩,⟨(R Z1920 u102 102),(R Z5615 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6983 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,Z7574,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3978 u72 72),(R Z7799 u40 40),(R u65 Z225 65)⟩,⟨(R u26 Z1290 26),Z5078,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2152,Z5842,Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R Z7134 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4254,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1490,Z5237,Z1490,Z1490⟩,⟨Z2356,(R (R Z6352 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3201,Z7256,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),(R Z4519 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1737,Z5379,Z1737,Z1737⟩,⟨(R u113 Z2571 113),(R Z6656 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3395,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z1046,(R Z4773 u72 72),Z1046,Z1046⟩,⟨(R Z1950 u40 40),Z5690,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2769,Z7001,Z2769,Z2769⟩,⟨Z3680,Z7650,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7700 u94 94) u108 108),(R u65 Z28 65)⟩,⟨Z1086,(R (R Z4836 u72 72) u124 124),Z1086,Z1086⟩,⟨Z2029,(R Z5730 u124 124),Z2029,Z2029⟩,⟨(R u63 Z2808 63),Z7036,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z281,(R Z4030 u72 72),Z7837,Z281⟩,⟨(R u26 Z1311 26),Z5138,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2212 u47 47),(R Z6108 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3018,Z7173,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4318,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),Z5276,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2399 u102 102),(R (R Z6400 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4610 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1814,(R Z5417 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6908,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R (R Z7536 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7732 u94 94),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z4866 u72 72) u124 124),Z1129,Z1129⟩,⟨Z2113,(R Z5758 u102 102),Z2113,Z2113⟩,⟨Z2859,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R Z5159 u102 102),Z1382,Z1382⟩,⟨(R Z2266 u12 12),Z6182,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3093,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z706,Z4426,Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5306,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7395,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z952,(R Z4668 u124 124),Z952,Z952⟩,⟨(R u68 Z1860 68),Z5488,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,(R (R Z6951 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3596,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3873,Z7758,(R u76 (R u68 Z176 68) 76)⟩,⟨(R u26 Z1236 26),Z5063,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2140,(R Z5797 u102 102),Z2140,Z2140⟩,⟨(R Z2909 u88 88),(R (R Z7111 u40 40) u74 74),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4190,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,Z5197,Z1425,Z1425⟩,⟨Z2342,(R (R Z6238 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7237,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4484,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5356,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6596,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7499 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u68 Z999 68),(R Z4751 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1930,(R Z5636 u124 124),Z1930,Z1930⟩,⟨(R u113 Z2732 113),(R (R Z6987 u94 94) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z7584 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3986 u72 72),Z7806,(R u65 Z233 65)⟩,⟨(R u26 Z1294 26),Z5082,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2156,Z5851,Z2156,Z2156⟩,⟨Z2965,(R Z7142 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z4266,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z5245 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2360 48),(R (R Z6362 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7270,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4532,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1761 u102 102),(R Z5383 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2575 113),(R Z6677 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1053,(R Z4777 u72 72),Z1053,Z1053⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5707 u124 124),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2778,Z7010,Z2778,Z2778⟩,⟨Z3688,Z7664,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R Z7678 u108 108),(R u1 Z12 1)⟩,⟨Z1070,(R Z4783 u72 72),Z1070,Z1070⟩,⟨Z2007,Z5712,Z2007,Z2007⟩,⟨Z2790,(R Z7016 u40 40),Z2790,Z2790⟩⟩,⟨⟨Z247,(R Z4002 u72 72),Z7816,Z247⟩,⟨(R u26 Z1299 26),(R Z5093 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2179,(R (R Z5898 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u26 Z2981 26),(R (R Z7158 u74 74) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨(R u26 Z1501 26),Z5258,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2365,(R (R Z6372 u24 24) u88 88),Z2365,Z2365⟩,⟨Z3224,(R Z7283 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z787 79),(R Z4546 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1786,(R Z5389 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2595 49),(R (R Z6890 u74 74) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R (R Z7714 u40 40) u94 94),(R u65 Z34 65)⟩,⟨(R Z1100 u24 24),(R Z4849 u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z5740,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z2826 63),(R (R Z7048 u74 74) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4046 u72 72),(R Z7844 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1355,Z5145,Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R (R Z6128 u74 74) u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4336 u102 102),Z671,Z671⟩,⟨(R u26 Z1517 26),(R (R Z5283 u102 102) u124 124),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6414,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3252 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4628,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1821,(R Z5455 u102 102),Z1821,Z1821⟩,⟨Z2654,Z6915,Z2654,Z2654⟩,⟨Z3528,(R (R Z7543 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7741 u40 40),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z4883 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,Z5771,Z2122,Z2122⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7092 u24 24) u74 74) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4158,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R Z2316 u47 47),Z6194,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3127 63),Z7215,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4458,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1630 u24 24),Z5320,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6512 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z966,Z4692,Z966,Z966⟩,⟨Z1885,(R Z5589 u102 102),Z1885,Z1885⟩,⟨(R Z2695 u124 124),(R (R Z6957 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3617,(R (R Z7562 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3879,Z7764,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1280,Z5070,Z1280,Z1280⟩,⟨Z2145,(R (R Z5805 u102 102) u124 124),Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R (R Z7124 u74 74) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4206,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,(R Z5206 u124 124),Z1447,Z1447⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨Z3194,(R Z7246 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R Z4506 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6614,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3335,(R (R Z7504 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z1011,(R (R Z4759 u72 72) u102 102),Z1011,Z1011⟩,⟨Z1941,Z5655,Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R Z6994 u40 40),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7631,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7687,(R u65 Z20 65)⟩,⟨Z1075,(R Z4791 u72 72),Z1075,Z1075⟩,⟨Z2015,(R Z5718 u102 102),Z2015,Z2015⟩,⟨(R Z2800 u102 102),Z7025,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z260,(R Z4012 u72 72),(R Z7828 u40 40),Z260⟩,⟨(R u26 Z1303 26),Z5120,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6064,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3008,(R (R Z7163 u74 74) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z631 15),Z4292,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1505 26),Z5265,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2380,(R (R Z6380 u24 24) u88 88),Z2380,Z2380⟩,⟨(R Z3228 u94 94),Z7287,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4552,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,Z5402,Z1797,Z1797⟩,⟨(R u49 Z2610 49),(R Z6895 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R Z7722 u94 94),(R u1 Z42 1)⟩,⟨Z1121,(R Z4856 u72 72),Z1121,Z1121⟩,⟨Z2084,(R Z5750 u124 124),Z2084,Z2084⟩,⟨(R u127 Z2841 127),(R (R Z7063 u74 74) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4125,Z7849,(R u15 Z305 15)⟩,⟨Z1364,Z5150,Z1364,Z1364⟩,⟨(R u48 Z2243 48),(R (R Z6152 u74 74) u108 108),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3068 u124 124),(R (R Z7203 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z691,Z4352,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5296 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6428,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z917,(R Z4644 u124 124),Z917,Z917⟩,⟨Z1845,(R Z5464 u102 102),Z1845,Z1845⟩,⟨Z2666,Z6928,Z2666,Z2666⟩,⟨Z3572,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,Z7746,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1174,(R (R Z4892 u72 72) u124 124),Z1174,Z1174⟩,⟨Z2133,Z5778,Z2133,Z2133⟩,⟨Z2896,(R Z7098 u74 74),Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4172,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1399,Z5177,Z1399,Z1399⟩,⟨Z2326,(R Z6208 u40 40),Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z7224,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1655 u94 94),Z5341,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6544 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7424,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z972,Z4708,Z972,Z972⟩,⟨Z1913,Z5605,Z1913,Z1913⟩,⟨Z2700,Z6974,Z2700,Z2700⟩,⟨Z3632,(R (R Z7566 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,Z7768,(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z5075,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2149,(R (R Z5816 u102 102) u124 124),Z2149,Z2149⟩,⟨(R u113 Z2947 113),(R Z7131 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4246 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1469,Z5215,Z1469,Z1469⟩,⟨(R u48 Z2352 48),Z6302,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3198,(R Z7252 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),Z4516,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,(R Z5373 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2568 113),(R Z6640 u40 40),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,(R (R Z7509 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1023,(R Z4768 u72 72),Z1023,Z1023⟩,⟨(R Z1945 u40 40),Z5662,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2755,Z6998,Z2755,Z2755⟩,⟨Z3672,Z7644,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7694 u94 94),(R u65 Z24 65)⟩,⟨Z1083,(R Z4798 u72 72),Z1083,Z1083⟩,⟨Z2025,(R (R Z5723 u102 102) u124 124),Z2025,Z2025⟩,⟨(R Z2804 u102 102),Z7032,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z267,(R Z4020 u72 72),(R Z7834 u108 108),Z267⟩,⟨(R u26 Z1307 26),Z5131,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2193,Z6086,Z2193,Z2193⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7167 u74 74),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z5270,Z1509,Z1509⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6390 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7296 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5409,Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z7530 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3813,(R (R Z7726 u94 94) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4861 u72 72),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2107,(R Z5754 u102 102),Z2107,Z2107⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,Z5156,Z1371,Z1371⟩,⟨(R u48 Z2253 48),Z6176,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3088,(R (R Z7207 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z695,Z4366,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5302,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z7346 u40 40) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z948,Z4652,Z948,Z948⟩,⟨(R u68 Z1854 68),(R Z5474 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,(R (R Z6947 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3589,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R Z7754 u108 108),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),Z5060,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2137,(R Z5789 u102 102),Z2137,Z2137⟩,⟨Z2906,(R Z7104 u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z426 1),(R Z4184 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),(R Z5192 u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2330,Z6222,Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z7231 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4478 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5350 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6564,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R (R Z7494 u24 24) u40 40) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z4728,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z1922 u102 102),(R Z5618 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6984 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7577,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3980 u72 72),(R Z7800 u40 40),(R u65 Z226 65)⟩,⟨(R u26 Z1291 26),(R Z5079 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2153,Z5844,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z7135 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4256,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z5238 u102 102),Z1491,Z1491⟩,⟨Z2357,(R (R Z6354 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3203,(R Z7260 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z758,(R Z4520 u102 102),Z758,Z758⟩,⟨Z1753,(R Z5380 u124 124),Z1753,Z1753⟩,⟨(R u113 Z2572 113),Z6668,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨Z1048,(R Z4774 u72 72),Z1048,Z1048⟩,⟨Z1977,(R Z5691 u124 124),Z1977,Z1977⟩,⟨Z2773,(R Z7002 u40 40),Z2773,Z2773⟩,⟨Z3682,Z7656,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7702 u94 94),(R u65 Z29 65)⟩,⟨Z1093,(R Z4838 u72 72),Z1093,Z1093⟩,⟨Z2062,Z5731,Z2062,Z2062⟩,⟨(R u63 Z2811 63),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z290,(R Z4032 u72 72),Z7839,Z290⟩,⟨(R u26 Z1313 26),(R Z5139 u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2229,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4322,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R Z5277 u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6402,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z887,(R Z4612 u102 102),Z887,Z887⟩,⟨Z1815,Z5432,Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6909,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R (R Z7538 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7733,(R u65 Z68 65)⟩,⟨Z1141,(R Z4867 u72 72),Z1141,Z1141⟩,⟨Z2115,(R (R Z5759 u102 102) u124 124),Z2115,Z2115⟩,⟨Z2860,(R (R (R (R Z7088 u24 24) u40 40) u74 74) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4144,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z5160 u102 102),Z1388,Z1388⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3094,(R (R Z7211 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z712,(R Z4436 u102 102),Z712,Z712⟩,⟨Z1606,(R Z5310 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z6468 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z960,Z4672,Z960,Z960⟩,⟨(R u68 Z1863 68),Z5489,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2685,(R (R (R Z6952 u24 24) u40 40) u88 88),Z2685,Z2685⟩,⟨Z3613,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3874,(R Z7759 u108 108),(R u68 Z177 68)⟩,⟨(R u26 Z1239 26),(R Z5064 u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2141,(R Z5799 u102 102),Z2141,Z2141⟩,⟨(R Z2910 u88 88),(R (R Z7113 u74 74) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z4192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1426 76),Z5198,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2343,(R (R Z6240 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7238 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4488,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6598,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R Z7500 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4752 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z5640,Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R Z6988 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3647,(R Z7585 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3988 u72 72),(R Z7808 u108 108),(R u65 Z237 65)⟩,⟨(R u26 Z1295 26),Z5083,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2159,(R Z5852 u124 124),Z2159,Z2159⟩,⟨(R u26 Z2969 26),(R (R Z7147 u74 74) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4268,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5247,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2361 48),(R (R Z6364 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3214,(R Z7274 u40 40),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),Z4536,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),(R Z5384 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2576 113),(R Z6684 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z1057,(R Z4778 u72 72),Z1057,Z1057⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5708 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2779,(R Z7011 u108 108),Z2779,Z2779⟩,⟨Z3697,Z7665,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7682,(R u1 Z15 1)⟩,⟨Z1071,(R Z4788 u72 72),Z1071,Z1071⟩,⟨Z2009,(R Z5715 u124 124),Z2009,Z2009⟩,⟨Z2792,(R Z7018 u40 40),Z2792,Z2792⟩⟩,⟨⟨Z249,(R Z4004 u72 72),Z7817,Z249⟩,⟨(R u26 Z1300 26),Z5094,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2183 u108 108),Z5902,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u26 Z2984 26),(R Z7159 u74 74),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4280 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,(R Z5259 u102 102),Z1502,Z1502⟩,⟨Z2366,(R (R (R Z6374 u24 24) u40 40) u88 88),Z2366,Z2366⟩,⟨(R Z3225 u94 94),(R Z7284 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4547 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1788,Z5397,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z6891 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7522 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3769,(R (R Z7715 u40 40) u94 94),Z35⟩,⟨Z1108,(R (R Z4850 u72 72) u102 102),Z1108,Z1108⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5741 u124 124),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u127 Z2834 127),(R Z7050 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4048 u72 72),(R Z7845 u108 108),(R Z298 u102 102)⟩,⟨Z1356,(R Z5146 u124 124),Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R Z6132 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7191 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4344,Z688,Z688⟩,⟨(R u26 Z1518 26),(R Z5284 u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6416,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z913,Z4630,Z913,Z913⟩,⟨Z1826,Z5457,Z1826,Z1826⟩,⟨Z2660,Z6916,Z2660,Z2660⟩,⟨Z3536,(R (R Z7544 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3842,Z7742,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1167,(R Z4886 u72 72),Z1167,Z1167⟩,⟨Z2125,(R Z5772 u124 124),Z2125,Z2125⟩,⟨Z2886,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4160,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u26 Z1395 26),Z5173,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2317 u47 47),Z6196,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3128 63),(R Z7216 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4460,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1631 u24 24),Z5324,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z967,Z4698,Z967,Z967⟩,⟨Z1894,Z5598,Z1894,Z1894⟩,⟨(R Z2697 u124 124),(R (R Z6958 u24 24) u88 88),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3618,(R (R Z7563 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3880,Z7765,(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1282 u90 90),(R Z5071 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2146,(R (R Z5809 u102 102) u124 124),Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R (R Z7125 u74 74) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨Z1452,Z5207,Z1452,Z1452⟩,⟨(R u48 Z2349 48),Z6292,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3195,(R Z7247 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R Z4508 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1723,Z5370,Z1723,Z1723⟩,⟨(R u49 Z2549 49),Z6624,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3341,(R (R (R Z7505 u24 24) u40 40) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4761 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,Z5656,Z1942,Z1942⟩,⟨(R u113 Z2745 113),Z6995,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R (R Z7636 u40 40) u94 94),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7688 u94 94),(R u65 Z21 65)⟩,⟨Z1076,(R Z4792 u72 72),Z1076,Z1076⟩,⟨Z2019,(R Z5719 u102 102),Z2019,Z2019⟩,⟨Z2801,(R Z7027 u108 108),Z2801,Z2801⟩⟩,⟨⟨Z261,(R (R Z4014 u72 72) u102 102),(R Z7829 u40 40),Z261⟩,⟨(R u26 Z1304 26),Z5127,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6072,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z3012 u124 124),(R (R Z7164 u74 74) u108 108),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4294,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1506 26),(R Z5266 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2381,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2381,Z2381⟩,⟨(R Z3229 u94 94),Z7290,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4568,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,Z5405,Z1798,Z1798⟩,⟨(R u113 Z2621 113),(R (R Z6896 u74 74) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R (R Z7527 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R (R Z7723 u94 94) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4857 u72 72) u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2095,Z5751,Z2095,Z2095⟩,⟨(R u127 Z2846 127),(R Z7064 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4126,Z7850,(R u15 Z308 15)⟩,⟨Z1366,Z5151,Z1366,Z1366⟩,⟨Z2245,(R Z6164 u74 74),Z2245,Z2245⟩,⟨Z3085,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z692,Z4358,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5297,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6434,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7335,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z922,Z4646,Z922,Z922⟩,⟨(R u68 Z1848 68),Z5466,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R (R Z6932 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3575,(R (R (R Z7548 u24 24) u40 40) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,Z7747,(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R Z4893 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R Z5781 u124 124),Z2134,Z2134⟩,⟨Z2897,(R (R Z7100 u40 40) u74 74),Z2897,Z2897⟩⟩,⟨⟨Z406,Z4178,Z406,Z406⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨Z2327,Z6212,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z7226,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5342,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7437 u40 40) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z974,(R Z4722 u124 124),Z974,Z974⟩,⟨(R Z1918 u102 102),(R Z5606 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2705 49),(R Z6975 u40 40),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,(R Z7567 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,Z7774,(R u1 Z213 1)⟩,⟨Z1287,Z5076,Z1287,Z1287⟩,⟨Z2150,Z5822,Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4250,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1470,(R Z5220 u124 124),Z1470,Z1470⟩,⟨Z2353,(R Z6332 u108 108),Z2353,Z2353⟩,⟨Z3199,Z7254,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),(R Z4517 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,Z5375,Z1735,Z1735⟩,⟨(R u113 Z2569 113),(R Z6648 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R (R Z7510 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1025,(R Z4769 u72 72),Z1025,Z1025⟩,⟨(R Z1946 u40 40),Z5671,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2767,Z6999,Z2767,Z2767⟩,⟨Z3675,(R Z7645 u40 40),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7696 u94 94),(R u65 Z25 65)⟩,⟨Z1084,(R Z4806 u72 72),Z1084,Z1084⟩,⟨Z2027,(R Z5724 u102 102),Z2027,Z2027⟩,⟨(R Z2805 u102 102),Z7034,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z270,(R Z4024 u72 72),(R Z7835 u108 108),Z270⟩,⟨(R u26 Z1308 26),Z5135,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2210 u47 47),Z6096,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3016 u90 90),(R Z7169 u74 74),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4310,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z5271,Z1510,Z1510⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6392 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4600 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,(R Z5415 u124 124),Z1812,Z1812⟩,⟨(R u113 Z2632 113),(R Z6906 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3816,(R Z7727 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1127 u94 94),(R Z4862 u72 72),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2110,(R Z5755 u102 102),Z2110,Z2110⟩,⟨(R u127 Z2852 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z5157 u102 102),Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R (R Z6178 u24 24) u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3091,(R (R (R Z7208 u24 24) u40 40) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5304,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6450 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7349 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z949,Z4656,Z949,Z949⟩,⟨Z1856,(R Z5480 u102 102),Z1856,Z1856⟩,⟨Z2671,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2671,Z2671⟩,⟨Z3593,(R (R Z7553 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,Z7755,(R u65 Z130 65)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2138,(R Z5795 u102 102),Z2138,Z2138⟩,⟨(R Z2907 u88 88),(R Z7106 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),Z5193,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2339,Z6228,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7233 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4480 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5352,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨Z3317,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z4730 u124 124),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1923,(R (R Z5623 u102 102) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R (R Z6985 u40 40) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R (R Z7581 u40 40) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3982 u72 72),(R Z7801 u40 40),(R u65 Z227 65)⟩,⟨(R u26 Z1292 26),Z5080,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2154,Z5846,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z7136 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4262,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z5241,Z1492,Z1492⟩,⟨Z2358,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2358,Z2358⟩,⟨Z3208,Z7262,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4524,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1759 u102 102),Z5381,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2573 113),Z6672,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1051,(R (R Z4775 u72 72) u102 102),Z1051,Z1051⟩,⟨Z1989,Z5692,Z1989,Z1989⟩,⟨Z2776,Z7007,Z2776,Z2776⟩,⟨Z3684,(R Z7660 u40 40),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7706 u94 94),(R u65 Z30 65)⟩,⟨Z1094,(R Z4842 u72 72),Z1094,Z1094⟩,⟨(R (R Z2077 u102 102) u112 112),Z5735,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u63 Z2814 63),(R Z7040 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4038 u72 72),Z7841,(R Z294 u72 72)⟩,⟨(R u26 Z1314 26),Z5140,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2230,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z7177 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4326,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R Z5278 u102 102),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6406 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z902,(R (R Z4616 u102 102) u124 124),Z902,Z902⟩,⟨Z1817,(R Z5441 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z6910 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7737,(R u65 Z71 65)⟩,⟨Z1142,(R (R Z4869 u72 72) u102 102),Z1142,Z1142⟩,⟨Z2116,(R Z5760 u102 102),Z2116,Z2116⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7089 u24 24) u74 74) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z5162 u102 102),Z1390,Z1390⟩,⟨Z2300,Z6186,Z2300,Z2300⟩,⟨Z3096,(R (R Z7212 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4438,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1627 u24 24),Z5311,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),Z6486,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z961,Z4676,Z961,Z961⟩,⟨(R Z1865 u108 108),Z5491,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2686,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2686,Z2686⟩,⟨Z3614,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3875,(R Z7761 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u26 Z1242 26),Z5066,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2142,(R (R Z5800 u102 102) u124 124),Z2142,Z2142⟩,⟨(R Z2911 u88 88),(R (R Z7118 u74 74) u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4194,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1428 76),(R Z5199 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z7241 u40 40) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4492,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6600,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1005,(R Z4756 u72 72),Z1005,Z1005⟩,⟨Z1932,(R Z5650 u124 124),Z1932,Z1932⟩,⟨(R u113 Z2738 113),(R Z6991 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7587 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3990 u72 72),(R Z7809 u108 108),(R u65 Z238 65)⟩,⟨(R u26 Z1296 26),Z5085,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2167,(R Z5855 u124 124),Z2167,Z2167⟩,⟨Z2971,(R (R Z7154 u40 40) u74 74),Z2971,Z2971⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4270,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R Z1496 u94 94),Z5252,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2362 48),(R (R Z6366 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3215,(R Z7276 u40 40),Z3215,Z3215⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4542,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1765,(R Z5385 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R Z6688 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3451,Z3451⟩⟩,⟨⟨Z1058,(R Z4779 u72 72),Z1058,Z1058⟩,⟨(R (R Z2002 u40 40) u47 47),Z5709,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2781,Z7012,Z2781,Z2781⟩,⟨Z3699,(R Z7671 u40 40),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7683,(R u1 Z18 1)⟩,⟨Z1072,(R Z4789 u72 72),Z1072,Z1072⟩,⟨Z2010,Z5716,Z2010,Z2010⟩,⟨Z2794,(R Z7019 u40 40),Z2794,Z2794⟩⟩,⟨⟨Z251,(R Z4006 u72 72),(R (R Z7824 u40 40) u108 108),Z251⟩,⟨(R u26 Z1301 26),Z5095,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6036,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2986,(R Z7161 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z622 15),Z4284,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨Z2367,(R (R (R Z6376 u24 24) u40 40) u88 88),Z2367,Z2367⟩,⟨(R Z3226 u94 94),(R Z7285 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4548 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5400,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R Z6892 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z7523 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7717 u40 40) u94 94),(R u1 Z40 1)⟩,⟨Z1109,(R Z4852 u72 72),Z1109,Z1109⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5745 u124 124),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2837 127),(R Z7052 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4122,(R Z7846 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨(R Z2240 u108 108),(R Z6136 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7195 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4348,Z689,Z689⟩,⟨(R u26 Z1519 26),Z5292,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6424 u40 40),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3254 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4638,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1832,Z5461,Z1832,Z1832⟩,⟨Z2664,Z6917,Z2664,Z2664⟩,⟨Z3563,(R (R Z7545 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3847,(R Z7743 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1168,(R (R Z4887 u72 72) u124 124),Z1168,Z1168⟩,⟨Z2130,Z5773,Z2130,Z2130⟩,⟨Z2888,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4164,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1396 26),Z5175,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2318 u47 47),Z6200,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3136 63),(R Z7220 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4462 u124 124),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5325 u124 124),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2533 113),(R Z6532 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7409 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z969,Z4700,Z969,Z969⟩,⟨Z1911,(R Z5599 u102 102),Z1911,Z1911⟩,⟨(R Z2698 u124 124),(R Z6960 u94 94),(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3619,(R (R Z7564 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z7766,Z194⟩,⟨(R Z1283 u90 90),Z5072,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2147,(R Z5810 u102 102),Z2147,Z2147⟩,⟨(R u113 Z2943 113),(R (R Z7127 u74 74) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4220 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1464,Z5211,Z1464,Z1464⟩,⟨(R u48 Z2350 48),(R (R Z6294 u24 24) u88 88),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3196,Z7248,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),Z4510,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1729,(R Z5371 u124 124),Z1729,Z1729⟩,⟨(R u49 Z2550 49),(R Z6632 u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4766 u72 72) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1943,Z5660,Z1943,Z1943⟩,⟨Z2750,(R Z6996 u108 108),Z2750,Z2750⟩,⟨Z3670,(R (R Z7638 u94 94) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7691 u94 94),(R u65 Z22 65)⟩,⟨Z1081,(R Z4796 u72 72),Z1081,Z1081⟩,⟨Z2022,(R Z5720 u102 102),Z2022,Z2022⟩,⟨(R Z2802 u102 102),(R Z7029 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z262,(R (R Z4016 u72 72) u102 102),(R Z7831 u40 40),Z262⟩,⟨(R u26 Z1305 26),Z5128,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2189,(R Z6076 u40 40),Z2189,Z2189⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7165 u74 74) u108 108),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4302,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1507 26),Z5267,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,(R (R Z6386 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z7291,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4584 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,(R Z5406 u124 124),Z1799,Z1799⟩,⟨(R u113 Z2622 113),(R Z6898 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R (R Z7528 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R (R Z7724 u94 94) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4858 u72 72),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2096,(R Z5752 u124 124),Z2096,Z2096⟩,⟨(R u127 Z2847 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4127,Z7852,(R u15 Z309 15)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R u48 Z2247 48),(R Z6168 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3086,(R (R Z7205 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z693,(R Z4362 u124 124),Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5300,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z7339,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z941,Z4648,Z941,Z941⟩,⟨Z1850,(R Z5471 u124 124),Z1850,Z1850⟩,⟨Z2668,(R Z6935 u94 94),Z2668,Z2668⟩,⟨Z3578,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R Z7750 u40 40),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),Z5057,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5782,Z2135,Z2135⟩,⟨Z2899,(R Z7101 u74 74),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z414 1),Z4180,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨Z2328,(R Z6216 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7227 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R Z5343 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6552 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z7472 u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z979,(R Z4724 u124 124),Z979,Z979⟩,⟨(R Z1919 u102 102),(R Z5608 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),Z6980,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,(R Z7571 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,(R Z7797 u40 40),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),Z5077,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2151,(R Z5841 u124 124),Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R Z7133 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4252,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1471,Z5236,Z1471,Z1471⟩,⟨Z2355,(R (R Z6350 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3200,Z7255,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),(R Z4518 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1736,Z5376,Z1736,Z1736⟩,⟨(R u113 Z2570 113),(R Z6652 u40 40),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R (R Z7511 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z1044,(R Z4772 u72 72),Z1044,Z1044⟩,⟨(R Z1948 u40 40),(R Z5679 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2768,Z7000,Z2768,Z2768⟩,⟨Z3677,Z7648,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7697 u94 94),(R u65 Z27 65)⟩,⟨Z1085,(R Z4827 u72 72),Z1085,Z1085⟩,⟨Z2028,Z5729,Z2028,Z2028⟩,⟨Z2806,Z7035,Z2806,Z2806⟩⟩,⟨⟨Z272,(R Z4028 u72 72),(R Z7836 u108 108),Z272⟩,⟨(R u26 Z1310 26),Z5137,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2211 u47 47),(R Z6104 u74 74),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7171 u74 74),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4312,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1511 26),(R Z5275 u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6398 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z864,(R Z4604 u102 102),Z864,Z864⟩,⟨Z1813,Z5416,Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6907,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3817,(R Z7731 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4863 u72 72),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2112,(R Z5756 u102 102),Z2112,Z2112⟩,⟨Z2855,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5158 u102 102),Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R (R Z6180 u24 24) u88 88),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,(R (R Z7209 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z697,Z4424,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5305 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6454,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7352 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z950,Z4664,Z950,Z950⟩,⟨(R u68 Z1857 68),Z5481,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,(R (R Z6949 u24 24) u88 88),Z2679,Z2679⟩,⟨Z3595,(R (R Z7556 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3866,Z7757,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨Z2139,(R Z5796 u102 102),Z2139,Z2139⟩,⟨(R Z2908 u88 88),(R (R Z7107 u74 74) u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5195,Z1412,Z1412⟩,⟨Z2341,Z6232,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7236,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4482,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5354 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6576 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z7498 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z998,(R Z4732 u124 124),Z998,Z998⟩,⟨Z1929,Z5635,Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z6986 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R (R Z7583 u94 94) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3984 u72 72),Z7805,(R u65 Z232 65)⟩,⟨(R u26 Z1293 26),Z5081,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2155,(R Z5850 u124 124),Z2155,Z2155⟩,⟨Z2961,(R (R Z7140 u74 74) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z4264,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z5244,Z1493,Z1493⟩,⟨(R u48 Z2359 48),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3209,Z7263,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),Z4528,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1760 u102 102),(R Z5382 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2574 113),(R Z6676 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3415,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z1052,(R Z4776 u72 72),Z1052,Z1052⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5700 u124 124),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2777,(R Z7009 u40 40),Z2777,Z2777⟩,⟨Z3686,Z7663,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R (R Z7707 u94 94) u108 108),(R u65 Z31 65)⟩,⟨Z1095,(R Z4843 u72 72),Z1095,Z1095⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5736 u124 124),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z2815 63),(R Z7043 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4040 u72 72),Z7842,(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨Z2235,(R Z6118 u74 74),Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z7186,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R Z5280 u102 102),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6408 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z903,(R Z4620 u102 102),Z903,Z903⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨Z2645,Z6911,Z2645,Z2645⟩,⟨Z3521,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z7739,(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z4874 u72 72) u102 102) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2119,Z5767,Z2119,Z2119⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4154 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R (R Z5163 u102 102) u124 124),Z1392,Z1392⟩,⟨Z2303,(R Z6190 u94 94),Z2303,Z2303⟩,⟨Z3124,(R (R Z7213 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z719 u74 74),Z4440,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1628 u24 24),(R Z5312 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6496 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z964,Z4682,Z964,Z964⟩,⟨Z1871,(R Z5492 u124 124),Z1871,Z1871⟩,⟨Z2692,(R (R Z6955 u24 24) u88 88),Z2692,Z2692⟩,⟨Z3615,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3876,(R Z7762 u108 108),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1273,Z5067,Z1273,Z1273⟩,⟨Z2143,(R Z5801 u102 102),Z2143,Z2143⟩,⟨Z2912,(R (R (R Z7121 u40 40) u74 74) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z455 u74 74),Z4202,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u76 Z1437 76),Z5201,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨Z3175,(R (R Z7243 u94 94) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4496,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5363,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6604 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z7502 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4757 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,Z5653,Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z6992,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7617 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3998 u72 72),(R Z7810 u108 108),(R u65 Z239 65)⟩,⟨(R u26 Z1297 26),(R Z5086 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2168,(R Z5860 u124 124),Z2168,Z2168⟩,⟨Z2977,(R (R Z7155 u40 40) u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4272,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R Z1497 u94 94),Z5255,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2363 48),(R (R Z6368 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3217,(R Z7277 u40 40),Z3217,Z3217⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4544,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1772,(R Z5387 u102 102),Z1772,Z1772⟩,⟨Z2593,(R Z6884 u74 74),Z2593,Z2593⟩,⟨Z3452,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z1064,(R Z4781 u72 72),Z1064,Z1064⟩,⟨Z2004,Z5710,Z2004,Z2004⟩,⟨Z2783,Z7014,Z2783,Z2783⟩,⟨Z3703,(R Z7672 u40 40),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30171 ok30171)
