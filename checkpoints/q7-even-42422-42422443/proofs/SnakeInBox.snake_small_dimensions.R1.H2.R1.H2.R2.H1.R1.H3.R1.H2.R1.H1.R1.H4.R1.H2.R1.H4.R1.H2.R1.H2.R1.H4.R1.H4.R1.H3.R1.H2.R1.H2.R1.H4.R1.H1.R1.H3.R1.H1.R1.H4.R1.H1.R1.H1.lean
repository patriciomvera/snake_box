import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 8117306064141126238228) (lf 57349)) (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1116985074618007580) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 122609640030216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 3359063) (lf 8117513238520078680100) (lf 1138699)) (node (lf 129204227498123) (lf 981897981551394894) (lf 129204227498123) (lf 129204227498123)) (node (lf 46734814781461) (lf 9297933724652820332584) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 12819152934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 107214866432035) (lf 14093533244) (lf 1812111379)) (node (lf 12013838485) (lf 6862963493724590800912) (lf 12013838485) (lf 12013838485)) (node (lf 1827031) (lf 7896071249239915102252) (lf 1827031) (lf 1827031)) (node (lf 8255135803) (lf 122608700489796) (lf 8255135803) (lf 8255135803))) (node (node (lf 85232590957988797898440714) (lf 107214597963804) (lf 909834882237677636) (lf 85232590957988797898440714)) (node (lf 11658900736126696767532) (lf 8855193843688383250456) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257831) (lf 9298023806540972556346) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 1062940778772611080) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204359) (lf 3522863) (lf 134150351650836) (lf 1204359)) (node (lf 56628540137479) (lf 1080971124630487086) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137682628) (lf 927837185984806940) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584210991) (lf 1004410478438940684) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3539297) (lf 115459861659686) (lf 1155085)) (node (lf 33538124849165) (lf 1117010368419266646) (lf 33538124849165) (lf 33538124849165)) (node (lf 1540295949585891350) (lf 7600896320263237877800) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980549875) (lf 945860936517435434) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509587) (lf 878304191582781456) (lf 127556637229126) (lf 46731190509587)) (node (lf 65424633258007) (lf 7084369458605781860368) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 9298239971626505338924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329235005) (lf 1062958376529264710) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 138551552344092) (lf 9002956972751445442630) (lf 85837127663781805736280084)) (node (lf 17181450430) (lf 783709903683698712) (lf 17181450430) (lf 17181450430)) (node (lf 13282196226605860028456) (lf 8855419045659984740416) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3219847) (lf 990889780730806280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 1135009369000722460) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 14966489108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3260781) (lf 8560280133385698639910) (lf 3154255887)) (node (lf 25841409253391) (lf 7600743184681767469072) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978123) (lf 981877083783987240) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 655423) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 878294296514854936) (lf 129756465823826) (lf 5838675991)) (node (lf 8120705065) (lf 8855364976076177129488) (lf 8120705065) (lf 8120705065)) (node (lf 8929278100447367282850) (lf 9150449847353957941294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975708) (lf 1062964973599031378) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 1080956277062172707) (lf 9003002015344788996178) (lf 1826977)) (node (lf 1459221259480481796) (lf 8043618169236979400728) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063144) (lf 1135026961187029076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195149) (lf 1098999263142838280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 129753378816036) (lf 4765048839)) (node (lf 127554691580068) (lf 927847087293972544) (lf 127554691580068) (lf 127554691580068)) (node (lf 63227757748243) (lf 1080983764853276700) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541480) (lf 14966620196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 1062942977796046890) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 1116971880478375952) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 9297942734051098345516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 1004423675128807474) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 963877532842246168) (lf 945863679390810172) (lf 13745439023113)) (node (lf 138001260044443) (lf 819738698689249304) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676933) (lf 7896071254737473241142) (lf 15906676933) (lf 15906676933)) (node (lf 2056439) (lf 9932275720) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 837764099630121004) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 1116976278525345816) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 122606686879752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375389) (lf 107761535320076) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 93468420816916) (lf 548869)) (node (lf 10773348923201055662114) (lf 864786796906020910) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129206509461643) (lf 837764092583575580) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057823917) (lf 134155384815624) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885902347) (lf 3539287) (lf 8707854084876131860516) (lf 2885902347)) (node (lf 6862972516324592599178) (lf 1117005970372755534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 7600842277067709333544) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 1004411579695415334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 119859854393379) (lf 16375513148) (lf 10134659219)) (node (lf 11946721428) (lf 7895981161854204739600) (lf 11946721428) (lf 11946721428)) (node (lf 193522637176912) (lf 9298023798844391161900) (lf 193522637176912) (lf 193522637176912)) (node (lf 16980598971) (lf 1004423676336767044) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 107215269134364) (lf 945863679390908484) (lf 14698111115)) (node (lf 516155) (lf 6715389545532692463640) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 9298239979323086733370) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 11945787400) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3277107) (lf 7748515297854340235284) (lf 1335435)) (node (lf 96218610196615) (lf 1135014320159031342) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970471896088716) (lf 1135002771930857500) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 1004413776973873164) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 134151559610406) (lf 9887580933094851559428)) (node (lf 11068532865973856059404) (lf 1135026965952036954) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134423) (lf 9297996775047603634216) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 1062972119015325738) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 115462277578826) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 837748701165731856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876163) (lf 9150404811357684154414) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 1004418179181199434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 819747502097350696) (lf 1098989367538090058) (lf 270363)) (node (lf 1597507) (lf 9150368770466037219352) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 9298276011418640646208) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 945863679390810120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 765702100633337892) (lf 11074117765)) (node (lf 57727112241189) (lf 927843788759089210) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 1080969471201902620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1004410478975811604) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3154239495) (lf 3375473) (lf 11408998442) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 8855121781696298680336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765561280206010400794) (lf 8855401018067335692328) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16577880247) (lf 14966997074) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 878296495538143256) (lf 134155183489116) (lf 5838921751)) (node (lf 1405189058061467672) (lf 981863889644453904) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 7047258181) (lf 981880382318870574) (lf 7047258181) (lf 7047258181)) (node (lf 1056891) (lf 1062972122370768988) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 1116985074618007587) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 864774696976515096) (lf 1613957) (lf 1613957)) (node (lf 7449960523) (lf 9150666044325327929434) (lf 7449960523) (lf 7449960523)) (node (lf 3326221) (lf 81373255860236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 882795691481989156) (lf 13355901063)) (node (lf 32438747504683) (lf 107215269298240) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 1135039055815114780) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 1004410480049553444) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 3416479) (lf 11945869362) (lf 44531361882121)) (node (lf 92487031319406406267060242) (lf 6715371526736136437776) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8389369947) (lf 819749695819005996) (lf 8389369947) (lf 8389369947)) (node (lf 141303956283625) (lf 122608700391484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330320810210796666888) (lf 1134996726496591896) (lf 1062958370958917692) (lf 10330320810210796666888)) (node (lf 1126004372998013082) (lf 83568521084952) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369543845) (lf 927841584434233398) (lf 15369543845) (lf 15369543845)) (node (lf 2023663) (lf 90163980304392) (lf 2023663) (lf 2023663))) (node (node (lf 270353) (lf 878307491996762156) (lf 270353) (lf 270353)) (node (lf 15637995717) (lf 9150666008041444212760) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930661) (lf 105015306240008) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359007) (lf 115458116829196) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 107762072190996) (lf 286739)) (node (lf 11611218085) (lf 95668451049518) (lf 11611218085) (lf 11611218085)) (node (lf 13624713357) (lf 963864884028997660) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 1004393985764278284) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 3490139) (lf 765703200144965670) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 119859854393428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 6863008542915004121128) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389332) (lf 1099000915765919782) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 107212047613968) (lf 115461874925636) (lf 12013723795)) (node (lf 16375906452) (lf 9297933711458680799248) (lf 16375906452) (lf 16375906452)) (node (lf 193522637078560) (lf 1080958476085788716) (lf 193522637078560) (lf 193522637078560)) (node (lf 16846250171) (lf 1098986074036666436) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 13086916636) (lf 8707809066472044118084) (lf 33537319477269)) (node (lf 1564859) (lf 774702704428941336) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 9150512907644345892928) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050817) (lf 13556596744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 927841589735833654) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806791) (lf 1080963973643681820) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 1062954524816015372) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3211625) (lf 990883183661121574) (lf 9731940491)) (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761433) (lf 8043645199630836695080) (lf 1761433) (lf 1761433)) (node (lf 8121147495) (lf 1564732) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187332) (lf 981891930814890000) (lf 134153975529546) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 7896071233846752313360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 8855274920576303972398) (lf 1892547) (lf 1892547)) (node (lf 139105067245789) (lf 1099000918181838922) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 864783498371137576) (lf 990907372917112912) (lf 221199)) (node (lf 680003) (lf 7600878297068635340824) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 1135020364117213262) (lf 16175145189) (lf 16175145189)) (node (lf 3383707) (lf 115454224498696) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 11006345252) (lf 13221798021)) (node (lf 2751766537) (lf 963877535123947578) (lf 2751766537) (lf 2751766537)) (node (lf 7583965201) (lf 963883575726948380) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323209296) (lf 1004418175557320724) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 3539313) (lf 120957688315946) (lf 9731956871)) (node (lf 131403384971431) (lf 774698303697944592) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 9298239969427482083368) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 15571083368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 97861904072754) (lf 14429659287)) (node (lf 67624059232299) (lf 8855401004873196158992) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693605) (lf 9150666020136072118318) (lf 7315693605) (lf 7315693605)) (node (lf 1007727) (lf 666609712007053320) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 1134999473395925027) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 9298023787849274884120) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 122605479125012) (lf 16846266603) (lf 16846266603)) (node (lf 3522833) (lf 7231862344203410636812) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 1062939679261163556) (lf 13745036271621)) (node (lf 58827831894059) (lf 1080969474624847936) (lf 58827831894059) (lf 58827831894059)) (node (lf 981902380672499858) (lf 6862963506918730334248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 122606553006116) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 3359103) (lf 120958225186866) (lf 10035389081661512712200)) (node (lf 12550824083) (lf 756683907872915472) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 7084387488397454164012) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 122609640030268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 92363473354780) (lf 127550328799292) (lf 1269787)) (node (lf 68723839311931) (lf 1134990677302804504) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 1116992771199762486) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 990882084149297160) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 981891932693938220) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 783718697226534940) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 107764957872136) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490079) (lf 134149814779916) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 115458653700116) (lf 1204357)) (node (lf 15369347237) (lf 981891932828155950) (lf 15369347237) (lf 15369347237)) (node (lf 15906611397) (lf 1135001672419213340) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 14966423564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476885643) (lf 3440993) (lf 11140562982) (lf 11476885643)) (node (lf 59926403964965) (lf 136352529055828) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426781003847) (lf 8855256902879259574312) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798484) (lf 882810541734133802) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 878297594512916496) (lf 134153572876356) (lf 14161436819)) (node (lf 7986405427) (lf 783705505637187600) (lf 7986405427) (lf 7986405427)) (node (lf 827459) (lf 9298122878036193493036) (lf 827459) (lf 827459)) (node (lf 68727732019293) (lf 108864469598278) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569877) (lf 131952334995484) (lf 945864778902536262) (lf 51131384569877)) (node (lf 4362575905) (lf 6715398552731947221016) (lf 4362575905) (lf 4362575905)) (node (lf 13282196226605860044900) (lf 1080969471202066496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1157563659344281792) (lf 15570108424) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 91270471270436) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 981884785264377910) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920481182758551566) (lf 102260219002908) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 1004393986301149204) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 3342697) (lf 8707745999584586399782) (lf 11610988677)) (node (lf 129753983303820) (lf 6420151563962208682000) (lf 129753983303820) (lf 129753983303820)) (node (lf 1794139) (lf 927833887852838952) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 13289119814) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 15838576720) (lf 1237015)) (node (lf 3691323417) (lf 9298023783451228373008) (lf 3691323417) (lf 3691323417)) (node (lf 1925283) (lf 864786791604420654) (lf 1925283) (lf 1925283)) (node (lf 141304224653533) (lf 129757338239056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 107213658685480) (lf 1044956066809086032) (lf 1319067)) (node (lf 1728707) (lf 9150404799263056248856) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 9298239990318203011150) (lf 16712081641) (lf 16712081641)) (node (lf 3260681) (lf 990907372917112840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 11006509092) (lf 1543577607)) (node (lf 128104447402149) (lf 1080971125435793466) (lf 128104447402149) (lf 128104447402149)) (node (lf 63227757764691) (lf 119852807913500) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731837160) (lf 1004393987374891044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 3309941) (lf 801734196187250730) (lf 13892706443)) (node (lf 1071961176664260750) (lf 927820693310242832) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855771) (lf 7084333445201925619756) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121147497) (lf 16376389748) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429642887) (lf 89620398899224) (lf 7748524321546269409330) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 9298275985030361579536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 9150422830154240180278) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 882782497342062600) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 783720904101576748) (lf 2214830105) (lf 2214830105)) (node (lf 14430101703) (lf 9298086838244058185752) (lf 14430101703) (lf 14430101703)) (node (lf 16040943787) (lf 122604941836296) (lf 16040943787) (lf 16040943787)) (node (lf 3293461) (lf 765688906493804556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3162451) (lf 909817290051633188) (lf 9740061023700435124228)) (node (lf 96218878664843) (lf 1135014321366990912) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995625029) (lf 7895981175048344272936) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 1004423674189283364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738606222) (lf 3539327) (lf 13153894460) (lf 10738606222)) (node (lf 133603213631667) (lf 9150341744470226436112) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 9150422824656682041388) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332443) (lf 891820491177246788) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 94562496643100) (lf 1098999263142838332) (lf 6107144219)) (node (lf 35738221912093) (lf 6862945483724127797272) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 7600923351756606799930) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 765703198936973320) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 1116987276527599660) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 927833887449874460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 111063492804616) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227941) (lf 1044912086343876620) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 91269397528596) (lf 90117)) (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 1134999473395925020) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 122610311200776) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812045835) (lf 3408215) (lf 8707809048879858073636) (lf 1812045835)) (node (lf 102816082649227) (lf 1080977167783411747) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 6715398561528040243240) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 14966636582) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 107215269134371) (lf 14764703804) (lf 3422724115)) (node (lf 16443138213) (lf 7084324422609508073488) (lf 16443138213) (lf 16443138213)) (node (lf 1827023) (lf 8043645201829859950636) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 945863686705791044) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 102265520603164) (lf 7748542345840383574084) (lf 12550627475)) (node (lf 11658900736126696767516) (lf 9150341748868272947224) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040911047) (lf 1080966172667183162) (lf 16040911047) (lf 16040911047)) (node (lf 1056889) (lf 11408850952) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335431) (lf 3162419) (lf 7748434233061047418900) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1116988376039227438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120959836651660) (lf 95663149137948) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449960527) (lf 891817738975625228) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3162467) (lf 120957419880486) (lf 15944059559947)) (node (lf 59927477723173) (lf 1135024766928781398) (lf 59927477723173) (lf 59927477723173)) (node (lf 1540295949585793046) (lf 837761895305265192) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139104933028069) (lf 1004418177033715754) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 864780748316999696) (lf 129755660517446) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 819734302656217104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892581) (lf 9298276000423524368428) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 1062972120894373958) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 774711505823563816) (lf 8707854103567829532742) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 7895990173451506008088) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803303) (lf 9298140903429819285568) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 5369200648) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 8117315080136474017828) (lf 4630683653)) (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 927847081589604380) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 1004400583371014164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301739535) (lf 3309933) (lf 8707854085975643488294) (lf 5301739535)) (node (lf 61026049810471) (lf 684626313834856464) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694859) (lf 1080956277062533160) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 1564752) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 774702701744513048) (lf 134154512400466) (lf 3691175955)) (node (lf 8120705049) (lf 9150512881256066826256) (lf 8120705049) (lf 8120705049)) (node (lf 1876069) (lf 9298023799943902789678) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910172) (lf 1062972121699680338) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 1080956280485314600) (lf 8707908158857985982556) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9150422813661565763608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1117024657037197396) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 1062977062656868360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 134151425392676) (lf 11208351879)) (node (lf 15570641062) (lf 927848738507571264) (lf 15570641062) (lf 15570641062)) (node (lf 63228026183699) (lf 1117012562409111580) (lf 63228026183699) (lf 63228026183699)) (node (lf 140753663525096) (lf 1004400584444756004) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 3219847) (lf 882798990822244394) (lf 1187857)) (node (lf 11289668611578869858322) (lf 1134986279256293392) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956382669815962) (lf 6863008545114027376684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 1062972119552196658) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910037) (lf 981891931351760920) (lf 990899676335603772) (lf 1677910037)) (node (lf 855786745484361882) (lf 837753097467166744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676901) (lf 8855301946572114755638) (lf 15906676901) (lf 15906676901)) (node (lf 2056431) (lf 81369229328392) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 837764093187670060) (lf 4362346521) (lf 4362346521)) (node (lf 15503777927) (lf 1134990677303263256) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 105014769303560) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 108861046964236) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 9002776801278559600660) (lf 90119)) (node (lf 88255274378863047984037892) (lf 864786790463569966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 864785690750451740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 1004384090159480844) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033517067) (lf 3359067) (lf 9003001990056021557284) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 1135020368882270286) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 783718699776720936) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 1004418176765280294) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 136352529055779) (lf 108864805060676) (lf 10403094675)) (node (lf 16376021156) (lf 8043555114444149587984) (lf 16376021156) (lf 16376021156)) (node (lf 193520221159456) (lf 8855364991469339918380) (lf 193520221159456) (lf 193520221159456)) (node (lf 16846315739) (lf 1044942878508122180) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 113260637044764) (lf 990899676335702084) (lf 14698373275)) (node (lf 516151) (lf 6862963498122637312024) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 9298276008120105762874) (lf 15503777959) (lf 15503777959)) (node (lf 1056833) (lf 491528) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1597579) (lf 3326259) (lf 8117450179329202356244) (lf 1597579)) (node (lf 127005338443943) (lf 878304194132918326) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137633420) (lf 837769590141796380) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194347) (lf 122604942393356) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 882796790993616934) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 1117024662070427760) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036119) (lf 7600923341861002149928) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863588) (lf 1099000916034355242) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187346) (lf 927848735286345744) (lf 120959835799626) (lf 10182981046451145187346)) (node (lf 1107989974220161190) (lf 9297996761853464100880) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 9297978763947629002798) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672121417788) (lf 1004423676739420234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 878301994170105896) (lf 8117513259410799607882) (lf 270359)) (node (lf 565315) (lf 9297942723055982067736) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 981897974504915022) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326211) (lf 990899676335603720) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 765702101975515172) (lf 13221601413)) (node (lf 2751782921) (lf 927848738104918074) (lf 2751782921) (lf 2751782921)) (node (lf 7583965263) (lf 1116998268757737500) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242088) (lf 1004411578487455764) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3457393) (lf 107763548586026) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 9150269686876188377104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696388745191374874) (lf 8855419032465845207080) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577781975) (lf 14765514844) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 783715955561054232) (lf 129757942218856) (lf 10268893331)) (node (lf 1405189058732556312) (lf 1080943082922999824) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 7047258149) (lf 1080959575597416494) (lf 7047258149) (lf 7047258149)) (node (lf 1056887) (lf 1099000919389798492) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 1116985077504344104) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 8043645190834743672856) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 9298239996915272777818) (lf 8255266891) (lf 8255266891)) (node (lf 3375377) (lf 6272631652368769122316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 90165322678308) (lf 13356032135)) (node (lf 25841543503883) (lf 963877535526600768) (lf 25841543503883) (lf 25841543503883)) (node (lf 133605092909203) (lf 1135043453861691420) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 1004411579561197604) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 3441021) (lf 107764085456946) (lf 10035389073414974177288)) (node (lf 12550856883) (lf 6862945479326081286160) (lf 12550856883) (lf 12550856883)) (node (lf 6241869853) (lf 8855256905078282829868) (lf 6241869853) (lf 6241869853)) (node (lf 17249018101) (lf 122608834625596) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 111056043720764) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 981868287690506264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041038983332) (lf 9150512902146787754038) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2023647) (lf 882795691481792520) (lf 2023647) (lf 2023647))) (node (node (lf 532513) (lf 927848737165393964) (lf 532513) (lf 532513)) (node (lf 1908935) (lf 9298239960631389061144) (lf 1908935) (lf 1908935)) (node (lf 62129722662957) (lf 122607492284424) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408159) (lf 120955675049996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 108861583835156) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 107214061338670) (lf 11342749829) (lf 11342749829)) (node (lf 15906611403) (lf 981879282806915100) (lf 15906611403) (lf 15906611403)) (node (lf 139104127590573) (lf 860280996711710732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3318163) (lf 8560054953404329705510) (lf 13624254603)) (node (lf 1417261) (lf 131948912214051) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 7084369471799921393704) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13724936103172250681444) (lf 12819185706) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 756694357259911184) (lf 120959433146436) (lf 14161207443)) (node (lf 1499191) (lf 6715398548333900709904) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1116987273641623596) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 1099000917779185732) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521685) (lf 117660831105052) (lf 9002956971651933814852) (lf 51129505521685)) (node (lf 1564855) (lf 8855211858086892765208) (lf 1564855) (lf 1564855)) (node (lf 62129454243881) (lf 9298086860234290741312) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249018097) (lf 655368) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8117513229723985657876) (lf 872488965)) (node (lf 100617059360903) (lf 927848737836482614) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523106831) (lf 1116992771199516700) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943823) (lf 1062972117002059788) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 3228009) (lf 1044926379994873894) (lf 11610988683)) (node (lf 95119165653132) (lf 684626310076760080) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711868569) (lf 8855301938875533361192) (lf 16711868569) (lf 16711868569)) (node (lf 8121147479) (lf 1826876) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 1080953530431176720) (lf 14093533264) (lf 10268876947)) (node (lf 4362526761) (lf 8043645186436697161744) (lf 4362526761) (lf 4362526761)) (node (lf 1892515) (lf 9150422825756193669166) (lf 1892515) (lf 1892515)) (node (lf 139105067180253) (lf 122609640030288) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 878307491728326696) (lf 1044950569250865232) (lf 188431)) (node (lf 1614019) (lf 819738700702728216) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 8855401038958056620110) (lf 16712016101) (lf 16712016101)) (node (lf 3178761) (lf 120952453726216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882795696851353733) (lf 3260741) (lf 107763145932836) (lf 882795696851353733)) (node (lf 7046766629) (lf 981886984287633466) (lf 7046766629) (lf 7046766629)) (node (lf 1513271052884099088) (lf 981897974504865820) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132188991568) (lf 1004423673115541524) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745239183) (lf 3178869) (lf 127554758180906) (lf 11745239183)) (node (lf 131403384971407) (lf 783705503086903312) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 9298275998224501112872) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 15839256684) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 878307490654584856) (lf 990889780730888242) (lf 12282159251)) (node (lf 32439015923739) (lf 8855419019271705673744) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 9298239972726016966702) (lf 7852564549) (lf 7852564549)) (node (lf 974959) (lf 738667307118723080) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 1134999476013858856) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 927825091759816728) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 122608834625599) (lf 15906726091) (lf 15906726091)) (node (lf 3178773) (lf 91268860657676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 7748515306650433257508) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1080971125838446656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089988771729391762) (lf 7084324435803647606824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 945860936114782244) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170764) (lf 3383707) (lf 127555295051826) (lf 87970662170764)) (node (lf 16308986035) (lf 7895963147455695224848) (lf 16308986035) (lf 16308986035)) (node (lf 8389369941) (lf 7600896322462261133356) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 122610311200828) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 107213658325020) (lf 129749620490300) (lf 1946378259)) (node (lf 33539064438813) (lf 6346436649659320827928) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 1135007169977679926) (lf 7047274567) (lf 7047274567)) (node (lf 1827007) (lf 1044925280483049480) (lf 1827007) (lf 1827007))) (node (node (lf 105563922038928) (lf 1080958476085461027) (lf 105563922038928) (lf 105563922038928)) (node (lf 58829979639883) (lf 819747494782369820) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 122608700391432) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522847) (lf 76971183144972) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 120956211920916) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1080959575597105187) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832672909) (lf 819750793317302300) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 1004400582834143244) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3473761) (lf 107763280150566) (lf 13624369291)) (node (lf 33538124898317) (lf 138551552344148) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 9150404808059149271080) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566740) (lf 1004410480452206634) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 13288210502) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 8855220860888101011472) (lf 3691307031) (lf 3691307031)) (node (lf 876647) (lf 8855419034664868462636) (lf 876647) (lf 876647)) (node (lf 68727732019261) (lf 122608834707526) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 131954482479132) (lf 990900775847329862) (lf 51131384569869)) (node (lf 8657575997) (lf 6862972505321892069400) (lf 8657575997) (lf 8657575997)) (node (lf 13282160193960349040680) (lf 1116998268757901376) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162371) (lf 15838576648) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 6567788577942053109796) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 981891933365026870) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920481182758518798) (lf 981886979388424220) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040714415) (lf 860280997248581652) (lf 16040714415) (lf 16040714415))) (node (node (lf 774698310208405636) (lf 3178861) (lf 8560199068592405823526) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 6715299469142098378768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398278219) (lf 8855364989270316662824) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 14966898758) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 107212584484888) (lf 16375513168) (lf 1677910035)) (node (lf 8120623145) (lf 927820693713305616) (lf 8120623145) (lf 8120623145)) (node (lf 1990851) (lf 7896071250339426730030) (lf 1990851) (lf 1990851)) (node (lf 139104664527069) (lf 134155384815696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 963877533915988008) (lf 1098999263142838352) (lf 1319063)) (node (lf 1613893) (lf 9297978751853001097240) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 1080981565829988436) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293449) (lf 1098993765584617480) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 115459727441956) (lf 2617319431)) (node (lf 11342758052) (lf 1116999922454822970) (lf 11342758052) (lf 11342758052)) (node (lf 47834460741651) (lf 131948912214044) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153054011731837160) (lf 860280998322323492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 3252619) (lf 909820588183748650) (lf 11745222791)) (node (lf 1071961176664227982) (lf 79170474573840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 783720898799976492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122665) (lf 1004410480989077554) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 83568521404440) (lf 945853783786258482) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 756688302966538264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 9297996782744185028662) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 76971182751752) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 819749701120606252) (lf 2214830097) (lf 2214830097)) (node (lf 15503843527) (lf 963853888913047576) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 122605478772744) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 8707628891700623392780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098481635332) (lf 3277139) (lf 945846087204864036) (lf 9740061028098481635332)) (node (lf 129204361732267) (lf 113262784577614) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 8043555127638289121320) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 1044940127917113380) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738606220) (lf 107213658325027) (lf 13288128572) (lf 10738606220)) (node (lf 133602945163411) (lf 9297915697060171284496) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 9297996777246626889772) (lf 16980353243) (lf 16980353243)) (node (lf 8255332411) (lf 1004411581708681284) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644179) (lf 95668450738204) (lf 891820483728162884) (lf 3959644179)) (node (lf 68723839311917) (lf 7084306412609045069848) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040927463) (lf 864793388674187322) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 11140382728) (lf 8658067569) (lf 8658067569))) (node (node (lf 417827) (lf 1116999921515298860) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 92364614205468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 122609103093768) (lf 16175177963) (lf 16175177963)) (node (lf 3260709) (lf 1098955282677628940) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 7231871355800711905300) (lf 155653)) (node (lf 1351717) (lf 878301994572759086) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 783720896249823260) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 129755190755336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3424599) (lf 9002956954059747770404) (lf 2885787659)) (node (lf 129205167055019) (lf 1080977171206242382) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 6862972514117985091624) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867123) (lf 1004400584578973734) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570207763) (lf 13086916643) (lf 15570108476) (lf 5570207763)) (node (lf 16443138197) (lf 7600833256674315042832) (lf 16443138197) (lf 16443138197)) (node (lf 8657805393) (lf 8855301941074556616748) (lf 8657805393) (lf 8657805393)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 107214866432028) (lf 8117477227315245695044) (lf 14698111123)) (node (lf 11658900734477227884572) (lf 9297915701458217795608) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16040911015) (lf 1135009369000935482) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 882798990016725000) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3195187) (lf 9002812830075578630164) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1116999921649516590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129755929673868) (lf 1080959575597105180) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449927759) (lf 1004411577950584844) (lf 7449927759) (lf 7449927759))) (node (node (lf 15944059559941) (lf 3195235) (lf 127554489745446) (lf 15944059559941)) (node (lf 59926403915789) (lf 1080983770423492698) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134471) (lf 8855274917277769089064) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 1004423674591936554) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190542357) (lf 864770297789153296) (lf 134153707094086) (lf 46731190542357)) (node (lf 100617327796375) (lf 9150404794865009737744) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 7084369475098456277038) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 878296496611885096) (lf 9003002008747719229510) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 8043564126041450856472) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145191) (lf 9150666030031676768320) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 120952453562376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 2751782949) (lf 864793393975787578) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998050958) (lf 105558753935388) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 122605479100436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 3342701) (lf 8707908129171172032550) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 7895891089861657165840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033349713947) (lf 1116985074618368040) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130743) (lf 1826896) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 774708756306296856) (lf 127558113624156) (lf 5838659603)) (node (lf 8120508441) (lf 9298086833846011674640) (lf 8120508441) (lf 8120508441)) (node (lf 7315726437) (lf 927837186387722286) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 1098993770618060882) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 1080956277062393896) (lf 9003056064037875679324) (lf 1269903)) (node (lf 11953940565910645915652) (lf 9297996766251510611992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1135039055815114836) (lf 7315742795) (lf 7315742795)) (node (lf 3260685) (lf 1099005860212703240) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 801730898994544676) (lf 13355835527)) (node (lf 15570641060) (lf 105558753935395) (lf 15570641060) (lf 15570641060)) (node (lf 102158438020455122562727954) (lf 1135026961187029020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 105014366797860) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 3375485) (lf 9002893906963499352106) (lf 9346855575561)) (node (lf 11289920813158002606098) (lf 6346436645261274316816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 7084369473998944649260) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 1099000916571226162) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910025) (lf 1080971123154092056) (lf 1098986069003108412) (lf 1677910025)) (node (lf 1126004372998078634) (lf 864774695634042904) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443547845) (lf 9150449851752004452406) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 11006148616) (lf 2056415) (lf 2056415))) (node (node (lf 270361) (lf 878304193461829676) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 9150548914451132366872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 1564680) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490077) (lf 111060070252556) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 97866467393556) (lf 155655)) (node (lf 10773348921001831055364) (lf 878307492130979886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832722117) (lf 927836086473162780) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091565) (lf 860277698176778252) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3391835) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 117660831105108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879364) (lf 9150368779262130241576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 1004423674323501094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 878285499884830736) (lf 111063828348996) (lf 12013707411)) (node (lf 16376021140) (lf 8855211853688846254096) (lf 16376021140) (lf 16376021140)) (node (lf 193522637176864) (lf 9150512896649229615148) (lf 193522637176864) (lf 193522637176864)) (node (lf 16846315707) (lf 1062957277017636932) (lf 16846315707) (lf 16846315707))) (node (node (lf 981886983751221386) (lf 113262784528412) (lf 1098986069003206724) (lf 981886983751221386)) (node (lf 516143) (lf 7084324427007554584600) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 927847081992372288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 13153894408) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335443) (lf 3424567) (lf 9002893894868871446548) (lf 1335443)) (node (lf 100616656707719) (lf 864791194952532022) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 864791188308672540) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1004418175020449804) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 909818389160493094) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 1135039060579942512) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 864783493069537320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 12819251250) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 107212048072720) (lf 127556905664586) (lf 10182981044251920580612)) (node (lf 1107989974220161174) (lf 7600923328666862616592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 7084387489496965791790) (lf 1925351) (lf 1925351)) (node (lf 114852675792886373586534460) (lf 1062960575552520266) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 837761900606865448) (lf 9002956974950468698186) (lf 270351)) (node (lf 581699) (lf 6863008534118911098904) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 1080977167783460942) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 1098986069003108360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 8707628904894762926116) (lf 11074183301)) (node (lf 7046766631) (lf 102265520816186) (lf 7046766631) (lf 7046766631)) (node (lf 5436465169) (lf 1135012667535654940) (lf 5436465169) (lf 5436465169)) (node (lf 13577312605488510992464) (lf 1004413777510744084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301985295) (lf 3482023) (lf 11409162282) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 9297843639466133225488) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12765696388745191309338) (lf 9150566937645734903848) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16577781943) (lf 14967079004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 134155988795496) (lf 10268893319)) (node (lf 1531963) (lf 1116971880478834704) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1116988373153251374) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 1062977068226936936) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 1116985074618228776) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8855301930079440338968) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 9298276025712291807322) (lf 7181262891) (lf 7181262891)) (node (lf 3457297) (lf 90169349013516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 891803995751956615) (lf 3440975) (lf 990882084149493796) (lf 891803995751956615)) (node (lf 58827026571307) (lf 981890282822516800) (lf 58827026571307) (lf 58827026571307)) (node (lf 133605361344659) (lf 6420241649148895789096) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 909832139095752740) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 3506557) (lf 11946033202) (lf 10035389081661512728588)) (node (lf 12282388627) (lf 7084306408210998558736) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 9150404810258172526636) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114409) (lf 14965932092) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805780629) (lf 92361661374492) (lf 1062960569982206012) (lf 10805780629)) (node (lf 35738222026797) (lf 1080947480969052184) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 9298086854736732602422) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 891802890870751240) (lf 2023615) (lf 2023615))) (node (node (lf 10805780625) (lf 107213927120940) (lf 10805780625) (lf 10805780625)) (node (lf 1908933) (lf 9298275989428408090648) (lf 1908933) (lf 1908933)) (node (lf 68727060930605) (lf 12818284552) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440927) (lf 127552744914956) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 111060607123476) (lf 1106053)) (node (lf 15369314469) (lf 963877534318641198) (lf 15369314469) (lf 15369314469)) (node (lf 14832722061) (lf 1080958476085461020) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 1004396184787566604) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3375457) (lf 8707628905994274553894) (lf 11476787339)) (node (lf 33538124898341) (lf 131948912214083) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509764628) (lf 7600878305864728363048) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936103172250681428) (lf 14966669354) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013756563) (lf 878294295977984016) (lf 127556503011396) (lf 12013756563)) (node (lf 3691405351) (lf 6862972500923845558288) (lf 3691405351) (lf 3691405351)) (node (lf 876645) (lf 1135001672419541036) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 909835989198389318) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 119857706909724) (lf 8560280149878373056580) (lf 33537050976269)) (node (lf 1564847) (lf 9150359763266782461976) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 963875879145603136) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018049) (lf 14093533192) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 9002956945263654748180) (lf 1409359877)) (node (lf 127005875364007) (lf 107214598209590) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 864793387331960860) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1099000914021089292) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3260777) (lf 1062940778772791334) (lf 9731940485)) (node (lf 129753983303844) (lf 6198790635077291409424) (lf 129753983303844) (lf 129753983303844)) (node (lf 2039961) (lf 9150449844055423057960) (lf 2039961) (lf 2039961)) (node (lf 8121147447) (lf 13154902084) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876933) (lf 1080971122617221136) (lf 14764703824) (lf 10268876933)) (node (lf 4362526745) (lf 8855301925681393827856) (lf 4362526745) (lf 4362526745)) (node (lf 1990891) (lf 9297996778346138517550) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 122610311200848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 516111) (lf 927848736896958504) (lf 1062964968028782672) (lf 516111)) (node (lf 1630403) (lf 7896026202248525037592) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 8855419053356566134862) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 129749620490248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3293509) (lf 108862657576996) (lf 1105927)) (node (lf 57727112224777) (lf 981891933633462330) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1080977167783411740) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062972117538930708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 3195253) (lf 129753781469226) (lf 13892722831)) (node (lf 855780147877691534) (lf 837748699420655632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 6715398563727063498796) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 15839518828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 927848735823216664) (lf 882803388868755506) (lf 14429642899)) (node (lf 67623924949035) (lf 9150666003643397701648) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 9298276001523035996206) (lf 7852564517) (lf 7852564517)) (node (lf 14093889000144529899582) (lf 747674506507681800) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 8191210140627507527822) (lf 1134999473396146216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 8855364980474223640600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 122609103093823) (lf 15906726059) (lf 15906726059)) (node (lf 3195157) (lf 8560036924712169029644) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 8117450188125295378468) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 1116999922857476160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970752647314) (lf 7600833269868454576168) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1004418176631062564) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 3408255) (lf 129754318340146) (lf 87970662170764)) (node (lf 16308920467) (lf 8043537100045640073232) (lf 16308920467) (lf 16308920467)) (node (lf 6241820701) (lf 7896044227642150830124) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 129757338239036) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 94560953065500) (lf 1098993765584617532) (lf 1946378251)) (node (lf 68723570860077) (lf 6420223625954293252120) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 9150666024534118629430) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 1062939679260966920) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 1080958476085649452) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 837761893560287260) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 108864469516296) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178789) (lf 1062926485121630220) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 127553281785876) (lf 1597573)) (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 837765192095219740) (lf 15906414733) (lf 15906414733)) (node (lf 7584211047) (lf 122604942229516) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3490145) (lf 108862791794726) (lf 13624500363)) (node (lf 59927477723179) (lf 981902379597906006) (lf 59927477723179) (lf 59927477723179)) (node (lf 1540295949585891398) (lf 9297978760649094119464) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 139104933028083) (lf 891817740988891178) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 878301992559493136) (lf 115462009143366) (lf 1220629)) (node (lf 30239992635415) (lf 9150368766067990708240) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 9298140892434703007788) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 1004418178912763974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 136352529055772) (lf 1098987168514834502) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 7084333434206809341976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 1135012667535818816) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3187075) (lf 16375513096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3326269) (lf 747687702123823140) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1080971125167358006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 1080966172666970140) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1004396185324437524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3195245) (lf 8707773021182350671910) (lf 1171471)) (node (lf 129753983254668) (lf 6862873421732043227152) (lf 129753983254668) (lf 129753983254668)) (node (lf 67626206978131) (lf 9150512894450206359592) (lf 67626206978131) (lf 67626206978131)) (node (lf 7986667575) (lf 13557555274) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 756688302966595608) (lf 120960372670546) (lf 1677910023)) (node (lf 8120623129) (lf 7896134284241535614992) (lf 8120623129) (lf 8120623129)) (node (lf 1990819) (lf 8043645202929371578414) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 990907379560972370) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 981877088682983464) (lf 1099005860212703312) (lf 1319055)) (node (lf 1459221260487139394) (lf 7084387477402337886232) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145129) (lf 1080983764853276756) (lf 16175145129) (lf 16175145129)) (node (lf 3326217) (lf 1044956066809085960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 120957285662756) (lf 4764803079)) (node (lf 127554691580068) (lf 1135009371618508858) (lf 127554691580068) (lf 127554691580068)) (node (lf 63228026216531) (lf 136347495596060) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507124990184) (lf 1004396186398179364) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706439) (lf 3424633) (lf 93463857561642) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 981863889643995152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 8855220876281263800364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121131113) (lf 1004411580500721714) (lf 8121131113) (lf 8121131113))) (node (node (lf 7896026202252887867526) (lf 107212584943640) (lf 9002956961756329164850) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 774702701744455704) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 7600923349557583544374) (lf 15638241445) (lf 15638241445)) (node (lf 2105567) (lf 1044912086343319560) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 878301994438541356) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 981868287690965016) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 105014366601224) (lf 16846250155) (lf 16846250155)) (node (lf 3424537) (lf 97865930522636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098951421958) (lf 3391829) (lf 990882084149657636) (lf 9740061028098951421958)) (node (lf 102815948431499) (lf 963883583041880142) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 8855211866882985787432) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1062954526426628132) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 107214061027363) (lf 13556596796) (lf 1204243)) (node (lf 133603213598867) (lf 6420241635954756255760) (lf 133603213598867) (lf 133603213598867)) (node (lf 16913244378) (lf 7600923344060025405484) (lf 16913244378) (lf 16913244378)) (node (lf 8255266907) (lf 1004413780731969604) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 107214061027356) (lf 8117459212916736180292) (lf 6107127827)) (node (lf 68723839311901) (lf 7600815246673852039192) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 8855301948771138011194) (lf 16577798375) (lf 16577798375)) (node (lf 1056893) (lf 91263491948552) (lf 1056893) (lf 1056893))) (node (node (lf 1351843) (lf 1135001672419213347) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 981877083783626780) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 12818448392) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309861) (lf 90169885884436) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 7748380189865518874644) (lf 286725)) (node (lf 10773096719422698307588) (lf 837765199141748782) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 819749693805658140) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 129757338238984) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3490135) (lf 8560280132286187012132) (lf 5033271307)) (node (lf 129205167022219) (lf 1080977173353726030) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 7084333443002902364200) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306159701) (lf 1004410480183771174) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 117660831105059) (lf 15838576700) (lf 5570453523)) (node (lf 16443023509) (lf 774698306382430224) (lf 16443023509) (lf 16443023509)) (node (lf 6241787937) (lf 9150449846254446313516) (lf 6241787937) (lf 6241787937)) (node (lf 16980599003) (lf 990899682979577924) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 105564055535644) (lf 9002920942854914785348) (lf 12550627467)) (node (lf 532543) (lf 6420241640352802766872) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 9298140900131284402234) (lf 16577781959) (lf 16577781959)) (node (lf 1056881) (lf 1044928579017981960) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1204363) (lf 3227955) (lf 1098959680723976212) (lf 1204363)) (node (lf 100617059377319) (lf 1135002774548742190) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137682572) (lf 1116988373152940060) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449927727) (lf 909832137485139980) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 3228003) (lf 129753513033766) (lf 24740957921293)) (node (lf 59927477723149) (lf 1117012567442522202) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650899) (lf 9150422822457658785832) (lf 16577650899) (lf 16577650899)) (node (lf 16712114405) (lf 1062954526829281322) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190509573) (lf 878307490117713936) (lf 13556645962) (lf 46731190509573)) (node (lf 135801968418983) (lf 7084387473004291375120) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 819750795330633774) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 122609103142986) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 878297596123529256) (lf 945866977925791818) (lf 85837127663781805736230924)) (node (lf 140750441922720) (lf 8855220865286147522584) (lf 140750441922720) (lf 140750441922720)) (node (lf 132506789404841) (lf 9298239982621621616704) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 127550328635400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 93469494558756) (lf 10000375941)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 981890277923356700) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 882810540257738772) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301723147) (lf 3285391) (lf 97867943788586) (lf 5301723147)) (node (lf 11142328850567594852390) (lf 8043465042451602014224) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12765696388745191374922) (lf 1134999473396285480) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577880279) (lf 14094426194) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 774702703288090648) (lf 129757136912476) (lf 5838659591)) (node (lf 1405158271735889944) (lf 963849490866536464) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 7852597349) (lf 9150512897748741242926) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609204256988) (lf 1099000918718709842) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564827) (lf 1080971124227833896) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 7600923333064909127704) (lf 1876165) (lf 1876165)) (node (lf 7315742763) (lf 1135043453861691476) (lf 7315742763) (lf 7315742763)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 8560090981101837107236) (lf 11208417415)) (node (lf 1400875) (lf 105558753960000) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1117024657037197340) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 882810541331480612) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 3391869) (lf 9002956957358282653738) (lf 44531361898509)) (node (lf 11289920815357025861650) (lf 6420223621556246741008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241869909) (lf 7600878308063751618604) (lf 6241869909) (lf 6241869909)) (node (lf 16712130793) (lf 107764957872188) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677893641) (lf 1116999920173121560) (lf 108857020432444) (lf 1677893641)) (node (lf 1126004372998078618) (lf 927825091356753944) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547813) (lf 9298023804341949300790) (lf 16443547813) (lf 16443547813)) (node (lf 2056383) (lf 801730896981164040) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 864785697394393132) (lf 4362346513) (lf 4362346513)) (node (lf 1630405) (lf 9298140881439586730008) (lf 1630405) (lf 1630405)) (node (lf 62129722712109) (lf 1826824) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522845) (lf 9395896332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 9932603412) (lf 155659)) (node (lf 10773348923200854310916) (lf 927848737299611694) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 94563637493788) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 1004392886252634124) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403029131) (lf 3440987) (lf 93469628776486) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 119857706909780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544200348022960848916) (lf 9297942731852075089960) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306045013) (lf 1062972118746890278) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161191059) (lf 89619861569552) (lf 13153992772) (lf 14161191059)) (node (lf 134152365310100) (lf 9150359758868735950864) (lf 134152365310100) (lf 134152365310100)) (node (lf 1585337443753263136) (lf 981879282807242796) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 16846250203) (lf 1062972120760156228) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 10939432988) (lf 8117513256112264724548) (lf 33537051025429)) (node (lf 1581247) (lf 7600833261072361553944) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 8855365002464456196160) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 13288128520) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3277113) (lf 9002902902068126203924) (lf 1597587)) (node (lf 127005875314855) (lf 878307492667850806) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 100061195714588) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 1004423672578670604) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997286160605188) (lf 3178857) (lf 91264834306086) (lf 9887652997286160605188)) (node (lf 130303739125901) (lf 1135043456478969976) (lf 130303739125901) (lf 130303739125901)) (node (lf 2040023) (lf 7896071247040891846696) (lf 2040023) (lf 2040023)) (node (lf 8121147507) (lf 14966734898) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 963877532305375248) (lf 129755928952906) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 864770298930003984) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 837765193840148526) (lf 1990887) (lf 1990887)) (node (lf 139105067245805) (lf 1062972121162809418) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 878304193193394216) (lf 9003002010946742485066) (lf 221207)) (node (lf 614467) (lf 7084369463003828371480) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1117005965339295822) (lf 136905372803301) (lf 136905372803301)) (node (lf 3449251) (lf 1098987168514752520) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 97867541135396) (lf 13221666949)) (node (lf 57727112241161) (lf 107214866645050) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 113255335444508) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 122605479264276) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 3506545) (lf 115460130095146) (lf 9731956875)) (node (lf 96218744414351) (lf 756683904920027152) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 9150666016837537234984) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 15570821224) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 134156257230956) (lf 12282175639)) (node (lf 33539064487979) (lf 1134986279256752144) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1135002771931168814) (lf 7315693637) (lf 7315693637)) (node (lf 1007735) (lf 1099008066416705644) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 1116999921246863400) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 9150449835259330035736) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 9298276037806919712880) (lf 16040960235) (lf 16040960235)) (node (lf 3490065) (lf 738667308729532428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 1044925280483246116) (lf 13745036271623)) (node (lf 32438747488267) (lf 981891934036115520) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113218) (lf 6715389554328785485864) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1004413778584485924) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 3539325) (lf 115460666966066) (lf 10035389081661512728584)) (node (lf 16308953267) (lf 7600815242275805528080) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 9297978762848117375020) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 115461539381308) (lf 17249018089) (lf 17249018089))) (node (node (lf 87971199107220) (lf 92369915805724) (lf 120952453726268) (lf 87971199107220)) (node (lf 35738222026781) (lf 1116976278524887064) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 1080963973643927606) (lf 7449944167) (lf 7449944167)) (node (lf 1958111) (lf 945846087204503560) (lf 1958111) (lf 1958111))) (node (node (lf 12953329817) (lf 963877534184423468) (lf 12953329817) (lf 12953329817)) (node (lf 15570878660) (lf 774711497837576220) (lf 15570878660) (lf 15570878660)) (node (lf 13429788193594314408036) (lf 14965768200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 129751768203276) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 9932767252) (lf 1138821)) (node (lf 11611185285) (lf 981880387217866798) (lf 11611185285) (lf 11611185285)) (node (lf 15906463885) (lf 1116987273641295900) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 12818939916) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 3408225) (lf 97867675353126) (lf 13624270987)) (node (lf 24741897609229) (lf 131954482479188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 819747496795750440) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 122606955495466) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 774698305241579536) (lf 129755526299716) (lf 14161240211)) (node (lf 3691405335) (lf 7084333429808762830864) (lf 3691405335) (lf 3691405335)) (node (lf 942181) (lf 8855401020266358947884) (lf 942181) (lf 942181)) (node (lf 68727732084845) (lf 1004413780866187334) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 119859854393372) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 1581121) (lf 9297933715856727310360) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 981890277923520576) (lf 66528037642281) (lf 66528037642281)) (node (lf 17248952513) (lf 14764703752) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 9003001981259928535060) (lf 2483101701)) (node (lf 127005875298439) (lf 963877534855512118) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 927843783054671900) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 860277698713649172) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021453) (lf 3309929) (lf 7748515307749944885286) (lf 11611021453)) (node (lf 1062944631225090188) (lf 6346364587667236257808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644751512) (lf 9298023796645367906344) (lf 16644751512) (lf 16644751512)) (node (lf 7986896983) (lf 14966882372) (lf 7986896983) (lf 7986896983))) (node (node (lf 83572884127876) (lf 1116999919636250640) (lf 15570108496) (lf 83572884127876)) (node (lf 8120705079) (lf 9150449830861283524624) (lf 8120705079) (lf 8120705079)) (node (lf 1925315) (lf 7600923345159537033262) (lf 1925315) (lf 1925315)) (node (lf 141304224719069) (lf 129755190755408) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551816850932691550222) (lf 92369916166184) (lf 1098993765584617552) (lf 10551816850932691550222)) (node (lf 1663171) (lf 8855256894083166552088) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 9150666037728258162766) (lf 15638241449) (lf 15638241449)) (node (lf 3227913) (lf 134148203872264) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 111061680865316) (lf 1006706695)) (node (lf 7046766601) (lf 1080966176089964602) (lf 7046766601) (lf 7046766601)) (node (lf 50033618231379) (lf 1117005965339246620) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 1099000914557960212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222795) (lf 3277173) (lf 134151828045866) (lf 11745222795)) (node (lf 1071961176664260774) (lf 864770297587531792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 6862972516317008347180) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147509) (lf 16376127604) (lf 8121147509) (lf 8121147509))) (node (node (lf 12282159239) (lf 83568521142296) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 67623924883483) (lf 9298239956233342550032) (lf 67623924883483) (lf 67623924883483)) (node (lf 6778560549) (lf 7084387493895012302902) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 9395339272) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 1135014319756378152) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 9150512885654113337368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 105012755791880) (lf 16040943819) (lf 16040943819)) (node (lf 3277077) (lf 93467883945996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9002893903664964468772) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 1135012670153392192) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 774711500521963560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 990896932388569124) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948684) (lf 3506559) (lf 134152364916786) (lf 9731948684)) (node (lf 102816619585683) (lf 8855193839290336739344) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369885) (lf 8855274919476792344620) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 134155384815676) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 94568939094044) (lf 1044956066809086012) (lf 3959660571)) (node (lf 68723570860061) (lf 6715371531134182948888) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927751) (lf 9298276005921082507318) (lf 7449927751) (lf 7449927751)) (node (lf 2105473) (lf 1098968476816801800) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 864783491727163420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 122608834625544) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195173) (lf 990868890010124300) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 129752305074196) (lf 1138823)) (node (lf 30239724216359) (lf 1080959575597277230) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 864786790262095900) (lf 15906611341) (lf 15906611341)) (node (lf 7584211023) (lf 882810539720867852) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 11140726822) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1080981571400237142) (lf 59926403964941) (lf 59926403964941)) (node (lf 1540278906820018198) (lf 7084387486198430908456) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114419) (lf 122606955659306) (lf 16712114419) (lf 16712114419))) (node (node (lf 46730922074131) (lf 837759150552727568) (lf 120959567364166) (lf 46730922074131)) (node (lf 65424633258023) (lf 9297942718657935556624) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 9150666019036560490540) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 1004423676470984774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 138549404860444) (lf 8117513257211776352326) (lf 85837127537679366701088780)) (node (lf 12953567392) (lf 7600842268271616311320) (lf 12953567392) (lf 12953567392)) (node (lf 13282196226605860044840) (lf 8855401031261475225664) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195139) (lf 945853783786012680) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7231871364596804927524) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 1116994970222805020) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 12819005460) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3244397) (lf 9002956955159259398182) (lf 1140973575)) (node (lf 1433647) (lf 7084234350616960499728) (lf 1433647) (lf 1433647)) (node (lf 51133398278171) (lf 9298086847040151207976) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130803) (lf 14966931530) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 756688304778575896) (lf 127557442535506) (lf 3691192343)) (node (lf 4362412057) (lf 8043708236831480463376) (lf 4362412057) (lf 4362412057)) (node (lf 1597603) (lf 8855301942174068244526) (lf 1597603) (lf 1597603)) (node (lf 1153060609606975724) (lf 1004423677276291154) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564833) (lf 981891932425502760) (lf 8560280157574954451026) (lf 1564833)) (node (lf 1459212463387459588) (lf 837753099212242968) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016041) (lf 1117012562409111636) (lf 16712016041) (lf 16712016041)) (node (lf 3178765) (lf 1062970465587003400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 127554355527716) (lf 4764917767)) (node (lf 127554691580068) (lf 1135014320964337722) (lf 127554691580068) (lf 127554691580068)) (node (lf 50033618214931) (lf 138546787287068) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 12819136548) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 3449251) (lf 990885382684377130) (lf 13892968591)) (node (lf 1466419) (lf 1080943082922541072) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 9150368781461153497132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 1004418177570586674) (lf 8658034793) (lf 8658034793))) (node (node (lf 1253401) (lf 963859940656201752) (lf 107757508788284) (lf 1253401)) (node (lf 138001260109995) (lf 783709901133414424) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 864791189650931766) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 738671705165299720) (lf 2105535) (lf 2105535))) (node (node (lf 270365) (lf 837764092583575587) (lf 270365) (lf 270365)) (node (lf 15503909063) (lf 1080947480969510936) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 122606552645640) (lf 15772246187) (lf 15772246187)) (node (lf 3244315) (lf 9395732492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061028098951421956) (lf 3424597) (lf 1098968476817162276) (lf 9740061028098951421956)) (node (lf 129205167038635) (lf 981897979403911246) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158341) (lf 9150359772062875484200) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1062972118612672548) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 107214597963811) (lf 655420) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 6715389541134645952528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 864785692092792876) (lf 1827035) (lf 1827035)) (node (lf 8255266875) (lf 107764957970500) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 100066497314844) (lf 9002902928456405270596) (lf 6107389979)) (node (lf 68723570745373) (lf 756688305919426584) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 9150449853951027707962) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 990883183660941320) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 1135001672419401772) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1080956277062172700) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 14965932040) (lf 16980484331) (lf 16980484331)) (node (lf 3326245) (lf 7748371182666264117268) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bee3c192f508ae222c44688f311d22254441850d0356128297cc1df114206843f3c84b0fcd4bde0d082a7033d4b560f592d4a5eb05fc38092f388ae132a978c1ed02dd4bbe3848364a5db18b43158540a5d70e4c0a78328a5d3077c27a92e78f06143437092e59132237646f88dca5c7077c27a850c975f2ebc9718b7b066e2dda971c343067a324a5d7c34506760d045d752e1a5c225041a189b2a5c30d141a08952a5bf4b7c6cc4ca383ba328c1b792d4a5bf367c22b8da0a5bb16042e04fc18ad23f0296dc0fb10994af681b91970902470264dc3ab008604b494983c288e719fc2394bcf99362f3a8bad2bd189630fc1b68c16a2cb1e3c306873ea04f409c8ba848122c94b6688c90210902450a239c11908e54b5e1b78bc2939f273c53a833f12cd4b563c5850d24a24752969c17908ae1322968c3b70bbe150295ed2bd1a0e0dbc67c52cf80920ac410d52cd8a62009411f436787220d9a6b2c1b9038605ba409c5c7010a148413988ad107e204a64dcd65067e0cd464d4d65996a0ce46b252cb8382073c0b74bcf97722e0c1998bcea593043c23a52c78a0212da962c18706d14b0e27f850108dd4b062c485850ee94afe13b836485cb07ec17252bd86e60de46bf52bb854e3f3295cc3b9021e11ca800c70906cd3ffe95c8fff08f2400295cc48709024202926c78f24994ade1dc8472a56b15cc02e859d00f64ace45b87bb91261eea958c9b512aa0cfc53152afa24a44c4217913aa2ff45fc8c3842f231947ee0ff858104750e8e1c781ef074520668fd8818a55b0304165436987220da2955c3910e120da2954c5df013a0a3a16dc39505b54a9e7eb8fdf053a3fba952c5490b394a8e16b92a18c7218d42a043bf87560efa94fc1f9010a09d294ed1f70f7d4a6e3bd8728a3d70ebc2e691eb252d4a6601f83c4a52f07e40458274878b153c1e248559126215294ac8930fb14a4e42b87db907e1f6a7e0c05104353eae7dc8fc108fe3eaa8edc58b23b5203e3c887428f9b11440f487870c420e34060834d112a226c47988cd0fd2206447887cd11964a4416580ed01de193c32882670aea016c04280330b8e151413a8811101e224c46d87a7114e20140098521044a050c35c81b70eaa05c43798368a52318841c680c105914a3e3c883a4873b1df41c381eb06f60e72946c78708a2143a945c1f107494a261d5854f078148f62a6803724794a1e0429232a3e715348f95285a3ee1fd2941c0fb0fa54a06931878d0ee940fe1da85030a020f92411c08b04e503ee470882281ef03ec0de80f690db035407a47b184a2092c81f47af910222143d887af112a21b428781ad087549fe08c8476a4fb00e41e0807724f71ed442752798aba086a93bc039078149d61da806501be0f92939c031029a0bec1965271855649be024821aa4db2104935c8f3103149a60df81d101e9499e287819f24cb225c3f1c8e90fc5498e38287030a8149860f8925f81a603e292ed059213e091c7c9421b83fa086a11ec1ff0479476e0ff91da874f0e3c3ca83a6a4b705e426652598c42194292bc621043e0b2a222c50301be111292ac0d301ed494e2879251908e227644f889ca49f0e44388924d8c561dd2925c4ff07221c4c3ba522f8a4248bc2fa52498916040c09752478a960832922c57900c20f5a921c20b00f249063fb87b591c61ed291fc6310cbd48f60fa82a3041d48ee3848774a47322fc3fc523784aa082a91ac71d0be948ce01980e9015548c6290922f91762384451522383ea00f4911522d8c8a17142f8522b8e3e1452914c3c10bea489e42888bf91b622fa912c71f0d311e963d288d70d31488e152820ea4431b3c0ad832c90c7218c470884ca43f154c021848b0789487632b86550ee9486e2418105025d48660ef81b70a1a1fa44798894a42f04bc90ac7fb0faf231c3eb521390c623843df46e38dc61ba43ba5211832e02ba907c62f0cbd48360de81bb05b61da4197520b8baa1504015828ea41318c416d46638e0e137a2fbc091017517ce37386ef0ee914562fb85150be5197632e875b0cc5481e2e285f4a40b1a5c28e859ca4074084181900ca4031c441b251ff8a8218f43388774a3fb146c2cd51ed821604240ea44458c76111216cc39505b11d1e281863b08911d163a287570e8d0026004800323d921a60a7816e9013140c22247ad8f5a202242fc89310bd202e434880aa3f723cc464485991c2218a3cec79d10b147e642c88e1115d47de470880aa3eb216c43251f38e3e17d20a8c15103a921ee3d2887aa3e3002400091ef8ae60f52458c59d0f431e8445848298f4a20a242dc7a110b547b62e283f8a3d70fe43d4c7a9102147a62fa886310d3238445d480391c6200a16ac39505a91ea63d48868901b200c471880c9003238440051e7904e479646d880ea3c7226c8f0c8cd0f9905660aa8159006105360ab81530061052e0a6814b00610e961c783a4a3bf030407751dd8cbe156433051db80d608fa8ecc4ff07fa11120dac1b503621bdc1ad872b23af20c447988e4a3ab0e1c1ce51d39fae0a9486a51d19f9a41848e7c29f208d082e0fa820aa39b1d7c3ab827d06d1472e883864522093f1e87a864521e53d7e031806703a93d468e58f51006600dc7e34f51a3963d7c01e8f50a39700d401d80411ea54726153829d1fad471e14e82a3208d) (ReplayFast.packedGroup 6 0x20c43f188c706b60d640d081a30e561ca492380850b8e19ac08185f1117647dc07d87f304e60b9435d8627114d4f1e2289252a78b053c19653778c3e4dda9e1c3f1084d4f060609387a3aa4e1c07653bd8e1a4ef29dfc0d101f14ef60c182fd06d54eee06993b984ee0b629dbc18b09c11fae3f187eaa76b183c9d9c5bd0cb94ec639593af8fce23ba951c5bd25454eb606a80f8a75705fc380835aa753099c15b53a7829e0cba9d2d3570a1d4e8e2c0823ca743187c21c539f838a03d29cec17909e24e6e37a84cca7330ff427053978aa20a949119395a47217d29c0c1df27014e4e1fe8444836b1bdc39581b511ca49ac164539187fa4e3e0c5871309c14e361ec84428ca704940d0464d8ca61d34326538b83ba4e263c491d4a70f1f3c423538581a60b629c1c78b23a94e06946937fa4ca068a9bec60b241d4dee44e881ea6f3034c9b152538f16494c8ea5377818610e29bac0d526394dce0bb81a2a6e34c9c34d48d1909223429b7d3670a214db60bc86f525e54dae30f8650a6d3143c9b3c89d119d4d96069827726c718c416c53618c760b629afc62905954d7637a84caa6b7221425053598a1a4d5e3959355918e225a9a9d28d26a3478c077534f849e417a9a6c3c1269721543f75349914e22529a3c7ab11294d163d387eea68715642e05331836e22a2990c0ed0c9e1f463e888d0a5f718bc22352e18aa64ca295fc55925b94aee3178658a55b030c07752a38c5e1982943d0530aa6418a93ec77d24ef13dc286527388fe4042933c60f247d493631882d6a49320e445052478e52153439547cd87221f32409c1f9102548d61c99272a4530eac91452118d664bea906c3952545482e0ef9266a3df0eac93e51eb83fe4c825e7c7830a192ebe01d9210939f080490548f98a9a48d247bc391266123d6382924c91e7022c8f548f1a5c2273a474c2a32575239e1c692ac91c70e5495f48e1975e2f3a1e2c3ab0789237e1d592769047173441148db853e4a1a46bc7970cbd23360df920c913f0eb48f7489383ea491a448c04324910b8e0fd82e2840f07d410342c9871a0b2213ac1f904e909ce0fc82729097079c8ef43d7875a0f5a112c1f70449088e0fb822285970e3416542c5871a0b121fcc3af07f10c8e1c58322859b0e3416642c7871a0b1a106c1f5041908260fa8208841f07d410742e983f60ba2173c1fb05cd0f061d583c0877b0eac1de43d3875a0f4a1eac3ad07a91fa642587e89093212c4244839909620e2410c84b10411f4642587d0836f227c0db47e5913e1f92438c89f10e120fe44f88908f9f227c3e74013907e004a41ec83f10791ffe41f87fe8f9320fc3e447bd907e1ef2415c83f10551e9e44987a68f8f224c3e348cb919a232a437c8cd10dd2076466881c902f233440b487f91be21fa442c8df1109231e47488e6911b23a4446487d91d221f2419c8e91065229e47988a68f5723cc3d5488b91e6222a440c8f3110121ae479886a906323cc41848ad918e235a417c8c7105d060646d818090ef236c43b486791b6219a3e1c8db0f8521d647188748fe723843f9479b91c21e6a43cc8e110f11d5647c8754915723d43aa48a991ee1d52453c8f10ea914864548520914b229c29048a3914a14823f9c8a30a411fc645685208fdf22ac29041b78fe206da3f6c7ef036d1fa63f981b68fbf1fb40db47ab8fd206da0c0c7df0301004e3d580128f4f1e9c00947a38f46004a3cfc79f00251e6e3cd801286b30e241ac435b87120d6a1fbc3af07ed0fee1d783fa88cb0ec4232531383d64c4a981c25926054bbe1c892ee8cc713fc33152d184024b42800c39120014b261dc92c8a51b07a494652978b9a4a5a93fc67f24fd487e1d5921ea44715449115245875a4912904c395241148061c8920085af0e5416b42dd872a0b72224c50308910a261008288851b0804146428b84020a2a26dc4ff09b5102e1db840a8887140c22144418a061102223c503088d0cae1c9832a865f0e4c197433187260cc2237c3b908dd0dae1c8836a86cb0e441b2436387220d8a11fc1ff047d08ee0ff823a848307fc120428f84020a3a23bc3b908ed11c61dc8470847307fc11c44ad8a0212b2194c39306510cb61c9832c85ff080c17f429184020a421f2c3b507c911d61dc847487430e3c1d0439f871e0e7a98ec62f23b1138e27f84e289bf13fc26f44dd89fe1372270c4ff09c14b3e1da931ca59b158c96752c387724b0a954c201255114fe29f92cca4430e4c9105341a0c6122c829533f8c62198299ec0f900c608f299dc8990fbb237c3ee47eb8fd606da99cc4f325a94cde0979335a5260f0a3ecc8930fb204b2443c89f110d20b646f882ca667018c0ea533184ee0d8a997c0d3265b07b407c532b80e63e2a994c69707864c9e42a88d8a64b040c64d5323a52a2362990c063263608f298fc5f90c0a150298ec06b0b160f9298dc0db01ae00c21e1c3ab07854c6600e852904354c5e298802504794c561c986c5029e0cb2989c78b0a194c4680d9103032a3faa8e6c18723994c3e3c584f5024a4b8c9329300a61b4bb432c50b786de4c22803c33f06662d82239c3b908e540168029007091642da802c48308fe4012985c379261313d496a5307872a034c90453058a46086a981c1fd0b0249e400a823ea60307741b792ff82ee068297ec483231d)) (q (ReplayFast.packedGroup 6 0xe441ca829305320a2c74955678ffa215446f556587220e54ab1c5df013a0a42ab0c037112551cea39859caabf17341fc555d81d23b0aaadc52f05fd505e2a5941711255566920807aaaaf49041055555819a06daaa9cabb066e2afaaa8c79d113d553e33687f2aa9b1e9c3fe554b87260e54aa4c58b00d6090290ac04102ce4852aa3c52d003e0902aa2c551041e48e490355438fea1ff43fc88590f8e22fc1fc80ab089e17c2aa0c557008a54eaa9fc6450be154f604585cd07f554eea8c820eaa73349419e8b9caa6f19cc355553587220e4ca99c1190cfe0bfa9d4c0a1275154c66d2833d1ac554be1c88395071e2ef45ce8269171954b61c883952a2d54ae0b392b4aa53341c19a8cecaa4f0e441ca93f4aa4b0cdc19a9323825a4c8c34b5523869e356c65483331b01548604280acaa3f0d3c2e3929eaa3b5464106551b912654663fe88550781545e0488288a42b04b490a8892aa2b15cca89c05d07ad5446020812d242a0832a87c573254954361078697115a1feaa85c66b0d2d5426310864eaa0f0e2437b88a6aa0b1e249c3c1e7270d4f7602283bd27ba082aa81c20103fe0b5aa80c797074553fe3c985bb0cb519e633e8678a9fb1bdc39554fb85ea046c339830ea8f700c498d947aa9f3010410354f7837a2022a7ac7d3025953ce2f18424a8430334a1054f18eb21da432d54ef812e0234212549583d2030ca4a8510a9db07bc1cf54eb806e09442aa94e980f6539e920820ca9cb016c01c807b29c749ec1df54e1879a537e2c783eea9bb062c38984dea6ab1df49aa54db819e034401854d982ee1bdc1ac543f83d21134a1f54d783e20e9a9fcc37f04d24fe2a6ac4f70345534e2258b8ea9a313dc66354cf84a2417aa66c55707854ec61bb93b0a99707c41cf54c9829a00c4176832ca98f0bc41b354c583be05e4275937fa6fe143268ed4c51a3a13ac60c54c589d213dc609536b8b2e4daaa61c15b095953062748b70a97f1bd49d24113822e044c0ea544f81ba18bca2751dd8eae1c3438891dd0a81515e6d7844d169936de146863328ad2d0e5a18b55089a36da5a1c45108962d0aa5ec63b01be111aa33d4671a3d52ee14b8e5ea97341447ef8297219152de1b68269275552d63ad8740a9670fa413254b186b64754a57c833108552b60488814a8cf11445874817a8ce0f0240ac5d505190aa6310836d04d20aa440a881724d6211416481ad27114e0e0f593828e9b09a41b682a9102a205c935884505921d348ea54ab84220af2a54c0a71f99529e202818b276e0da2a52c77b03d211442799428a947076c228878709ea50a2a50c0c303b61134a4fd40323c7478c07653218f0e07a499040db81b608cc16d47ed8fda03b29edc1e927b603ba9a3c141268e1442a4ec05b0449523e31d948ea9370b54a4cc1cb0661525e37a872aa92b10e4437c86f11354d5628693550e5106d613481b4a74b1df49d25493a6360b6aa48c3b9076e1372a47c0df05b5523622292a926c11016202818909c1522e1fe948a90e71fa4439548b8eae1d6ca44c4e1038a2022a43c3a50eb21d6ca3853afa75e068a9d8c1770dee4ec40d154858a920f02a41c2570ca1520602385f6a8ff011c05d547d80e64d42a3dc27905b151e61c488310f560d6409c82df065951de0bc84caa8eb071427054738f42228aa37c22705ae0b543b4946ea8e3089c16d946f83960cbaa36c17b06b14d8606f9360a8d702ac3e48856a8d309d402d87a71021519e2ce94658f42213aa31c71104fe0da2a0fc391283d51869aa850ca8bf3e94858824720d951761fe8422a8b7071407c545986f2510aa2bc5df10114e663839398a8ab0f74221525383d6494aa29c18b06cd4ede14682890bbe4edaa28c8851131513e1ee8446a89b1c14147544b824a067aa24c88d112d511e22b84c6a88b01cc0775443a3aa068ca20c7e5108d50fe06180eca643187c0619320a87b1e3c306923ea7fb197c048862b05194ee69dc8277074a06e40de93fca877220444a8510a87308cc17b8030a86f1e5c945543584ee4aaa9fbc17727ed50ce10e8262a863060c0ea53f786ee4fdaa17c1f1251d1fb68f087eca83318840608895113649ac8f088cb25225064076542d8eb21d843a1542b8f922312a14d3ff2519509e3058742a84b09a486454238d8e1dd2a10c6290871507e38683670cf319e43ba541d8f2e0e92a0dc6290591506614f864ea82f1674a0ac7a10fed504e3ad82daa82300fc056540f8e220da2a06c2670bc60ae2a05c79b0fea083aa04c17706de068aa03c37d0efe4752313c3770c4d501606080eca80713dc3be850ea8031e441d153b984ee1d5c3ad8369038a4ee29ffc89b1196478444a926b0182188492c88e7049e03ba9fed3b927f71d8c1b453f982ee4fde37b835aa7eb175414541518a0205429f9c77f27dd4fc63cb8660a7df475439593ed918e210a9f5c78f26f94fa6134835a8f831e843e053e7a6de193a9abc78726ae4a3245ec7a111794f961f884388c6b0b5416d8635051d4f8e2ab93e1808a4f7e1de820d27bb1ffc42b53dba3c614423e5d26b0f954f660e5816ea7af053419753d5819a10ea9e9c4f7279d4f4638984e2a79f077c22880a7251a4e0444d81b123c203b29e6c6090a814f2e35e814909454f26307865c8c4f1bdc0bb838909ee1df40ef8895112e) (q (ReplayFast.packedGroup 6 0x31023f8c2e710561fc271bc37d19f538362f182b49bfb14946f8c5350d55378e0818043025a4a0c17247ad8f5a215a5bbc16716ed1f4e28e82e48a3337c472f8de30fa60c0428c95351d6a38fc7638eb11e323cdc46c4de386063b5a3e9c3031dae3ad43e98ed29bbb0aaca9647d38a321f4c70b4dd78de21b748ba47d3ab0e54d418087d31c763a84021848b020a375c09681671bc5375e3eb8853243d1f4e15883ab1c7e3b1c021848b0cd2041471f800303ee07340df8393072a05bc6f2805b02ce04b4a9787d32a4a1e6c5c4826b1731150e0b38c9a8a3314642a98eb48a3337c4a9a8391072637f476b867505fe0c0c18280fd1ce638dc24080430a92153c2a18519000607dc33a83031cca39ec7068e7d1bae396c72387d3082e39b4045879b00b63772723c12f03323cb473b4dfd9cce0c0c7884df1aa6a000c1028dfd0a863c2c2ab85550aa2387c7818f111e1a0c1433a8dd71dce391c74c8245008247d414a94f90ffa4a546f8847d1e5a3c1a6f8c12d02ce37c26feceb51d7237f470b8e3f1d9e3a7436995351d02122c90f8853115a53a434b4e81808a54d474084810dda3d1274ec0452a6a000c74e8481090e122c7a28f3d0ab619d435587150e7609141068eef1e821fe415188bf0bea170c2e38ef91d4153a63348ec6a7bf016c12394e8a44b0114a8e51f581fa564a8f8c3771aad3cde42a921e9e5b1cec37686aa80eb016c0b380749e33120c33492249d733ae475a4f15866e0d0c5cc4ef987220e54ab64eb9860a54d474e8ed708fe3b1a74ec0451d034f7c713c2450005388e02d807a9c0b1b7434b4dfd9d6a011400182492a35375e1c883950baa55b247cc2a5041500262e388f880073cb400480031bfa375c022959c9baf37f46eb80032b46152c77c88929bfb000cad1854b1d02552c6f2803704161fd43fe87f70f3a1eec3d08ec31d7215cc02e859b00f2113c1ea4df5804e0bfa004cf2d1e2a0fc40018dfd00120a9414c8e268013178c7968f151bfa0024ab280032b46152c740954b04161fdc3d08ec31e4237d43fb87a10ffa1f1c00195a30a963a04aa586451e42388c46d8e9c9bfb178c00495650006568c2a584111bfa0a6475a8de32ace224a6fec5e30012000cad1854b041637f47028df09e2b000cad1854b1d02552c79b8f191e2a19142e291f105260a64aa38e9ca3e308247a6d2390be13cde00195a30a963b0c79088b90ffe08242f180032ad23a026f4c05d1bd13cb6ad1800304aa3792790c5731dff19142cd4e238006568c2a58e812a96569c7114df980f24acc2cd4dd78776000c7408eff1bae37e277fce810526551c00182971d253be63fe885507823ad2702d5a31d02552c77c85730006152c12a805d04161fd43fe87f70f3a1eec3d083d500f2166c2278efe9bfb000cad1854b2a3137e674082932a8e000c70982992b39375e20e84112ad25672004c003006e00f402295a31d02552c6f88dd71bea38142088dfd001237e26f4c42f07a9227e20e83ee8007227c6f495951d02552cad180031d4f10441f740039d02552c75e8eb90006227c7618009885e00248fa91f08007227c72f80031bd337940198e168007000caca8e812a9637a4208841d1e6e3cb47a68f21085e47c442e886707f2173475382ab2a8d37a6acf8e80913f568444f8de92aa33ad420e8ed29bd3227c6f482432b425654740954b1d9e3ae475a8de508220174ad48ec31d7a22bc2179550913f37a4aca889f1d9e56ac7694e279c26559471355ab848656ac45b87bb2b5a379470b805d2aba01e2ad6ce812a963ae2ad5ce810486552c75c95a98ae615142cd86451d85569e2b9859aab4b50ac903555b8a8a15cc322859b117a17c244fcde92b4256547678eb5081e090caad8e171d02552c6f2955d00f21ecc3ce8eb91d863af4217889eaab73a04aa58de500ba3ae26f4d5a11bd2397a982d1f507f137a66f48391072a3a041c9823b0a5a08e400f82911d2537b640887c72a4137a6ad195a51d024c14149839507260e4411d852d0472007c148955b2a9607440df80f3057256a46fa8df11bd237b420795a6ab530e4475a8ead1d62385c20c834f1d9655740cd8ad4ab4b3a04982955b2b2a1dc43af82b10cb65692ad3c34f1bfa37e421788f2ab4b3ab475a841b0ebe1d9c3a183911d863b4c7588ecb0c8a0d3c3918d88ab47565476755a19d020eecacfd5952a960fbaacece810526551c75a8ed31d26107414b8e16ab3719cc95b559587da5652accc33515fd565e1c883952b21565675a95970aae0e4c740839523f60964aca82432a39565e1c98e81072a47ec12c8e5eab2b011401c8ddcab2704141c883932a6a0bfc33a8f44ab230af415985d50521563ea8c820aab1b217c3f7558b84ae00e442b884f0f7a1e8403d833d2549562619e834319c94c161c98395047200541c98395260a08eaaa3c39107260e5414595470511561e1569526ab0b1eecabb4f0b9e16152c2a48e669e173c2c2ab8e7aab070c4418583910726560608682feaaff542440c88e6aafb0ccc6b8557b8abe1cec3555579899e11ba992c48b264955de02e807aaaeb01040b3825129d155ce33992b8aab70e441c98395047208ec010955aaae30174ab7c16700f555b60488290aad7021405555698ece0e443b88393072a0a4cab4852d0bc2090400f8288aad3) (ReplayFast.packedGroup 6 0x3b6c1828f129b9713ac6e54e5380be568c74a4c51854a0a5c75449cf80be568c4e782971d29273e01e8ed10a96314442b83c1139d314676887ff2b81273e02f840f1d6d017e02f89cf1ca63b442a58ebf1daa0a9491185c518a1394e01e8ed10a96106475b83c110ae1ffc75982a12b81273e72989ce9d1b00fc75b4e538066379a42dc50109fe216a4e7ce531daa3a343418e412a323a4473082930eca07243b5804d0ac6086c18083670d02273c78fceb305363a524e7c76f03a6175414589cf04560b6a748c05f1c8210647468eb72a323b442a38e909d5f10bcadd4e919d7e3b24730808708fe0f0c426885710a603ec3e488ad015a3acc33483011d5e1a64083837705cd3a367468e409d1f0c1c7a74e539c82394c746ce61060e3b62735c5750ae60c1c2824e5380be1a0c3ae85e30eca392e27f873f09f92d4e27f8b5310a13756adf884e9ba310bc45d8dbf90b23c42628c4ff0ff22d4e45f85f516a31c5427e4887869e486a111c57500b6093c111485b96962d4c22b8b508db7152c91b46d58a02140c02e805b0b933c8c9678e8e89831b747a344bf8baa0a3a231c5750ae639649678e6a88631e6c23187f280bf3b442808503086212fc7298e4d1cae151c42d8e49007e12141e1884f0f422cfc02f8e4b259e38e46ed824f07ef1b74952405f9cae394c72484850a8e00fc1e1884d10b2021c02f83f7085e393a02fcb3f090a151c01f83c310a622b4426879d075e374428084ff0976130472883b924fe390c0fd866b2a161b5436d87f30b920fcc454888718a21274250805f07a93146280850309d6314259fc5010a0615d42b98e3910e74b3c725485b9da2216c72884bb1c9e02840e981c109fe140c1f38e4b1bb603d4ad9485b8766021c1d7850109fe49fc72192c308e207ec29780fd004240fc6ed8e4b1c9e00cc217805d0f3e216c79644bf886202840e981c109fe140c25f95af2a3221cc1f380f51b7e3ccc78e8e01085e03a459d84e7167d36fe21884bf2b5e21cc6df847b1e7602840e981c107ce3c9407a8e09167b10bc0748b3c9b7f10c425f8873097637543ae876b09fe1bc46df4dd5897e10c4ad788732a32028476881d3038213fc28183e701ea1b747a38e091e763c9425d95b29b5710bc6d548739da23cc46ea86dd10e537563ae876b0de121ce79895191e5211ec05081d30382140c79380f528ad10e643984389a1f113406193da98b3140428185750ae62d1e74392cf1df5141e1e683ee8a0b14042818e91259e3c9225fd5191e7e3cac05081d30382140c25f8f091e6a0f9c07a95bc897f02841dd8422897b140428185750ae63a349678f1e8863390421895ae8937175430c44998f0e4f9a219d3670c9d10c6050842729f2074c28081c10a060f9c07a8d0f1baa3ca47958f271bf63c5c62c80e9097e12f42738b3b168e141428384310866126424d93309a1f02840e981c101ea0f9ca7c85031a1e3cfc79a95bd9c0656f478f4d0f8142074c0e080f507ce53e42818c5909763ccc7008f1d01d210bc2738b3a98b313fcae18d0f18b2304a687c4ff09ea343c27b86171b81570e05081d3038203d427f95c3014e13d45a455c3860e02840e981c101ea13fc28195c318a6113473882a11dd9570e27f8adc98b313fc62c84f30c2e3192ae0c54b007a083aadfc7a10b31398e25d884d10f238c41828e62ab7b03a42178b3d167556ee030857907a956e623892c3004214bc81f4b3d8a0213fc2818b3d08ae2cfaadbc84d077956d63d987b70f3a22fc1ea85130be91e963d28852ab6703a42178b3eab6313fc0cb84bb08fa3162acfd59f025956be050842280130a7c00455ad89fe317c2758dc0ab57153c91455a9860e1cfaad1c4ff0a06568604e85df0815567e3eb8853077d56760748adaab2b007c05d55938a062f4c2258bde8197031c065879aaad3140427f94cc97cf0cb419782ef179708bc2a04b6b96d613ac27b8be6978313fcab48bcb17820dc45f3556989d2139c5f155678aa6326aab2c0cd28355556a92850eaa971dbc3ae865aaa871f0c3db553b8f0e11449469525a6ce1942a8ec76f0eba1982a8dc8ad1169546628084ff29d153e633992c2a9d3043c23854cd877249fa708ce25259e3842396c77d0e59530e62f94c189d23162a21c71303160da29f7c37d06ee2ef29cfc77f0dea4fba9cac1ff03fa09725b5d4c116d548ee3c7923aa50751942cd523183724e7a90dc2e723ce3c2a90bc0870b8a550a7a2c2a11e891f163eb87c4a3eb48c4a9f51e9832a486a7acc70709b53d160ca9217041d3d06146852d04793cf6a0a820a815f03a40574f37810e02aa788c0871e213cb62b9805d07a93c462e283f89bd315cc6f44f0d9e32065446c929524353c2e2e3829f253d3c1e384873e9e0715d4a4e4ef98ae61672777c7610eb23b9e354873e9d731b3ca614ea1810e17148f483f89d3b00f401b8f589d3309f40c383629d03133c9644e7d808a533273bc0fb0fe939cea038e6d8f562102733d395041939960ee94429c63041c7184e3b8aae01141074e318cda1192709ce131d61387eaaa88a89c27397c71d8e1f008a155ca9d8293052a0a8c70995271c6138ee72f8e3b1d69396e00782e69c7701142ab8e3b0ffa2154723c557008a0f0271dc20f05260a54a968e929c471eec7114d878b8e17d2415cd8709d6)))) (q (q (ReplayFast.packedGroup 6 0xf9c010810302ce316464d848108e23a2a05fcdd7167e15d4289856d0a02140c129820d0ffa1eec05f92cf1bc2059c6e540bf8aea15cc1298513041a1fdc3d087fb105e1ff43dd92950fea03ec6eb92cb167e14746e98edd02060b9c1728317139e059c09492c702ee1b4c2d0834b00fe55d43c4836f03ba02fc73691d49baf073c3b5832d0aea15cc289856d0b1e047442d846304a61a440af89cf006e08343fe87bb1b963a2403d805504ca08fa6e5d03f00aa01ea4e7c5010a0637dc9678de08d23163c08e885b08c6094c4e792c70da61a442e48c51006e379a628c5730a2608343fe87f710aa1e842d0864518a231641f38f1a98a3144c1e049cf8b1e230e3ae85010ed61bc425b48a3a59e0b6a443c2552ac121ce28085031c21118e280850308c520a6720800700123b44a8c86911cea383c20b841d083e39bc7348e790a9211e473183bc904b024414648038f7a2182348c87311461a447208ed1110e0f9c2a5951918b23c1474383051db619b4083831505ca209441488030ff60894000820c9147140c28092cf110f002444f8e1890e71a44768854b24491a461298ed0800f3b44003869110b62cfc43994f9083639447248549083e395420a8e4d0b8a0ec41818e4303f619b43f7885511be376a439c85b1cae216c4438ed10a8e2cfc34880070ede1d7420a841b083e39347248e550cb2393c1d785c50c8a21cc45188c32b7d21ce280850303ee2a0c71c842f10e5230e45287ef117e21542f7868d0779221e28084ff0cd219ac72894cd1c85216e3488007083e0c1c42d4879a59e098a42dc0070eca1d74725469180123862003c7650eba001c3a18e41000e1a44183885b1e9e3d2c3918ef690b7216c38e87211de9216e7a4871f1de51a46720875d1da21dac27f83070de23b3476c86dd1b9a139c6e344c19e5e12ec7a1405f9b9631a2003c009000e382c158805f0982395c76887650eba07040e4876b1c8a0da41d28dd68983002470584171c9a017c71e85cd03f20ebc7688b3f0606390c722834f29f2394420e83f70a9239221fbc1070cda1fc202fc2b10092024440a81c124be17da003c5630ede1d943ae80070baa0ab418387410cc21862003c00710b6017c0e4876506d23b443ae876b060e0c043788741083a385470e8e3507ee386a02fc41d1c5d001e76883ab0a92386402f8417259a001c0028307060213047958ea5097a3bcc7a58ee10b9a19ac1a787f0898315244439519098211e41de884d10f21a42443c2431db2152424283bd10a6213c45687a12409216e0e4876506d23b443ae876b1d363c24774830706023c4c37887411db60fde390834f0dba362a02fced1290a3864426884f082e4b3443c87a1060e0c04121805f097a0fdc7a5405f80be5464348c6dd1e623d1c77284bb08f238c202fc549254a543c28e85750a0a1214994400980be00242078e8d09fe140c2e9840b0102103c20995a31da23adca4288570f923c7c0568eb303363b3215bc64501d2216a004ce41139e0adc02f80091da2568c72e85c7053e1514738953f11861f1c46d8dde80133b4402f89cf110e1a440044b538fce1d52348d5192b461a446288e5316a63a8a729d5a30cd20c1c5a98eaa98a354647488f048d2354642a295a30d223a6c62c8f0503f20a7c2e383b123ea3c02348d5a316a61a4436e8e5296a700fc2a283c10b8e0a7c5a946918a8a1a4472948c1a8ca4a92348d5191d460eac23f929910a622b4348871f1d2d00264438ed10a8a568c46080091d4a3a6c1d595191d4611e494c8853115a39ac3348c509cd7568c729c3071d55314638e86908013221c75b8ed1110e54640048e6b0a8a314472983071e8e19b41808ee49cd739ac7684e53807e0eac2e3829f03f222943f9922f0f862134a9084f9253100262e381f90a8a394c1d58009097a3cfc23f866926964a62729c5c7053e07e42a28f0518b2394c78448c1910e3b442a295a32a320c1c4608e9b1e0a31647848f1303f20a7c2e38e5387621c74334922e9183568c46086dd1d5523064608c510b8e0a7c01f854524520f0442b87c909ee5482460c29f007e54640048f3f0cd22302004c3ab090a0024913929898a30c1c7a548c18b8e07e42a283ab0782213442887f3117e16442f84887860e5464ad18ed10ede1d943ae81c909fe103439e865906020da44438e5303f20a7c2e388c11de23cfc76f871f069e20aa460c545076219a462891f30e3e230491788ad097a11ec34c4c519dda314477948879d563d1c77b8ee50cda041c4434e539d463a9474f8c518e3a11ec3228dc4939f0adc7688e551cfe273c2a38e8e939f017cad182b71cfe39544e7803f18a1273e768805f1caa0adc73f95a3139e0f04628cf0f081a3d2475487650eba072427f83071e9e1cf418083691dea3b8c1a787211055273e72a8e7f2a323d0c42988ad139e10347a483071e9e19a423d8e04939f395473f8f0f2a323d0c1838f4f0cd211fc36e9328856f017c76889cf1ca60adc62885c98a02140c2ba85730b9131462a595a318a200f4129820b0ffa1fdc3e387a12ad6166c2288f38856f3904729805f2b46273c6288ed1040a02843b7875d0cb60adc74a95191d913a560fa854b0b8e14042818ed51d764b3c74185751d293b562e385731d2b3b141d8850109fe19148fa8d1708ba346a748c66d0cd2) (q (ReplayFast.packedGroup 6 0x8f2916d27b00fd363e02d8f268f4711346c7418183021e8a914c7b300f13d0e0f68f42a4371ad409f9330a42b1e0c0f28510a40f0054aca52058f7620428fac337171147a63ad87690d4e16d437851e38b8e56aa8eecc6f18fe0cf45b940f3839603ca81fd2b300f13d2e0bb92189e9301747934f458e024d227a1d3ad0c793cfe01380ba9e7313ec0c64f35844e0cba797c227274d3cae3e188049e4f00e47934d0b889a342a793c0791e4749ec46f4f21a5ca144278fc0d305a9192644d88cb0c913c36168863c9e1303ec1734f03a5060f023d6c7ad07813bfe65b837f17ed3bde6408bef06fa31ca77ac09905193b9e3b1875b1dcd0fde1d883f6902f152440b45438a92150a779d50328f53bb63b191dc9dd707949a34ee5840650e2409c29f10253b8629d92349c0b151c7024dab89ce36aa03ac24b00e93b762a28efe9dab00fc1e04ec98a9a3c32057c033015d3b1627494be9d7f155c9ee4ebb889a5252759c6212afd3aae22793209d53077ca6a4ea58e26529a751c1e7278138962bd8e2492c3077c4b04e1183d238426dac4eb1b6923e601e88f89d3f01041064e9d872248ea74bc03b23d13a5601f83c29d2315147904e8f8a9e481a746c54524593a2e14e951e9d1307bc0b74e8783ce5012742c37f27a53a0e0f493c69cff13bc9b64e7989de4b4a73ac38d24ad09ce14f82729c3b055c70e4e7186f24e2a36dc0370db539be1278f029cdb011474e4e6b86ee5362734c1dd280d398e0ef94029cbb13ec9cc4e5787564a62411c1f91045395615794ac90b7047442d4e5381aa4bea727ce4f1ca629741b7899e9ca70dc41be89829c9f291453b8377130d39362a488de84e702142e382729c97154c1e14e458c6a0a22721c4e7262538f620080d9088538e62bd857d0ee938ce27b93569c63096c2ae82629c5f09dca214e2d8122023416c486f8a1e21bc21d4e2b8cba38a620e80f69c4b173c2ac854080cb01940ea4e1d845a0cba70dc257299d386628180d503a92586275850c92bf257c4b085409c2b18cc2a04e11818211448f1928c9c1f077c3c594589c17030c227861f0875382633a86aa9c0702441474df78eb61d8c39e4ddf8f2a0e8a6ecc70905d60d9c0e183289baf187ca9d4db582f22cfa6d5d2f518b351242854bc183be068259fc1df03452cf60ee940890c319ac17244c191820f0a004cc591d6e2f04282876f0eba140c2c78dd900ba002459e80350982178c2a286591d8a3c8432288b71b5a1eec2268078898300246ec8035167a375c5e094f909823ccc7388f39020a152c20e8e2b1e8a3bb2260cb3d0a0a074c0e084c101ea21842178ebf081a103c7198b3f1e91218605f85031e5a2cec3ce80e908a222bc707854b0b35130627f85030836104420e8f491e5e13046d540098a0a376402e8dd7178253e427f85030b1e0024414954b1bbe39fc79c8e33006e106c2088f491e5e13042178f2d1b6a218422887bd00f1377e2c780091bb2375c5e08ec50a8a141479088af11721e743ff8f2d085e377c7078e29006e082cad182991c29377e2088ebe9bb353e428284ff0a06163c7008ddf0012376420e841b0822552c7038e031bf637fc322842f097636d26efd4f91c02141459e8dff0b1e37dc703954b0c8a377a6fbc41d0832103c6ec8e032b6237ea6efcdff03a607042818dad085e11346fd8b4b082203d26ebc58f000e047459e92cb2a3a375c6ef8de69bdf32e42258cc29bbf163c0b380069baf564c7624bc18b1e375c0038b3d060e163c0038765039e1d7428081c103921dac18183a525960cb41b384b70d4a372c12b8def1c062f040cc8339185d375e12982571bbd374e19c82e498b314142c783bb0a0d31463c194c496d736b42268b4a8d23057c3484b3f832e567259ecb3d29c2141242fc85f0ff92cf62828b3f29f22cf408e8501259612dc3528dcb18a22dac12b8e0296d713fc23e8b6b02ce3802628c501023a4b2c25b86d3017e167445b87bb18a211f462c4dcb89fe13f262ccb471c0531467008b47806a55c259ec1d30382140c2a28547167a38247a7841d0832103c71a8f4b1e6203d45a38f3a967b074c0e094f918a2316420d840d083238cc7038f431e5e2cf479c4c5983a607047018f3f1e9210742078e2f1e563cd459ec0f516793146a7c81d30382140c23e8e011e8610742078f3301ea38b47948b47885e03a40cb8ad8939f140427f95b88d231b4c96345c98a02140c5a345059d76140c28092cf1d0512f6241869688c71ed43ea42b790a222fc2f740bf8aea15cc28980bf2ad2273c12b84bd0a0a1724082869118b20adc90a830308c50ade1f382b68d23041424085428b9314042818e8b259e3c72282c4bd017e0c1472044bd8aea15cc4e78257017e55a4289856d0b1e141436e8b3f0012001c720887308c61a4401b815f041a31443fe87fb0b921eec456841d1b9612f462c847f1e392cfe3ae876b0b1e1bc4280811d259612da25ec5130a3a381205fc5731bae2cfc6e980bf006a37da05fc5750ae6375c59f89cf02ce095c05f84632596374c3b2875d03921dac2c792c70de20adc5bf86a504220d9c7758be317220dd45df42b78ae653e478e8575139e1dbc0e9875d0382163c240847d18b212f420d84191e36389407a85c90cb20ada6e9c5750a2615b428084ff0a064b3c81f8e851bc2) (ReplayFast.packedGroup 6 0xa5c83853d3a7a630541b68c3cac0f0d0cb35503384d255926c5d6071b1540ae819847f20555b060bc84eb17813d0e7a180d31e3e18443b4932d01ee579420e96bd0b7e5aec1dc96bf876a12b425b56bd87de0ed4b5dd60d25415a9e27592d49e87182c2e796a72c563d0ab53c60b0b9e578c07b841d2d7657d4b2f8e252d4e4f02b5dc0f7082e1da42e7860b2bc61844af28bcb01aa110c1ee962d07d6098ab33c5571b1d581eb3383432c0d5ae63c4864ea4e749cc80c56b7a80e5ad69b3864cad67043409b56b183b2512ab57c1eb2d5b1e2c288925127055aae442849ead53232c32556a78eb61da4b52c6a50de15a8e1fe8442a7a70de41b78cf6a7830fbc9e084b697cf02c49e94bcbabb62f9a0add5db02b64db4adf8bcaad430f3422a969cabdb4bbcaf69000ad3f0de41b78b8aad3b1acc24e569b816e1092b4ccc33066a2dbab4bc27705695a560878680ad271a8495052499cc649249fb566597860cd46ac4d8bacca259a61fcd8b06e20df461f4d8b98d60dbc6c553c18b064f02acac1712b295a46b418b38acc31dc43b785d90522598404a81d4ad1f175c2a0568d8d1a13cc9aa568b840207f4159568980c20892b43d4791129194e27c8652a4ef1de493b5683ad062b5c1bb8b26a3af475c9fb568587b212b2b41c37106fa2b525cfc343173d5a062748c46acff04dc184567d83d61442b3dc6130a81594646387248223044401853338ee21dbcb289333048159e630b880eac871d8cb21860d1dce4bb2b3bc11908e959d608e830e8e2f229c38b86e0ace71d8c3b4962585d658941b3534b8aae4d2aaa9d6732aa60d0c19e8b20ace72cdc56583351649555eaab807aace30f74036566f874a06ec197566d85de1a02b35cb65066e2d82b34cbbd066e2eb2b33d607066e253ab32ca75066a28faa30c4f728c1598e1758e98822b1a84177830a82231dc43b781110229598604c9648acbf14cc29c863cabc70ed4af1565d821e04dab2dc4a507dd59662c183e4acaf200473755e3876e578cb2ac0d50885594e068806ca48700dc9215531976e0cdc5e65495a92a54c2b28c0672c59593e1da876904b6592c035962cac9b07ac0ef81e516c935863598d60ac973874a6456498bb20a42b23c023003e0054116814d00d959166d38c4906ee35f26d1cc4d09d6368ab21c6a122c9590670e8ee0abcb06ecaf2563f84220992b1ec0b701ed58ee15c8367052115ee2bd858504bd58e62a78f26abc714c4af1562d8ee21d8c3b7875b2c5958de3b8876f2c6b023c04681d4ac67012c05d56318bb20a32b17c3ef09620f92b16d2c1048157f60a595fd00614d6e44c845526b558ae2bd858504c558a60a49614ac4f0bac800962583860cb2b11c1771af9588600b828cac3f009c09b561d826e043c271545b8372516ab0dc1c506d503ce0dd80f2a3af475ca7e561982720cc27a2cf4512c1585e20a80f6ac2b13ac0bc9218ac270ee4a6e8aa8a99f13dca678ea8ac231764145560f809217dab06c6a12c171d8c3ad873f083e1d02b04c6a10d01581e4a99605867a28bab01c91d067a2432a4dc20103fe080ca4d5601ab8612b2affc41d0cb957f6099816eabd31d8c3ad95e8abf707fc0fe825aabf307a42268510abd31394af455f7883e19723f0c7e11116496aafac52f0a6a18f2af9c6752001514e1799452abe349bc07b55ef865a0cac0ab823c9deb0d9477a8366abdb061c14655eb877212b2af4c60b0e79579e305865cabcb072c07c55e38a6e18f21fbc1fb07ed57862e78618abbf160c1f755dd85d60d9aaedc1ff04060caaaecc5d91049575e3b1875b0e7d5756a8386f706ee239439455d38af61702ae8c6830921385631b8e14ab9f0bcc1b355cd982a0df4690533b89ea0494285933b02d133be19a8ceeab9708a403655c7844e571aae4c047026d571e177832aab131d6c3b4869f0de154a6ac49528ab8b107c07b55c384060ee433f8540a90f521c11388ccab8325144a4854093f327e44fd8540ab7f0bbc19655bd85de4f1278fc20103fe3c7aac7d58f1a8556e61b886f72b671a3439440e181c20752ad8c1df15ad56be27d84e0ab3b01ac1f7559588aa138aac9c0950519563e6a0868d1a715186a3094fcaaff16c4a9f55758b621972ab8c457236d558609281a4aa971e0c288553f8c0e1972a8fc2eb244154760ad8330a9cf48d41f754e183b21de427b872da8c21cb2a6cc14909414be697c850ea9ab11442258b04a99f499428654cd8f06333a7fdc05d2a2a200c03c4ff99ff21b747fd54bf8eb61da437854ad8efa13cc28654a788ae1282a4ac343066a35d2a42c44b03ca1922a3dc22704b951961759000a8b3070c198479f8f6a1e7a9b9c1df06e64dcaa1cc4e109b6061495b54098f0e1442a03c7870a11500e96783eea7bb15cca0b53db80ba40fcad353d3816a05329e3c35d03a919263c386490a214f061ec863c822b04540ea53af8316060c23a5399878e0fba9b6c15b065d4d5e022820ca6970114ac74f85806e01147c25347911a210a994c179275e525a990c03700b6069ea738078834b06940d481a696a72d4c75452e5a59e49d416a52d39b86366419b8d6ea5870cec6b1529999660cdc64c4aef95ee112c5775283842a099293fc345179949ee033823ea4af2e046598335193148ee27d873ca46f062c1b5523580d6))) (q (ReplayFast.packedGroup 6 0x2fd61b88bf4adcf065c0cd900ea98f0274ab194c700615b966218d7906ee364ab71cbf7196e0ddc64f4c6986e231a2b70c7870efa369a623c4f509ce311ab6fc4f509ce31825fec4f517f901d601a80749dab153c76a4f198a9a3c62764c03b1d9148462739210a58b09f49624f0d8bb23c32b61c791074156fe36495beab8f1b24ae354538e26514a9eac62927a923e62a888f8ab7b1b24ade536d8d9e4db291ac58b246910c61d884308fe307ec3f851d3ad8650228e8c33f06822f827fac3b72d353f6691383bc9f873f2c7fa4297a3a23f0c8e982971fdd3f3e20d82bc9f973f3c153829d05463f2a7e7d1cf1f9e0a647ec51cf854a473ab6ecc4509d6365ab6dd2a9084548962ab92249eeb3dd463e56d99a5e34e41b78c22a5b3065c0979273801e02a270cc5530086122c70c50b3a16649cc96c54b58ac6086aa03c763296943068609021090a4042860c489090e44627bfc337192d10ce3c38433280d328e7bf8ca304aa091c86056d78b0a08eab5fcd6306722f329b4c78726d2193ab49cc9106de2fca7edc2eb25dd3c362c28f0c9f0f0a847ed4f798a9601740d34f5d9f0e09347bc4f559eba09347aa557598e631fc19b8c6ea18b31cc5b9834318fd42362ae95d29f87474414c91d29f03452c7cd825520c13dd62258c748c6b18d4862908d048e3f0a31ac6351eea09247c0463584aa18d2468c8d12711557e0f581df17ed234646896b8a6e3022caaf5345a7a634127dec48508f23eea7bfcf7f1ee209247de457b8af603da5fec4e717f9410e24292e09c334dc41e0406180c24d12651d087049e410a2bdc0b70af518d6822824f211915eeb4986350cba0fb43b186350c625764a2d83692d2619742dc857b2aea49bcaf2942f0c5a18ac071875b0ed25afc19788e102be0fac70c86a1238e1d0c4fc84e519465b461a0833b19c938669438e192da2391c02288570ffe0834b6ac24504a23deab68cf65213a47ba70cce191f195afe2bd86352d2618c40ff93172c615a4e3058635816e18d264dc1050902326ab04c3112d660c2aa73c41b0e7918d631a87630eb6539c20d8742a9cf02c431a96d10af649bc3b196bf09ca582c35295d329ce5824aec942f28b6471c1b48fa7194558261f783b51e3e5a4aa73d3330b0a0fbcb0494e6ad7f18d4b624ca3994631cc5f790b718e1597e2c2823cac1b453c245901e9c33414c990909a8c6b107431a8e18abc7154c8f755df8492505a9e0c03925c138663b8945b2bca03e470c80d32bc6577a31ad6d52da2107c20b841d0b9e07b431a95e32bbe59541f5960b0d4a4f02aefc5cf2bea18f4b2f8e252bbd18d60f681bd037606e405887630eb61da431c8f1f0c6a40043a0960d2b861a94b5f8540adab107405893330b0a5b442bd96d5246a582631d9608adab16141f785c10d4a582a943d2870aaa155c88c56098b0a07fc3b18769076a4b948ed92a1094a0bbcb044ee78c263b9a651cbfb194632b2990c24726415b4e3228f9aada31844773534f808e59727d3d34f1f323e9c7b2534fada24d3c81c56d184aa091c85256bd9f32094c7b256bb909a21641fd50b3a5b2120c24591109f4f09541248f7a9efb19a434c4f69a1663e9c7b482491ef942ce859906f049e40f2859c24704aa42cab4cc86307f13d0e1238f42ad1f09540d3564fa1a6441414a905eabd71aa4af556318ec61d6c39f8ee72bd71a8497655a986de5a62916d299199d26de4db89b112de42dc4d64f49866e2ec27a1c05b245915ee7a18f490af54cce1689630a45b15440d3c037034d410646f80392459044610181109e9302dca55457b81ee3d0c3b1875b20823d242bd8f432b525b14af292f1083608540fe8769096e5af4b5d83eb2bd53d262bd8f432d8a106c0fe8f490b7e1da47a1857b2d8a57940fe841b1e920964197876328b657641b484152c5656a4058875b2516090c38a80e30b7a0fac97895e32ca6595425b966b0c7a12b408c85c32c9e4ccc7b08f831f1a3e2c021829d2b554cce84e96392666443ab27d1072b3b43547cd901f21ea45d41a781672cd14cce886910b202243acb69909aa13b017402d909c9e9302d40588f430ed2098c32e95e32c9656722bdcf430af63c7c7a485bf1e8615ec78f80d31e920fac3b495e5265a12dc2db84ad07725aea7a4d6c508365b44b5e457b9e861d8c3ad95d91e9215ec820c6a50e7d15ee0ff80b1016a3d0c132964f0af61d8c3ad87690b7a16dc1f695e328b65794b25962d266600840f68137096e12b4820873d08421a84b47504189f63e16184867f08e93d267a182650af6090c38a80e32d8a106c20a85bd07d63d24b2a863d0b8641042a88f84a083414c8208f649f0b5b5cb6a820905323e12b6bc7fd0ff2215445f8e470bea0a648654f49a22e448c7cd90610aae3d22aced59d2c5959de33f9676adab154410655a98ec61d6cad456d382ce0c542178bb0a083153c01c88df2c72215c02e805b0ffe083482056c9a0b20a947f356938ec61d6c39f8ee72d25471e8e396c8ada30854b67c6a90ad55b36865829920a5471e8e390d5052a4182b65d0c9053e441a8e4c29b23924352b64d0c9220e0a6482856c7aa522e32b62c7630eb61d0ab61c7872a495a660bb8e64acd707f41098030ac0f0cf46ae51f5aa5247d45ca50e1ac0e5a62838c835103a55927facff521c2) (q (ReplayFast.packedGroup 6 0xddc0d1532989e24ca2923c28901b25842745ce8b23ee1fd4911422181f607dc33581030fe61e6c110886090e3211c438844f0c3e030c9f280c3089e211c42287cf119603b4b8c80a10bc6109a754c5012845234633c82fe8d77113c46846b9906213dc37b817727ee0ddca8394fd248e3aa435c86bb10255ec62b18264a64719a40829322af5f028459e41ada92a2fa2078ca63136a0d0454440eb81d606b40785779871604fc3f456298d1617a4392550583860d9aa02c77f02f213c473253b1818654129bec50f289213325edd1e11136142a4abc95717c225663ca83a092af532c561895917be255c5c88b691d0a2f6a5eecfc107dd25664ac94cb15862da44ab8b91014e076c5ee8bd3018603b44ac8b6929962b0c0ed91e11136552a5eec79712b2532c5618b6912ae2e4405381db0f06552c44d91e1280a2e849c9920f17ba178c30584eb2de62f8a5dfc7832c512566a658ac316d2255c5c880a703b60e3c4ac895d26fa2f8c3bc97af17be1e5c27b844d17a6140c317920f2afe19842f185fb0b4a4ec4b798541177e2f7438686772ef15ebea65845115854df6a658ac326fa5eb62288bdea6fb1e44bd6937d17a55eb6a65844d1585255e4ab8bdbad862f8a4abc9572f562f7a4abcbdb16d213dc4ab8b7f29962b0c22885972d6a1c7c87f57ab8f2e0e825edcb6909ee1de44ab8b7f29962b0c0ed833b1766143444c889511ba20c4bd58bdb0d661b842c7859727922f7abd5d2212a3e0b7c7358bbeaf53113473155cf8e1a573a4adc709101d255e12194cb15862da43c196c317c613dc1d082110f2e2f7c228928d112e231c4ab8bbf06ee4924a7e82671c19255e14994cb1586256c4ab93b90f9a2e82bd3d6fb26855e961ec9654ad6b1144b5a928caf471884a92c78703021144a9257a18f0e06042289418af3f134423752178aa2485abced6771d715d0e08397429cef041c73b9742af3716ac2da8540af331d841b3579788465c3c21556c78d1a359a8fad1f52d8d49fe1a0927eaf2b2fa419f8da4a42f00f41529216af2714b429285c0af2314c429485c0af1f14cc29585c0ae0f0804b83578d8d8a0cb2bc5c2ed06515e262a88f4d11f137d629a8df4a3eb0e5c8fa5787acf61cfab73d6e71f9206647ef5327877a4c9c70242e58aea0c54126859d115e200407d8225001a0b92b4cc04d24f151ae15694b4a2bb07e4042879a8f8b1f14096406183ee0182812d46b11bd3df6b4c8e469d2b11fc74a93271ef91cb63be872c88cb19a42325023a2ba409423f9022a2bb122c240915caf0b152c12a86db282a3be2bc1c4f703be4d52bc0c4ed25e951de2779476aeff06ec1d2474b8e961d2422b84a1099622364468882a6ff077c9bf576789f610120c4c1892ecd5df642491d4880f101c21f577b8f261e3c355575f896e0f64baf577987fa10fa9f6d3ed23a910fe220843f10115d7ebaf8446aeef0ff41ec9474aeeb0ff4a44577183164f442399770aee7062cbb8c71306cd5dbe75c9677244119662af855b0cb15db6295853d0d555dae2ad86aaaec70edcbb157698b721982bb3c18500615d9620184fb0bfe108221fc1c5087e138abb1c3ff0a815d8622084430ed25d7e0e584aca8eb1104221876328e9485e90b9222a7a3062c9e8575d89f6136a387c70b0e1e1502badc62f10115d662aa847b0e423df2babc41701ed5d5606a8446aea7006c0168136ac3f005cb0f46c78afa1b1c2a05751809202ea431c86307815d3e43a8864ae9b008409b574b854647ca915c2a724555d261219224ae8f03a4b9f5745811a024c4044e9f84a63a7a43bc79d2a2905ee43b88b2811347dc044827502f61e6aba1c66d05c95d062e283faae7f00cc03c558b8aea016c426958b10025272b9ec61f09ea112caaa573ba8125144251573989ee0df474157378f0e143ab08d6112ac620229d6c1f127595cd61c986c50ee94f362fe93ccae6718c4aa64f5f9ebe0902a86c5552a19035e00f80d7047e482233bc67b0cee1dd2839c47b20e5420623f9080ae63160411f572f90ee2142b96c6710cde1dd2b95c1db06fe029c0d157298dea13b4392572783ce5c961bd91d4ae4716e432c572186ce046c389870d08dd4d7e066935eae3f1b0435f8540ae3b0844188567b8c0259eab8dc5bf2c7d4c7e3c9931f0d7e1a7437857198c3e113c32752139e6e484c78857178d8a3cbab8ac5a92e2911b63c896a483031e1c236408381060602b8ac5b324c55c4e1ec94bcae231e04228846d1132226c46e88cb0dc21d4c328446d83d21144288407f88da138a03ec07f000201f2b87c5d308155c362c38774ae1703a47f857098682370ab83c1ff05b95c161db83b308515c0e0f391d4a9f714ec29e94fb006137c62af8df10c315c06339846eadff443c89a8487202d430686091132292122c80d56fd890e4442b7dc5230a5a1862a82c44f2a095be689f911509024072b7bd113227a120480d56f58c2e1d12b79c1db06fe029c99456f18ba21862b77c7630eae196ab76c5a50b62498ab75c757074152c68e590fe90671a943a2481b8ec61d5c32f45af8b5e168c93141a986da09a43c4862103520b240d681b1296106a640d926b106621041ad81a927115ba60048ed0aa9b16eca88c7930cc104c62ab8481020a5442095c131000a04aa103d54d040d55563c381df2aa9) (ReplayFast.packedGroup 6 0xddc0bb97ab074225943ac9687251927ae9dc89eb02ee53b44a849ebb02627ac45094ed12aa5ea44b549eb8716076c3f48139029227aa4fbc76905ad27ae29d85290a6e14c41da83b929da257cbef84ac92931ae40ed9813076a0ee4c1989eb1402030c4fb948713ba0e2c2268e63112a22846eb97790f56252409c8149074627bc3ac84ac9baf0edc1dc817902ee27c49e889e493ef1ae4c198a0109ca2694c0989eb0186076c2268e63113647840778073129254044fb8dd70b2e12d44fd58338d72604c053802b003a02ecc198a8b30730dfc7ef5833814e11347f3580392c64f444a8579186fe4ca2b01c3b3076e1092a25d6c3023d1fae3f5944a926b185c21246b98d725eac49a46b98d72256449b54fd8bda53f28e2c91d1d7224ba35cd1c512420e243c384e51222077cc09892b0896143c44b88c70fc6227444a861f057e0ea4b018915290e247435c86b5127222a427d8701126147163c384e51222077cc09892b0896143c44e861f238a580c48a94872f7e2472b01c5972aa947161dc83b727a224c437a89390f224714a32926783720e928e2d4012c0546fe3c18508a32b047c93397ab12b2604c4958935232a46fcbc85195926e24d4c09892b232a165c48a91bfa90e24dc3c0891d0716187c35a91c5114e225422591bf0a1147161db83b90de6136c49886f52d8624e28dfd80312594656496853b0a520ecc1dc9803237e465423f91c52d861aaac01c4f5122152463c187871555499e08f98030056007405d9491302660fcc1c81db01426104c1980c324ce610cc0c80ecb08713ac5525841b00600ac00e80bb302660fc89a52678f2e499ac1fc3b3076e1084307983d889a11445435839b0262634015801d300602ec1d983b730721082c1dc9811d72264ac1cc0a10bc6183c755899aa9230edc1dc949109b660de0dc8757074960d62758aa8b06713ac5405831805614dc3b18709051e0b62c17c3b707723d62c16c61f093160ae3138e62b05313dc2748996b04f13dc2798990b0431e6cc0fc7b300f55bce13b82b8a9e753cca4b49b3876a0ee435a86b3145e3ae4535411f823e249cc098a6307660edc22689b30842178c307860b13d229e44c484f72de526cec098a63124e047c22684e51366178c307860b13d229e4b798988b02b0bac18556f383d21df428788970fc60edc1dc837f2e565bcc9d2817114de1bcc271572381421092b02c7932e4526cec098a63124e047c1d983b7131226cc212943d0142528453c49b380560ecc00e83b70176109208fc9b314e6604c5318927302a1e1c0f4861f089e240c1d483b3076e581436984af096a14449f38ebb14d6254c5348899112a226c2f1806f00e221fc43591e11196382ca1f8651079e028404385450b3a230421488af09ca1e6c08f845b091d58163c381e90c3e113c48183a914ea58140af84b114d61acc2888ebb1132225444d888510d64784705943f00ba021c019807b0f6629a4c0ec79b028a116c250560594ea0ed41dc8953096e3ae4b025815b03a249a4d9d81314c629cc493982114f26054121981f136560961bb94fcb0436084c11d75d14dd608653989270486604c531981d136612d45348a7509ce165c6eb581f87660ed41f784b52f216076539981314c6113c061981b83d203bcc0cd1e111360602baec3b707721c1cbae58138c76604ac0bca470dea4f4453758158186113c0f480ef23c2226c7318988b0270ed41db80df089126ce493895300e626cac08c5b907dd603e1da83b70c5e1122c06c62f0881602e3b18448a61b0ed41db80c101864c32c04d0010e120c143a05807876a0ee409f814130011d1e06f8746b00b0bacbc64e958aa63a52c01c3b3076e108ac00ca351d722a32986ca7b0e8e284a2d1c5230a5e168c98657ffa3b6523abfec34506822f42bfdc3712d195fe639c87330ee95fde2098808ae5f5cbc22957f58cee11d2bf9c4f526fd4e9627b81df27495fc604d840aafdf0bfc18445d18b9e17443ba40e1ac6a038256ec45115b95fb630a86030a815fae27e9796a8630b3ca1884beafd34a842a085d505b14f1e346872c864b0c949e357e78eae1a02b22c4cf09f936262e785d5270915ae353856a98d359146348c3d06fa3622634c36f18d1342e6858b0c9977113465d57e5837a1d6c16c466389f6198abf1c27b05695f8633984748813036420446a38d3a1a8c2a057df8eb20e82beec75706d15f6e27e842a9e0f1e4478357d9851a0a242ee8366812b175404a53258aa64c92bebce0906115f5602183c0afa71e3c33057d195da0cdc5744bc9857a024415a495792ae2f22be7c7590ed2198272dc34f1cb609d204ac4bf0516025416d440988122022be6c5d5055e1862be5d23523b64d8491092cea66f010c243933697ab11345ea533f8f2e4cfab2cc62f2cb15f2606982daaf8f0354bad57c58df251dabe1c5d5055e380abe0c7930b724cfaaa5c1e92a955efe1c586b5115149ee0a7927a85cb19ac1725335a66a04aa8e4d1c9254d23a6474906105423fbaa8ec6cf2a3923064608e4caf7b133cb3b4ded9bda3c2abddc3d92ea9118602e83b10f3a1e6c2309514af73159c10d57b7847e47ec03182d8ab0b56143fe57b5844e0b6abd9d5bd262a0c2418685670d555c6636293a6ac230bac98a538b86de4e2aa11c29d0bea202c94b53e582ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5baeb61846092070ed41dc86b312055a260f497a0ad0f034cbda565189ee4b52b01c3b70772600aa82c2eb061953ce0dc97dca5ff0ddc97f51c5876a0ee45198eb914f928fe1da83b923892526bbc8141129228faa57d4cb08c1525e9e88a5e92071ad4481547d876a0ee45028eb91429512e1da83b90d661ad4c1d544986c660dc1b254198686039a70fc6291c3d2a7654e8eb914755036b288896a8175e0c9aa81e512751aee30f86baa7430df4a024aa18cda2a829b2c0d508914d5e3c48650a62b604c50951e7823e2ab28daca5127a22a728cac1dd02f206828b6c6f50efe1ca28b4d4af1cd540160e4877491e34bac76288f08aaf155c9ab4f2385be087418a89ab1d8b1b141954bdb81ce284a550c107069e0b9c8f39296877b1e941de4a7987160e1c1a34a7583ea00f4043940a94e71f3422893fe94df00dc2a88f4d041529ae3be94ce94d315ec9c24a6385d60cac19487612a0921de43b884c941b153c46f49e9af5e11824d9c6210c3e2a24c098a2493133c8c03d45798af25a224a9c7610e7d252675c8aa09207290c75c8aa290df0ed41d985bd07dd1fae14f86268e970e2c1c68a0488c311844f48a7901ce28341c683b3076e249c53180cd14e6240c4c481df12921d2c2128a6b014212c44378a690fd6254a3a5c903136622543a5490393d229e4bae890314dd1d2e53a8953028229cc4f48a792eba29bc286874b14d129d64f48a792eba29bc25a8a6914ea139c5e749b388c2249c53980e7141a298c066838d13661eac0a0895294e727a453c975d14de05e44c449b3911622044f48a79004a1184493975d14de039c5068a63019a038c1c683b30a62057cb17858f096a29a453a89b30f06115c273969d12924b9c4c4961507660ee40d78147099210bc8da854d14033ec48f79188924f0ed41db965490df0ed41dc8eb909622802230c9e914f221bcc178a6f08c202840738bdb14e628344938e11120713ac4c4486f88c202845ed8a73124e039c50684e51c2111865ed8a73124e039c506886f09ca38444f48a7908c213ec5374461924e039c5ed8a731d8a07a4506862109ca4da42308787251a50644f4953b0a8a3a8444a926b11ce15d494885c71116240c1d4922f13121be492d486f924e3b140f480e7141a2f6c53986212e0a178c24c4461924e3b140f48bdb14e61e1c0738a0d0c4203044f48a7912060ea42729369251a54ec4378895113650642a2857324d621ac44591e125224e8407780850b9a00cc91785f509f622ec4c48a6f14d21184be24bdb93d229e41d983b70c16109449390051d8a26240ed84e501ce283406080a117b603b2802c9e914f228be3058a2e9d8b11442268a73023e298a4f4c9e9131139fe0f294ac836b0dd40da4a4783d211449b44a2f87660edc2104a01945e04fc4a949e9940227a453a87791366039c506838d076e0ee40ef84f70a1a225444e88a92a0e605a500c0e7141a0ed41db861b0c52110453149e989ee077c3be80e7004a0ecc29883b7077229a44f493d1148e05dc1bb86f70a1a4d5444a889710621f8c735865317820b7c4a9811d262a09045178315200927a65348a6f0a7e12bc535453f89ee077c3be8e7f2892143208fc3b5076e6032073c11f01ce532c53c8ec5148e1bdc4c4853f140229ccc098a6313d202dc2259249281a4e924f4c11f01ce532c53c853f140229ccc098a630a5214dc1da83b713d218642f6916922da10bc8b94ec58a7e047c07394cb14f22804539877b131214a429b83b3076e0ee49e88a6f02f213c476289e90c3217b4a4b88ed0fca10940508b3e9d8b039c08f94cb0a7e29e45008a731312604c53183b9076e4f445378277016e0ae40ef844b0bc63b1229fc0e7023e532c53c898901a60ddc1bf8a4713d24eec13b82d50ec60d94175853f1feb08446ebc0b70565280608f80e7299629e44c48a0106ee0dfc523936513d131462f197229403039c08f94cb1312077c9bc826714f20edc1dc97c114ea49dc44a883114024fdc53793d1148d28060ef9277112e231c27b877d07660edc62880a129e527aec1498351341047e073942f3046262427581df023e604c53189498bc6182c539861f08964da208fca692c0602844c484f5023e077cc098a6307660edc21084fb14de25246da87e3112e2f3c53a97c114e6112cb9b494981ce034cc1889e913120e541d983b506e6291c2bd80f928b64cb41f781c128ca254c2f98a2f067a29d235cc2eb0611047e07383b31fe9039e08f80e70d72252419e895913391ae6073811f232a1ae427289eb1302521cc0997ab03c226344b9899b018601ccc1e935293d7047c0738949a9da24ea073c11f232a1ae4272944b129227ac07393b930260ed41dc8a011516297c52180c3071205dc75c97ab089a2a8c55687871dd52806c098a0106ee375c5199487265626d26ebca0106ee1bdc0ed844d274a398c92485e3112e099c3f182b901424f92500d3b903b6604c5258a2b0186521c22689af28fa398a073c9eb12924ee435c81db09ca604c1db83b9071604fc50080e71496030c2268e63112a1eac0b8817914aa5bac27140e7827e0e2c0ed84e502ee0ddc3be9219299e039c87f4a0183b62a2c52f80c302ee5de4450928d2f562ab24f5c6b9302627ac06194ed12a927ae4a493b90d72076c27289eb29da25ac4a789510dee) (q (ReplayFast.packedGroup 6 0x1bdc29d85290b2a1aac1a6802f076600741da83b929da04dc25b940b1d720d3c17f902322ad22ae37b81eb2ff51f9ec098927023e284c4968a97030218849a44271844216544d04221844216543f384610c9e077c3c18a9b09ea143444a82710de60edc1dc87011552138c0dc839e8fcf193c2ca822103be1e0c54d84f50a1a225413886f3076e0ee43808aa909c6225c3f1930f260225ac1adc11d1ac909c64188783120605dc1c488a704e228a4073836f066e0d6c1a08a4304ce51bc4eb42718c5218848f38a8a8443609c0ef8221121629ec324864f0ef209c450980e70fce193c3bc8839914214323f3c3772ef909c61bb86f702ee0e241d983b70c521d5445587e7118e068c6289824844324ec485864906ee193c3bc86f702ee0e241d49813124e047c509892d152e076c060862124321d54aea87e7104220e434581a325fe4a441658e6b010a00ec07f8271044253d249dc90b0c92193c3bc86f702ee0e240ec98071276284c70f8a7b2432249c060892c92775064327490b8a7614a42ca86ab005e0ecc00e83b9121604dc859490b8a7614a42ca86ab0c9e242c1d983770d1a0ee4813490b8dee193c3bc83770d1a1ca447687e5023a4c0437fd4ed08c11656bae85948c93193c1da83b913f5165632785950c921bfc4f8860d0c9e0ed41dc890908c25074a8088d7037612dc3b484ac921321bc1a089be8dff1e0c1d983b70c16109421080a1132e13940bb837326fd19262ca860b0c9e0ecc1db864913225c1427588970fc610940508b3d2f561182324c4e70c9e48443c1811f0e020e241da83b90c92512c4c689931d72260419b80e712fa18a44538895179e0794258893a8c93192485b80e68c93139c3279705112e1f8c908811f0c160ecc1db89e903be193c3c1817f0e020e2437f94370c911bfe32797051142077c0bf86ff141e51f406197792802253237fc64f0f060e241da83b90182585409c86ff238a18a47a286ad095a500425b46ffae0a22840ef878302fe0e2435a97791e8a18a4a0089548c9324ac48c8a3f28020334314921b1219165632783b5076e0ee4a488595152e2a949088a9f1d7228f4324833701ce28843149761150d19261da83b924222a7c75c8a3d0d6a0e247a2899a8b2b524438a83890c9e0ea43248a911212242c4b18a813026249c50c89310c4207a422881812d125e8c44a84990b22165445386fb0dfe48ba4b1c389076a0ee4225899703be05dc97188a1216e039c2308a19280203344b18eeb2ef22a724cec6172955252622b94d88c9352443278949133a249c324861f0c4229ec507921101ce0cdc8e24649a922193c1da83b90c9226cc4fdc6b30d6a60024d9c3891e8a2642324d491129226744d9844b0e020e2432784e70a122254453944b0c92163c4fcc3b3076a0fba324c1df0a12225c3f183b3076e19242f1942f13d327a421249b3924e0e243278a7b2422471435a8f451319267638083890c9e0ed41db83b9125a4844273892f147e1ad44ce88a7112a46fc22597611255267630f86211256604c48c494982fe1c041c4864f03d211440c0889512921acc6d5899c9293060444a864f076a0ee44a48a8d1d7228d435a899d914e187c310931514f525260c0889509ce25244ce86b5114e187c3108a7d302628524cec181112a26cc45386d92a7525260c088a1112a07a41da83b9129226cc45386ad095a04e43f480c1018626724d9c61f0c4226768e2981328f925260c088950d6a229c30f862112920cdc0734949876a0edc1dc9761141d24de30f86291441242e1da83b90d661ad454e47eba3f23be2327ca9907660edc3f58aab2922252455384e7145e226c46589fb1216289432789371c223144a84464f921628944fd8a2f1136232c44a926b12922a9c3f58aab136652444938a890c9e55942f189f9053a0a7ca62899c921728bc3f59491155626cc4fd889b1196193c4858a990fd62aaca4889b312922a9c517889910fe2254435889b23c2232c450884913f6039cc098a89086224dc2f189f91ce226724fcc53b0a5214dc1d98531076e5a6c4fc443183d6139cb5c943f0186382c75d953b01de15cc1f983f50a8a00cc02e82570b3a4ad446088af02ce10c42474a5b8a8a48ba4fdc7eb155611444fd4a2f9532252455384e70fd6524455581810a1227ee49b844b124e2a224b3c4510c9d25264ce975d15620ee41db93d114b61faca4883b303be0ddc0bb946118a2533a3f5ca9912160ea41db83b90c7e25249e8975d14b62ac43be899d03be4b8c1bb8177112a5184a6788310fd64fda4a4ca9907660edc55384e71292259c558877d0dea10842f1860f13f628bc476889d25c62672517c77d0e560dfc4ce4967945e252654c8aa709ce047c54483b5077213f44ce81df02f25f7c44a88a13006039c2308a2528020e34066896712921eaac01ca9909ce05e4c01811f1512077cbef889b23c2225c3f1860b0a7614a429b83b30a620edcc0b893730460de44fc8425287a02847438a24b0472a6427392d4b02f0ecc1db969b084a27ec0508379167d600e08f8a8903be5f7c44b87e30c160ecc1db844d084a24dc05080b7286e2cfc4fd837908c15f7e989850b08c21134a1b8936afbb0ecc1dc9189091646dabe2c4f922055ea62bd97c8af4350042305723889660b29b2c3b5076e4d92b82c78312c1) (ReplayFast.packedGroup 6 0x45620bec6e1092212342b9854900864d3208fc899110a193c35984a1029200bc384889b11965d7411083b5076e047c0be8a3b2c060ef4341940128ca589c23081c50eb22424221873f154a60f454085e30c3e5ae21dec64f0f060b3644c88dd07660ed4262411f859a0ef444c88850c9e1acc25081af112a222c26485cb0d1e051c0a4849d092e12dc017864f077250042308341244a047c7d884358072262208fc64f08c20d040178537077210bc08f891d23de24ac48a82eb1ede604c10895ec823f00bc1da83b708a210d408f8443147a0714a3245cb8d06193c44286b3094204e424e849710fe0ed41db848f096e0474bee842f02de06f40f78443125610d6c1e886f01e10ef644a888b1132221432786b3094206bc26586f907660ee449683bd231211442268a97023e29ea1dec02f0e2a154c1de42cd912a222c44c88850c9e1acc25081af09961be426485cb0f06127446e83a90dc215cc16689051322257421a8549133510d601787150a760ea41d983b92326463cabd940122c24644230837914b50b3632786b3113223743c18885093a1b842b98895111612840d784cb0df21d4426485cb029206cc935887f005e0ea4248848d008615241e0884d0fe607dc0fc88ff059a23f40738dd90682089c47d417d876e0ee449893d1124101861db83b9236900be030817d076a193c01786230d0e13cc8df889911ba10d43c183b3098b537c37043f584220a321f9d317135e0bac478417d876a0ee475c82210c9e1ab43598a5105d64f1425b40618c9e08840308a2b067a254419b86fe80c3193c01786230d0e13cc8df889d0f061894110806107161ad419e833701ce11840be88a90dea53b4b01417d8c5224dca80894c80c30ee41db93d10c9e00bc311868709e646fc44b88c7086a1e0c51d86f50e520184073837d1301018629d85290d5610d432787830d0e188c01784f3237e225c46397290dea2254435889910fe22744508625004a0ea429883b507721d2c1208a050c520334a1093d511520fd41f986ad0d661abc3588a37096212b44a7813903ca1fa4262817d091a124485f854f00860182343c4350c9e00bc31183b9076e088452f93d1155214ec29486ab076a1a1c5218eb92ae22a8a343c33d066e1bfc4b544358c9e1e0c3128623005e08841d983b5076e0ee4346868f0d0e297c48193d11552139c8df8899113a22144be83f30d16290c1c587e708fe130c8bd843511511f9e1dc83b70442297c9e8802f09fa46c2345c3b9076e297c9e88aa907520ed475c82eb1546115c8cc84a122b60f3c0a287f08d0b115c25081af26b91896311802f0a7614a4355822107660edc1dc8625231a46dc23c91bb0d0a26cc5254685876a0edc1dc8443088207143b184e309f91896311802f0442193c1da83b707721a34347897d14be2a2c9e89813124e047c2208aa9145224e4556861b09ce5a2470881e91d424da2311c2210c9e0edc1dc8649149e2a6c9e8877915221bd448586230fce29ea311c3b7005e0ecc34591810d1600bc3278a9b07720edc1108a4f27a22a4427491bf112a1bd43bc86491216229c3128623120a0ea4342802f0a7614a435583b723511a2e327802f15360ee41db8221149e4f4454884e9237e1de444a86f50c92242c45386250c4614ec29486ab076a10d44c6919d0c9e24141d486858d161a144cdc7f32b6d26361d983b522f5242e1c3838d17b500be110864f07660edc1dc802f0c92293c54d93d10ef22a4437a890b14f61134496899109fa108c05080b7298a0dfc4f6490bb0261f9c1c68a12805f266c4d0848113d6242c4c6853b0a521aac110864f005e0ecc00e83b5076e0ee427e93d1130a27a4525842f205e04dc25883ef14a2163c35992e8934327ac29d85290d5626824f5c64f0d1a0ee41db822114be4f4427e890b9336263429d85290d56088432783b3076a0edc4f8842f12161a3452f8a8b0846108408f844308825f340e293fa921714ec29486ab13d60ee448591c093d708841db83b913d6609ca4b490b933614ec29486ab08f2242a4f8c3b5077227c4242847f233d27c61da83b9234211e48d249a18772450a4cdc98d0a7614a4355864f07660ed41db83b9133627c44fd8a150d1a2684b0984ef231e45f422b842f15465d845454a1587660ee48cb91930976265c27c961293f714ec29486ab0442193c1d98a5f14aa1a34276919693e314ec29486ab0442193c1d983b5076e0ee49e8947514be292c346917e933714ec29486ab04420ecc1da83b70772266c8bf84fd27a2292c4f4c927023e24842288a589337088432783b707721a344d98a5e931b14ec29486ab0442193c1d983b70772266c8c191870d1a11ec52f898d13674f4427e499b8a7614a4355899b13d212144d949e9933614ec29486ab076e0ee48d68479136713f44c6499b8a7614a435582210c9e00bc1d9801d076a0edc1dc93d114be261434684f9235a120481881df026e12c41f78a510b1e1acc973498d87660edc1dc9185235611fc8d7497d87660edc1dc918108fe469a4b1c70922c924ee19b96271475242e1d983b90b2b452489e847f222509c63b08740844308843278271132222ac073802b069a14dc14884610d1a14ec29485950d5600bc1d9801d0772242c87390e50902402ca768136921708843278271132222ac230868d304e))) (q (ReplayFast.packedGroup 6 0x11440f4878711364ffc465894d302625541f9861f290500ae00e802f01ce0ba44a0894f066600aa073d4af005e1b1400e892705d2039cbe085b9262e1244531895d12d60ef44a842e9896a00ba073c02f0d8a007429d85290a6e14c44a0895512ca1e2c0f5844b0c3e5024b568895113649ac46586510b1e0934248935f12d625341b8837b12a25704b3993ba8057535c23040258f2616ec378401d804a00bc00e94d7005e0ecc1da84610056123a012c01d005e00944fc85bf01ce50bc230833f0861039e4fc802f0b7e163c00e84c5124e057c1d983b70b96039ca65833f2562271c4eb861f05d1172e00e802f262e579409044c5805e0ecc1da981089231e34b52448f866a0cfc4d540618b7e098a00ec01d004a0184230833f00c21184017971b086326bc4dc930f12e50fce061844d26a257e21dec37126710ee618090b2803b00bc1d983b5003a00ae2df83ee803b0074012802b0a6e0a3c4d289b90772039c9858972877326bc01783b307724c5c4d38269211e433c8658f2308fe120486390d7060a402200ec02f00560074121833f06724c640738461262e1e541d281bb024202ec48e898113ba5b54a5443a9909608863e588e681e3084412d4025876e0ee49e880f1066a0cfc11083f3135628ec012891d075228141dc83b727a228ec0f18387069a00bc51a8e4309ce226444a92d5110a49ac44584af146e050422b87ab0942127c0b8874f0ea6131c47382c90af2099c40292ab23ca290c1bd9296875300bcc098a3307525ccc51e43a9923a23fc01786d30f12187c22795f91132225444d887f10d64784465843114690096078833507e6249c519833f13560d3401283a9147a078c2259409114221241de4025935600bc0128531048228142478a3d0b76098a247c9271466078c3c4862908964f9ca048895114249ac435884926be55949ea9421271215e414e880d252d0fce07881e3067e0fcc1fac3f5005d0fce01782eb300a070c362962707720e5c1db93d1069a0fcc4df89d70dea13a447b9319134a0c2c1bd868326a910de1c381791ce508860788335067e00bc11089ab07eb16fc4fc43bd930239c44ee82771fe90ea6b99802e8443057c078833503c60cfc1109813072e00bc36282eb2c4e3b1411392b113ae1dfcbe083b507723ae401782eb1d8a089c4dd83b727a226fc362962713ae271c30f86f5036606c44dc84e908964df422b84370f5e127a174d4850bc617b4b4d89a4844300bc11086c50752589c17443a9817a0ed41db80c101860fd450742e9805e08841dc81b1017a0edc9e883bd05d2603c1d480cd136a16ec4fc43f5ace611221deca29127203341fa8a8a85d308841de82e91442033454383f5ace64d921dec02f0d8a02f41da83b712320334495980b2c490ba611081b107720edc9e882e907532864a3e84e926262254445935d08ae284a174c0cd0c420ee41db93d1005e601417581c31d8a08744938a8109d24c4c44a926b06c60b3613382c68443281406080cd123a249c51941218d8a0cba08fc77d0a1903c6230806192b200be327806106865bac017406181e2018401783b5077212dca178eb91b1503c63278783024200bcbae83b3076a0fbc2c797a101e2192408f889911ba0cdc3708a350d060d0417489b881e300bc03081212f4212c4327833701e228dc0bed45b28c903c6017975d02fa5e840f583b507660fbc2c7864f0d664b9c327802f2eba05f40908683044203c4a00846106820cdc4df82e91475088698997a081e3115c327868f0d061acc017975d00c2249c0be812101c60ee444c8895110a21fc4458949093a128409c81af028e4bc4264811d091e50048f78fb1085e28cc17480f082430184017892701c65d74110864f07660ed41dc8a4f130a29544a8812114961e0c97184b11132225452883ef110a222c359858f093a39e497483d1085e1a3c5004061805e5d74030817d152213ac4c8417d89ce13d44cb4061805e5d743278061023e1e0c5e792e303d2244208fc64f15225c144c84061805e5d74327889524d6047c090806102fa242c548892d132225741668bbf146a50042308341137237647ed821d044e099c1628a12859b02f4986417d80c2125c08f8121005e5d74110864f0a7614c422b960302fa1a0ca008461068226fc17486d1127505f632787830d660b32030c221075212c40be8060875300bc29d85290a6e14c41da83b907e905f6327811f024200bc258892f132605e40be811d280211846b29465077905f60f488970fc600bc1d983b7033e0284053893513dd0486017975d0442293c52a895108ae12c4528411f912e1f8c44a888b11322214017975d0e2a088432783a90772047c5278901130a295449089510f06077c0bc9477096213243a786f90dfa294424e84a1028a051c090868f0b96122ca0096c1033e11841bc80a506822794ad58a75135e185c10890828243237443f864f075205f208fc02f0a7614a429b8531076a0ee408f812107eb257c75c96c31b150486327811f0f0622544458899005e08842588a8d00c2264ca3b874f0df21bf40908683280211841a089bb05d20ef619b8a3685d300ac29b82eb1bb23f6c185822707e904864838a8d11ba21fc01782210c9e0ea41da83b90dc2124424685490242010c1e09401109a118407d87f3066e0ba42b98a3705d6) (q (ReplayFast.packedGroup 6 0xa400d80bb1f960c7c487836b1332133430581fd04023e1c82644cd82fe07f4100860b1f850dae3108787252220644b3431f86e61aba122c293040608040bf92ef043f1bf486441a9840243220bfc0e7048a05fc13482010c4a43220bfc31f043e05fc2798a4c82ff0c7c312824501ce08040bf9425130505fe0bf831f0c4a087c122836b01ce06a4522826902ee4fe441b883510621f9440e88e52e5614dc4918a7126ea559453041a98c4a4b520bfc31f0c4a087c122836b01ce07f4100817f0fce0dac122821f0c4a0c7c0bf80e704021f2c522826921be1a3c20f87ae82ff039c4c3899513061bd413494b702fe06a441b88351062266441f881d10821334ab2853b07e25f1c4c547e794da294c3bf826923ae56a415290488f9705e4312821f048a07f4100877f03ba39948e7939e863f0ba410f831f09ee1f2a18fc2030402091418f821f06ca1bcc31281fd0fce178c8e347e783d64fca3e5c4e913290c7e347831f0f5f1ebc122431f840608041b180a106d6261c10f82e914da13c43e58a2d02e20d94379862501ce0e340ff841f22a6437c858831f05861df45a9468f8c4a1abc1224625843e09141b5837b06fe261a10fc24506d629dc10f8379133d087e12280e704021a3c4e98625043e29043e5942514b91a3e10180e7048a1a3c13481fd03fe0c2c3f386ed04c11f9e52e87cb14820dac53b8337155d1a3e1b58a77040607fc100909121b20c5452087e725d62abc1a189688a771dfcb818e69121d0916afd8244864307f4828424586d607f4100868f064226c4522853b100a21bc1a78245208d21be10181fd048a413a402c20303fe0804847834f212d14ee1b5853b13610c86190868f06d6393c29dc1fd03fe0d4e84c9051048e3e2a190c68f01ce0e3410181ff0402274c4d189ad100a1dfc29d89132132432487480c103ce1ac41618353108e21040db950702720c843568331135120363569618900b274c1b889ac8f5b0facbaa468f8d1e274c3e58a4106d60ccc53b468f8f960dac34787ad100a21bc073836b04021a3c3d687cb100a087c17481fd06fa279c53684f1101a0acc0ff8871083e428a438c34d03fa07fc1009045212a430c20a90bd252e47dc3fa841b1c7642e2406c36b06fa279c10081fd1c192016516837d12fd1eb64d8837d12dd1a3e1b580e70f5a201410f868f13451eb6101820106ca1bcc3e582e903fa28b44ed8a3912fe077427887ac900b0dac402880d0d1f0ba44d889bd12de1dfc0ee868e8f5b50143d693f2901b0dac406886f8666261a406c1ff03fa40f41009091069a203485a84f72162104c20c90ad21564a5c9428e3a901b07f41b582011c1a20164f3833313451f9e10181ff1d891f2e10181ff04020d941b1876128b11ebe0fe8201238d0dae0fe820306160dacbb647ad8bc6028415d46f9840607fc975464f9306029c48f436b840607f46ef97530611039e073836b1e3e1eb4446844d100a24ca1b5c0e70c9e080c0ff82011e3e540c92682d50ed2186c3ad8763126602f40e281bd29360dac1d28787124607ac48f891b0f960e2c10181ff0402454486e880d215d193e32787e701ce07fc100950305aa1d6c0de95fb074a26c2327c1e901c61f9c073864f03fe08043c586f9115223c43d7938310e2540c16a87690c3602f4a4d886f146123c637c8203040223be876834f219922a640295fb13851be607386f9040607fc1009503249a0b543b1961b14ad223632781ff0402493454246f98f1607a432786f924a64e0c4388a4905d229fc275898a90e3139443846f98c9e07f410086f9149222344f0968b056a02842f18eaa911b07f4100888d1d560a74151904a911b07f4100829b0542412a437c38b040607fc100878903ce43b4866909f101b0d4c18ec355063a0c7c998480583fe080492647e781ce07fc100924d0fcd1fc63bf97268fcf039c3278f1f0fce1eb4499844d15091f9e0fe81ff24b91eb6073864f08a21eb23e5c923123e0dbc48747af9d06494c3d6c44b12511d2e27b92528dff1bfc4ca84e7131d1bfe27584f5151d1bf637e897706de278237ec36d06f2260a37cc20304020d8c1b281c50ec65c1a35dc1e70d751ac61b897028c9f037c31d97068a63223497a40e78c9e039c4ec81fd04021abc29891c68d5f07f410094b88a63193c20f91030a6225ea327c0e713b2193c504836d06f6281c2628a268a5313dc88140e783fa080407385288d1f07f410082b50566178c05093288d1716e495d45298a52193c5048687144e1a2c1be897a8d1725ec3438a270d06193c50486af142e1a3c34546af8c9e282450e8687144e1a0c3c482e9140e1bdc27b87290d1f23bc4248e688d1713c48b6468783fa080430b82b48c9f188c50194ed12960cf44ac8a228c93080c874462583fe4262311c20303fe0cac19487592efd172ea0097528a7707f41008dd68a6f1deca7e42e983160ba2298c4f5142114a610181fd06151316101820125dd123e0ec8e6b09ee20dc44e811e88c31d843ac926706cd10c62a98039062a1eb42bc43f586ce0d8c2ee882487e71b943758774856f146c15b43bd8aea152c124859c876f1b042c643b58f265da21d9d6e726210ba610182010e260daa073c60f056900be35e894880570aac132401d87ea00ac01783b3076a604401784b5003a250448689650302) (ReplayFast.packedGroup 6 0x2fc4cd494f80864cd2414c03d2a191dbe07490248a0715549f04465ae82003c23241c98a060724b74821d1da209344ca876f10b609823b7d2cb0a06269428086a5096d07260e4876f0a0626641838eb7244a39823b9c5ad0a81074e1a0957c8393074c10e876b039e0cbc0e48503134a1d740e084ff074a5b741a083330d4a35c20e9c1d31bc2090c281855b134a13943b2875d1052509c96e41d38a06269435282430a06156c3b98765039e1d743b589a7060e0c1419689a9129e4b7411f823b003e2694305876f09ca074ca1e947f085526a61288e58934f26642814995839213fc5fd84eb19811dbe28183e70ede0fb43b596e9043a16342b289a509fe1bfc27287650eba1d0c2ff86a10a8120a628186a5134907263b289a50eba13940e487428e7b3b44b74853d8a7a39320e4c9ad0a0653e439e81c91e0a103c7948f33085e0f9c78e41c9934a140ca7c873d1de2185c272875d038207242438e51074a602427f84e709ea311c609836d18751cf623e85030e7a0fb4414473d88f2269430589ad09fe3c0422596de8a07269427287650eba140427f85030e7a26a4b87840f004e11c44d389951e8e11e4789499588f626524d2c9ab134a56b24d5c4e709fe13d42798c649353269c4d489ab135e26b64d684ef136126ae798847b135526c627f850309ea314a4d7c42f135e11ec23c8f2507ce3c4a4d5cf292a3226aa4d7c9af090a26aca8c8f1d07ce3c124d7cf47139e3c924d6c4ff0a06139c62949a993523ccca8c8f3b1357122472049a988f63cea4d3c4e50eca1d744d287412b59269627f84f7298126862268d8c933f0164c10499b8082577a4ccc1cf03821bb44cbc16f258d26562428f049327226c8f0897283a7074c0e080f88a0b016c02e85049323030ca0d48059c4e20124c7d3ef16c60dc45b248eda8f6089cae38213042a054c47b892a91d723b441f88eb110a1a124c6c6bd29b111862309625065a1d5cbbf498b8bf6181c2a0498989fe15ec352878d0e0e1cf43ba89878bfe184448f49858d4e1a7c2a0460d8f1e1834485865e91a719ac2a6871f0b8e1a6446991f701f6396a3f5d51504ae1faa4c1c16726452606164875127d125fe053949e92fb1c1c91d497b8f7e54824a2c20303fe276c975894492e707a4076496f8f0e19424b5c0c1127125a63f1972a92cf09a483893f880d3156430c406580d201924b2c5b30b5215024afc18b0e2657724aec18b0e265374239836692ab029c9c34951813a177c146494f843a4b042c096e8929b0374018494b86f2494a4a4c92d04fe3bbc2a04941a75e400249dc17903be4df249cc45103d24d4a49bc64521fd0006000800d025924d602282512ab2155a499d58d07a9168629985810afe01b4018459fa9ba10549e842078dea13a44538895023d07d60fa820681eb02c407a45138b42144c2cf45838b065c32298c531005d007600e94c692630074bf446a3803a1a8a497c01d2fd924b600e967a8b4700742d1492b803a524a494c01d2f35249e00e97868e1f007438746c7803a1b1a0c4c01d0311248e00e97148b5f00742d74921803a4c7a48fc01d2e3d247600e93d692370074b764919803a4f32088c01d0221245600e95ea92270074b184911803a2f9a487c01d1795056e00e815a921b0074b35490b803a590a484c01d2c8d241e00e964a920b0074afe4903803a3852480c01d1c4923fe00e8ef291fb0074a6d48fb803a532247bc01d254123c600e8eec91cb007477248a9803a47aa446c01d25d921c600e920c90df00749404837803a498a41ac01d23fd053600e814c829700740a54159803a0562018c01d0061150600e8540903b1c7428a481990324962345c7930d15203626f9796900b000c1268e7a8fcf1d8c33041c7838e4012266c1df09991f2e0ef8a6a8d631dfc35847af8c424d5a37ec0d52fed14f6125958a864314f4190431d8a7a0c72357c78b2cf91a3e33d979e8d0f389c72f46538c625ed2327c7072b5d19263cb923e8c4b152c74f415382a65e2a03fc18500fd188e3c596e0881318cc20445cb803a0afc073931a8a7700ec96c453783be4be2266c77d28c10e8e0ec933a86d70e5c870435583b2194a190c6c92c810c7e3bf95b8863b1b2477042c384aa3de2136c1d924ed09ae06e9670848b4d84972421fadaa40e41258f64836f440c880847921f106a606a880882ff3f5c14a8fcc805b547425b4029a70649b4165401b848a00b4101820102fe4bbc07381ff003627844bb817703be06dc324909906aa0b0c16081a913b600a431189e68353039c16082c3071a0c743c581a8836f080c100817f25de1bf44f3817f040607f42e583088053039c1c6820303fe1e2c9c18847108206dc40688a6803700b4101820102fe4bbc0738269130609ac13681fd0052006c10f8379052a0a6c522942f01763f3210fc20103fa471c101817f25de1abc1908417083a182c87e90f914ae43fc2258f7c83535b0c4f3402d82fe00a400d81a9043e1e44a1783a3048a02ec4bb802d0402006c8648fd7032a04dc804421f8352080c100817f25de091410f89e6848b1a1c0bf41a9840608040bf92ef03520c7c1228a44863f0a4c101820102fe4bbc014801b063e02ec3278fd6835308040d4837321910c7ea17817e83530c7c0bf81a906da50bc4c3431f852608040bf80e703fa)))) (q (q (ReplayFast.packedGroup 6 0x26ea529ca350ec21242528c7091469293e0488a4d87ea0a22047c08f0175292e00d878f12361cfa524d4bf29fd29166b3833d17a1290e2b1849a9483006c3c789130cb528fe8e581ac947b08740018679064e17442a04a3b842a241c2a087610ed2178251cc049146f02c420b841d07de552448387690d9e06a49674a358d4a28ce3c6873e94630a144ddc01b042a26ea517c54f2e5e237a516c7610eae1bc239ec01b01a61cf44984a2b94560dec1bc8c5e8e7b18c49bc945b0e7a5f0a515cd9d06fe3112514c417088a516caf280b1016a0fbc03592cf00621294178811a8b3f02442ef92a90b3e102a513ceff06f20dec60142fd85fa1502472c0b5083a2394512d1db07dd288e48f86b694430bcc1854a1d8e6a21ba478c01b11e128662a48f02942f552444f4a1580b615d46fc4a13abea24022d3c6550b4d23c6478836894232614a5f45a78036169c2ac86570e7a1502507c7bb00f928260868030940b57c42ae953e893f1c743919108893b226444a88851116127424f874f1409281e37a811f11322254442888b093e28160d784ca94072f3ca28969c94031c3c26c49fb87220bc4439803093f30bdc14380308c5318a475d49f196062bfc19b8b0e93df5b2489c49ed82b212b24f5c18909bd27a682c8fe7054243fa23bc02108ed136e38784da93cf1d643b4865e835b5254a9881ac93cb364419a8d6a937341748688299228d217645f885c914b18ac4dc487baad645743df486786e2302226cc5db0815071e26c81c68a43171ca1144bb8e1e1382232c00303ee3b4c75e8ecb1dae3b1c2a685c5075e12ec33488a50a42219c43d84648f8b00ec3e28f3693c310bc90949dd830e276e0c1803093b306f49ec49d7a88659da4e9c133026a172a4e7c1ed01a60752230c2eb08c1271e96885d508490fe627c83f893874a641a092c2937f172c16e406780ce018c0ea49bd84aa4f8a3b7c0390edd26d612b8b46935f49cc09442e58a8e0b92448c48b11224a4c7254999933226bc81a8485205126be23c847b205926668159036932f037c97d49958dee0ddcbc1420985a25922032c5510411001e00380648b07001c2c143f3800e0fca47ac0072861038600380e08ba3001c2e848d5800e5fd2468c0072ff10c9600383248be7001c2f948c3800e2342439c0072c6919de003867690df001cb96485b800e3d7a41ac0072e691dd60038e388ebb001c74e4679800e19e2089c00702251cf6003941e8dc7001c47a46d5800e4b0235bc00710dd1a5e00386e28d23001c90e45c9800e493a280c007106913fe00391ec8983001c3ba41d5800e075222ece1b2d790fe63bc95b2800b003c00280aa8763001c0ff872f0e6a17fc9608540818b151c0628696839f146c1fc41c9868632aa0e0c03f25c102fe22e86b70941001e6f3800704a248940e08f01000e094491281c1017e3c4c2aa83b103923b3407481cf083e38821d8c1a7264201742e441cf800e094491281c1006e02fc7898555041a1fe445f87fd0f8e3c3c0e788d51dfa1714ba58ee8839f3c3c71089970849070605f800703923b3420d8419081a0f9c0e781c10eb9073e0af83ed118507060038251006e155410687fd0f7653ac26095770daa21cc78d92171e2d02fe05f81c91d9a13fc39d84fc817f001c12880bf03923b3427f81c111aa13f438a81cf1da21cf442d8f00839f00dc28083eb0dda12dc0af92251dd23c3c77e8efb1e021714151842f00ba56d4abb41c1800e09440e080bf060a1094ad192251d363ba47878e211d163b6a05fc03707da3b441d880bf0d22505a0e0c1c1039e05bc0038999258e3b44b748e410da626524d4c0e923dd265ead18e9b11b63c0246ac1c9082a3b32003c0071cc1216e05f81c91d9a37cc12a88870fee1e8476e841f1e1d1dae33682e68ecb149c2e0475d9e763cc471a92171e9d1b7e01b94168a0b03a416144c1806e4f7a1d8ced12dd226bc443431b889a32aa111c1051355031645888d4800f073c0e080c5132e001c0e48ecd2a321dac3b283010d02216c2ae804d03fa1d7427f84fd0e7e17fc30b85410b5a49e2062c0c506021d740e48ecd2a321dac00387650d021bc402681fd09fe16fc2d49279124e13f2062c0070ed61d7437886d303fa1d941f689a9018a088c39f85ff12ca42cc4da42238392372c76640c5aad20c32003c0071da20c1c4cc4009868230fa003c58f000e0024260824f0a0a00d4a7c816700f61ecc4008e6f062a03141818ede818b0024127858f000e059c282803500f61ecc4008e6f062a072476684ff018a151427e873b06063b8a062c1050762059c004824f0a0a00d40fb80bf039201ec3d987b90f7a20043cd87d7105e22e47378223018a04a453c859d063605d436f92188983163c003885b098200240fb80bf03923b34a7c8df31c02093420683b1083237ec6ff8e070a8a19142e2859b060622bcaa78dea898307040e7816f001202fca7c8501008615244de8e01049a120426084b6937b010c0e081cf02de02fc2808505049e12dc36992a5116e1eecab749bbab9e15024dcc5fb0cbd26d63328eb725c23b624d9c5c52ab526c6152934a935f49044d744c18da613024d7c03700b6091c03d49ad867a0cecabb49ab82ce559a4d4c9a9008600e46ed49a99c9200d46f949a78532361a4d2c463168d266e1518e3a932b) (q (ReplayFast.packedGroup 6 0x41e48258aa120d525161218fcb1c5625142c0927b139d25161218fcb1c563fd434394371f86057c2338ced062625140f680f7265a2764af293bf10e6011c5048328939f087400181ed28b6273a3a1c78f0e853e1e1c986570bf6262c5438679066138ae7e5932f1f0e090c91a8e2a9feb383493c80f3009a4bc27ebc5b10a813f2ea1b8fca9c5738ac1f74fcb88ce3f0c74e4f339e662e327e1c7930b721984317865d048612bc07b92cd083a500c7d34f87848619747d385632be12e2619f833317113de61bb8cf09ebf48d41f74f4f982e0df46914e3786de38da7a3c7091d553d1638384c09e772e5c1b88b8a9e672e5c1be8b5c9e6304d4099803099db5b44683833319d93a7674e8d07067e2e5274ec341068a2e3251bcc7316e60cd4637492192421b042484a118c5618b45084a05a9ba11cc6f348e5843a08ec36ac0030da9119e1498a37140a119a39ecd7b06e63112233c4670c16119c472945b0cae156407b94370b4a1cf472a88f1186a119c07b88e50ab2195c2d2873d1caa28dc31f80e3219243fc7988f8b20a20fa491a8e9d048e426274fd0c921fe426487d8eaf21f9239607b8467146e0a4c3f3945b1d3e175472a8e0301224c1c47283669d3f516c3f39437146e18fc07193792c9e0da461a90511f163a7c2a58037246a285484c4f31882e43ec43a90fc9e530bac47044dd83121372792d4d117f53c8e0e1809f02993c7e3898f009e3b32dc19c8d669e372444c024f178efa4d6264bccad066a325a789c2eb27893c4627a84f318053c3e3c295a89e0b0fbc2c1962e9e07162c1f74911922203ca780d2b709c53bfe64a83371955119e233865c9dfb30045f9833717ed31962738c649de707f47684eb78a4614b4b10821a849301142ba8249143128561278a1483932df40e48cbc9ca7148c29786aa9883102c26b842a9307026c0c4840a88cf16e4233495d806a260a233c3eb08cd21d621784532e9e4dc2233cc412246394c1f68c41052628dc07b8e0d20c244e42d885a50c7e038c88b8e47109e21d4229842f225e3adc9bc92a925a2167cad0841508ce257275bc293146e03dc7068951238d31061f58c411de531361a2833f189531061f6829301ee394c2d885a5189a0a4c07b8c41146e383482c863f01c63adc7b24c4198823bce51b829301ee38348e34c4187da31024e7c9cf2679310614980f71ca616c42d28c41189b25442cf95a125a2034c233932d096d3106071863f0546310462690fb21fa3bcc87c4c4d9f223e3c6268f8c9d6f414c82a8ef320ad310607b8293146e38346204eaf8b9a022c21793051d5d3136217972f1c8d310682c90ff054644e261aceb7188230d41ba8c4c9df70e4c2a08a870cf257ba779c42f145d3bc62178f112e9e114a776cb7b26162d6a775ce171da60a9472f4ee9993a32dc19b8cd29dcb44147c5824f21313b8e8e496cb254d3b8600a93a29dbf5b3488b4e9fa0a244147c582551d3d3b6e828910504aa3e2a76cc57d0da13b460f68dff25e128de74d80f728b64ecc2fd85bd0fce28dc1b489bb1caa08ac9834a3781ee4ecc2de8e9b009207f4be19379146e098a503c4e9140d31061b6837b18813b364c78b709d6f0de41bf83731b0139ee1178e7a9d571e3c39f4ea99d260a747694ea19fda0a9c8a5489f913e03da74fd051220a3e2c87d854b006e4f6a74ed05121323e2cb3390f89d3716f41324e8b9d260a5472f42a1a0b20a54866417fa97205fc150829b208d399614995271cc939ee2fc8605106e314a739c8e920a23f7c15291069ccb3a4ca5d8e169cc315242a291169cb3010c7fe4e5187da108a727c5d3101139261a2833d15d1390e543832c9c832a1c9e24e3b92a2108a71cd499241138d624595669c4f17842a04e25837e07340b74e2181320a3a70fc5591be5385699680d1019e37fc4ec4e0d8aba49ba703c679061d38062c0885a9bff04d4482413182ce04c2630c2d104b5017e02f84f709d231826fdc6cf120d2abe3868711125117261c884c10b922aba6f5c7611bd537e627b96809be7174430c4deb8bc22a1a6f3c713246d37863c7865a8a7318442ff8a868a5714e429586189bb719dc95b4dd9880220223f3c7570fcd375e03382389b9755241f74d8baa8e06f46c54daba87211ba6c5d5930a5a216a694c1bd13a621a2629ca87098131464c286f0988f018c11f4c3b8d8a12425f3c78d10692f2e5e58ab497b718c415f80e7072a1e4c48f84c086370c6c5764bcb866a2ba25dfc33519392ed6adf823e96a70afc07382352b7a262a591c48713312ac64cc848b25792abe38685408d973aa43658540955b052ca7d4aab84561502522ca451b512aa65978b4d066e2c8a553c1e5157d2a9635194be95471b743f54a9f8e221502214d2a908512a7629a89c69537133cad0411382264ada54cd65b096d2a5e9688420952352f4ad04a8fac8a1092546cd9917be0cd46b74a8b9b8e13dc62e4a8989e631aa543c6cd0d921502542c70f150306242704a7f8d6a2ed22edc5db098129f604a82d694f7046c2e54a7986fe2f4253bc1bd0396274c0b74a75803620dc51a4a71837e074407c4a6d98920dcc6be4a6b9a520cd45d44a618ebe1dc432d4a5f807215249ed4a5d923e1bc252dc16b02da075252cc39f074206f4a094a57964e0dd459c42e58dba0b9252ac3690e22) (ReplayFast.packedGroup 6 0x3e6c7b282a51ead49ee01c8076a4ef159c93752738ab61702936c9650d3717642ee869685bb071416e44ff89fe572234ac25120c1145e34d85170d2941c683892ce88c7118c0955267809a086a931c411088149762f681e50f0613dc136837f29c23c5c44d86dd0ea25aa2927c575118148be360922ea483240c0d44bb188962ec291bc621093136d60538db4a45f1afc4c5521d81a6564a90dc903088148362288af8a3f30d941b3828313b5465e5fa8c69241a165c8a94c6589ea13cc6325153a3f235fc1bb8da889b3598c4ed836289ab10ac21284d509b135ee29a91529873465c61c8d9d06ee35ea90ccda709d23682906cbf518d2165c61f519798720df41b78d84a31731a42289682934326845974b57a316550483e4b4596ae112c2288b4496d7465c5b551ffaa8241ec23f907e9843188430f8c20a32f112c8cb4d159456345467f837d181d47e661f8c4aa3df1cd43978c528ba31e642e851ed82f213228f5c3db2ec5479e55f844d178d475e22292ce97ab06242714ac1958211445ea51cf8c8a451a64ad257089632528e4c645203d471680097cc9bd71da46f54db9af3a12da5abcb57089a36e28e0d4cb11c129b69e98a6d268946fe19c8d76a1bf2bbc86f51b7a24a42a486b8eaf22612c8e21084472fe129861c988e0933329844cc8489164546d63b6875f0de146c6ac8835d056546be2af85d10e5e18621dbc235076d46b68088479203146ae8288ebf21f146a63c686f0a34f2f1c2258bcc9e8b1e447a245dbabea21ba2ebc5d70bb5469662d845115b5133e26790c08663330c2288af085f70bec198429785260a5a267c4cf2165438626784709e7b4384021803f1f910ef61de854b1e7946868598c968d6f006c35b4ac19592112c560519f88861104a5e81bd039659828cbc4511675464e3098a5ca3231e3452e518f8f1a1d02629c39318a5461e19f83331775217e42f9244a30b5ffca5e5183a31211ec8c64bbf977e3c726eac27b1ba945fe2ee83f297131b1447d4a37971228da54ec52d0a4a2a728bec4b724425ef475c50dda2fa2e0486e8cb2a2fb49fcbca4e278432389a8bdd2d105712e36180915b05712e265c48ce506722e328b2c9ef21bd456e8ad9562a2c34424807848b21f14576572845118f9456ebb995a0a2b344dc7f6921722590a5e4a882969537109454d842a8ecb14bc3b24c9596fa325419a8caaa2af13dc5b4502997ea43fa64bcc972052357c19c8956a143400c84d8481214120a610081192a6609f401841c190523f3483181c120a520a6aa08fe11052446261ccc3918be0dc462251538a4e1862448c89121fd454619e8c6e95bf31542268ade99772ffc6688e2b19492bbe5778cbb08a22bba873c903088d439647b82daa1c33f8401d9010a1bf4164aa0910e91233f9c80b8195112143761a18ccea1b3036c47f50c7a0a2489487c50c588fe416a861d0512a8243e2448d10f21da44ec4489016a17f40f4aa0910b221a426c8878eaf219542f623990b2a1730d0c5be4dd5846a1502122d2350b160912411c5491ba91ea641187a92a7937566ea83c29b171e4c330801b142127e63cb966e92bb08044fc43b18c220ec236fc2550dbd25561bc89549277120c4ae48eb89d624ea276c4ed11d510de0ee84369263006c49842cf859e362a509c655142522460218890934f15444d340f5819e03d2495d5031255056e367815a90e3006c438502b8e1a40aa85ac2ab2c1d42c60ef927c94870ab452150af8f064b8a4c5c01b131542b6227937680ff1c2c03f50ab803600c2302c6050bf2425600d85408dab087436a50258aa64c9a0fcc039204902260fc8088a123060cb904ded8f024daa192c39306490a7e14f8deca1071e04b145079854a5e2247dd5db11f5244e00d8912a0e3111491a4a01882628044065065868a2cda826d221046a570a825cf4f1a0d3a7674e90c485fb060c17e50498086567a822c66b102540f682a90572072416475790469c2b006c70a41d383a6357c19d8d9a98833104212414d865a576c0a64e439c8607fc1944b2388fa2c8c8c94bf786862fda81bccc5195a0d0c5bf503586820cfc5d4503186820cfc5eb502f85f2558a48ed5db12393dfe6628f7f19590bf600d82fd06d128e619f898f147140b6001824b1bc940ae1798364992f325c5bf5029867e0ccc5d950278f261bc2601cc4b067630b2266cbf51dd23bf4266902297eb300c5fa5023993e324419b8ca69e3b3c745e84a39867e28e45e24bbf977e2e12601d6e306fa0dbc6544bf598062fd45fb500ba8b60da2802c2f106c53fd6a2081a485fb09fc17e83669db314d42ee8ed90981389eab195cf25a138564468e268b5f16bc7554ab181320a42530d2bd15624bf44cc4a4982b212940364a3986de3b324a2c77d281a143a233d63d08ce28e4490d5fb1241119e4a28467134628e4490c1ed1c29168e2dd939512424e543c78a6129e2168c52486e30d4528e6a1b894508ce28e49838ff5200a089c86250059fea50dc23391f49feb5f0451c4fc38686343251cca390b7a3f0a7e5c88d098128e632e8fcb03fe3f0c1328a3901ed3f2e1318fc39f8625142338b7318fe119ca1b8945068631ca7e1c94508ce16e43c9866114224e544d14e7b8f1e087400181ff1cf51b2e36584c09e773cec5c64e2b86ee13324e7d06520f6))) (q (ReplayFast.packedGroup 6 0x197430385fb0c52178c14b8263012a54044dc8ced0492461ca5a8d6513b2005c90488151eaa1332124c29704c60254a8089b908ce18fc7d38d671fa63f847f682491f99300e6018341066630ca6b3cced25f2029c77e4aad9dfe32f24bfc1e912fd26e66b3860b1ace183c4dc44cdaa021f9cbe78369274e13324dccd67052e098c04a9501262e26e40508467240e1f9cbe78417274e389c6b289d91c4a1384bad8ced1e0a289c3bb8aac9c4f119ca3f816d02d658dc5b8875f0cc130ae19b8c2a9c0f171c2e290da9acf0a5c32e4aad9dfa3dfca62930b196126e614b95f68dc31e0c79087830dc123c684d857922151f2e41b873e852f16f414b460d8f1e244c32f45df9fbe43fc0748f8a852f183430780950f96183414b821711e204cc85c85de91e302543e5860d084a206c00d82971aca276490488f10571183614b855d012a499c3e5860d0cae195471291d10b4a262a306c0952a02276490489e7274e10944a88ee319d9177e15c83010036183440d8425085602742ef95632c76062c27e48f1842e389c04e801d0afe052c03647cb852e0254a80801b0142383496682ab0c1a23c440d89b9155a2fd477e8ee9204605dc3e54aad9ace19f24dcc36906ca0c046b248f180364e9c364857d1232279a314ca87274d0a5e14b860f057a0254314829702da006c0598dff012a18a412d82970c1e05ac08e801b0c1a087c2d285b107d601b40e288f08c530a5c30782bd00360a5c05c80950166052c4ec8d650c1a0fac0368aad2ed60c4214bc25b043e0254a808467003616942d88629023a05b40b58133026a42e49788b71052e178c32a860b1f0e55d47748f7f1fea289c279955f278d0a5ea8089e7084a4e9c14b95748c53096c1f580950b4a087c23389d91c4a482497d8e07137210941f882970c5126e62d2825b012a389470383eb13b24bec9048d65043e26e2703c6550cae262c8328e0693730fac258950113ce4e9c7bf84671dfa13d476c8edf07e210544dc86289dbf40f485f92251dbd3b662338f3f2bb2254476c88252a2e10843c785351e3e13f299dcbf5187230fc1a0833b2d8d2ac655884e2a66b0e446ed93d0a3e33a641b181c50b41344e6748d13066e33fa76cc0911db20a326b3cc3f00120cec60191f11acd4c7e004931ea5e33ad49128e5e9e7f006479f4ecd88563b34212529982d62dc6439947e94f329e45b88b6494f30de453c524d8dba151c49d4d57867a355a832c65510de181498a4fd5a0ca3f526b8cd71066a366a4fcc33d0686357a04ac09513f2362a77dc37b267133be5cb8cef1a1139165ae8335180d2f2e5e58ab696e30dec5b84e399c720cfc19c8d569c732ef41998bac979756645814a6195a2113460649f98b7202524e3cbcb15d926f6884910711d31c74881467da132092c7c5428183d2047a04ac0950c1e197404a801b2f5616f447082810b4a16c432a86570bfa246477d8a8718a619f471c4281af56025400d88e10b4a16c440d89e706560bbc446854111c20cac1778281138e0ae2140c8e1065e055c14080b911f5025604a82632f5623849b684b68b933e4c82c9137137a443a04ac5bd01290c6e7e480e9202d025618d86570ab219542d297ab00362384474801b0baa172404a48e9a49a17ec77d431b8b7a16942d889e707d60c6c94c89f911d2086c00b8e451dc527be1c78a6091d3279c4fc88e913de119c212842b052e1394324948f25e14a664f3821f0436005c7228ee32f563a72722d299065e0cac0e582eb1c890c6e4f3926f043e27e418d91c693f33a744fc91dc863749bc18d932fa21e4cb691290588637279c233801b265a238419582ef06364b4490d532d8f2e19249fe5327959e2bec7158aea985b2bb4567837d15f52bfe55b8b0f067a2bfa1b5c36b185a2d9419e8c4a9eab3d54772829b1eb9489e91383c09e47072c7914a4586fe0de452253239802424e19e8bf29ebb3d7412b824b21254c7e22696e4a637059ca72531996062c3c1a18ab6a62f090c9668fa6a527113463a51d18cf221bc186462998fe31b4572862918e9295e52b837b16720db459542b787820adc50c503783d2077c55946298f0618a25e8d29317a20dd45de4f4d8aa23d341074677a06e47444ab83451b3511be33b846ea62b21bcbb55065a62a0cfc8325315957e0d045655311a0622f1a478d50113ce4e9c77e8ee903be13dc85888970fc64bfc811801b2b9e23c413f8540a61b0c2cac08310a60f3e34125909a8503024c14085e0a603136c94251538172014a85cc631125526861a089a09d9b0ff427e431b9faa0c6c22690b919792f16b3b830c931f263c7668bd106de2f1261fcc3f22a5461e02694b49e3b00849424ced99da55d25dfcf1d230e2efa97ec88d0cbd3fd65138c0115f232d466980a709ee3fd49c152f9afa22be2978d2d506354bb612b8ea0a5d3189c85852e5a9a62e4a96cc44701ba4e8a965d05904a23e4a963c6450a254b0e1008696a5831dd42a052bdaa3e4b3a958ca87065d4a9ec168bf88b932a1c2e44fd5956a2be41a18aec9eab3d5412b824b1fa94a969f18f64a5431604bdb5299af562382949c37b06da2f12368c4c10b061b42942c01f031a019a940ca870655412688b90f9054e3f82374c00d20911a5e374869f25021a5c3ba85d913094a0610085dd12c949feaf791faa4fb) (q (ReplayFast.packedGroup 6 0xfb420786bb2cba280256fc3b30d8d2b66a0395e0940312dc1869677271e54cc69b936c91eb0ecc363908a8d775d8475c82130422178c5cf8263072a5d8475c81f30bc6006c6a3961f060204dc0ac810b11ea12b41b182710d751b1e56f845115b105562e882130ac6084425b86c70846174c30c827102aa12a4252965d07de506c18641558d8e17442b182110846174c30c8271280e084c25b81f300365d7c0aa83e107be12ac4c1883714021d0404b875f03a905562b182110846174c30c827102b6084c2568155026e351a363c5d10426158c25b86c7094a59741f785ad04b20c349b68db88d8f174420984e50426158c10884b70bc6006c36383e107b20f7c94b84fd0bfe056c9e746c78ba2104c2728211096e178c75c9761279d17467d585d1096e006c21185d306220c2c790961f04ca096c2ac85ad07d61b1c0ad82411b7212b4b89936495b32b6456f4addadbe13d42738adca7f70b6c53e81c5200136e64eb85d52b8527a6121932e8ba34f6425b826504b615641f5821d000617448fa935113d117463678db902b613ec2e853d98036185c30186150f324f629e7d64d26a247d41b59553035a4fec05393cf06f260b42c78ff91b21351e1d9836a9a6f1b3c6dc8e1d1a6d1aee8fa836b1a8e30d427a86baa83f37641f24d47a3ea0dacaa981ad148a4f3a69bc22f15092e7e8fa9351173d24c6b7d8d7b12612e7eaa981ad03d25a24c168d37173e351aa0dc5ad07d658029a8d55308a206b28d5d351168946067d38aeea2bf457c912906a9d7f3afc8d5819b2301373627b84eb1b9950662e98068a82f3a548994109821212b2a09c3eb04c9372e6e58262a81b3c8c1964e198dba3862a05c621206e1262a02c119216540de0f2903685a70b4cac95403844e4db29fec52f0d9257ba9fdd6b703594fe606d82330ed22472477c8ef21fd4fce3ac876c9ebf3d7c7d353efa5ba1d944385035a1ba3f5422892372812226c465864d27de165c81a8d40a7df2dd46468343190d4fa612b91448863092c2184a3d88ba4b7410f49bf91ee28f44df458d950e150448185ad045e0f6c2c653e783d256c27d5c3ed04c931766178c5d066e31127d4cfa91f554f860a793df950e243a545c27915154f6e1a0833b16414f66108830b06220434b0f95c92b2e0acc07882650b5a150417982090cf14f5e2d693d5845e09829e9d46f044e0ab412d53cdad225a0c595836f15c54f261ed863708814f1e33f811927793ef686888f322551aee35d84f71f79422e9e390fe8e8f4ebc87f44d9a3b61d1c8454237a056136411b8540a78f405c89d9135275e122462f51f1888a48d48f853bd929a4eee4818808a75f44ec3909134a37b110422180632c5914167f5914520ba3e5c282911e95eb2bd49088aeaa3673e5c0748feaa33b44f480d8483229146669d79144a0f73e747cb847b1f293ede83f919d1f6e5e148de4fb19f6241ec8cc978523654ebe7cb905d2f0a447a9cfd13b226a11ec89953959f3a4e1eb85913a954343dc8a190d7154244c29bcc2fd2b214dde00c82fea6eb07142238982a53b25342234ebfa0ba3afc8895297831209226ecc031129a376286dd0db16693c9694e929697fb2ff479245cb90e24ef42e5537187221a1c5fa536b9f1a4d2c7b25365838628029accf8b21f2177c884909d2bc54d5eab1919ea6a74d2c72f53518d1a2daa9a6c3930cf25264404446388c601ea62bc1e918ae60b463353498ea24da29a2c48b221d3c467888f248b97172c16a5317a13e44dc1278f92951708a40184a8999a613dc6004993951613d4544450993261422795cf8b220a42641278f2aa6232fd486152fb9dfe4d2c933d111223211ec88951d7a3ae0fba927d6f708fa5bf2913d45309f94826aa09118a3ff11fc88051f18886110406e965ea31312942395183894a4b3a0fcc5df03f146067e68ebf1fc13cae8828f8b21f2493c84c4a7b9e5654820fcc2931fbe44147c590c921f202142a481f893ef0b540e281cb14f50bee4fb82faa2e30b5c43882d50ed21d8c2e5810d2d2932b66638cc315e232b4b9c8bfaa2cf416489b82551f25458e2e582d8a2ab41749a59112a1c741748a282551f2d0bee43882d503960bec2e550db8896114459650b9a2e23e8c835978522cd422e91a82392dae018c224508786c6070c8f84c21984212625acc4f716b1373e3c1877d0f0e373a4a6c0d9129942160318446a1034b747af42718eb209c256cc44b15b141de310861f1911419ea748680a077419c81d824f1ecd30ce6198d7706ee356283ac3d9096d41ce04f8158a0cb1dd49a150318036184c7fac8370e811aee62d8c4515b61aec6274fbd9b3a37146d886bb169d3bfe7de8eff20e641da7ded08b210241d27d6d06d2a82458a7d4cfbd1f5211ec7d64f1f8eb23c7a7c3d4432cee0d941b1867b275d3dfe2cb864c9eab165c92c42dd803640ac1b188f705b93c8600a974c96af2d5c8ff91829e3f1d843b486ca9e0b07a49ff4eff890a11e48424efda1c645548c08aa123111db63b087690eda1b2a4ebc9d72a653b7e1a08b6e9db30bac789876106c936e66dc92209c4f40c46c883452621389691385f09acf094412b908693730dc4b5742498e1e138a04ac249096a025240ad0b3052d13366018efc852f074c7bf424984920a5caf34249852e4f2414b80950036) (ReplayFast.packedGroup 6 0x1826577902885af104c00d841f281a40ac2df89590bc612d41f5965d0d021d8c5df92a108820b5c74f86091c72376c477476d8036259415985bf0b1e256425a86ef07d60c2c17982ef233e228c33c8f0d043e1db2451d02d25e110fe00d84190826107c4ac84af096a10fc45183ef06220ab4122830d042e11cc55891a091475c7421fc4b5095e52fc51684190826107c1f7961f09fa10fc02686392c3910fe185918909c610fc0e288a3236118265778c868bfb18242fe85b9123e409a643d257138e07a491b8c8316ea0cd46434efd931e01cc9e64eeb84d62bba732cc3918d24f3463296b49c575f5c1884ddb9c720dc486d91e7067211446b1476d95de457c3b68bbf24ae271c39096b49b9b5934634982d14725b926dcc413049213f26b3c3ef246a0252558cf23024127968cd8fb320fa5e148dc46018c021ce48c949cf939e457caa08efc905720ac4f24a738e1a0d9a31cc10b026d0ede31c83b694ab006c87248ed803623b2469c29d11a5292606e9454948b0e3c7a24a3b8efe5c922ecce651dd50b3e0e282ce85a717641694a0984062822514c41d145128c60fe8a3a94271e1c53947178ef21c5a4fdc015149124ce1d68932803b080400e4989840627ea4a4ca3114a9249e27d8988898b13144a442f98036249a03fc08d0c2e53b43cc801b083213f403f93d31c5e2914497821104bf0e54159825b04f2082433c830a80ff023430b84fd0832104ca7687990c2a180c258801b04220acc132941304b6097c62a821d0e1e01fc00182f91426376c99a8ab085f3467c8de82f92ee5264e6dc8edb1ace264c7fc819b1b973194a614db997fa36e26b3cd671f6536e67d991bb2372466c7fb907d00661b742aa92b49a6f0bcc8fc4d0b89d63332631d21b08860bd44a64a6b94d6315a62ac5590ee530f631d8b9f8ba237625b3cdcd18d613a46314a6b8d8e0dfc5a24a458b5a098c1158dca84bf16b41f7858b04bd28068fa89bf948a0daa498d1ff21f10a5695f83ef0b160a548ed482b8686581a35dca6b1a8117461ee929c852b0bbc497408d811a5b0c35d8563011a290c14a882b0ba25bc430c8fc10ba60e841cf8c2105f61d640dc81bb0d8e2d0c5a28aef21020da449845d1811a1aec52182951056158c2e88b671402085c1d0839f05f61d643ab81b9037626fc1f3840f096e1384256965d17892d9e209841907420e7c61082fb0eb206ec4dfc6c716862d14577908112630cbc46ac67d068a0cec1bb8bac9057290c2b18211187a186462b86c716862d142e9837f22121b7488283eb04b23a7a17dc3a12fca0e7a14ac08d0d760bec966829516ce0a862f1839f03ae0a8487f8fe7033644d22e8c3a129e60e7a17dc29516ce1aec5218563011a178c1d08211073e1ddc3ab96fb0c3206e40de85d314aa138449890ff226a4ebc41582fb06e62e7a14ac6bb011a107c14a841909ca290c2b185e307420e7c3ab875b037206f41b482d92102443c7c9909f0a7a092cb5b8cba854317444df429594860a842b185e304220e7cb7d81b9037a2954498829485430a8487f429591aa43fc14a837705f530f62b182111842174c30c4c2187420e7c3ad94f6973f40dc5cf889524d6308462a8c25206630f262bd4d51a152fe621183e708812e7e81b851091ab3054a058c048d772d9c35d808d2d8623545cf97a708ba2bbc9974b9f91aa2d9c35d82930c2a28f486f4b67811a28061d0839f0eb606f483a84468d77023412196c307420e7c7d5875b037a504c22389e90d8e2d1435d837f218d1aee04696c306160e843ac875b073e06e40dd81bd2826111c4f486c7168a28047d585e31a160fbc2ac80690936503c71586ba9403504c7d586030c2a0fbca0d84b693d33eac4f445d18ba240dc1a28b6d305a2d9a4dfd2a717fd23561e496088edb4634912907e8d77114458042fb99c2502c690429599ae502c67b4155a6462d6a046c08d052a05542b192cd230e086c00b830d1d3a43744708fd505d611442ef84bf05433f9c14d90cc82ab02340aa83eb07ce1174997907515dd0a560aa808d2c9a185c30a8799052a0ab410b85e30036238481a82fb2f96162c17682ef137d0a560aa83eb011a0f9c22e8293096e0f6486f4155811a05542b192cd052a461c7e083ef0b824234bd3857d2c9a178c4f788d107660a84a5e903485431b1c15045d198ae2b82150d64d21ba60b47138bf8852b02340aa92cd0ac6006c30b8603055a085c3cc82950832103c25b876d0ba212b4b2e830d054223d22e8c1c3039641ca150d3c72ec10a560468155055a158cb2685e307de4fbc81a417f950e50320aac08d0036055420e841702fe0fbc2ac92dd0eca486c14a948106210a5681e90bf1d3e0a8414a8aef211e091c7c1417f882e10741498615055e0fbc96e90be82ab02340aa83112c3e0c2c74e817f1e5212fa0aac08d0036185c30186150f320c44185810d096e04dcb0f876d079205541f787652ba6560c986924b11aa5d7cbf54155aa3e4db475c904d2b2102360f985e30036055420f808d0ba208442b197510426481c79f8ad91bb212dc2558873072a0e4c5cf408d82aa105c20f801b0ba208442b197510426587c50081550ba20844ba8808d083e158c56c90b505b212dc71e85e31d722e7a2e8c15527b23cfcae4831082ab006c25b85d10ac6084c0aa841907ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c03f855f12b253b41cf86ab1ca638240dd95bf06123c84120825a82ff027c03f855f003605fc1ca8209081e106420e82b304ee09e414a82ad125e19cc33a84db061204cc4e9818d14b50ab625a8e52852b01fc2af809f02fe0ab4104841d056609e4307840f088a0f24301801b052a0b5c49789850cde19d40a688e085af15b472986d305ad0ab64ac86ab1ca638241568308841314a404f801b00fe183c301829508ba0d742af817f0d3e25642f18871055e09dc1044529803601fc3078603052a0d74781898486bb05fc00d807f0c1e180c14a809f0abe0a4c3558e531c1219c418488e3055a0d74ade8a251f4e4c421aec07f0abe38241ae84eda44212da1aec07f0abe027c0bf86ab1ca6382418488e1055b53b41cf8a591e4206ec5da417f803601fc3078603052a027c2af817f081e106420e82ad0da626142b693c905af11745779059226e1b7c7c942ad8792006c3558e532a6e382433893fd09b60c2411d8fa7055a2ff40db92f8855b53b4b0f9379026d0a5614a869f12c90a56729934282ff027c301860f00fe006c0bf8959130a0ab418282951e063b1214ac5e305290ab604f860f02fe178c156809f0d720a4c861895908ba2fd2156c959052b12d422e829482ff027c307807f0abe1a0c14985e30d56394c70493fd061208ec7d3817f21860a5c4708ee9245a12c43bd8bf5099a5dcc1be8cb1196a324c65797290d6a13b20bfc29329da0e7cb0f81b92b9e564420b8c2121bd027e301860f00fe0a4c00d82ad06060ac4183809f130a05fc207841927920ecc36390171fce23bc86691270076021479280ac82ff01fc04f869f0036180c4b2855f04220c0c156835d02fe0b5c438443fa1f2403c243910286bb0b5c762417f813e12d4108809f12b2183c00d860300fe1a7c4b2830706060ab42f1817f052a0d747728f5d1f0e38e41a78f890496425a1aecc9721425be41268295990e271c228925682ff027c03f82110d3e006c301896506060ab416b409f80fe0c1c10b821105620c0c15686030abe006c7299537052a103c20c817f013e0ecc266409f80360e7c17d81b9037606f411d811b013e00c4150c3e700d90a5614a82ad00fe157c30782111ca64d0ca9b8307042e0ac418182a113ee0b5ebe583ee8543157c355902b1ca64d0ca9b85e327fa08ec14b90a12df20934104429580fe157c355866f0422394ca9b82b106060ab400d94ed073e0bec25b81b903764ff411d96851b72180c307807f0abe006c1d0839f0eae06e40dd880d25624b141508aef16861b1c46a8b4483f3394ca9b824880ff185c307807e838f0d8c74c89da836f46cc89a407f836e02340fc84190792103c20e807f02be18542f1801b09620fb41f381c7148653b41858a3d08e6318c10493d115de264a0e3c1f907ce0fb40db808d08320f24207841d00fe185430185e3038e276422188f4838f006c15984b102da0c04720813305660c04a76829305ae292414b829529d23e1c25c81c7057e0d7486487a921f90d768cb8c69279a114489b4295a73e2d145a186c70d1a13e45509178838f1e64104902d052a08ec94280672dae16240e384cd20f613d49f442d782660acc180801b29da37fc71e8e990c120a5411f858522c608e214ad3171dca4cec8db425f954244220fcc1f914860c440fc82af148606dc04694ed00fe185414985e3003605b40b58a3d06160a54104827d1bfe09ac86f4209a64e2fd42ef41f983f206dc04684b129da01fc30a860300360c3414a84730c5220520fcc1b7011a12c4a76807f0c2a180c00d825f05ae4b341808e4104121d9481581f885af06dc046807f096204d400d825f02d653b430a8293147a0acc1858cad01660a542398a091dd62d5a12fc1b7011a12c4a76807f02be185430182930036104c20f82b3060213f4720944303f24afc3b283eb25724d6499d8aa083f307e48cb933b2299082695c84cd052e13d42ca41c1a27a11fc8a4407f84223eacb8e81b7011a53b4132801b0c0631542d684b103820abc03f84230f32096c10e800302da05ac104825f2ac638041ae830a84bf09dc12f42098c2a180c9e98a87205e0cb20e0c25b0c2a0acc20f80b90166105cb8e821d0006006c0b6830b205624140998473260106de30b81b72e3a0c44966830d05ae006c2fe8959095e12d423981c113320fb40db831105ae0c34257847312b2006c2fe971d259a12d40e08999081e52fc5fc88f4838332b41d98c45067e2da20dbc01b0bfa0b5cb8d86d3095e12d421f85a907da1b9c377892f03820ab48158301009a163c4ac85e32c3e3c84b2e831d0d02325c3858e65036d070633283eb07da0a4c18588a3021a11cc33c82f32b920acc72881c1013a558c77f8b571f520824a5e95410f622bba21fc01b0bfa0b5cb8d84b5095e25642f18a2d297e10fc15692cd06021db420783e708820d9430485291b9a43fa294cb450d8e462c294476d945a0d944ac83ef048a3b140fc8bbf23164eba21fc01b0bfa0b5cb8d84af0da60a4c185845d08e610fc2b0840f07ce013c6318aef13ca42e47db8fb10e4211ec663443f895e0c2c239801b0bfa0b5cb8d845d12b20a4c97d8cac85af006c3018615083210fc2d4896505ae0c34ae182ef0b7e256425a91a085af006c2fe8603087e259430a891f0832104c20f85e30eda0134156830105ad) (q (ReplayFast.packedGroup 6 0x16c019807b274e1ecc603879d07aa4f2a21dc1e91c164ab401980c30f06186caa58ebb112a021c935886b087601747288b5d068601cc60580ad0f7e200419e8bef0c36301c2bc94871da3239c6024e51aa9622644428087006625e44ba84b11822303c35980ad303a1efa705d1e11136552a628c4670c5e2982351c97718a23054233862f0c5618b43518ad1181a30643be8d0f00e62fbc4c28ed098a31b4c2ce8ad10c6e2fbc19f8867a9ae302a31bc467182a219c2338c15089630349d68c0b1ca2119c60a844b181a18cc31b85bf0eb61da44bb8c5090cf07940af87870ec6186c3b494090932226c2f188cb0ca2163c3e08c1729ae302c6568e4514a658944338c188f831d6c1a1928b181516760f287870c3625e44ba84510302126444a889b114249ac43591e1119619442a28ee50286301431d8c0d1a1e3aec705943f00e2021c77c87c10159050e2a2845103ca0e3406088e7252225cc077805b0aea171c01980850b3a22bc400879b011252740a187e89dcb226c8f0807327fe4ab4602863b18191a8e0f2897708ce18bc31586310c5a2b445308c0d180a030c75f8c170d463b445f7807301de478444d95e90a153b463b480249d7f119c56887832a96343c44a807324d62fbc9af85bd286539969188368915739941fe8c131156265c60a878708a22b440f697552f762d741e68c1103ca143424e8457181d22ae1ff89770792103c6078b9f00420f9c1f684472eaa52f49ba959315a2114460a96052fa64aec60b8c190f2e302c4559005181139960d4844115a2114460a83e7132f119c530862f12ee39945ae8c0f132e13942738bfd1826182c42f9774932f12d460b84b11822303ca27862f08ce2b440f48977179e225444589972fa630647458e99901206f40e580d91bfe05ba745c3f107fa304c37a9446932f513c2de85a507d6265c11e80949ccb119c5308e650c5e2fbc1da8345182d29764378a5c9ccb119c530862f0b7a4fc4605954d1ca30d0c60b4e0f89ca18bc4bb8e0f07fa108ca4493c9078e1c3a707cc1309ce303a700c621180937e63c394cc9467248c51942758b8e09d26edd1691cd1340605b8d0093db1b0c4f6472b8efe1caa105c03d0415373601b95569b93106456c4dc7aa9242141204db9a44a4452231c03508c5046e0e2811a904714744114db79f9a3d5c12a8fec9b53583488b4da399fa112c6824d7980f24acc77c4d0b8eb25f9a61bcc3714d934262ee828c9a0756ac8304d0181aa523c6584cf3883a106c3a24cf1883a539a658c0911b6d312e955917491eb23d46d4837f189532be01382f1097d32b6b578c0a990f57346824c37889627964f28c87186e0db46214c8786e60de46bc44bb8c9e5bec25d44a983da119c97241138952044a635c721093e453a631d1470e3e4522615d5a106c52a9e7bc8d08936f00cc01d8f60933315342a2914c88ef11dc1f24921a07e167237fd0e32dee14a2300cd0b180114ce39d860085d3403c880848121f107b625a81ed05d203e4af280cf01a23bca174d4cb124207b423380f92bca033c06882e92f1e3b42174c2e903da579407c80cf01a20354b1785331da10ba649080f7083607b407c89d907da1074a2d925f14e2579402380cf01a228244cc8dd7043e038c1f38ed1154e1bfc17489b6954f2a9c82e8f971e86428a5fec4f509e630625e3cd9d1ae60cdc6e34bb589de37225abc1ff00d600c2558c4f7185d21963da8864954f3efc84491a30586470a0bfc41102fd2a8627a84cc951756248f4890294ff1d149778f3893ef36342258d9893cb33f4606836f19e5276e1bc836d1855274e9f984ac8e171c2c7cd48d5a40223521a9d05121f20d4c9f149cf8072538c93d49c789d6383a4ccc329065a162499e47a58aa61e924c9c7610eae46ba482cdeb278923d67a7837b06f231aa46ad02b0a8116560f585948237072c08d894c91a7440c8a4914721e2234c86848a384fe0ad242fc91b2ddd20563be85108f632ccc2748b388f53340c684939d18151e8e6fc8da28f331acc53f476d9dfa2fd2385cf831f163e744698f888dbf217c2ab46159d163ac2304c227291d180e2ff8c548bfb436c22887a28a6334046728d030a6233c22cac1e9154d14a629491128b0b4a947c64529a7c64172280c4fb231d11e6242847922850d767c680e91fc10c8687d90fd2192177c43a42fd97ea431a16bc37f1e2d0ab600a80210ba10a567a48bc680ff185c03f42098daa09020bfc3e70885027e01382fd052101fe03f801b013e05fc1048295125e19d418482ad026a04cc0788229151600c405982b2855b027c0bf8fab055a027c03f801b02fe082414a892f0cea19c433786730c0626149e983950486183c149879909823184159841726a2273a156c09f00fe006c0bf8209052a24bc33786730c0626141cf81bb096e504c25642958b5a08ac12e420982fe090c04f86030c1e01fc2af829300360824156971b01e21aac729821d0cde56f400182412a92018c3cc85012d46292427e840f082e0a52156c17f013e3eac16b807f00360ab449786750ce6180c4c2820902fe090c04f860f05260d7415780b90166105c4e7832126a10d7600d89850f3219d418486710cde587c79095972b224c54b12962d01e10b5e04f826502fd0ab60bf807f2e36394a14ad1551b9613d475f420982fe) (ReplayFast.packedGroup 6 0x173c3b4948f02860e5416e804d060245c43408e2105a6296cb2e42dd8e2a1a84186867f21662dac141d10f2276505c7f341ef83de014402685630036025414182dd061a126c35088f727f50a0e0f78051012a01342b18283063e0c0c179887109360d7c8c7808c863f006c1ca831f05e623dc43885d5093623444c38f1f096d0c7e16e830d0e76126a141c9d91aca573c52a41ef8ac6006c2e5828303de1da43b188f702a20b4c35082f30d0247e4bb9830d13f653a20f7c5630b9652d44958caf0ac6172c2ea892b030640045218021003647e42d387e68287158c00d92cd009207bc0a197c30baa024438482252f525d42112c229045634dc2a041ef8ac6054471681ef08ce5d420f7c56302a238b430c8d892ea1054631895e0828729a420f85630036050c47b86a1280d050e71697508107050c5ae81ed15a2020c45584511829020e0a18b5d03da2b440f4897912ea054460a831f1832205444c88951136228444291e1109207bc6038225180a0304a808c0b10963a1c3588337182e303c21d8033071605244c693cb005e1eac22d805d010508960a88c1502862d741a8839503de301c0a18b5d03da2b440f4831f1832205444b88c70efa054460a822506662fbc19b8c1729fe178c91787931832089426080250de61a0c4cb872483df050c5ae81ed15a207a418f8c19102a2284424835903de305c36283b483df0d64605814316ba07b456881e9063e306440a88a1109222549358151182a0d045f781ef180a03043588c091db2298c133821d05890d660a18b5d02a2540460a431f82a230540a18b5d063e0d46a808c0a863f0d4418f8bef0d5e22541a0888b0b3a305a1a8c31f17de050c5ae8c0728020ccc605431f82862d740a88c152a02302c3c782250b46305c19b8c070b7a196c73d826283df34a4329415183de05442808c1702862d740f68ad103d2502444d88cb112a25dc18f8c0b195a0cdc60387bf029e0d443d797110c9a301434185e31e6a3bbc3ac86cd0f950d466048c0b066e301c1c3926b0f0e050c5ae81ed15a2163c36c88ed180a18849488351114d0c7e0a8814328022d720f7c1510a02305c0a18b5d17de0d04a008c0a82a318dc6038c1902862d740f68ad103d250244508849112a49ac3c3831f18221b3c9b683b5043a05443518f2f0ea63b420a8cc190c6e301c0a18b5d063e3044a8f8c090dee1e1c0f68ad103d2502445088490d9e0ed40f7922105be0e4c2808c171136232c44a883117de4ffc7bf85972e221f04602871f181a037c1ac817102a10c7e2808c170d6630642808c1702862d740f68ad1063e2fbc2cb97110d1a303a18fc637180e30642808c1702862d740f68ad103d2502444b88c7112a1e1c6078bfd0d46302c18f8c090f7f050c5ae81ed15a207a44bc89751426298c1138c048d471184a4386a3181118de2808637182d1a8e70095068c6f050c5ae833729da302a280c14316ba07b456881e9281222844248895111621ac44c88850c6e301c3518c0b0a0230643588c090876303c5fe8c1902862d740f68ad1131a00bc22a8c1327a20fc48568e8b181914060a18b5d03da2b440f494091142212444a888b0c6e301c6078899110a1a942598c11005e304c38385008d47050c6ef8b5c8c6f050c5ae86c50b3a377c1da459d82862d741128be70e121c1c6078c091826139c97a843b896630421dacc0b02862d740f68ad118321ac47898c08828708943df8637182e0ed4362947102850ed60af83b51c8a302a1dac63712b2305a0a1c1e5076a305421d8ad108a2502444d88cb23c2225493588a10c6e1efc121859d18321df44bc8975180a18840a197a28c6f18dc19e8c068c6f1efc1da8c1508762b4422892150686302c44d91e1112a49ac0f28313290e301431b86212522239c06097a300e239bc53d80ec88771efc4bb843b182e1a8c0f8928b067a1d6460380f701ea02d448346a388761a8c60b443ba9ae302c2ce8c1912ee303c99c837108763c6c60447bf97de1efc19f8c0a8f7f2fbc1da8c150b3a30643be81e5044a1efc4338ad108a201cc5308c0d01be20248ec83f11826347437a937d036224e2530c59d18321df46874867a4c21efe3df8c1717de301443394d715a1219e1da8c150b3a3064a528c0e876b089443383b5182d265e5fe8c0e9157119c1128977132e29841e488ab289e376479f8e0e90cf5eac351459d82be08944bb96c318160cfc5f783431c8a305c2ce8be68d470d0c6054637a3be30122cec7030e0a24a461d443b82be39144334225844a10ec25a8c16887708942ce81ed14c2303456880c303d2382c21d80ec844b08945ae414382865422112c2250d46305a112c225182a18bc3188c51181a3afc60242258c6e2b440c08451113608948f0843b287d1f063c3844b26de37b22cec42d0c5e30542ce845115a207b45ae86378d4618dc3df8c168b3b16741128ad103da1f045ae47bf868a2fba2cecc170b3a2b440f686a316b9167660b8c150b3a12d45ae42259ca20784606863b180a03043178c150f02186c90a97a3112a226c9ff859124d6478494888e712e603bc042803300b602b43df8801067a0892728cc0d0c7630140608e511c1625ca728cb5d181a18ec60280c10c5e30543c0861b0ed207a42588c112a965e8c44c889511364ffc2c8888524d6478447380ef043a))) (q (ReplayFast.packedGroup 6 0x184402fc8d300be0abc92a405f94861754034849b0ac2017cae291452226417472388570ffe221c7cb405f89361584272805f2f865b6a02fc4e509361584b7d8d7b0baa01a452188d3118a038c1f780f704ca498420b8445271e017c23b81c111aa41c41f28fa7034d23562728417271e12bc5b38f111a2a165c8824477894a11da469ce5501ed23162af88c50936080446980f71caa5f0ca2d95f311ed234e462855f09361a9439a872f2a4e07b42ea82010d9612da462c2af01ed18f693582c4836b1dec0da45cf8b9e18f2439cf9901d244da3e8c0ef0fa225ba402d48f0b1652f23b8c55f00fe18623b6c00b1e4d073e043803301d2073c91442e785ce43da3b3c54b0c8a47f483c475f81d2363a390c6f509d23c5a0e7c8590f3a017421781cf07a91c2e33981128adb072c1968c468a4305644e9400783a2011c0038f3f0e4a04da281d2cf0655127e4de8c6b18c50fde0ab83288703148c10a823c86b335cc19a8d9c846f2f4479d40078422001a0e3d10321e20d3c86841558a9e10d2003c04700360aac10c830102aa08dc00381c7060e0d64158838107ee127c4c78bf51dfa0cfc7c48f83069e360224fc2b1060e0c040aa80470a0202cc0a643f7808e0284b0f81371e42054c5c492dd0a050e06023830102aa001c1c086c52c3e05321c0c715008e006c15582190602055411b8007038e0d6486e838107ee2fd48cb8efd1f310fde00d835904320c040aa8381056252c21c0d2dd2f264a02135cbf7180108de900823714c5071e135839f0a5a06ec72141558602001c1ac82ab0142071c4ac96c328920bec1c0815507ee0d1419d8b61176e2aec24f8b9887ef0fdc5d48acb17d22dbc24fc4f71c210fde19c8b2518664caa0aac15509ee127c1fb8ccf15f23844646449f96ea2e047088ab487ef0cf47248c831c2232621c0c25f170a327419e8cd284bf097c8df8bec84bf0d1419d8bba838f086415883070556001c18081c708f223820e3cbbf0036011c12f81c711aa0d940109087145a238212fc2930702106c20a934f04be325c390871f12610e061498047070259740e0841104be1c8438f88e887031c2c469849f0eda441a135c3a105f60c043ac95ee800f0c04a76830706b20aac15882930036011c003855d026612d496e87650b824bac843857f09624ae414b84cd0166052c798826b07da070420a825f0e420e0474f836f0bfa23ba1c0d0230cfa4c1c2a9847f0e3e433c2909128800f12d418380a105620aac1ac94ed0a060a4c00d8219000e0d3497788d51db23e1c2b68297070243dc86b914f2286171c4cc83f687031c8438f83811dd23e0c12b90d28e43450423f847b222e106c8a3438193321c7c6c38ee9118a20f41c08341066635da003c1d102da006c0b588731bfe086409980a105620aac1ac830729da140c003890525d639042019284800f0c1c15582b103a21c8461f8cf314fe001c1f74721860e0d6415582b113861c842cb86dd204643dc1a790d68e430a5c0e8914d21e6452c8698f990d1a153499d834f0e8a29fc8118521082a019c12590ba8a073e2c882910904ae1b746678cb515f2472c3c48ea3276232349b08cbc86b3084418082ab0562011c05983590cba279c0a692a10c6247ea1acc09507da19720e8c0a103a21c8472f8503082a377428c8eb506b2107c7588ed71d5a3a4c7698ebd0aa60d3c38f85208e43081434381d1244a3ad2281c1d11d6a0d6481687211cbe3b5c76584850a051c8676580a103a214641ac87670ebe1d046ee800307220e4c76b8ead1d263ac418a834f0e42356a0e8ca71100a0d642088ed707761d9c3b881d10ebe33c420d95511d862024765871d168920163b8875f0cc2000c10e86fb87da02521acc3070df60d64402830512f3000c1c88393071e3ab475883152d26324a1acc6fb07260c143b383910ebe0e541c783ed0dda0d6434397932ada3a4c7568eb1069e408a37dc003043a096a170c6fb05c251b24bbd63d00fd25d6117862892a7066499b48ab8ee21d6c3b486551c3d1bbe22082d308851b9e37786e71c3d1a660f6846711562dea2c2c5530d31069e02a92870b0a069c7939052836b18842f681b4925724ac19f83451afd24ae5e18341177923967778a8691a307b423391a6915732cc65581e52e4521c617793fc90d716fc04644e788ae139c24e9312897b19a425e486780fe11e6352847914a516be00d86a50b5d168e2d18a529097488c3fa88590b8a021c1fd93970f9712e45a842d789ee0b5a3e0c05b01c658e23dfc71f1c3104c612881308f5f065404144538aaa00dc128820c82f705ec229472582da1c923a9c6c523511c960f692988dd31f1c91946d981d2236caa1973e8d4707f410c821704f20c746ea465b8dd2273a329c54f1c4902b604291e50f8622fc78580ad06ee361a326c6f706ee4e9231bc0871d1e50aca0845f9a6f64a422e5c8f72c91169eaeb8de08b47006c3c685ab0b6a1f2a2cecbdf158638445d045018eb2254a23cc01b1465116e03f82bc88771cdc39886a50eea17021dac7370e6221bc960435f9c8608fc04a43598726239404a424780b6091c6e64351842223820e0d26708f2070201ec03d006e3d5a18fc78f0ab61cbc2fc8655143a4b0216ec6451c4907be0bc92f282a307bc53e86310ac6054400d88f70d421d8c3ad87410832) (q (ReplayFast.packedGroup 6 0x29a41458a5318690a2e0e8829305820c1c14580d303fa012447e81f704ba06f41cf8a6903da0a54ace42c18006034c0e281bd03ee216c296954905160744149804901a20e7c0fe88fd04ba0e0410d825914d2033c0f6830d021e30d42908a53096d0a2e0fb81d10526012406980d1037a0e7c0fe88fd04ba0e0410d825914d2033c1818a0902320bb41458295053a26643698f8321ae433c49d900885173e6c8a5914f2282493480f425d838a293c17682ce83ef07440248293051607f447e97b90486034c0e2825d019e5f6418380fd01c60184160910721323e2c0fb805b21fa58e420890f8858306f40e8804905260a2c1cf81fd11fa054c06981c504ba033cbec8363060e07b414a8f9b21ea429c80f8bad21a90a5606a829483ef0ebc84c8f8b201e43240fb805b006a01d4045879e852b07b423381ad05260a744f2844b21990a2e0e881fd009223f414980d101aa054c145821b04c60fb412e830d04ba0a4c0e881fd009223f40a981c5019e0354068828b0436098c03083eb0b1e034c0de81ed08ce043cbec8363073e0dac14a81ad0382105474f973d13c90a6e14d89f917660cdc4ab429b9ae22f82145c1ed0a4615a410a855d07de0f9425791c084bb07440fe804911fa046406780d114120a4c18180d3039606f412e828b1c1a16fc0a9898905120e7c1f690b3052b0a5420a849f0e8a2f1a14ac2931d3e1cf44ed91748517098c5ee425d83a207f402488fd0232033c0688a0905260c0c0de81ed07d6098c7e090b302a60e7c64b41d18526034c0678467238e0b4c90e8d0903a20a2c12d80d30526471c067825d038a293212ec0d30526471c90e80cf059e0a24068825c8517000c292852d0be6170212ec0b512b9074614991c7243a14b406980cf037a07140e8905920c2417c32285452fb20a2c7b2905f01a2033c0719039142a02d401a8a091ff9074612e81d11f360a8c7c5425d8aa2152c8a541d18526471c90e852d037a097414a81d100b60a2c85341d183a2097214ac29301c60a6c14a9321213d0a6e15180370526487429681bd01c6191450a828b21310a5690e852d037a0a2e132872484bb452c151910483a3038cb4741cd8dba40820dfc82b052a2f5a0aac28b1bea0a22001c0031d9e0fb40aa4003800608740e68391037e0e3c2c7824d05363ab40e882c1060609747588bf50d4a05bc4f742c18b1e0a6c75681d11c7e54d476380030aea055476b85470dba12f424188d9252a3ac474b8e170836104420e846483a3000c10e8393071e0744180830504ba17648da8ced05671dcc22d429b800609342c7821d07260c5414d81d11c2e098c6f292692aba2ba214dc003062a38fc001824d0b1e08740e681bf0726098c6f2816f16ed055614d8eb500060e441c983951d623a4cab18ebd02aa4fd4a96828b05123b4c70b8535004e0bfc7568315054e0e441c9838f19c633941b783710c6d0556758815503a240b415983012b0e52ac4bc42b38006087412d82bd0c2e28420aace3f039a06fc6f2902d02ce05bc0018de500b63ac475a8391071e263c30b81551da50a6e28c868705663b4c14d82b117a10a6e7588e3f039a0e440df8de502de059ca97969f07321854041800305823ac41c8829b0e9a2d8a30ac391072a2e1c1b68b9a85671a1c1338e130c2a028415988268d0f099c75a88bb0d0e18549a948bb8a320c040e8800307220e4c7588e171d5a3b4c934829b069e0c5403f8ce28a33099c2f1851903a23b8c4a9830706023ac476b88bb1d59254e28c81d10d0e3ad44d88e5e8a33178c1338519056a384c8e3882781062d4471f45199c7e3ac44138ead2a6a14641818ec71d923b5a413c2670bc63ac47548eb50a9e000c1c88393069e0c540818ce305c6254c15c88271d96479420a8b5d1d792f46934807e936326c470b492180b600e42a4857512412eb60b38315069e2eb25e1c1030251194e2e38652977f160493f4bbd894a566a5ddc6dd04ae3be25bdc94d088502de05b800696e33fbc074913896df099c15c4b6788ce07b45c04b618a9e254a5aec29d069e022c13a4013814601bc00947a58cd61e947254b51832a3ac2591c05d1af12a4695489512ee62a4245dc71f0a9a171c6c388bb23ee03ec3358e5a95a33f646c34a87a01e0a748044a7fa46a4e8c1f74a7d8c420b2a53dc24b2005073e02e81ce94f308445fa4725a4be4cf22d1c6a50b451be60e887248b9708042e544ef8df24f820f7c4ef03dd1746364966c8047008c2e84a719a124eda0a1c2b1028529a60c1900480bf119c02f4a6180360874001878f1f9529760f5964d03da4f9a521c1c5164528c61098a30942707a45094a3d84863d7a15bc545056d28ce1218a3c9453006c69b4a11871e4dc24fdc6c92699081e3be82068ba300542e8420384064f1a4e7d0310e8926f60e88b70932f29e4799493184023752482c55f23dd23a6317879314b923565b981ed15c9234e1fe81a8918b15042018e148ee7119c15e805f05651ae610886b88bab16ec508447781424f0a235c5b70ee5069e2258d5c80bf017c46981ed0baa080430b80f70122050caf281a704b6504c13282290ab216fc62a80b5096e00c423589d2834f0804469839500be03dcbe18091083a516c38481a7016a11dc16888c507de28a40358a09238923162f992be88ef234cbd4805e834f) (ReplayFast.packedGroup 6 0x34e05f80c718ee07b419f8b90818f02fc07380c70246034a111c5dd07e5048e07b8875072e07b414d869f0d4e1a94078861481a703dc05f80c72c7a034c1ac822728b607b423396af0446011cb59812307a1088e0f680d306b2089cb57846708be0f44b89844508e61044807910921f244041118f8a88bf07b40698359044e5abca2d845f02475234800812325a9117e0f6846707a30e5c546844b17a60cd46b44359a4be0e5c0f688cd00c20a6a069c39706b2034c68a4359844e07b41ac8379079f33a419a8b9086b307b45b48335185d034e06997c905aa017caeb413f954a19e2091c39702460cd455883588247455c5f140c78246031c0f68ba1017e039c19a8d270d8a30ec488832d1a9e601416f8d2f091e308a091c0bf03da2e841a18d4c818f02fc0f68ba1068616fc6a640bf81ce21bc41f81ed12ae535c69c84671b32079442d87211b1a27dc30f97232812474c2f68899112e163c6ce88850fc630ec6af81ed12ae04fc1c584671b320794b9185ed1b3a160c6cb85e70bd61e1c5338a65095e365462296dd2796263405f81792c2a0f441e7845f0fde4bdc06381230f4d1c86390863b2eaa0f340d483ff0b06365c2338d990f0e5c4c1ed8d95188a19e44b085b3113230ec44293cb1abd1c8631d84671b3236742f681ed12ae0794515872111a6365a42dc86f107e535c42d48bb8bda4da2437d4cb10de34e243ac0d3044e571c47697c905aa29542ae8c6090df1b4c0f6867701a61b4c0f6829b044e571c7188a5490b758f467f483fa996366a415ca5d25cd209e6e18bb518cd1f162a88e6688f746743e2901908f64082405c80b1b0d201644380372b091f168ce847d0912450a3cfd0210dba4072001c00311d11c2e001870a8dcf000c37343b580060ed218fc003063d10ee001843a8227000c089477580064192237c00308dd1dce00191d08da3000c368476780063c7237fc0031be51b8e00189928baf000c2eb46b780061ada2edc0030bb51b2e00186ca8d37000c52d46978006375a348c003143919e60018a2280cf000c03345838006249a27fc0030b050fce00183f281c3000c07044c18006230a1f1c00310dd0d86001885a85fb000c3ba42af800619e2150c0030dc50a3600186908403000c26041d5800607520c1c4512d5d042e0bc89c681e3000c078802b0122042c131933322fe0804146822b1309042e078802b012208047298dfd1c060a341328215042626ec1b0822504c503c61f680f10b7e5dac338855b2a6e38246fe80f104860154100818305260aac71580472cfe3c84085877309be1a5a0c1c0030122380cae781b9038a060c27f8e2b121a4efc85a40f187da03c2114c69f0f3d03c600192c30ab649c402a80910ab6394c715976b0b82011c790831d2e62025202ac20103da1bfc14982ab29da1d9c02383e3026603c41148277187a01541f682fd2596430c98f93cc80ab080404887670dfe0aac0f68f3101e208a413b805529da0a4c0af845d17ea0abc788841b22ee41b47d2854b1b9908a60788767040202441f18dfd0dfe0aacab68047060a5dcc798814b1ca60a4c27e874d045208ec34d83c70d5629cc0e282a08d37087c8aa42299bfa56fc720976b0aca11748aa40f18ece080404883e31e6237f418286ff05560a4c121963f01e208a4ab6977307da13f434bc74d22a90f8e37f82ab07c6099400182010d361a7c49443e380061d9c18282010d2e02443b382011e621bfc155845d0da653b414982010f8a2fd413f9773130a13f478883e323311f163e2841b0d0d1f1678891028f3f000c100926c8ecf12d43b3477389fa10545ea47678dfe0aac6fe8e2b0aca156c1558e2b29da0a4c0f6928308ba3c44157956d22aa13f420a84b12ee10abe78882ab055e0a4c13b8bf51f5a13f49c9865d15de457a37fc1ed012251fc25a81ed216a1bfc715474d9b9613ac27a84f71b811bfe0f68091216a58cc25a8dfd051a156c132855b03da481c79f8e5308ba12c4788959b0dfe1054222962e8e7b0b7c341811d06191cae27b81df1cc649949f2472580ba10d21d8c00307611a1e8828f8b04ae431a31bcc35010638dc553461591ee4e122f9ca7b1ec117667cd8167203d15d682f82a32295146600185f2897b225c3f18895106212f49f244f18d421aa42a044cb8d72598c79842f780320bdc0a644bda7524fda0fbc21103ed119673983b30105116e968880512a1112604385c52d750ebe5a684511b850e661fe8448872b47ac9dd439396860d042fe4391896211ca1c7c38f04ae092c852438f9ef609347cc4381854e47ca169d4bd12a21bba167c62f297a4b6214ac767282a23e204fc01b0a820a44386809e8517096496e425d81ee01fa0fbc01b0d8a298cc0a9625045e1a9c34f8a9e834713c437a817903ba211c42187e5107e231c8ca81a32736132c39581050bda1f120e8c901297d034689b85732235033e14981d103ee0b040fe804911fa034406a80d3019e038c12e828b21fe3e2c86491cb052a552487d83ef10ea104487e42c184b2383214ad1052396095c02481fd07020bb447d92211bd61b341f2841121f6297c87c428b852607440fb80d303fa012447e825d01a2035406781cb0702086c12c828b045e56fc6fd8a3107ca3a9a145c1f703a20a4c02480d301a206f41cf81fd11fa09741c0821b04b2)))) (q (q (ReplayFast.packedGroup 6 0x4ccc0a846e18d8e315c1bc85fc82c706bc0b18bc08d47284c0c0440784661a8a014d2d31b8636641a08cc31696079c3c284071b76547c367940326da360c012821d018200a2203d2d31b32370c1a08cc306862f7c37084071e5d1b869698dc31b320d0c5ef8b4b03ce1e1401280c1080e3c4c9d38d83043a00a662d836f02ee5c0c01488410ea251e2203cdc3092e36641a18bdf25a656f41a08cc3003611ac62d86e10ed21d8417584731b060dbc96a96af09d62dac2038dbc8dc336646e18341198616dc1a18bdf25a61b84975828b06111b862de85bf1b8616dc0f68b4b1b32079c00d858f149a4f1472083f725d61ab41458f3106161a0c370840916d529362de85bf25a5065e0cb8fe6946311cc9b69532944f2e4c55b97a3170d288e38e901a88cb0af42324a1da39e451250ad1371f2644ec9269132854b32fc65081b51911082e152820a9423373c28849f98dc61cd41f184bc91eb23d482549f78ab25ec24f7ca271ded0b6e53b82da90434be49ed882092bb18dc881495792ba255a4f5d65d08e60c324f2d5cf281e11aa4edd4bd26ad1f4e40080fb0fa652723b3c767047d1e663cc8bb90d7a2f923e8c1e90fa11d2e1be874a90432be459b833316491d564108754938f4c1479649b18e6a08024bac01b0a4614b44ba429584aa0a524c9c85525111ba60f58660807f00fc01c80451ea5082e07485510416490c3fe800b0dd1262631b81872b9e1504143940e930334345c7834319f925e624591148b0f453c36e914a8a0748841f285870a05258680b8f93227644dc88d8167006a151c95a495dacd20d0c6ab4957acca35fa4aac44d037d254ebfe8b85068632da4a7c141294d24ee117832a87ef08b41fb46bb8d763c54a9c492782ee09a44c049238ea20b2248cc2df2ee524366e88e8c91fb18442ff813e91f3017c9c248f7a26e095c7c941319f26405c8878131226523a65bc83351921230e0f6846718622db419a8c4891635abc682486f85e60c3242dc01b1bb1212e8b9906b1fe6212c8b544db894a136a41fcf3f2b911f161ff921a832f065c80b45898b12414c88b80370f89162601c934b1a0513061938589047e0084260481580362232073c2bf01ce23da401d48d248d0c7e3978735063e1dd23c9cffd203e0a8c8074727812a10ea390d01701a23e4c88d951310062d1a30ac6a10d52240a2f5c5eb1cb2414a2f5c045008240422f3ca090299177692791ad2ded175631893fd2dae02522ddd51b0d250e2e0a4838b1132225444287ab2b2a26322c6c58d0dda362a2c6c5b9297e544216cc56d05b22efa2c1c55b07c61502299c54902ce121c0cc894e897b157c39a85ff09fe1502247c6e32bc20fcc6f844698aa6392c970884f0a3a22c21e8c55b0dda17021bdc1ed08ce5afc0f68467067e0ccc5db42d78a661a94138849081a7084415a4025804a11a469c83d117420cfc64585bf01a500962348d3907a22e8419a8d2701a630ec6a782d719b60dec01242d781a60f445d084691a720cd46938c3b1a9e0cfc64581f71a5e02fc58c86b1108e227416b81e1102900960128d4b08d234e405f81831631009606983d1174211a469c83351a4e1b1419f8c8b01ce16ec01285d50d3e123c66d94ff04224f5448c448f88d234e406983d117420cd4693833f191616ec61d8d4f0efe1e4c07385d5106a1bcc36280250d0602fc58c837b0fe2210c46387270bc65bba234c95901a50b5e1e88ba101a602fc58c80e705ae34e419a833f1a4e322c2df8451089a11a46a58d450bf6181c001858c85af02fc58c83d11742078406980e70f2a11442268d4b1a8a11a431785e300fe17ec303860b19b6247c6a782010de60b5c611446981a602fc58c8451089a352c3458d4487a312d406941eb87d60fb4167809481a7034c6a680bf163207ac1e88d390682322c2de8c23089a35149da862f19b65f4c1bc96511a9d0f4606983d12a022e820f5c3d103d62e821e8c0d31a9a039c1a18345067a34e46458d270f2e5074452957f03764f7a0f5c0d303d6540469c41eb9a9a1e0c06980bf16320d0464593b519b6308c4aa80a7021602f40618d49263a3512069c0bf1632352c0698d3903d6336c6118379030507ae61180bf01a634e46a58d4d16320d0c1a083371742322c693821127ae5ce46a780eb2db2060a075d5bd1db2131478940d39a96353405f8b1929da2e840f0818101a601fc1a2833d1916349c611821108c25b0c6978d4f09ee12f2069cd4b29da2e8405f8b190302226c8f088970fc611446a68cdb067a349c2308d2f18460784053817706e603ac0b3819c818f163c1c740bfac7a031c05f80d303d6322c1e8837917f50f462338cc303da2dfc0f19389108e22743c483d11bde14421e8cbfb27262584660439d814203da0f5c46903da02fc06983d103d61e241ce8847113a123c2c185dd2162353a2c1c0bf07a2123c06981ed08d20e74423889d03d61e24288844b216236c2247c469017e034c1e885e7091e160a2f3c46907a2034c05f8c2303da0e740f587890bb90e7619f839d17c51776423889d0a1a4e4c3a6458383da160c1bd96ae8b070cfc5f1448f8896313a234c48f08d2039c491857b0a31123e23480bf018e0e5c0f68c3b192d11a60f680bf018e0e5c33b445f819e03e21e8c467017e07b41acc33f17bd048e018846913d5) (q (ReplayFast.packedGroup 6 0x446c02e8553075604143eb88ad006a115476089ab049604ac008800f020203fc84f81db0b0215042e1820d0b0a4b843f787790dae15dc19583d301864cc421c86f507f50cae22a943b0941083602e851d0cce544c1ea84a1018622143ef4193a2760f9c1f6913711ee1b744b041059f2600d44298193020a20ec94a812d0256040c8768303227643fc0cb8199032a44d420d8fe68327214c3fd8f9320b2064c443846e832739f4887410590a61ee47c98035020a44ec0c981979c96443a082c8530f72021c3398567020a065c23886ed03a71aacabd860d0875065e7c9819387da0f9c89b89b5223504167c98035023a44d4082819703260efc887419387da23dc5fd41058ace4b34937927121fe44e414983030e4606644778384810f021c08281d3226e44ec82c85551f260ec4229910f0fee1e845dd819283a70414043913322760fb4887847f0263416496593e2820b021c89d8105202e04c4899910f08fe046489b8f93007219a41f5911b1c964f04426885701f61ef44d69743068d04c68998087227619a47c983ed226e0f9c88d81d32272106487f93af0261074e87f83e722360fb489b9133010e44ec3348f930e3e04c62a386dd0b762eea082c087020a0fb41954105942a021e8998f93020a04c41839017090211f4887913507da106c20c840d11ee0f9c7f39139224e1c8488d808708ae2d1c4329740826344cc9658131202e074c1f6932e83a73e4c82c8037259644dc1d8910f07ce446c18290ed11264f7426c880482633e4c82c8037259604740b3813107da44dc31287fd0f7655dc0c94105820a44cc7c992cb11ee092c18386ed07da427c80b910f02ce0c0c121856725ba0c1c80b90ed0cda378c18997ab03a504168998f93020a405c24683ed226e0f9c88d830720b2099401b854b09a60c1466290ed100a083426cc33d1ced134e7c980370da64f72246d10f27c60c1c82c4471a21e44dc08c83b0820b44cc0828f93006a059c09687d50f6a11c489b85432aee064c887447187d60c6618c8f9288df0fb489b43b1a2ce4cb2172c2e506970c1c89d42e58072392c426880105ca0c541a3c30121d90b9689b857907d6446a08cc3470b1e0fbc0fe910f0232405c02683072276121423f91352266063e252810f08e2134c870918921da44ec2c782e5213e460c4a6869b101252fc25b41198b1e0fbc7c9910f0916120489d9133177a046447b90ed0692063c18a909e868f443c7c980390b1e23dc8878347202e4f8c82c834b22760c0c87681030a863e4a1a5c6dd08d10d1e887854907864f8c4299059115a0c0418390ed227619ac702432ba276443c8998481020a26ac7c942e3a26e21548878e4d1f25032e1218f93006a059c065826520b20b8c88785570ffa1eec1f58319aaee446a171cfab01973e4c195909f21da090c12c91370692032c0b3803502060c6409483e7223626d43d987b901f620bc171834706de43fa18cc7d50f6a26d40c9c3e72235032e121832b213e09641a490ed062e0c6408181fb04860f9c1dd91371f26059c01a8ec1023a1c8488d83ad136a01743d987b90f361e743eb882f1e5a04b409480cb02ea064c23e9135083610347f38087224d064e2508883111221f43f481dd03260d2c36e848c869344dc7c9816721da040c08e910f0a92150c99284812dfe44ec8998673031e0c4c0c88725223506468c184a52a9255e4222418fa1da040c887854302ce43fc24380351d82015c09487d710a6393202bc167006a040c0c8818f032a015c3d987b901f620bc17183491e1e0d1a02bc07b00fa015c02c87ec865743b40818243062a3e4c01a816700b61f4cc0f42ada1824b240e04283ad861a8471e87350e5e1cec30885ff0036240c2a083b121ce486c0e889050d960bf406e840f082e0ff4360838f08de0a0c1d985dd18b90a0e00d83071e624d44997420987c60ec20e8c72f13610546a02830c8133571439d85ff0c22182c04c81d102a213bc04641d18c2217fc399801b0e72026462985390c16571439d8209274e0cac04682ef03a1082630885ff0e66006c39c80990c2e1cec36a8541022a461c177830c82a316fc3a940998132500420c841f082613ec30586110bfe185cae2801b0e721ccc39d84e50e2a0544365846f050608242fe86e125a9082600d82ad1d31054604c8419083e13ec39d871502a23f9c89d910f1d2a44ccb3b8891096253a20a8c0990962185c30d87690132500420c841309f6182cae2801b0e721ccc39d84e50bc6082426c82fd1202192c121867904b61bbc4ec83eb088605442e74679a606431c3708445149258b226cc4d90cf2098c3b3c3ef23ae552233cc6d3245a291c41044d984860d041c784d90bf9082604c94010826182c30885ff2b8a006c39c87330e7619e48c882091686090c26c838e8cf30264209860b0c2e571439c87330cf108268c88b43088a29241048263241a48b233cd401096a2d0c2228a4904120fac33c46ef8602419a33cc4430dde3a7c0e28c4a8c9712d43b24595acee250204cd6c309f6182c30885ff0c2e571400d87390e6613942f1859503e629342c782fd10d615049a186790c3602643b38a4f0f0e14349b3864a949f495c536867c949b182c30885ff2b8a006c39d9191011921aeae2860b0e7621aa04cc5ff0c2e571439d902b2b9e0bcc04c95ed0616) (ReplayFast.packedGroup 6 0x7b447084c5ac4e3f6c36686c90989144626c82fd1bf2333c60081df0aea13943009391197a112cb9185110bc622844ad88491ce232d22bac2fd199e30040ef857515f24834053928d1296225c44d8cb50fc64784a0080ed170606c4b588cc48aeb0bf46fc8ccf1802077c41c88491ce250bc65a44d99802331427a8ca705fa333c26c8af9251a228442496c3196a0dbc9c144d9998a329c60081ed285e2e0c9878cb488e3114400842fd9802331427a84712a020bf465a40eb8d9a03aa238c4710f1e30044e58b832f5632d4662930f194e258c384890b0d5223847ed827f18a5134e2338af9089a483c65e447188ce2be46008c7f014e077c9f58cbd089a50fc8f0889b08e218042854493a41a00421a5ccbd0f2e0d2a17ec78b070e119c57c81e90c1611c4666849305fa143c44a889b114249ac8f093eb197a030ca1f92ad014230040bc837906de1fa463f8ca702ca1c244b18b8309b23594955943509a5136618383050576238c269c2671322323217ec60b0f1e119c57c89cb089a32f442f862f25763aac17e858318020ffc1bc836f0bc231fc13f8ca689271e3c2338af924a611341a58cbc891b0df496a44718c1613ec383874288df334c65a8c0106fa2a2496a445fac7a2be2224c3110632582221cce6906fa51041aa443186fe077c27b85ed11761d449d243d388be03da1dfc0a129550ec63c88f07289a1cfa1d6c0e72cbd0eae4819754870b47c41c74381812258ca1a5c62f25461ba21a4c7cd25190d1e633834316d90cae33b978d192d0c66023804d0565045608a892c862b38e44748c9e85cb10ac8be842485c716947eb425d80d6058a106c01b16f500fe01f8e6d1ed600cc7e841fb8846109404c84fc83ab19cc6d541d38f1a261c4be4197a4d620c449341938dca1bac37f418f8526550204dd4ef013607520b1c4af07c904c6376976a825b06fc22581ac823713dc0b141198f0a1e0468241058efe4fb48b6410198ae47c41c7915c81a348d4b6b8446819715d488240c5a436110c3398675023501de20d840d1095015e36381251581004603b83ed221e004402b974920b101de02b82650021015e062830700ae032c1f5813100ed032e02b910f018a0c1c89d80111f26446c0658259213e10c41a340cb818a0c1c89d8057221e3e4c0088243226e034436e88c080af015c0628307227643fc7c983ed07ce106c20c840d226e446c7f39139224e15145dd85c5117a0e02062c0c5010e405c00880cb08e6129488d84971f26059c01a824306321ecc390879d04b2491484f40c59f26021c80b8011019611cc252911b00ba059c82c80c5126a443a062cfab0021015e062808707da0f9c02b90170022090c3908101019503160628057202e00441218f93221e5bfc08c913704b24c6c84f40c593d2004202bc01100ae099402b9137010e043c7c9811907ce446c183913b0a8e031495b86650dba2eec45a88ad0e8e1a4a062c3072276151c08c83e722363e4c24b8aa280af00442de91350b7e16dc0cb828b0696427c1f6910f0022163c1218f93090a0b92008c0870022015c1f583ed221e063c0969135090a44ec18386ed2ae6041482c92cb092e031484f412d80ae063c0c9812d032f0fb4965932e8327021c02b83ed031e064c89d810f221e0fac88d8f9303f619ec33f90ed032e12bc2dc84b50a3243849a7843103a6427cb4c91f11e1a0ae20cbc1fb00ae065c3b241fba272063c02b83ed221e021c7c992b925923a0425884b9224e4d3c50684491fcd065e0cb81d3831e015c1f6910f1f26021c1f5911b00ba41648b2934f02be24d20cbc08708ce063c02b83ed2d32001c0f58a9b0571064e33986ed0ab65dac0828726831f015c1f6910f0022021c80b96ff091644ec33986ed0ab6074a062d11b0dbe443a02bc057018a3e4c89b9059110e1ff41f382e2818b015c89b83e70231015e06291371f26063c12b8056831f405c008913b03264d1202bc0c51f2644dc88d9017006a021c760872102ce26d424b87b92b3611cc3eb80fd21da04a487f819503323f9c89a805708360c541a4909e818b44dc008808708aa3e4c08e810f018a41648b380370a960ec488783e72236063c89d84932b3621fc24b88990fd6552c7fd418f8dba4f72062d137060e44ec2a38011010e3e4c098911b018a2a8c08090ec826344ec02681fd226e021c1f3910f090a063c89a40c5860e44ec33581fb226e1b7447b8547009a021c0878f93223603441d68aa3177651cc24b88b5115a1a4c87f93af0e3e438489c912728d6173486640118022405c098913700ee065c1f3830701a244ec18088f70dba031433590ec832f004480b813100ee013c89b8087021e41640cb913b2b3612c409b41978a96021c7c984530dba1fec3fb88ad0f42542c5dd90ed2312446a03bc077226d04c67c98011202e0fb4887803902620c1c89d8301025a43fc87691390e3e1e92098c131221d04b6b4c92cd04b900467c98167002104162c081ff0ce65dac939855b2ef6181497e407782321722008c0871f2600d408287d7002204b408190ed08e64b2c2588b7e802304143eb8f93006a0044181812d020643b2008cf93006a44ec08e8193032e215c3de884d10b21e7408c91370aba21540fe83eb22360c6402e801100ed040624b84728023021c89d910f264a43b433f8f9307d6))) (q (ReplayFast.packedGroup 6 0x14aca0c805f05824b34a2d94cb13ca18dc1f58e9e83df119cb1e86ed1be106263768e5307a1061e56d84eb1691051e0a386d301de141c25b41479a3e2564041814709ea34420a3cd050a0e345c0c392d481df020c68881ed161a07a428381891a4252b40778c5713ea27cc0a38d1b07fa189cbb88cf6831307b40778c570036020c0a38d1b09f60ff472e8a4903120f240d9c5bb0845051e68881ed01de315c586844d03d2139c0bc85071a2e115c27a90af0d6648445018899112a0f34442926b111652f425084c903de33740d988f3124503be04180ef1a4250042838d17030e22c2077c1ed161a076c688815f0a0e345c4fa89f309f2398c44c889b110a47842d38d1f0d661a3425192e7036605140a3897301de029405182573041169e73188a1109239a46ef8d048947141c68b8d110a7e346c27c81ed161a076c359868d25ce128c25089950b1e0f3422a8cf729ba4f4420683ee872b0e5487345078a0e12c45c945078b5e3414283833519d5141e2d38d21010616bc6828e691086231c4208831108e1f94688951f0a0d16be68880830b4e348427b81d91cfe049444b87e325fe33dc2308ceb067a12bc68f45a78106169cb618d048b4f3444987833519ee547c67545078106348427c8d050efe321c0ee8cf70dee4bfc735873d0e51061e6828a6d190e061ca328ceb066a0cdc5c984e7896a347a0c3c01b038607140c581871a36141c5c98d65096a3cc468f8d1106820cdc2738c7d19d60f34484450786860cd468f980519d5130e24a85d300fe130c03483ee8987103c24ac44100fe12542b08dc8892b01fc00d849512020fba24ac5271af6026456c446d8ac61bfa1cecfc1012a359c7709278834b39a49a3939c833f0ff4bd2411f89ca067c1ce84fb034a028408f80f715c9047e0d280a11902020c0ef8451252631f41fe81b52792603431783cd07b231e408f88991142221442493cb1cd231bc639879713f6262c95d83e91d990696640808303be06945728451252631f41fe980d079a0f6463c811f1132225c45088850fc621249e593e51cd231bc638846118e506966408c770106038c23381ed11aa3dd40928e7f07fa035444b938d0fc6069425b94d713dd0e760cf84e5073a31cc92984fb13dd0e760cf84fb0739100e473946905910e7663b819f073a53b45b9439d8106320473188970fc6226444281df134613940af812525fe31c423087130316514cbb991dd18de0bc42578f0118f2100c20693cb12ca141a0cfc08309ca31ec0cf8ae511aa31dc2338c7d0f0e05e497188970fc60e74b58419f833e11c463e43a388a20e8c0d98938840307bc3a7894e833f13f4272860b033e31cc96a8c7301060dbc63889130e123d1c3ae8a350d061ab407a882b0b1e29020cfc4fd0c161e3c04181df134613940cf9293257618bc2c7868b123603d410086ad25ce1a0c525419f810613f463b860b18f6077c272819f092a54045b9850b112a222c0f78c7908da03d42d389130985169e36791508987182c3c782a104021c0c39885a713460b8a236c6c30b5e11b224ac60103be1d2438084c30a1e31c444c8f0710fe57420cfc6010c161e3c0ef89a3033e0284302850f11d6226444a86f30ea221fc445873f1cf21a0c63c8ebb092a31d41dd862f0cb210941ff86ca8c0b077c3a48c5924b5067e0bc81df2416067c3a487e08c030494a008b728bb713dc97480a727c9173e7e48ff109163f822e6d14d12f240722e4d2b708e642422ddc1ed0372070c4de8d6487ef0bac35c966307ee011c4ee979911f516160ad84ef096d15e634b838e86c30d841314401880210922bbc9b52566569a2a1c2a70f5d01d60198167032a01d43dc87b70fae1f0c4d7437199ae33841b88cd88287150c2bb804908ce19749f887e70cc2050c3c78e550176023c20f8369080a18dc3a691028a8715dcaff862d0eb615dc0248467000e006c05d85790ace0c0c40a8915074219cc4c4910121d2403c88290f9020e12042a18f8a8af3119cb0587630c625764024808f06d21d6c2bb80070c7e0e8431b900f220a442487c91610dba010c41190248aef16f47064045807201147b24575afe230aa075c0eb1e25082639a82088a2318bc42d44c18eb2130226cc01527f10b3e2de82ce89a71e047aa424f849e2482249c54717750bde01382f68517157414541138396044a011c021004512362ed8540844b07fc112446f8036231216ec54905b902b614e80ac83f35db40fc445f803623921dac55b076910c63868a288697072c38541138376044a194c9552aa50bf6175832885db0bb494e41b587fa47c207ac0f5091904464bf8e63036225a444b40f585fa334c600845f01ea333c2338af918fe029ca50834a81eb0bf46698c0108be31fc1bf877d1512077c21885ed241a112c0f88cbd01ea497c06a886d1962323405080b5036a4ca46538ccd11a60ff46f38a490221117e60082fd19a62a242378ca70926333c22f86f702ee0ddc9c08e3308a202842f18b6f2491124e2468c0108de329c17e8cd3052627344e4863f0f2e183c269982a891b32d417e8a8919a61234600446f85fa2a246698c0108de123465a446f9392273417e8a89052611bc646963d15f20d24667941d0372272c03f957f11ae573c446446f85fa4ee423742fd85fa13642498cce89b3144463f84d9285e) (q (ReplayFast.packedGroup 6 0x4a400680fd05da02a2152c7bd0ffe1f6c0958481008604a400680fd03de02a41dd82a485db11740fa42018fb604ac24087ff0402416a152c2a5055b3e9c0fac55703e90a9604a81d08403155c1288f9481531f6c09580a90916418c3ff87db0256122c2ab82511f3902a63ed812b023a0eec85981ef00861f6c094800f02561f243de84732cee129405492cd04020aac152854f0972122c021811d0776133c86b913110c654f2152c11d2c19080624583bb1c1a04747ce9125136a1732054c11d0776173c2458043272a02a20f7c1ef0ffe090c2ab80430fb604a407e800d025612045e187bd04020a940fac04300f63dcc7b785492b362ef424b81f51ed90a963de87db0256010c5e181790252003412181ef040203f4240856700f60c0c7cf8fa12b365f84257829789f654da100c4810916010c87b820100f63eea100c04308e6125c252807b1f8a3ebc2a481f58ae60f5c3ce884d2fa907be3ff82430aae010c3ed812901fa0034095848109162f0c3de807b03de3e740fa83031f3d07d612c85bf0b6e566ca9b84b126da5b0c1b541ef8b5a16fc2db83bb1eee3dbc7b395372fc25d94ae14179890e04aa03fc5bd00be006c03f85ad0b7e37c42ff84f082eb2d9476f8b5a823702ec3ad80b30eb2053400d82ed0eb21e3c05986170f1a046c008801b2c4e23ec48382b503de2bbcab685251465046e0a6891d05160fbc1818cf28027004c0a382ad054a2e04661820115ee2ffc73f837f24ca0ef2009cbff055a0a945c0801306fa0ddc6598ca508c23264027c33d12b203d2009c2ad198613e41528b81024a0a4c1008af703c227144e0801b201e3c84b0f81791cfe0f7c44c8897194a1f743f1846106aa5584b60811b193205c40ba8173014a332c0b4833d28c6573cbb9806f002603d44b28a09060207d442b804f20de39348344179854a2e0466182ad19660f84652843902f20a5a1f0c2ad054a2e046618cb302ee10e21dec4f9014e5582156c2ad196633445ff82a51702330c987930b194a31f42629256855b5b0c66842a597fe330c1008af7138a27040ed82a501ea0ab465284f5179e225c3f185db19a2500485b8cb2855b0ef41568cd0877b50046598cc3054a4c2c63e80eb24590a961de8cc9198613d41f08ddf2c2232cc64c931311322214017898d19961154152818b0cc633421f0cca51986080457b89c513820f7c668940119664c2c4338c7c87bf076c85892650bb50ef61568cd1280212cc91682ad19a250046598cc3261631f407590b719490ab6a7682a5853632ca140c4e90501044627b811084030804a658cb285370df4b28420199860e5c5b381ed0f16495c5ff930f25c6329444c88952a3e22144458cc916ce0e5c0f6930f0402329414bcccb12be495a138d6d31f31094e65c83411b5d09265a68b2f06822bc2123c297048e4b4c74d82491a260a6c0f68aa904a6029c62e4253852e0924689824725a616f462e82532bce2f1a129c1433071092614b93b525a6091e14d81ed08e22aa2119c5270a5e1e3453a8099139d07ee35f868083df005400f82331239076629285350ba6486a0e8c55b087606220dfc2a109e1064e3228010827f3fc4153910881e7094c01b86db048e0ef43fa833d2cad017eb1e805f01e6119c07b841d07de02c405a8417027e14ac6bd82650ac6578492088f904c6285c6fd92ce827f03cc233805f0bc606fc3b087570ec65bc42368561027e1394209841f0dfa07ec389819324c218dc76d92d50d31064e2728a3d023e32ec1529077089610ca09fc46701e606fcb7885610ec21d5c236813f1be235ec02f85e30326017c23380f3037e5bc42b083ef027e07b425b83e1153214acbab8423016a13720dfc13f08ce03cc2958d7b00be06fc2b083ef2b8a07440ec8417016a50e41f08a8083b3017c0f692311532137a0e8d5c500be06fc2b0856301e6119c09f8df11af6178c0c9d757032506fe09f846701e614ac6bd96fb0c32174c71481d12be206fa0e8c05f07de074426d943883a3017c0f6841f24622a6412441bf80be38a423380f30c32174c09f8df11af6178cae2819383da119c21180a1055a02fc15f8a3d03b203d209fc0f308ce04fc0c980f7259a06b60f680f7016a58220c9c9f700be227c23380f30a5635ec30c85d32482017c2578878827f157c0c940f381e6006c3c685ff0c22017c2339191027e1b8c27f889e81e750bcae281ed096e59342ff86110bc6006c0e894072f7607bc07983df0a8220dc2e881ed08ce06fcb9181ac83df006c0f6805f153207bc1e484c883df017c0f68a9903de59da079c5ff0c22017c1f789d3083a03ca0e8c5ff0c22006c23386e30e6a07420ecccc317f6331c5bf8cc118ee1e040ec979083df119c2b0841d081e106491884ba83a307b42bd86cb096d017e0f7857b0ab2017c2d485190ec21ada02fc1ef08ce017c3ac87610eea0744350801b0c0507460f7805f2b8a09c202fc4a103de15ec0f681d1094616b447c805f04b20904790831080bf128c0f7857b03a2128402f81ed07d612dc0f695e504b612b410989d70993597418644a383de1284a1781ed11c112860f7846709425e3c95f89110a720cba250c1ef0ab212843ac95db0bfe244448744a18b5a12840f795c50ab2006c7fa44a183de15ec0e8801b0a7107be07b81ed016a07bcb0484672c7a) (ReplayFast.packedGroup 6 0x5e3c0e883d10eca4b74bc980ef00be0eac21080b50162102c72981ed02361c1c25b96530245044608880f6823707b425b801b02b10446376855b07d60fb42d695fb016202d40f68111022b54dc25b8dfd0a410446afd81ed08ce50bc2bd84f12eaa5d9425b976f025a0042077c46707da074402f842a81b73cc44ec40d18ab21404aeb80d10aba149c29282bd056a2f24ab6930d01b60c4418c88fa81a358f42ae85592d2e07fc292852708d648d49d1801523f60af42c080d1239a046a068c70905f1033691c820e817f12bcbb84029819a370c05f801300520d145ef4029a9da00a46e28c5b032e3662014c0cd01a2500401440d1817e004c5ef833f03cd033607780bf00260cfc25a8bde817f04446e28c5b017e2d2c0688147014e07546cc810b1b7a033400d86a50b7e074c248411198b61c540cf81e6819b316c0688147022a0dfc06684f725aa06cc6cc40cd81a2370c08a8c5b028e0dfc05f8b4b09ee0444066812b1b321f8c42187f0822b370c62d80bf169603440a380a703b6371409894011b320de43c29703108e1f943e78115287e36f46d68e5d02e20d6c0ce41319b8a5b0c0d78d9881a303440f340ef92b23662068c20101de0e5c62d80bf1696006c5ef8a8d03ea1b1409881f702f2360c2d5836f02ee07746e2878d0d4a08cc06882f8840312d4077411598b613ac08a40298052091a0f7c0c12889079e6cc81d583aa25646e141d58da65b0ca768dc518b606ce6e180bf16962f7c5498a9507be360c230833d1add06be6e1834317bd067e6e281978efa02fc5a5837d032e211cb81419789ee045644e9312819b316c6ef811509ca13dc2758dc5019a36f208ac147032e377c6e181150255065e1bf94011b8904ae05f8b4b014e4dcc6c18b6b03b62cfc6da81af02e236f438984b107fa36ec27186b326b62f3a08ac7e3112e02fc5a581db1bbe2f3c6e140ef817e07ba066c0bf16d6370c06684b107fa51d44428dbb2d423d62066cdc30f06226405f8b4b019a0ff4afc8dac819b13ec6e18899017e2d2c0f480ef17be48545b584452eee00946dd80c102820332077c64f09f63d643838dc30f06226405f8b4b003657e46d684b1291629240ea8a8112fa0f2430b81b2819b13ec327938f02e2360c1c487de817f04acb1e814703da2f7c6cc81e318b602fc6e28a3b108e227485840bf9b32051c62d8379022a02fc38384fb080a4e0c420926b032e36b48198d83019a03ba0cbc57b11a504560a38d991b7a316c1bc96a681df02fc15f814701de29c450240ef832e3662066c0cd2c2e03ba066c11502563664066819789ca13ec51592d4819b0a4c0958d99017e067c6d680cd271e316c5368d832706065c420412b83e2017c1e98115ac7a3442077c0ef18b65ddc6d6805f022a371405f82bf2c7a051c75289671b050456383880e81df36640f68bdf095e079a014c1150052004c07783588053006c0148bdf0256079e1a18dc282571e3435285a301a202643a04115ad863662077d40102563662014d4011b3207b45a581e7022a12d40778dc30f0a316c10083791b064754014884111da00940608196822b25d4a008d9903da006c10881150b4607ba100c4611b3251940f680eb169603bc05383790b763f7a0fac0c1018600943048dac82f325646cc8b4b004a03041cb81e7003607bc62d81f51b8a0df40bc8e69151a210436281f71b061bdc0bb947883eb0b5c52941799696009406081ef03ea35bc10881791b060984734884124d600946b7821d058a12cc1338dbb2886052421b8dbc83eb2d2cb8b97191876080401241ef98b60e5c6e1802925a60d0c3c28bdf11da053c5a5802503ea371410092eb05fa0b7c0f742019b8a39a4420926b018225d4108821d045a0b141338dc52b7a006c76c8d831bb60b7cbd9892f1e6202cc15d41f584220304ade897503ce006c075892d1b060dbc0bb9703108e21043f2926b04c2087416282cb04ce1d4415d9479014250b42728b3c83df376c6c141dd83ce1bdc35894791081039e8f480e682f339a442081dd070e376c0bb83170f5504c600d833f0686004c6e188ed28de571c13d89288257004c25a970882532b3c27b8afa81a31c1438189291459031e10e80c680c708e403180d081fb06e40fc40a98fb604ac0218bc30152120487787bd0ffe010c3ed8bc302f204ac2408129001a03f40f780a9091643dc87886732b3608042538297054a55ec0fa81d102620a84156c01b05c507d60fa86351ed2266c81d42a58dda0ab214bc7db0256010c09480fd09162f0c05490f703de05e487886732fc213445de959b094e0a5c1dd83ee852f0ef40984201afc2566c2578567052d02a60f780430fb604a407e800d025612040bc87ff0f7a0474054820105da0d54152830307ae0e0a152c30305490f5e33a959b2fc2129c38390e3077b1bb42ad8a6125b90e0e2ab807b1ee10d5633a848102620c0c87181f485db0804054867500861f6c09480fd001a04ac24081790ffe1ef417681310606328c0fa42ed80861f6c09480fd015204743ff812b02f2120410081ef06060a9441e82ed07222d6a176ca31069a566c9b6871528be0e0c1c89006854b3ee47ff82510aad08060548303015219d40f780430fb604a407e82012b365f8425384d1054a0bb40e881310ab62982176c7bd0ffe1f6c09584810086))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc20c841d16d6315c56f8307011a5004363930b0bf904360d98977003604344fc8209050606fa086c10d061506fe1309180821b006c0df83c9021a2e7c0d985ff003615848c8808d280209940c641bf8832107420781bf10122b7a0dfc1b3081e15842ff801b13b206fc297869111fa02320dfc9d9003615049e48ac1037e09942fe833f15dd06fe0de928e8367107420c89770ac257842078bf9083225dc5b58b4518ae1b1c1bf97c4835f07f42b1891f0922186209ed4bd00c504ee09d813d0f4d00b69758ec50059067e9a48944833b18ecb4341978c265b3a0c4d14b1f36429c1279116826f0cd469541198f1204646834109826e597408484b6820f041c3b5417984ca03d20acc551041d055637c883e8263395471d4123803618544fc82828063256414583a129da0e7ca658a590eb21d5c3ad81b9037a00c418083670246001c2ae801b011a3b8c0088c57088e47641ca83d90ddd048eb0f828880630e7c0de81bb03720e843ab895905162964a65801b061a048c178836905e642d40989793050e084c018806d07d22a72098c55d08d63adc2a04123861a256414583a10eb20e7c0dd832f14b205544ac828b07421d641cf81bb065e0c340988213037a1d6c52c94cb2d8653b40ac82ff1af6048c06b880907d600445358e9e82473b8c0a3801b0b1e0fac513929d024505664ac828b07421d641cf81bb065e0c340de8a59299653b42ae801b0b1e0bd479f808d1dc6051c1f58a2721ce048ea6a812315fe059c18d41318aba1d949bb821a82473e8c7b18fb50a863d6a08dc3eb05a504560918aee82271c1cbb34111828e112c6d18fc3095103be7138caa81b71884060807f88a21f42022cb752f462ad2010cd6b0666364200ec249089a0562004c0450ab6006c00483eb003a008435083ed00fe036c0778ecd0df203c415a40ab801602aa077c0db008a156c077801b00120fac00e80210d420fb403f8111022603c4159411381de002403f83eb07da00742ad801b00421a8402280db056a044641f8ecc81b70114376855b003600241f5801d00421a8471540458ab603bc00d800907d6007401086a11c7a0fb403f8211042602ec76640218f8a11aa00ec01d0012008403f80d2803b036c022801d07d6006c376855b1bfa0e7ca7681bb01c3274c25b40dbad86011206bc0932ea1011607780090b7a00442fe86c718ae4c2c5b5402187da002403f85bd048603bc02280d712a21094048975101b6002403f83ed008a035c4a8842500421bb44128dfd0e6e0e8206bc00900fe035c07894aa81af0a4c0228021001216b41f6807f0b7a090c00d855b0e2a1cdc24682110b8616249b5404580120fb403f8045084a035c07082ab04b50386010800900fe0fb402284250dda156c07086ab1bfa489c70140e1801201fc1f68045084a03bc04897510b7a090cb6180db80221b8486340d7801201fc1f68045084a00842de80ef00361bb41458f0d044e03c439b83b507c65f8c14294811e7e5fba022c021001216b41f5855b25a2105433a8a91004708441594021803a0fb400483eb00fe006c2ad81110856108429a86710cea024406b915b0816137c05c81c3038a572c4c1401d87da156c00e8673001201fc01080230222034a011c55b0ce60074004807f082a16b48bd40218ab61bb4a9b801d0ce60024108811307d601fc077801b24361094210873709f65c0423584b107425f84bf181f30042045c070401d8ce61bb42ad9537001203bc00d801d07da3cfcbf0976508d500762ad86ed2a6e19cc004807f00360074b8084a707da109421587370bae11aa00ec00900fe13ec1f6842a8013002433986ed0ab654dc1f583ed0046006c00e921b13b60ff42ca401d8ab61bb4004953701de006c18f83ed00462a6c048860d03a2574cbc98421285a065a004c3eb07da008c07786ed0ab600240e883d12ba61d94bc9857d008a1084215809d01ae036c05c81970842006ca5e83fd072a276c06e8a430e12007206dc0090311035e169859e808b1bb4bc9801b063e25dc034400980361bb42d28009063e25dc45586570bf6160a004c5a501de006c06d853507da19d42ea85830f1e19bc04a8bbf0c9207ac1f580230dda156c341858f008a49c4215842509ca02742058a912ee6085c20385210236177c5fa8c3f00120cec6b0882a808b036c2d280ef003614d41f686750baa160c3c7866f012a2efc32481eb07d6008c3768045023600441ae8055096e3ae4194404581b603bc1f686750cde02545df864903d6008c37680452a824894965829304a204c493e8f95290212047b0404581b6169400d853507da19d42ea85830f1e19bc04a8bbf0ada07ac1f580230dda156c0228313047e035c00a811500aa310434d8e2a808b19d4827905b20c20114ba192db2511046e7ea95bd1041036e2ad88152ef6197a011c0230dda156c3558e09031219c4337828d0235008e00d86ed063e008c2be89e707a1008e00d817901de006c376831f0ab60744ae987652f2610842158093032e0e5401181bd251e072c00d86ed063e0744210842b01265e4c2ad92dd2562036c470419788162914008818d87262bba0bcc5a5037d05661298d8c82632684a2b412b8d3604cc0c6411b8a5e02542ea811a82472b041a28b428237279c16c41118b5a2a5a077c46707d61bb42ad811107da) (q (ReplayFast.packedGroup 6 0x18c43a94cb003658f408880b50162241c02f91070352096419397d9238d06a67c58063048642643e083ed21f10676031801b03da03dc1328263042608b40ce80b11bf612da0cec063042603dc0c4c0b1171105fe09e8063299658f400881ed08ce08e4096805f0b7e05fc10080f72396028401484f50c464dfc984962282ff04f403194cb0022119c0f6812d0b7e017c0c4817f07de12bc07b91cb0822106c014977118ca440a0c4c0632996004423381ed00c204b20bfc0630b165524132945b129104f6a65963d03da18dc09e818902fe4af4531418980c6532cb1e863703da06240d681d50ed206a4500819d05d625441b241ad80c6532cb1e81ed132e23d41a184670c4618dcb26801b0ec21d8c38981a90f460fc4286889511161ea407b9745016a241c4df4189827a018ca65963d0c6e006c0c487610eae1c4455786f107b626120c4c063031216d49414189ac7a532c31b81ad027a06240d4900b2c7a116a0d6d63d0a6a573c17981b924be3bd20c4c01b00c658f43b1843d0c6618ec8f48ef505e6490209ec063299658f431b801b03da04f4baa82d30ed21d8c81581d523d20eaa09ec13d00c6532cb1e8637002207b423383ef001216fc0968a6304b2605209ed4cb2c7a18dc09e96552eaa0b4c20887631cc904f6b1e94cb0c6e07b41e3813d05d605fe11c820106fe08240d7413d80c6532cb1e8637003603dca2d95cf06ce0fd43b1871115565f22090d63d0022119c61b40f98b7e018eb1e806303fa018c00481ac81df414c067c2511f19018e07b80cf00c603540bf83ef07b207b4a6b84b680c7018c02f80cf03e258f4008846707a63dd2067c05f08ce018cb1e801102423dd406780f92c7a0044233806302423dd402f80b5002607b40dd8271192a03bcbc68def2d663bb42ec81670c8a4072077c467002600440f680f5089603bc5be412183da03540bf83ef07b212dc06a817f07de0f741ed805f01f202c405a963d024208f411f8b57291a1b1417b412183761b4c2338063002658f400881ed01c606240908d010c8a28dc869829d2209018eb1e801108ce0e3c031814703fe476c09e84a9067208920ffc2872c7a0e3c0ff94d71876069c78d8636850f018c1c7963d03da3a74930923517ba1172031c063034f441412b8f8a80c70e3c14694d700c630ec61a95e53009018e0ff91db00c60a1c0d3428d852e532c146429783da50bc470817506e613b4175892a851b58f40f684671d3a23d486e8175132e49744a942898aba1702143c33f066600440f68bb106f50a16bc7979325ba4ac2135c21905164ac2129c23f0d9e23ea0e4ce27039103be1a180ee81c31594a9b8dfd01c1093e2e2884d10a2216445f83fb0f963a3a124c1b30025091628d8edc837f006c001885f037e3aaa120d1170e3e4462088c01108ce044211cc01108ce051c11284a9066a368a031d4bd00c62a2cbaa4233a296453438e9144834f07b40088467192a23441bd8339034d08962258ce684130824008846708964c2c01442098022119c2258da6840300440f688c3089606bc6218efb189d07f62ae95f083eb0ffc92041e7ab4a3cda086c00300be04320eec1671c690086556802106760d046ae41d58c6e265cb1289bf2a51074e00193b283a3000c91f417582ea313413541bf801206ce001865c82c71bdc1fc415b94c608b400d84ca812f006c278408780be000c086801080a7084c48340038bf6183c00186550cae006c1718053055e002418540538b7a5a643b9400382c6183c2fd86070fce014c001839d012a0fbc5ed91db16a6021a001c60f00a6050c0b185fb0c0e006c00184b104c60fbc2c5854102b61d9caa484130426025a0adc5fb0c0e13ba001c1630bf6181c04a83ef0b1601ac001815a80a706fca098053037e5f3c0b1860f012a359c2c5806b23b606cc258962f02da4f1493a8245064a52320d9c5fb0c0e06fc0b187e71ace2f6c0434053837e1f9c0b185fb0c0e006c0e881b3012a359c029858b00d6476c5ed8541063a009c288962f010d06ce0df858d02c606ca0e8d413037f0fbc0b1c3ed1b1606fc0b183ed083a1064307860b1f8200441f3874d0a0906fe20c860f081e4e3c1f687e7080a138425f81b9083a183c305840f0c7e50741f38637064200420b1c5bd04c6056c20c860b0e9a540425884b50792183c2de85fb0c0e1f9c74d84ef12ba058c1128ef482c73824239830108f6091a0adc5bd02b6106404383ee82b73a6c109860f028616f413185fb0c0e006c0b183ef0b1601ac2a080970482056c18e9659004e507a04bc06b084616f43f3801b08624aa4a4693631306460c04b880c82c716f43078e9b0286084cbd597cf0bf6181c1f381090b0a351a001c3eb003615040018162810f17ec303801b012a162c2a0806b096e12ac0df84b707b20fac54c80950bf6181c23381d1044e4cfc194808683a302540ad954883670fac3078417028606cc25b84ab04ca17ec303801b012a162c2a0806b037f0d7c177823e83670fac04a806b0b1658bc37c89d92eb506be6c98d6d066a2f62086c3ed036606bc086826508ba2bba086c10d036617fc20c897700363f04a03962b09e106be4bb840f02460f9c24a410d879206cc2ff8977081e006c2b0810d1f8206bc2228a492792202406c8541038a06f418e8360835f06cc2ff8977021a) (ReplayFast.packedGroup 6 0x75427792d506da048c0bd81c105ca3e1cb89813083ab0ff472e97771eb20614acd82e4830f02640018c490246000c04382e5095e12c41a3410b814e000c2028010814f5b0c4bb80a70022055420b80a10132021c11d800302164c2c86081d50955042e00185e300520fe4228823f088a042c012821305524e4410040a7ad86178c0ef800312ee08ec05380292e4602640438471041208f41bc92d508460ff40c340a783be026404380030bc613d49858feb014e5b0c0ff87872e464b8c13488950246222c21181c107e20ff422a91ed016108ee4bb831905fe000c0a3878701064b8c44a888b0bc6077cb91828d010e0264237842302aa43040eac1d5047511be27a83f107fa07d473c91ed035e115425784b107b23ae402f431992ee000c238814685cb070486094e902aa5172141d20b0362142211dc003047508fe22882088477048c6f841eb80061864af08e4e83ab000c34e872f097a0a0a0b8c00904c905b6278901c82d70f248a94157ab9e518c84a41358ce21c4484a412b871a03043f4410987da025400483eb0006011c25885b10b4a16f4257809b00220424910976f0d9e3ae4ae1839d0cfe18ac32f8797003a11bc0958a9b07b602e4b04412b83aa4582084c011000608ec3248328813706cc2de81ea808f0fb404d80470b7a02541f585a50b723c841f682e5047d02de18c88ff004e179a023c09b07d616e402380b70eb2042205bc5bd07da02542d2923f04764e8c0ab95bf114a0ab204dc5bd00ce0fb404a8581001204cc09a88a90d3602dc34d816d02d61094215809b09ae04aa05bc18b1e8e5f6a033c5bd03d616f40b683ed012a16040aa85b109fe1d6c3ac87772a0206fc05980b7008e028425a80110266133c28280672d2e43640b8801d0a025fcc26645058b7a0fb404a815503d6540414981bf016e1604008823b1e26430c280c40f263e2fd227fd23f047621c4452909489e34724008426ba13a01ea00dc01b04d5038600d80e080bf017c57f40538036014a02bc05f00ad048e02f812289df017c56e404580be011206bc05f01ad007602f801c831b017c0c6411580be04520ecc01b03b104a602f81288653017c194415580be05520c3c05f030d130e02f84c287ef006c1fb410180be0402062c01b018913b600d87c489d3006c545438180be0e02141c05f0505139e02f883e89c3006c4c444bd803612f226fc01b0c290ebe02f83ae872b006c1ca446b803611aa26ec01b13b9001e02f800689b7017c3b844d180361482267c01b1e61132e00d89d28993017c2ce44bf803627b225dc05f235512ce02f87b0895b017c5ac44ab80be17f2254c01b1501129e00d8b9e811b017c04644a380be4d42250c05f264d125602f8af48923006c94e448d80364ef2236c05f1581119e02f8f3e88b7017c81b4447803647aa21ec05f104110ee02f93188873006c314443780be30b2219c05f13e110c602f8bca883f017ca40441980be3f52207c05f2799102e02f8b44880b017c8d2433180be0cc21ffc01b18a50fee02f86c687f3017c5b543f580361b2a1f1c01b15090f8602f975087b7017c85a43d780be39221e9c05f15dd023e02f808e87a3017c52b43bd803626121dac01b12c90eae02f8c56873b006c387439380be5a0a1c3c05f2aa50e0e00d890686f7006c481436980be519a1b2c05f16850d8600d883686bf017c2fb414b8036052a05dc05f017507ce02f81f286bb017c561435b80be2b221acc05f16290d5602f8916865f017c492432780be2b92192c05f15e50c8602f8ae6863f017c574431d80be2b3a18bc05f15d90bfe02f8b0685f3017c58842f580be2ada179c05f16050bb602f8b0e85c7017c58042d980be2c9a16bc05f16550b2e02f8aea8577017c55e42af80be2b4a152c05f15f90a8602f8b128533017c58f429780be2c5a146c05f16090a1e02f8b4084d3017c596425180be2b3211ec05f167508e602f8af0845b017c5a7422580be2d32109c05f1691082602f8b2e8403017c59441ff80be2cd20fec05f156907d602f8b0a83e3017c55c41ed80be2c720d7c05f161106b602f8ac48353017c55d419d80be2b2a0c4c05f15f505fe02f8b2082fb017c56b417b80be2b5209ec05f156504b602f8ae08243017c592411180be2d5207cc05f163503de02f8abe81c7017c59840d580be2b8a066c05f167102d602f8ac68163017c5994063853203344d3405fa99602d4031805f08f20354b138189024202c206ac0b500be018c00d86c91dde035405a8063299602c40be812081ab03541ca406380be02d403194cb002207b42338a530af604b4bdd84b680c7018ca65801103da119c2df812d0af61eb205ac0f70da60444216813d00c6090c07c910501c602d400840f782f6044409e80632996006cb1e81ed23ea06a40bf825901ee516c68090c9291e27940ce86ba82ff018c121817f297a52cc863417f83da532c07b963d00be47d406a817e8353532c008805f08ce07b451f419d84d2255a0bdc11102f606260ce801b03da062483a9398833b018c00d85b7031105ee0888063003605ec2da818980c62444adf81f527bd05ee369813d0222017c2168063048600440bd910482ff32c48e3417ba396038e00880e302f6144a088c13d016205fa05ac05f239502c6031819d01ee02c43628e1d016a0622058d45b01ee))) (q (ReplayFast.packedGroup 6 0x44010854d007a083c3fb87a10ff222fc02383ed040a103404d8645103a3d3487182448137011c03e840d002200842a6803d041e1ff43e383ed1f3245147f680af0336441203ec011008e0fb4102802100fa19148ac407d80060af40a34067840a0a8ca588084808f0084023806722263e341028683085643e491e87fb115a5d64888810f2b920e4418540678042011c7c680671fc23e34008820501de082a033c0370042153420a8155221a0a4c2e2820f0ff222fcba590f8808f011c0c78154808f0814739954080433e6c002c04700ce0c1c01080050b0d008602380670042026c8a7806700fa00148a591171c9a213c3d082572a1e448c02380071fde00cc40b851d0a7a429c42988ad1cc20134a858693208611fc38a91472282043c252918329d22d5c0088b7121c23084bb8910701020f443b7409b80ce0c1c023407d80ce00148a58257008e0c1c8a78547008e019c0038fef006600148a58b7107ce2c8c8914067800a3e0403e912307ce019a03ec07d20c200148a58b71058501f600180051f02019c208801120c2452c132807d052603cc85391f107a501f60aa804680cf019c8304021860243d2002c01107da445c01c858f008e00241f5914f2246154c02e80210782090c426885701f61f2403e800706025a647f78b7121ea0a4c4d4866b000a374a03ec3ed0b1e1a5401040478006407c7cd81670136011c12b824b2296429c004828b096a0fb488b8da900225eb432d4047813604240238187008e407c7cd8167006a0f9c89195770f661ee43de879d0fae22e4249914f060643d48838011178606546f48fef01ae44ba023d01f1f36059c01a9117008e215c3de957700f601f4891800d03ba453c004914b1cc22dc464d9141022f119c5de41098136407c7cd8167006a0a4c0849117008e215c3de957700f6448c006805b03ba429c8a7858b0012159c8a58e61220e14cc8a38c9b228208ec339830323062ef42529095088e0644bc681172e02193c6fe41098212061e1f6914a8213407c7cd8167006a0f9c89195770f661edc3ce87c3002237a48978411081a3fbc5b88baf228d026e830809b2296407c7cd81670c4a061c89187fd10aa0f9c023409b9f36407c0b38009229e53ac02e83eb2245019e9129116808f445c80f8043243e453c004914b1cc20f02010d14b00ba445c01c8009229e154c21a8f270782215c3ff85d908a641840038b70800706cc1f68002803b03d424a83248007042402389d9001206fc0018067084a16942d8809b003a07449b18a9b25a2342c1778020803b088c00480470df606fc08485b90022026c0e98bbf072242cc00e41bfaa020422010c5b90022026c0e9843d089a0082084d7ab0b72004404d81d30211050e83090510e3e418a033c58d00cd042620c844d03910256004831080cf06fc03381b3021212da033c1bf03a6540403381431aca08f404a923503660024008821304460b3c5df8275082a13f41c884e284eb074c860801c847b0fb4aff414382aa001c03381bf00060ad402a81431146288415681b28287001c00182b517920a4ca8081bf03a618fc14885c302862fd4828910714de3e2a0a1c0070616074c22e821f047a1412033c1bf14ee4d8c02a80670492050c188424985560c42033c00300ce06ca0b9c50323b504ee132845d07a502263b18df709521d32042c26508ba0922038c6330bc101be31080c1071a07a4a0480992d1248dcbd18123112a2284037807124d64a4447385c7010a04ec044817312f504eebbc87ab1cde04ec4034173818205ca056c05b015905ce0bb8173080502b62e38085006601ecc1087b30f6e47dc3f980ad05c209d2154c6a50f1a48ea053c0a701610a3695c85c881e7152c07941978432065a0b1c37702c5046631f811884bb5dcc2ba425580d211e2023c003008d03462ad80d0838314940e0423d8ed2130200fc01f09b108ee0dd834a8447000c4f342138006206a0d1c37d034508060348ecc83d75a2435141d9800e2e320eac069151d027e013809e839729e431b41c18a6a13b20c3c255100905ee8598391061904c611183bc82471144c0c89728217256467f40a788ae038a04cc451303502361b2834308d901a600889770132048c04380032df602342ac83eb0dce506403493430936029c1b285c3048612ec88c92af224a3e7489890d7039e022c7578ff11efa42a41609062811b042c4bb80990246021c0018d7b0bc602341f7813107b205ec95c918703821174209801309fa4f4422884a082f725dc04c8087011a0fbc09883d90216048c0018d7b216611cc95b8019296a0c3a098c9770132021c04683ef0216048c00183d308ba0e3c8c3918321650236bd88263010e04c41f789770132048c04380032df601ac12e962f011904c64bb80030132578424d86190216048c04396fb014e0f641ee81eb08124d84a0981bd0396371c0ea84b72f1a11cc1dc410b92ee02640018d7b02160fac00883f90262111c0bd818683ab133c434418787f20e14198417b8132042c00880030052114411683f912ee04c424d9361004a07ac05e83eb04c6087453e881f113a42c42024131821600441f580030ac65ec422e83308217026408580108247000c2af848e8217000c1fc80a78986076426d40998132021c11d89770006029cb61810b00220fec0c3845102fa) (q (ReplayFast.packedGroup 6 0x1b7412b8513116622fc91590fa81e7001c008810d004219142b980f31eae1b742cc88b3117e48ac7c540f3800e0174008810d0042191436e8257092622bc45b88b511661e743dd88ad117e37a407e80f3081a5d1c7f240fd8e3a17bc28f869281e73fac0db973e81db000c0088089021a0084322802907ce266407680ef01e61e7c7b090130fd6124c24b88af116a11cc3ce88ad201a37a433590150d26103451140f380060434010864500520f9c24480f3223e3e3c36e825702ce106c2898fe3116e03a450740f3821a0084322857301e63e5c36e840d083616647c88f57115e10bc6df40f384ae043401086450aed03be7ca911d2032095c2bb40ed802204340108455090611ec7b09013081a106c18d90151de23f2206ac0110112043401080af8c8a0212045c45d02f1022682f83e7224202240438f990022022c119841b081a3fb40e7912c811700447cc83e72242017404380210112022c7f68873039e1b64b9f912d21a61ee43db840d0fae1f0c8a2809b06021d1454882110311026e8a6901d091214ea045cf99229a106c0039145203a12240b3846303324412044cf9900a215a4121821b007e3fb40198293229a021c010910510e6266438f81e7225a10348a296f503360352038c03f0569011e1b085e1212900fe0038049008e159c044808b007e026cb6182110606095415582b1016602bc20d8071002102be12a942d22060534550409b8822105421f403f808e022cb61821106060aac12a80890562008402482930136004401f809308221054a16814d099a10f40cc812708a2444c32990d0807f0a4c15882ab008e022404582110022159c12a83032d86026c0248007016601c420d803f285a06640a684cc80e3000c35096c308421cc439b818d06f6031403883f507fe1b4204dc007201240341a780110006063421688f3202a0ff420a84ef2035022e02382ab015e022c04d801109fa510c076856712b203f41cf40ed800631a4228840e8137011c045841b015e0ac401082ab000e0a4c80790f91c0e010c004809b2209022e05780470606022415880210ace0aac02480070526022c00880ed1c0e00241f39105034e556c87d40ed8006004401f87230e9a102c9e48a4907c500fe895803f085e0f9c88f408b860600842b385dd087e08ec7c3953712b25e34108808b038e12d418a40af808e0c0c04482b10042159c15580070526104420a85dd001208ec7c3953712b25e34108843f0116444c86891452036010c2e3809b85ba0042045c7230116121c865952321d5022e8049523201902261588021008e022c0448415000600a400883f90c8a0ff43a6800922890226001808b0136022415880210556001c1498715082a004420280af0332444c868804323c502be80890090a9e2b42045c003013600a41588021008e0aac003829300221914210800902da434c89691150116010c12783c48137000c0448029008e159c02482b1000e104420d8011080a0fe406283e902da066450e4089800600a4023856700920ac4003808908220044a5883f907d20312044c0030562008415590c90b8e001c807829321f2153c02183c5109a214442c88bf0bea1c5404491030e9a12e4a9e90fd07fa0fe4008408989fa105425c953d21f9011e02382b10112026c3a295d70006001c20a801107f22764404409b81120ac415582930142026c077849e8137000c04480290f0e011c15580a118be08b40ed8451013603b428491e10e9a2114a218d85271653b46ce409b845a0304061802526c236c2044c003008e0aac02482b1000e0a4c04d80af093e430423d841107ce0e44008840b085a498c5248089007d02be0038047083605ea04dc2b1000e026a023c00305620aac02380af00520284079849f045a042409180c105f60092084c04705620aac05780f3093e2f8c1088d9d067e331a079c2b10556011c0578293014203be20a800300520084008864709ca13f41fc94431842000c1fc842d080a00a411f8c392b5243f447990c8815f000c01480a10e8a575c12a84e5082a00441d783f926c2202426481bd251e0d0c11f40478562001c023809b8e8a106c85984fb1789011e00180490562001c02385690822106c186849f08f60044101840a808f08440038049218242cc186815113d619fcbde800304320124008848d095e045201fc1c71f7900b601f8007005a01a415c855d009a0fac1f68009084a2a7404e8301008e12d41da85a90c72055c4ed8a9b09aa07ea023c003007e013403483ed000e10ac01682b9153a15741458425013a0fac108908d0eca3a0426884b702660b6c24881d8805b000c034803f000e0fb40108011009a0fac004858f24f20c0412c85bf006210945488ee3028e190c0169525086500fe01f8155052600fc00883eb00d20fb4004804700423d94831905320aa050c01c928900ba56ac42688510a3617143ce88bf07aa415c28a844f082a1d1482e8485045900fe034802100220fac1f68009007a00fc7b2906320a63f3494488570f92236c82382bd0006004482982d3153643141fc40478526011c904407d8022081404286451b7100f603e803d00fa008404d80af24123e741f6914d052a0042057c003040a002422e826500260084008820b04e1026e0018021040a3fc40048db71fda09940c9801280fb0814739403d80fa) (ReplayFast.packedGroup 6 0x121423f848b017600b40ea90188073153402888d910aa395c1e180391ead01460288516804f178c023829301ae0c1c2b383031f923b8c7ee80ed01020f9c7f48a91004e109a076c3071f92040c7ef85e31dc6159c0048fed0a8a3f8479e8b611fd6009c7f484810786040c426885701f61f6c0838373025d009e11d86732a6e12bcacd868f051a009c2e583f281af178c73940578bc6412404685e3027e015c0088e4d109e1e8412b86dd258d02ee7f582a7220502b62168a2e811b3d5c1538f8a80af3a8488240518bda00a2023c0bb00ae01a4b628047011a20ccb6180510526119c25380ed002102360238069052602b2023c069008e39cc02b8069011a0c1c3a2408d80d2015c02382931dc610a403496c300ae1c24a168a51076658941b5404780ae01a4149846709ce03bc35286a90d42023493b830307b60f8406b96c3285a5b14089804708ea177449d8246811b03bc14984e708ce015c034802102021774004959b177a125c04682a3087d040607786a90d4a0914034829309ce1e4c02b852902021a1c0cc826517f5040600480ef80d2015c3a2409187da00da046d05d0bd63ff48298f6520be415424388770789015e05d8293002201a402b83e12d860234ba284df2bad023611e82550119015e05d829309ce004403480910416015c3c94091817610541498069012247c48e3941305a5024605d841b00d203bc0088021005219141098293238e032c048800906a60ec41bc823e81df02ec20d829309ce119c27d8f852166002403340bb80d23b8c12a801105265b0c11980bb01db023411e40bb9006589ca3286c91dde07141ca40ada38e0e0473940939cd64bfc16f9674811f49ac418807d815a29f2033c08f0022019c20d841507de01d422e838f000e49dc83891f1094a0aaa03ac08f00e9019e04780690042004403e84111f820214322905f00ce040203ec08f00d20fbc03e8420811f090c000826480fb024c03a845d071e001c024927700d6162c91a91db04a65414a4683e480eb01a401080110002004c322807d20bd010e1c78074800301a4000400d8eb20e0a000c00700220084000803708360f9c181800d04e205b43228a1d1f8e52c401a8167224206644d28bc2801b00042b4803708220f9c20d8029007e051c0108049000e0f6c05d8467011e2a1c006959b2fc212bc08981f8801b00348a2847d227d00362a280ef08fa3e5c2bb847d223d0006010803f01da051c00090f9053a0f6c8654001804200fc0768147021a0fbc2a28007022e010c7268039109a215c4278a19056e03ec3ed87a10a3a15c42b785130ef21b740e68167086a326c0548001001a450c27c95d5094a11cc17340439ec23e7402186dd091611a208bc545007e051c0038303022e3e2c7b08f8900865f540818a19056e213428e83751e11045e2b386830a8a393401c884d10ae213c15b80fb0f421c5428986d32a6e045c807920320320dd4083411782ce326c054837f22010436882829d07b6434a076c021000e00fc008827102da19140b391150a9e10d4006805d1c6a44848a68c9b022e44fa03ac01104c6004c03a8fc101da4b3493b8007004209c40b6864502ce445485285cd29c903b613180751f82004c00880690042191488a854f056101d61318013002200fc03a80ed0c8a25dc01040ed8526004c88a8977055901d6008810d01da3fb401b8271060e4294439901d00ea4412158cf991fda1d7c85242ad8042153c008864504e23fb4439876d0edd0aae859820a852b03a400842918026114418e413b83fe0042001c00302750236001808c8513000c144428580060a1200dc0030035015e00180568063000c018411580060452014c0030051004e0018012828f000c0a3410180060402145c00314210a1e001927284eb000c413424f80060a2a122c003146508f600184aa8467000c2514223800611b210dc0032431084e0018404841f000c198420d80064372105c00307f1080e00183d283ff000c1d541fb80065e4a0f3c0030c4507760018f0c83b7000c84641d98006270a0e9c00306d107460018364839f000c96f41c980064b720e3c00306b506fe0018d3e836f000c5d341b380060a1a0cdc00317d1064600181fe831f000c624418d8006358a0c3c0031b4905ee0018d7c82f3000c5db4155800636820a8c0031aa10446001811081f3000c07c414d800634c2099c0031849049e0018d74821f000c50f41098006286a07ec003179903ce0018d9e818b000c633409f80062faa04dc0031b4d021e0018d528103000c0408feb08fa021c01080091fda064c01440818006159422a811d010e00840048f5700223fb42a280ed081a00a47f283c907ce17147f180c500ba10bc2b9809b138e2a0c49987150102199422c86ab097e36ca04dc6450b8a37a442e85ee811308340e094bd2792027a031d14d0e3e441201bc08901e600dc0438020806f45347cc80370aaa178c04d8fed0096104420d912d0466018caa290d305260d7a04dd14d0022178c7cc84530ffa1f1c94a80a110e6485c01e809b225a10348a240f380060224102845d04ca004c00880ed821a0356322802081130224008810d0042266432280d501da3e7412b83e7224a01742bb8e91204222dc00387bb1fe24e1cb9f40ed81aa0044044810d004219144cc83e701da001c0798f8f1fc6)))) (q (q (ReplayFast.packedGroup 6 0x6442c980cd0bd20afc19780bd1c5e0b6205ed249132a034439540719136232c44a926b032202d414b8071047a09a492c80c726bd01c644c87dd0322077c01c83fd095e00440da823f01c601c405e817f2e320142069c1df007202d4008823d08a24e4c0da83fd013606fc014838f095e4f24a5680c10b6603cc1ce889907161f740c680bd2e3203f2068c6891025015eade804d003e09e413d845f274e23ec02b89310796065a02bc0d1039100e60088039031e061c0008147047a01a410681d90962053cade80f301b200a402b90af112a222c06e80b901a605541fe81b51492054c85540d3a15e225429f80d301363b9c1bd40dd8052063c0348201084a019c1f88e7902a900e6228800105e608f405a8419087a08240a795bd01b200e41ca828501be037453f838e8073148c10c845d050e00b401c40d9878e0e540de80d901ba133c0b74039807242ca06bc18b1c5e257c2bc40d388ae2204445969d1cf20f341f88440817b05040928168817703943d5816101fe267a05ac01308e20c5a059c5f9030102bea2189512ee10176ac480e680b3608402c805d2e75011e02383d700a10276359868480a302bc04e80f700a202d409e80b304aa0942059c0690e2a06949d084fd08ed02be0ce809d01ee014405a813d015e0944034835d215e226444a930b110a20c417a8419017602cc15d81ad005e13140d440b3827a4c2c17a90af112a20c40348051016a02ec05982ba81770dbc9d5826701a502ce19b951f035102be0e380f700a202d409e80af034639a2057c13d01ee0df402880b5033a5934057868d0209027600082f500a202d41ae96c304a2071c22d80b305764ee423081f103520e343108959013a0672059d6c304a2014405a86f5027a116c1bb968d016502be02880b509d604f2028c0af00d2035c05e8251027a088c1fe8a49279201441bb82bb0316510c4af977327a2055c41483c701721092028c0d7038e0d7409e80bd04a213dc0ef80bb03e20e34076819d295a1a34b468899112a1cb43a7805081db256405e8251027a0a6c07b40d7817a094406b80ec81df398c44b88c70fc6225441884f70dee0ddc73592ff0e7a4a6a076c13d0e9603da06bc959017a094409e8e631136232c03480bb03e2071c0ce84d303fa032e10880d3057a03c422440bd80d21c1c27d82a92cf20d7407b813d216e0e1c4af82ba80cf13ec034948b00cd02ee1ae80bb04a21c1c27d967901ee01a4154819d068207f409e84f5215e225c3f18e2f133a5ebc15d40bb81764e4c11140bb827a1d2c07b813d1cc6225c46387e3112a20c427b845b057e4ee415d872b0c9a492497f8e6b04e6204405d803b02061f6205dc13d02c602ce4ac819c815f000417a40a9ad56223a04ec6b5040d0236310881f119e239c328821d0b1e098a044c2670099020613b804c80f3164430e955480e3226444293cb079a110c22080bd0ec60e2a033c3fd1cba25f427d8f59030a5ddcacd40618f1218841d488e704ae206202bc0b30801014646e86450c861c5a026c071057100365e4800c809705e40d480db1731012609383390335011e0ce8339024100e61c8830e8063000406a8146803300040a3401580d20352006c00d0741000e0088003007e0052001c3ed0822012c20e8037002a15941f3800301120ad200ac3ed00cd00060348001001200c401c4001802a02440108019008e000401485ed045a11c4014400180021e4c010916105464d0201cc0011ce5006600080690042004400c80af019500661f68019000200240088069238e0a4c08d84b1041600d685e830c80630a4c033401980d2005600082931ce6107c8e3400180020c1c00a803707de00540218001000e01ac2c580691dc60a4c1838015006e01341808425153a4aa404e895109ba09741b38b57137646143b082f6802f001c2154015805a00060348017002a012401082930002002470682c107da00c412185bf00220c3400c803506be2a1a01ac167006a09ac3d987b90f7a1e7440088ad10ae4a2487c910b2232426c4788f192b760c4c888842d07220ca200cc2931f160a741af8f828003005402480210526006414e800104863f0493b802700723e647c687bf1f3900e6149825706be434a013cf6104ae4072000c0010029006600a81a70001005e00a829307d6019a00ac021002a009c01c8019011a005c0b3803500a23fb47ef854507ce0044824864511be0adc42b837f01510146010808d002e0a9c8828545004202341f385df2082412201cc021004e005401c8051054e3d5a028cf8b0073008400b8039220a151449b85768073005c0108ea10a8a064c2bb4027a01e0a9c7e44017a5da069a00ac01500420fac1f68f3d2092153c04680190782215c3de824f07d64274008801702ce2d1c4d4824b1fa500667f182a721f5005e12783eb0be60c6c84e8078802b256473980390526008477183030ace0c1c35280090da601447e097b9002a005c00c8027071e27bc79540278d3e00241498f41075a04c4296858b076e0a3cbb997e1096a12bc013815d06560a9c174405180723b8c18380090486098c02884e903b90146771803900121b4c01081310b1612d401382a7136e44147c5900f21f61514a954039807212d402340399ce600840288039027d01461498fc1006e09640304039a0921b4c01080570072) (q (ReplayFast.packedGroup 6 0x18e006806300ed01e605882551a6a0d640a68c1d2e722564696407780923552039c06300f201a401380ad02a21e1c22880731a8201dc0128c2709ea3a0c1b78d330172047405a40b98e124b14108831102d60c246b286a904b60bc40ab8231215502d61df828280e75004031c06300e65b0c6a04073804a018c03980790f0600340df8071183e2e7435d84f5024a13141d182831a5a059407283891e95018e1cb8063175201dc61386bb098a34cc987802480c70d0c5af80730686018cb57836f1e2a13145cd407380f211440a881b7001a01ca058c0b1003211c403c40b18162009c05680072e3902c601380ad042205c204ec00d00f201246a1808706862eac0c183371a5630a401380ad06f20dbc670815b1a69003602496c3001a53b45d5400d813a0124b618069067a34ac013800d01590276b6180490002338203cc1ed00920a64b618297055e03e43c08069004e02b400082a52956028403c835907ee0cdc150407986de05dcbf980248093012403c8001054901e602482af009207b403c829706fa4c24012407980f253b40284079804e02b403482110742008c19e8bc90eb202e41c182a080ef000466f4073868606fa038c00119b1018e0008b8680930124031400d8422008c05c800c80c711c409940498092018c14d81be80c7012403897391a82114450584f700f24a3444a8831112e231c0318d2d004e02b4108845100e64a3444a888b113222146a0889d08a207a43be8715004a563c0cf97110e361904bdf8d252a3e257c69d809d1a7901ce034915f00ee45ba038c001028e5ce466c4049a9da0122031c4f70efa1bdc1bb872b24921934735872921064112024c04908e2042408783df0299012601380ad08c2018c02481511d0a337a024c00100922e1a031c0690422228c1cf81b92b9e11ac13240278486009a025c3d900e101061a2833b0095009e05894ed01625b0c0568041016202d40638069009a25640398021019a0e841cf8757037206ec0de80d1057a034cab180c30b2e03540d380631fda0c1c0ca802681ab01a41f6842481a7085c10c827f04fa0d9cae782f1060642542d0825700c5034601f80d11c36156c12240d18002050c04895410482430a039c0f900e606da066c29900e62eaa063c2af00e62d7a061c15103da309c6998d5503d202f622880ee808302c4a7680b500d23e2c05e80071ec206547ab803f1eca3e2c0108001033201047cb81591f9e1ff44c98f8c817b02c40568b5f068a256461340b58002051c23882a4816302d400280ad01620cfc25a8050816311c405840b581620014056834108e207b2058c005015a02c41a081508163001405684b5067e06da056c0b10642004c22880b5000a02b407a80bd191e2fc4061925306de0cdc64284c51905030e5f880bf89ea009205ec0b5000a0c8400984510e962fc205ac025016a53b45ba40b586422fc427a80130f0e11440928283074603940f4850f112a013c6418461190a0e240bb81650f5502b612a80ad191d02c60008c6c815b0c84009845117e21d2c4ac80048153030473a8bb900e6036a053c62124d623244b7402d814e01a4016804c814f12d400085bf07d600440ff81c1297a0ed44388959146d00b6000802d023604ea016c229005a0924186822907da0fac2578011153a11cc1da90b310de276c1054085931e0cfc0e5406b857e558a024c33d19a900f601e8236808714c467f403d8d620cd46714031802601241a2833b02f1003e5c58377172d002e1629565058e030431081b2800f003c0168031001e001c00580690855003e007802d04ca11740098017802a0042007c02d001601a4007801700630c1c01b400f80d200b422e905f007a000c03a400b805a00040348021010a001c18080110086002c00a85450052003c1dd80a707de213c428806b0f4222fc28a85f10a3616642cd868d04860c1c0b98f9d270e02b2007c069004200040078f571fc20f9c20682571fc626cc7f2400f80d20084000800f1f1a0f9c2068f8f121a3e42007c0690062005412b82110025002e0348085000e00440168301004200047cc8fed21e600cc439800b222a0f9c206912113c244b2005c0071fda3e64000854f0ede029c005800f109a26a479380fb06722184183914c814f3b5446f8f56810b01a40168011010a117400a905f007a106c03a409b879e042a038c3992edd00e6088812d095a5cda002c03904aa001401c8001002208f403884510136055410d82810dea00a444c8895110a222c25780f3039e12740179781098e0f340c6817b07e259cc2204071885a079c0c880cd016212cc37a820900e20a5c25a86212c9a143444a926b111612bc07180a72f02131c9ae88f303620b22038c0b10dea1114a5e971307e20f3407180a7140e131c0d580a8800b0014038817c800b001405a80bd01360334063812301864e4c6c940bd817a01c601c8071016a01cc0088451096a03f205ec4f703be001485888970fc64f9416c8039002208f41fe80be800b01c40348001014200cc00280bd0322004411e844b01aa08041fe921307da44b2063c1e7013603346a1818108a23c1205ec29500e301c405e80c703ce343c9c98c42818f02f4038818f183e030404c40bd82fa01c606980cd2162226c465800105e606440ef81e7016a01c49c9823d04d2187cb91896f0412) (ReplayFast.packedGroup 6 0x741f6820500c60c1422e8069057a047c23240638122007201dc01d07da01c200ec06300760072033c007012900760038071003e00040338205062253b433a807300ee007425a8cec803b00041938013000a1e241758c7101060dbc00e407780ce01c40038205062219d4039801f144a0814188823500d20af4026827b012e0152039c01f29da29dc000820514aa0b6c16a855f0ad65b3c3b48055274e0af4aba4071840a0992021c005066e5a4a01ed64d0d06051c21891f504aa1a9c25783f3030233bc379839d026a22842799355109200f40214067800e01bc102831100ce057c004845d096a003a037c20504ca00ee00482050075019e102801f043e11742ad802d0391018e0009541019d01863c384512851016e11081ee8063001400f8031067e0142018c00d0032007c06084510c420184125824d00fd006602d800d00d2007c00c8031000a0084003806700de01440608255013e01c4016806308ba0e3c44a88a1007e087493588491eae0b1473486b1136e0a7a038c255013e014406080690496018c44a926b01120b12037c33f003d019e19f819a806300c44ac84b680c7116ca568028806312bc033806300b60034034845b003e04440f791e1113600c4367828b0d5e142c00284e52d8a291413a406780b612bc03381d080c7016c257819a80b70044031822300b61b4c25b806780b200c2031c345003d016e00f805b08a20d14028405b88b60034310801f0b2e474a027c38f003f016c027801f00c6003200fc07100ce01bc034804d0742296400f827905a21d6420388fb016e05aa037c07112b2016c07a804f2125019e02780010105013e0338f1100ce013c0c4801300e632a40bb84510f0e00044e889d500b601a40388077241602840378c81001a256402682bd01ea296419e8407193901de033804f00b60494663407380ce013c0c480011902004c4e889d500e24ee40f5800c809f016c03980670252004c3bd81e500e208e49718125112e1f8c97f82cb08c2013c18f407388e2004a038c05b00ce00140f1801306860cd407a8071086e01cc928938880e300140f180130f121144788850f1d0622545fa89ef24d601c403b8c9d2e722fca03bc2eb300a070c1b14073831239fc11c407184ce09dc948800c80cf095402d80f506865b0c002406380260c744b8896d052201ba02dc01308e2014202cd36d07b206d4bb7404988a200c2022c451028d00ee0038310803b060c0028227004a0032007c01d005e25dc007800d000a004c01d818302524b5201dc013086e013413380b2803b003c01780130022080c10780670962114400e80eb087900be0008019005e11c4193402f896a003c00c80010232020c0068621005e053c01282f305da0bfc85790b7112a0b8c93582fd1db208741664033806e001c2e6402f88660464012c45103022274046400f801e50040078025001a00040178255172900be0288019128e250c017808309ea2e42007c025001a00ec0288019001e00045cb8943128e2e5401784f3172100be3108a47005e3842007c03b0f2a009400c800d00a203041c683a503ae00040418b971286251c3c3845109ee0d24b9b803312d61424007889502ee029405180bb0a6d00ee6ef80250032009401d800d008a000402440338c420304523896b1c224a342f28033112a49ac53e82c900b64a7c902807a80930d340068025009203040f484510302048c0598099246e22542e3929f006649ac4088e2314f9012625882ff035e02bc041853f03e90116000834d05f203040f484512f46048c05992370a8a171c405929e8077003431084b1004a0e343c3803b008a000468c89fd1a4627fc17c86b3018207a42288181024602cc04c889504de00cc453805906ae05143d5404599f65a2416b403b801a00943c3862109620e3401d800113be33d44f182e319f2060406081e908a2048c3598895246e229c38c802e8077003400080830f0e05dc1bb84f703be0e34858937f112a225c45088310fc639ac9fb81a1023a040c01d8e8902721eac09580c906aa21ea012d4ed004900be0608621251a54ec4b588950a8a1644935883100fa4a42012c293001a01440608025002624f449f862108b61144017825501ea01140c08099024602cc24c85450b22023c44a402f804a004c22d800d170a0144228893f127a0a4c5ad8e6301de284c5bc402783d20142012d6c300d2032a006c00d009225640068025004e02b4024971b00e10036012800d00f2350a006c959001a00ba012c025016100be0398076804b12d412a8001004e02b40128ce11756018c0fb8136804b0094049808700025ce40418093010e060444c882d110a09540008063004e02b425784b50b7e08440fb8261043a02745cc8ba302921af4017832312322e9204ec0872e720cd460d409384aa000401380ad054a018c25a805103ee0cd41504087816a021c03cc069004e02b42d180b080c7018c03c80931a8630a4043829906de02fc7414093813a018c04981bf016b0a6c099409380c6297403c86f7004e02b405c8451016a307c1bb84f71cc6225444b821110621f8c46380930d064a6a05cc063052e0e4cb2882ae816b11444dc409d80c600641b882a5030601c203bc09d00ed018e03c80b529da02e45d58063036e01441d381d7017a2d7a05cd40104aa018a05ac15f12b2))) (q (ReplayFast.packedGroup 5 0x51c08c80252a4a01cc30f8980801b00b4004c0030002051c0048119087647d4012806e8013000c1318001001a003c037803b00ba00f4004400f80060034372826504aa01a410a82630002051c007822f00a61384a58400f800600040078146801b12bc000800d00de002401b80070069003600182550002051c006800f886233bc3bd8024801b000c0008147145a52fc41a8777001a005c019400d800600040a3802505fd002e03181fe8013026c001c0030012001c0058003005a25dcb8e8311061a07ec1448219042e093c2bf800f003e5b0c1cf804d00e219f40dd81bd0032006c03688290026097c26580490019004e023801e801f53b4005c0030012001c007800b0422007c0028003005a093c186835102ea19f419f834105d64b5a007c15f000600b400582110432093c0fd81db087201e4009800e8017019c001c977009a00740118027000653b44ac8977009a013c00f845d096e00fc10e83a10eb60e7c0de81d704ce5b0c230807500960084035800b084e207c93584e500322274464801509a600e2013c00329da28940274023800653b400f845d07421d641cf81bb009e2564b61803706060cb48ed80e08043045402c84b6803b00ac011400d8ef60034126824b0082029c05440158c4200540138060801b18841c68eb3002a239c38d87990ea9000e0068021003a084400f81a7000a00fc4bb800304aa07cc51c80d72fb5008600e800d08ba5c6c00f400380060acc006971b003a007c0d3800512ee0954042803100ed007625a800d801a0074b1f8030803b057c00689772c7e00140078341071e087402681a704ce0e6c00e8621058e207c44e80b3044a4b8c096401d818a00a408892e3018218f444a4013800a0d041998c03087a049ca518246801b001c006804f12ee004c1a880750099004e22e8265003d00364bb963f009a00340108013042e052c0b7801d00ea016a00ec005099a091c85b801c802725dcb1f800d009a117404582bd00260c44021805700a9013e131804e801b02040064019857e006202ec05d0019010615f8040801f0afc007402f857e00ba02bc057001900c615f803080f30b6c0064077ade6003203ac407001901ce304800c80e32964006406f91da0032032d4870019018ea5e800c80b72334006403b84560032010c2790019007681183410666356200ac1e100b5004e8288069000e0074102830f0012117401d807500de081400e830f001211740098021000201943fe87bb0f8e17ac00a403b80de00741028021061e002422e800100ca1ff43e387bb0026000c7a880158002004400a82711fda03a40559746803b0074001803b0002) (q (ReplayFast.packedGroup 3 0x519400e401380120004014800500365ce40c1801906de0094a328012802b12d4001c0090002007c011800304aa0052011c009067e001200ac009000200a400280510046060a008c02900225ce400a400380063a72015c00300bd00a60018146804f000c0414025800633b2011c003132d008600181d2803b000c8ba401b80060c9a00cc0031901005e00182f8802b000c6914013800631c2008c0031a0d003e00182ec8017000c17140098006003c000800902be090c1f5802f00160042006c00d0021003e001800902be090c017806f096a000c000814708e210ca006c0030089002600680090b1e000c00091f50876) (ReplayFast.packedGroup 2 0x194ed000200240288007001e00141a2801a800b000c00280010012001c01580650c420e34028800f0f0e5b0c2308027002e002c13686f7132a225436b88a680130004006400792b2000a002c0010051000e00380031aca00540048001004e004c0028341004a008400796af0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39881 : (runProg 6 (evenMask 217) (s39881,get4 s39881 0) p39881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h28 h48 h68 h78 h88 h90 h92 h94 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7049,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4312,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5071 u78 78),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2788,(R Z6008 u68 68),Z2788,Z2788⟩⟩,⟨⟨Z194,Z3716,Z7279,Z194⟩,⟨Z1059,Z4632,Z1059,Z1059⟩,⟨Z2145,Z5207,Z2145,Z2145⟩,⟨Z2961,(R (R Z6238 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z3926,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),Z4787,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5367,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3140 63),(R Z6544 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z643,(R Z4140 u78 78),(R Z7741 u104 104),Z643⟩,⟨(R Z1522 u26 26),Z4934,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2624 113),Z5662,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),(R Z6777 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7094 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z937,Z4360,Z937,Z937⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5094 u78 78),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2815 63),Z6064,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3764,(R (R Z7314 u24 24) u88 88),Z247⟩,⟨Z1093,Z4688,Z1093,Z1093⟩,⟨(R (R Z2212 u44 44) u47 47),Z5250,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z2998 90),Z6326,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z466,Z4004,(R (R Z7536 u24 24) u88 88),Z466⟩,⟨Z1357,Z4827,Z1357,Z1357⟩,⟨(R u49 Z2524 49),Z5416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3196,Z6594,Z3196,Z3196⟩⟩,⟨⟨Z694,(R Z4188 u78 78),Z7786,Z694⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z4959 u106 106),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R Z2673 u36 36),Z5744,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3320,(R Z6814 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7179,(R u1 Z43 1)⟩,⟨Z969,Z4466,Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z5137 u78 78),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,(R (R Z6116 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z7392,(R u15 Z308 15)⟩,⟨Z1141,Z4743,Z1141,Z1141⟩,⟨Z2303,(R Z5293 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3049 127),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4056,(R (R Z7555 u24 24) u88 88),(R u15 Z519 15)⟩,⟨(R u28 Z1412 28),Z4880,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2540 113),Z5462,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3226 u94 94),Z6666,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4241,Z7839,(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4997,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2695,(R Z5846 u106 106),Z2695,Z2695⟩,⟨Z3373,(R Z6880 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7213 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1020 u68 68) u92 92),Z4522,(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨Z2099,(R Z5184 u78 78),Z2099,Z2099⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6180 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z3866,(R Z7442 u94 94),Z349⟩,⟨Z1254,(R Z4766 u78 78),Z1254,Z1254⟩,⟨Z2345,Z5326,Z2345,Z2345⟩,⟨(R Z3092 u44 44),Z6436,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z567,Z4100,(R Z7691 u94 94),Z567⟩,⟨Z1493,(R Z4908 u78 78),Z1493,Z1493⟩,⟨(R u113 Z2573 113),Z5602,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4266,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),(R Z5040 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,(R Z5968 u68 68),Z2750,Z2750⟩,⟨Z3451,(R (R Z6949 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R (R Z7068 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R Z886 u26 26),Z4326,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1913,(R Z5076 u78 78),Z1913,Z1913⟩,⟨Z2792,(R Z6028 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z211 1),Z3724,Z7288,(R u1 Z211 1)⟩,⟨Z1070,Z4644,Z1070,Z1070⟩,⟨Z2155,Z5214,Z2155,Z2155⟩,⟨Z2971,Z6260,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),Z3954,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z4793,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5372,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u127 Z3154 127),Z6556,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4148 u78 78),(R Z7748 u104 104),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4939,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z5706,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z7131,(R u65 Z29 65)⟩,⟨Z949,Z4368,Z949,Z949⟩,⟨(R u102 Z1975 102),(R Z5101 u78 78),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2826 63),Z6072,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3771,(R (R Z7319 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1100 u24 24),Z4708,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2219 108),Z5257,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3009 90),Z6344,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4018,(R (R Z7540 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R Z1388 u92 92),(R Z4842 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2528 113),Z5441,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3200,Z6608,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4202,(R Z7802 u104 104),(R u15 Z726 15)⟩,⟨Z1659,Z4964,Z1659,Z1659⟩,⟨(R u100 Z2681 100),Z5752,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3326,(R Z6842 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7191 u94 94),(R u65 Z67 65)⟩,⟨Z974,Z4482,Z974,Z974⟩,⟨Z2029,(R Z5145 u78 78),Z2029,Z2029⟩,⟨Z2880,Z6132,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z317 15),Z3826,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),Z4748,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2317 u47 47),Z5300,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3057 127),(R (R Z6380 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4060,(R (R Z7563 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u28 (R Z1418 u26 26) 28),(R Z4884 u106 106),(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,⟨(R u49 Z2544 49),(R Z5489 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3232 63),Z6696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4245,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5005 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2712 49),Z5866,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3380,(R (R Z6887 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R Z7238 u94 94),(R u65 Z129 65)⟩,⟨Z1025,(R Z4528 u106 106),Z1025,Z1025⟩,⟨Z2122,(R Z5191 u78 78),Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6196,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z366,Z3875,(R (R (R Z7490 u24 24) u88 88) u94 94),Z366⟩,⟨Z1261,Z4771,Z1261,Z1261⟩,⟨(R u48 Z2351 48),(R Z5345 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3108,(R Z6496 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R Z587 u44 44),Z4118,(R Z7703 u94 94),(R Z587 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z4914 u78 78) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2577 113),(R Z5625 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3257 127),(R (R Z6753 u68 68) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4272,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1847 100),Z5054,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2764,(R Z5978 u68 68),Z2764,Z2764⟩,⟨Z3460,(R (R Z6953 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R (R Z7085 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u90 Z901 90),(R Z4342 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1957 102),(R Z5082 u78 78),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),Z6040,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z7296 u94 94),(R u65 Z226 65)⟩,⟨Z1075,(R Z4656 u106 106),Z1075,Z1075⟩,⟨(R Z2159 u44 44),Z5235,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,Z6292,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),(R (R Z7525 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z4798,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z5400 u106 106),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3165 127),Z6566,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,(R (R Z4164 u78 78) u106 106),Z7757,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4945 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z5730,Z2652,Z2652⟩,⟨(R u127 Z3294 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7151,(R u65 Z34 65)⟩,⟨Z953,Z4438,Z953,Z953⟩,⟨Z1983,(R Z5124 u78 78),Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z6094,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3794,(R Z7349 u94 94),(R u102 Z277 102)⟩,⟨Z1121,Z4732,Z1121,Z1121⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5263,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4032,(R (R Z7545 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1393,Z4853,Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z5451,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3209,Z6628,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4210,(R Z7819 u104 104),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4983,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),(R Z5822 u106 106),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3341,(R (R Z6863 u68 68) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),Z4492,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u48 Z2050 48),(R Z5166 u78 78),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2884 u24 24),Z6148,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,(R (R Z7407 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1168,(R Z4752 u78 78),Z1168,Z1168⟩,⟨Z2327,Z5311,Z2327,Z2327⟩,⟨Z3068,(R (R Z6392 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4076,(R (R Z7581 u94 94) u104 104),(R u79 Z545 79)⟩,⟨Z1456,Z4891,Z1456,Z1456⟩,⟨(R u49 Z2548 49),Z5506,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3238 63),(R Z6713 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4249,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z5011,Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z5882,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3399,Z6907,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3686,(R Z7246 u94 94),Z152⟩,⟨Z1038,Z4542,Z1038,Z1038⟩,⟨(R Z2131 u106 106),Z5196,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6208 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3880,(R (R Z7497 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R u90 Z1267 90),(R Z4777 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z5352,Z2358,Z2358⟩,⟨(R Z3119 u92 92),(R Z6512 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z618,(R Z4123 u78 78),(R (R Z7715 u94 94) u104 104),Z618⟩,⟨Z1504,(R Z4920 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2596 49),(R Z5636 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),(R Z6760 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4296,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z5058 u78 78),Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R Z5990 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3465,(R (R Z6958 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R Z7089 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4352,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1967 102),(R Z5087 u78 78),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2801,(R (R Z6048 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1083,(R Z4668 u106 106),Z1083,Z1083⟩,⟨Z2203,Z5244,Z2203,Z2203⟩,⟨(R Z2990 u26 26),Z6310,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R (R Z7530 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R u28 Z1345 28),(R Z4806 u106 106),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨(R u49 Z2512 49),Z5407,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3185,(R Z6574 u104 104),Z3185,Z3185⟩⟩,⟨⟨Z690,(R Z4178 u78 78),(R Z7776 u104 104),Z690⟩,⟨(R u28 Z1618 28),Z4953,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2668 u36 36),(R Z5735 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R Z3316 u112 112),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z7174 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z964,Z4450,Z964,Z964⟩,⟨(R Z2001 u47 47),(R (R Z5131 u78 78) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2850 127),Z6108,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3800,Z7360,(R u102 Z292 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4736,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2295,(R Z5285 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3031 63),(R (R Z6366 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4048,(R (R (R Z7550 u24 24) u88 88) u104 104),Z512⟩,⟨(R u28 Z1402 28),Z4858,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2536 113),(R Z5457 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3217,(R Z6648 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R Z4228 u106 106),(R Z7827 u104 104),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4989,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2690 100),Z5836,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3355,(R Z6870 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z1000,Z4504,Z1000,Z1000⟩,⟨Z2086,(R (R Z5173 u78 78) u106 106),Z2086,Z2086⟩,⟨(R Z2906 u104 104),Z6172,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,(R Z7412 u94 94),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z4760 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2340,Z5316,Z2340,Z2340⟩,⟨(R u28 Z3080 28),(R (R Z6400 u24 24) u88 88),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4094 u106 106),Z7599,(R u79 Z556 79)⟩,⟨Z1470,Z4903,Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z5596,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R Z6721 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4254,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1796 100),Z5035,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2739 113),(R Z5956 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3418,(R Z6935 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3697,(R Z7265 u104 104),(R Z164 u36 36)⟩,⟨Z1052,Z4552,Z1052,Z1052⟩,⟨Z2141,Z5202,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6220,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3886,(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1274,Z4782,Z1274,Z1274⟩,⟨Z2367,Z5361,Z2367,Z2367⟩,⟨(R u63 Z3136 63),Z6534,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4127 u78 78),(R Z7729 u94 94),(R u15 Z622 15)⟩,⟨Z1514,Z4925,Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z5655,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),(R Z6764 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4306,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5065 u78 78),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z5998 u68 68),Z2781,Z2781⟩,⟨Z3491,(R Z7019 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7054 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4318,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5072 u78 78),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2789 102),(R Z6016 u68 68),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3718,Z7281,(R u1 Z199 1)⟩,⟨Z1063,Z4637,Z1063,Z1063⟩,⟨Z2146,Z5209,Z2146,Z2146⟩,⟨Z2965,(R (R Z6240 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z3930,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1323 90),Z4788,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5368,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3151 127),Z6546,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4142 u78 78),Z7742,(R u79 Z656 79)⟩,⟨(R Z1523 u26 26),Z4935,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2632 113),(R Z5690 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3553,Z7101,(R u65 Z26 65)⟩,⟨Z940,Z4362,Z940,Z940⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5095 u78 78) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2820 63),Z6066,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3765,(R (R Z7316 u24 24) u88 88),Z249⟩,⟨Z1094,Z4692,Z1094,Z1094⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5251 u106 106),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3002,Z6328,Z3002,Z3002⟩⟩,⟨⟨Z470,Z4006,(R (R Z7537 u24 24) u88 88),Z470⟩,⟨Z1367,(R Z4831 u106 106),Z1367,Z1367⟩,⟨(R u113 Z2525 113),Z5417,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3197,Z6596,Z3197,Z3197⟩⟩,⟨⟨Z695,Z4190,Z7792,Z695⟩,⟨(R (R Z1655 u92 92) u94 94),Z4960,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2678,Z5746,Z2678,Z2678⟩,⟨Z3321,(R (R (R Z6832 u68 68) u94 94) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7184,(R u1 Z44 1)⟩,⟨Z970,Z4468,Z970,Z970⟩,⟨(R Z2025 u104 104),(R Z5140 u78 78),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2862,Z6120,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z309 15),Z3816,Z7393,(R u15 Z309 15)⟩,⟨Z1142,(R Z4744 u106 106),Z1142,Z1142⟩,⟨Z2312,(R Z5295 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3050 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4057,(R (R Z7556 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u28 Z1413 28),Z4881,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2541,Z5463,Z2541,Z2541⟩,⟨(R Z3227 u94 94),Z6668,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4242,Z7849,(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5000,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R Z5850 u106 106),Z2700,Z2700⟩,⟨Z3375,(R Z6881 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R Z7214 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z4524,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2102,(R Z5185 u78 78),Z2102,Z2102⟩,⟨(R (R Z2911 u88 88) u104 104),Z6184,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3868,(R Z7446 u104 104),Z353⟩,⟨(R Z1256 u26 26),(R Z4767 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2347,Z5340,Z2347,Z2347⟩,⟨Z3099,Z6444,Z3099,Z3099⟩⟩,⟨⟨(R u28 Z568 28),Z4104,(R Z7693 u94 94),(R u28 Z568 28)⟩,⟨(R Z1494 u94 94),(R Z4909 u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2574 113),Z5605,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3254 127),(R (R Z6741 u68 68) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4267,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1801 100),(R Z5041 u106 106),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2753,(R Z5970 u68 68),Z2753,Z2753⟩,⟨Z3452,(R (R Z6950 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7081,(R u1 Z8 1)⟩,⟨Z887,Z4327,Z887,Z887⟩,⟨Z1923,(R Z5077 u78 78),Z1923,Z1923⟩,⟨(R u102 Z2793 102),Z6032,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,Z7289,(R u1 Z213 1)⟩,⟨Z1071,Z4648,Z1071,Z1071⟩,⟨Z2156,(R Z5215 u106 106),Z2156,Z2156⟩,⟨Z2976,Z6272,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z3966,(R (R Z7522 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z4794,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z5394,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u127 Z3162 127),Z6558,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4158 u78 78),(R Z7750 u104 104),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4940,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z5707,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z7133,(R u65 Z30 65)⟩,⟨Z950,Z4424,Z950,Z950⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5115 u78 78),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6076 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3773,(R Z7343 u94 94),(R Z270 u38 38)⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨(R u108 Z2224 108),Z5260,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3012 u106 106),Z6348,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z482 u26 26),Z4020,(R (R Z7542 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R Z1389 u92 92),Z4848,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2529 113),Z5442,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3201,Z6616,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),Z4204,Z7804,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4965,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,(R Z5818 u106 106),Z2682,Z2682⟩,⟨Z3327,(R Z6844 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7195 u104 104),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z4484,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u48 Z2038 48),(R Z5146 u78 78),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2881 u24 24),Z6136,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,(R (R Z7401 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),Z4749,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2318 u47 47),Z5304,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3061 127),(R (R Z6386 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4062,(R (R Z7564 u24 24) u88 88),(R u79 Z539 79)⟩,⟨(R u28 (R Z1420 u26 26) 28),(R Z4886 u106 106),(R u28 (R Z1420 u26 26) 28),(R u28 (R Z1420 u26 26) 28)⟩,⟨(R u49 Z2545 49),(R Z5491 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3233 63),Z6700,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4246,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1754 100),Z5007,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2717 49),Z5867,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3392,Z6902,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z7241 u94 94) u104 104),(R u65 Z130 65)⟩,⟨Z1026,Z4532,Z1026,Z1026⟩,⟨Z2125,(R Z5192 u78 78),Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z6200,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3876,(R (R Z7491 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R u90 Z1262 90),Z4772,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2352 48),Z5349,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u108 Z3109 108),(R Z6500 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4120,(R (R Z7705 u94 94) u104 104),(R u108 Z595 108)⟩,⟨Z1499,(R Z4916 u78 78),Z1499,Z1499⟩,⟨Z2593,Z5630,Z2593,Z2593⟩,⟨(R u127 Z3258 127),(R Z6754 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4284,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5055,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2766,(R Z5980 u68 68),Z2766,Z2766⟩,⟨Z3462,(R (R Z6955 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R (R Z7086 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u90 Z904 90),(R Z4344 u106 106),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1958 102),(R Z5083 u78 78),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2797,Z6042,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7304,(R u65 Z227 65)⟩,⟨Z1076,(R Z4661 u106 106),Z1076,Z1076⟩,⟨(R Z2160 u44 44),Z5236,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2987 u26 26),(R (R Z6294 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z3982,(R (R Z7527 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1341,Z4800,Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z5401 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z6568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z684,(R Z4168 u78 78),Z7758,Z684⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4949,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2654,Z5731,Z2654,Z2654⟩,⟨(R u127 Z3295 127),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7159,(R u1 Z36 1)⟩,⟨Z960,Z4440,Z960,Z960⟩,⟨Z1984,(R Z5125 u78 78),Z1984,Z1984⟩,⟨(R u127 Z2846 127),Z6096,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3795,(R Z7350 u94 94),(R u102 Z283 102)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4733 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 Z2278 108),Z5265,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4038,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u90 Z488 90)⟩,⟨(R u28 Z1399 28),Z4854,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u113 Z2533 113),Z5452,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3211,(R Z6632 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),Z4212,(R Z7820 u104 104),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4984 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2687 100),Z5825,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3351,(R (R Z6865 u68 68) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3637,(R (R Z7205 u24 24) u88 88),(R Z87 u68 68)⟩,⟨(R u28 Z985 28),Z4494,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5167 u78 78),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z6156,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,(R (R Z7408 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1171,(R Z4753 u78 78),Z1171,Z1171⟩,⟨Z2328,Z5312,Z2328,Z2328⟩,⟨Z3071,(R (R Z6394 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4080,(R Z7584 u94 94),(R u79 Z550 79)⟩,⟨Z1464,Z4895,Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z5507,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3241 63),(R Z6714 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4250,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5029 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z5918,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3412,(R (R Z6918 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3688,Z7251,Z158⟩,⟨Z1046,Z4544,Z1046,Z1046⟩,⟨(R Z2133 u106 106),Z5197,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6210,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3881,(R (R Z7498 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),Z4778,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2360 48),Z5355,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3124,(R Z6520 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R Z4124 u78 78),(R (R Z7716 u94 94) u104 104),(R u15 Z619 15)⟩,⟨Z1508,Z4921,Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R Z5637 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3262 127),(R Z6761 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z810 u78 78) u112 112),Z4301,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1885,(R Z5060 u78 78),Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R Z5992 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3467,(R (R Z6985 u94 94) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7091 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z913,Z4357,Z913,Z913⟩,⟨(R u102 Z1968 102),(R Z5089 u78 78),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2806,Z6052,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3761,(R (R Z7310 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1084,(R Z4672 u106 106),Z1084,Z1084⟩,⟨Z2204,Z5245,Z2204,Z2204⟩,⟨(R Z2991 u26 26),Z6312,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z455,Z3998,(R (R (R Z7532 u24 24) u88 88) u104 104),Z455⟩,⟨(R u28 Z1349 28),Z4810,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u49 Z2514 49),Z5409,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3186,(R Z6576 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z691,(R Z4180 u78 78),(R Z7778 u104 104),Z691⟩,⟨(R u28 Z1619 28),Z4954,(R u28 Z1619 28),(R u28 Z1619 28)⟩,⟨(R Z2670 u36 36),(R Z5736 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3317,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,Z7175,(R u1 Z40 1)⟩,⟨Z965,Z4452,Z965,Z965⟩,⟨(R Z2002 u47 47),(R Z5133 u78 78),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2852 127),Z6110,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u78 78),Z3810,Z7374,(R Z294 u78 78)⟩,⟨(R Z1127 u94 94),Z4738,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2300,Z5289,Z2300,Z2300⟩,⟨(R u63 Z3036 63),(R (R Z6368 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u78 78),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u15 Z513 15)⟩,⟨(R u28 Z1403 28),(R Z4876 u106 106),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2537 113),Z5458,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3220,(R Z6652 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4232,(R Z7829 u104 104),(R u79 Z743 79)⟩,⟨Z1712,Z4990,Z1712,Z1712⟩,⟨Z2691,(R Z5840 u106 106),Z2691,Z2691⟩,⟨Z3357,(R Z6873 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R (R Z7209 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4508,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2087,(R (R Z5175 u78 78) u106 106),Z2087,Z2087⟩,⟨(R Z2907 u88 88),Z6174,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R Z7436 u94 94),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R Z4761 u78 78) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,(R Z5320 u106 106),Z2342,Z2342⟩,⟨Z3082,Z6412,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),(R Z4095 u106 106),(R Z7612 u104 104),(R u79 Z557 79)⟩,⟨Z1471,(R Z4904 u78 78),Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z5597,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R (R Z6724 u68 68) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4262,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),(R Z5036 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),(R Z5960 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,Z6944,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3703,(R Z7272 u104 104),(R Z165 u36 36)⟩,⟨Z1053,(R Z4624 u106 106),Z1053,Z1053⟩,⟨Z2142,Z5203,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6222,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3906,(R (R (R Z7513 u24 24) u88 88) u94 94),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1277,Z4783,Z1277,Z1277⟩,⟨(R u102 Z2382 102),Z5362,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3137 63),Z6536,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4130 u78 78),(R Z7734 u104 104),(R u15 Z630 15)⟩,⟨Z1515,Z4926,Z1515,Z1515⟩,⟨(R u113 Z2621 113),(R Z5656 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4308,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5066 u78 78) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6000 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3493,(R Z7021 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7058,(R u1 Z5 1)⟩,⟨Z864,Z4320,Z864,Z864⟩,⟨(R u102 Z1906 102),(R Z5073 u78 78),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,(R Z6022 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),Z3719,Z7282,(R u1 Z200 1)⟩,⟨Z1064,Z4638,Z1064,Z1064⟩,⟨Z2153,Z5210,Z2153,Z2153⟩,⟨Z2966,Z6244,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z415 1),(R Z3946 u106 106),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4791,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 Z2468 48),Z5370,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4144 u78 78),Z7744,(R u79 Z657 79)⟩,⟨(R Z1525 u26 26),Z4936,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2633 113),(R Z5692 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),(R Z6783 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3555,Z7106,(R u65 Z27 65)⟩,⟨Z941,Z4364,Z941,Z941⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5099 u78 78),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2823 63),Z6068,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z258,Z3767,(R (R Z7317 u24 24) u88 88),Z258⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨(R u108 Z2217 108),Z5255,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3004 90),Z6336,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z472,Z4007,(R (R Z7538 u24 24) u88 88),Z472⟩,⟨Z1381,Z4836,Z1381,Z1381⟩,⟨(R u113 Z2526 113),Z5432,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨Z696,Z4192,Z7793,Z696⟩,⟨(R (R Z1656 u88 88) u94 94),Z4961,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u100 Z2679 100),Z5750,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R (R Z6835 u68 68) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7186,(R u1 Z45 1)⟩,⟨(R u28 Z972 28),Z4470,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2027 u104 104),(R (R Z5141 u78 78) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,(R Z6128 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z314 15),Z3817,Z7395,(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),Z4745,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2313,(R Z5296 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3051 127),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4058,(R (R Z7561 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R u28 Z1414 28),Z4882,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2542 49),(R Z5481 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3228 u94 94),Z6670,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4243,Z7850,(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5001,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),(R Z5851 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3376,(R Z6882 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7220 u104 104),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R Z4525 u106 106),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2108,(R Z5186 u78 78),Z2108,Z2108⟩,⟨Z2912,(R Z6190 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z354,Z3873,Z7452,Z354⟩,⟨(R Z1259 u26 26),Z4768,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z5341,Z2348,Z2348⟩,⟨(R u108 Z3100 108),Z6448,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u28 Z573 28),Z4112,(R Z7696 u94 94),(R u28 Z573 28)⟩,⟨(R Z1495 u94 94),(R Z4910 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2575 113),Z5606,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4268,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1817,Z5045,Z1817,Z1817⟩,⟨Z2755,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2755,Z2755⟩,⟨Z3456,(R (R Z6951 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R (R Z7082 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),Z4328,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1955 102),(R Z5080 u78 78),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2794,Z6034,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7290,(R u65 Z221 65)⟩,⟨Z1072,(R Z4652 u106 106),Z1072,Z1072⟩,⟨(R Z2157 u44 44),Z5220,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,Z6280,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z3976,(R (R Z7523 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z4796,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5395,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3163 127),Z6562,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4160 u78 78),(R Z7753 u104 104),(R Z669 u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4941,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z5725 u106 106),Z2645,Z2645⟩,⟨(R u127 Z3291 127),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7136,(R u65 Z31 65)⟩,⟨Z951,Z4426,Z951,Z951⟩,⟨Z1977,(R Z5116 u78 78),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6080,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,(R Z7345 u94 94),(R Z272 u38 38)⟩,⟨Z1109,Z4728,Z1109,Z1109⟩,⟨Z2241,(R Z5261 u106 106),Z2241,Z2241⟩,⟨Z3018,(R (R Z6350 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),(R Z4024 u106 106),(R (R Z7543 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R Z1390 u92 92),Z4851,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2530 113),Z5443,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3203,Z6622,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4206,Z7807,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4979,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),(R Z5820 u106 106),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3328,(R Z6847 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7200,(R u65 Z69 65)⟩,⟨(R u28 Z979 28),(R Z4486 u106 106),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u48 Z2039 48),(R Z5147 u78 78),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2882 u24 24),Z6140,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1155,Z4750,Z1155,Z1155⟩,⟨(R Z2319 u47 47),Z5305,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3062 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4064,(R (R Z7565 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1447,(R Z4887 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z5492 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),Z6702,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4247,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5009,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z5868,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3395,(R (R Z6903 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3683,(R Z7244 u94 94),(R Z139 u68 68)⟩,⟨Z1027,Z4534,Z1027,Z1027⟩,⟨Z2128,Z5193,Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z6202,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3878,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨(R u90 Z1264 90),Z4773,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z5350,Z2354,Z2354⟩,⟨(R u108 Z3111 108),(R (R Z6508 u94 94) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4121 u78 78),(R Z7710 u94 94),(R u108 Z604 108)⟩,⟨Z1502,(R Z4918 u78 78),Z1502,Z1502⟩,⟨Z2594,Z5631,Z2594,Z2594⟩,⟨(R u127 Z3259 127),(R Z6755 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z789 79),(R Z4288 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5056,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2768,(R (R Z5986 u68 68) u94 94),Z2768,Z2768⟩,⟨Z3463,(R (R Z6956 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R (R Z7087 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u90 Z905 90),Z4348,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1959 102),(R Z5085 u78 78),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),Z6044,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7305,(R u65 Z232 65)⟩,⟨Z1081,(R Z4663 u106 106),Z1081,Z1081⟩,⟨(R Z2162 u44 44),Z5239,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2988 u26 26),(R (R Z6296 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3984,(R (R Z7528 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R u28 Z1343 28),Z4801,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2510 49),(R Z5402 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3177,Z6570,Z3177,Z3177⟩⟩,⟨⟨Z688,(R Z4170 u78 78),Z7763,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4950,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R Z5732 u106 106),Z2658,Z2658⟩,⟨(R u127 Z3297 127),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7162,(R u1 Z37 1)⟩,⟨Z961,(R Z4444 u106 106),Z961,Z961⟩,⟨Z1989,(R Z5127 u78 78),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6100,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3797,(R Z7351 u94 94),(R u102 Z286 102)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4734,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5266,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6362 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4040,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u90 Z499 90)⟩,⟨(R u28 Z1400 28),Z4856,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2534 113),Z5453,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3214,(R Z6640 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z738 15),Z4224,(R Z7821 u104 104),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4985,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z5829,Z2688,Z2688⟩,⟨Z3352,(R (R Z6867 u68 68) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7206 u24 24) u88 88),Z88⟩,⟨Z986,Z4496,Z986,Z986⟩,⟨Z2083,(R Z5169 u78 78),Z2083,Z2083⟩,⟨Z2886,Z6164,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z335 79),Z3843,(R (R Z7409 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z4756 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z5314,Z2329,Z2329⟩,⟨Z3073,(R (R Z6396 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4092,(R Z7590 u104 104),(R u79 Z551 79)⟩,⟨Z1465,Z4901,Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z5508,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6715 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4251,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z5033,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z5922,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3413,Z6929,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z162,Z3690,Z7253,Z162⟩,⟨Z1048,Z4548,Z1048,Z1048⟩,⟨(R Z2134 u106 106),Z5200,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6212,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3882,(R (R Z7499 u24 24) u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1271 90),Z4779,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 Z2361 48),Z5357,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3127 63),(R Z6528 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4125 u78 78),(R Z7722 u94 94),(R u15 Z620 15)⟩,⟨Z1509,Z4922,Z1509,Z1509⟩,⟨(R u49 Z2598 49),Z5650,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R Z6762 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4303,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z5061 u78 78),Z1886,Z1886⟩,⟨(R Z2778 u38 38),(R Z5994 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3488,(R Z6990 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R Z7092 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z917,Z4358,Z917,Z917⟩,⟨(R u102 Z1969 102),(R Z5090 u78 78),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2811 63),(R Z6060 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R (R Z7311 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1085,Z4676,Z1085,Z1085⟩,⟨(R (R Z2210 u44 44) u47 47),Z5246,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2992,Z6314,Z2992,Z2992⟩⟩,⟨⟨Z459,Z4000,(R (R Z7533 u24 24) u88 88),Z459⟩,⟨Z1355,Z4811,Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z5411,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,Z6580,Z3194,Z3194⟩⟩,⟨⟨Z692,(R Z4184 u78 78),(R Z7781 u104 104),Z692⟩,⟨(R Z1630 u24 24),Z4955,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R Z5737 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3318,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R Z7177 u94 94),(R u1 Z41 1)⟩,⟨Z966,Z4460,Z966,Z966⟩,⟨Z2015,(R Z5135 u78 78),Z2015,Z2015⟩,⟨Z2855,Z6112,Z2855,Z2855⟩⟩,⟨⟨Z300,Z3811,Z7375,Z300⟩,⟨(R (R Z1128 u88 88) u94 94),Z4739,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2301,Z5290,Z2301,Z2301⟩,⟨(R u63 Z3037 63),(R (R Z6370 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4053,(R (R Z7553 u24 24) u88 88),(R u15 Z517 15)⟩,⟨(R u28 Z1404 28),Z4877,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2538 113),Z5459,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3224,Z6658,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4234,(R Z7831 u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4991,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2692 100),(R Z5844 u106 106),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3359,(R Z6878 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R (R Z7211 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4510,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2095,(R (R Z5176 u78 78) u106 106),Z2095,Z2095⟩,⟨(R (R Z2908 u88 88) u104 104),Z6176,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R (R Z7437 u94 94) u104 104),(R u79 Z344 79)⟩,⟨Z1181,(R Z4763 u78 78),Z1181,Z1181⟩,⟨Z2343,Z5324,Z2343,Z2343⟩,⟨(R u28 Z3086 28),Z6416,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z562,(R Z4096 u106 106),Z7622,Z562⟩,⟨Z1490,(R Z4905 u78 78),Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z5600,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3251 127),(R Z6728 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4264,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),(R Z5037 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),(R Z5962 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3434,(R (R Z6946 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3708,(R Z7274 u104 104),(R Z166 u36 36)⟩,⟨Z1057,Z4628,Z1057,Z1057⟩,⟨Z2143,Z5205,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6226,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3914,(R (R (R Z7514 u24 24) u88 88) u94 94),Z406⟩,⟨Z1280,Z4784,Z1280,Z1280⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z5365,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u63 Z3138 63),Z6540,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4132 u78 78),Z7737,(R u15 Z631 15)⟩,⟨Z1516,Z4929,Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z5660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6768 u68 68) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4309,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5068 u78 78),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,(R (R Z6002 u68 68) u104 104),Z2783,Z2783⟩,⟨Z3495,(R (R Z7039 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7062,(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z4322,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R Z5075 u78 78),Z1911,Z1911⟩,⟨(R u102 Z2791 102),(R Z6024 u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z7287,(R u1 Z201 1)⟩,⟨Z1069,Z4640,Z1069,Z1069⟩,⟨Z2154,Z5211,Z2154,Z2154⟩,⟨Z2968,Z6256,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),Z3950,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),(R Z4792 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u48 Z2469 48),Z5371,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u127 Z3153 127),Z6554,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4146 u78 78),Z7747,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4937,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z5701,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6790 u68 68),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R Z7127 u94 94),(R u65 Z28 65)⟩,⟨Z948,Z4366,Z948,Z948⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5100 u78 78),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2824 63),Z6070,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z261,Z3769,(R (R Z7318 u24 24) u88 88),Z261⟩,⟨Z1096,Z4704,Z1096,Z1096⟩,⟨(R u108 Z2218 108),Z5256,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3006 90),Z6342,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z477,Z4008,(R (R (R Z7539 u24 24) u88 88) u104 104),Z477⟩,⟨Z1382,Z4838,Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R Z5436 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3199,(R Z6604 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z697,Z4196,(R Z7797 u104 104),Z697⟩,⟨(R (R Z1657 u88 88) u92 92),Z4963,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2680,Z5751,Z2680,Z2680⟩,⟨Z3325,(R (R Z6836 u68 68) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R (R Z7188 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z973,Z4472,Z973,Z973⟩,⟨(R Z2028 u104 104),(R Z5143 u78 78),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,Z6130,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R (R Z7398 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1151 u24 24),Z4746,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2316 u47 47),(R Z5297 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3056 127),(R (R Z6378 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4059,(R (R Z7562 u24 24) u88 88),(R u15 Z530 15)⟩,⟨(R u28 (R Z1415 u26 26) 28),(R Z4883 u106 106),(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨(R u49 Z2543 49),Z5486,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3229 u94 94),Z6672,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4244,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5004,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2707 49),(R Z5852 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3378,Z6884,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7224,(R u65 Z128 65)⟩,⟨Z1023,(R Z4527 u106 106),Z1023,Z1023⟩,⟨Z2121,(R Z5190 u78 78),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6194,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z357,Z3874,Z7478,Z357⟩,⟨(R Z1260 u26 26),Z4769,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 Z2349 48),Z5344,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u108 Z3105 108),(R Z6494 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u28 Z579 28),Z4116,(R (R Z7698 u94 94) u104 104),(R u28 Z579 28)⟩,⟨(R Z1496 u94 94),(R Z4913 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2576 113),Z5607,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3256 127),(R Z6751 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4270,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5050,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2757,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2757,Z2757⟩,⟨Z3458,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),Z4340,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z5081 u78 78) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),Z6036,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3737,(R (R Z7293 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1074,(R Z4654 u106 106),Z1074,Z1074⟩,⟨(R Z2158 u44 44),Z5221,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2979,Z6288,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R Z3978 u78 78),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z4797,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z5398 u106 106),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3164 127),Z6564,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,(R (R Z4162 u78 78) u106 106),Z7755,Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4944,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z5729,Z2647,Z2647⟩,⟨(R u127 Z3292 127),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7144,(R u65 Z32 65)⟩,⟨Z952,Z4428,Z952,Z952⟩,⟨Z1978,(R (R Z5120 u78 78) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6088,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3793,(R (R Z7346 u94 94) u104 104),(R Z273 u38 38)⟩,⟨Z1112,Z4730,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5262,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3019 63),(R (R Z6352 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4028,(R (R Z7544 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R Z1392 u92 92),(R Z4852 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2531 113),(R Z5447 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3208,Z6624,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),Z4208,Z7814,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,(R Z5821 u106 106),Z2684,Z2684⟩,⟨Z3333,(R Z6855 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R Z7202 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z980,(R Z4488 u106 106),Z980,Z980⟩,⟨Z2040,(R (R Z5165 u78 78) u106 106),Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R Z6144 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,(R (R Z7405 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1167,(R Z4751 u78 78),Z1167,Z1167⟩,⟨Z2326,Z5310,Z2326,Z2326⟩,⟨(R u127 Z3063 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4072,(R (R Z7566 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1452,(R Z4888 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z5493 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3237 63),Z6712,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4248,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,Z5010,Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z5872,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3397,(R Z6906 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3684,(R Z7245 u94 94),Z146⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨(R Z2130 u106 106),Z5195,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6204,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3879,(R (R Z7495 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1265 90),Z4776,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,Z5351,Z2355,Z2355⟩,⟨(R u108 Z3114 108),(R Z6510 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4122 u78 78),(R (R Z7714 u94 94) u104 104),(R (R Z612 u68 68) u92 92)⟩,⟨Z1503,(R Z4919 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2595 49),(R Z5635 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3260 127),(R Z6758 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4292,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z5057 u78 78),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R Z2774 u38 38),(R (R Z5988 u68 68) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3464,(R (R Z6957 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4350,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1960 102),(R Z5086 u78 78),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R (R Z7307 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1082,(R Z4664 u106 106),Z1082,Z1082⟩,⟨Z2189,(R Z5240 u106 106),Z2189,Z2189⟩,⟨(R Z2989 u26 26),(R Z6308 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3987,(R (R Z7529 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u28 Z1344 28),Z4802,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u49 Z2511 49),Z5405,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3182,Z6572,Z3182,Z3182⟩⟩,⟨⟨Z689,(R Z4172 u78 78),Z7765,Z689⟩,⟨Z1606,Z4951,Z1606,Z1606⟩,⟨Z2665,(R Z5733 u106 106),Z2665,Z2665⟩,⟨(R u127 Z3299 127),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7169,(R u1 Z38 1)⟩,⟨Z963,Z4448,Z963,Z963⟩,⟨Z1990,(R Z5130 u78 78),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6102,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3799,Z7356,(R u102 Z289 102)⟩,⟨(R Z1125 u88 88),Z4735,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z5267,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3030 63),(R (R Z6364 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4044,(R (R (R Z7549 u24 24) u88 88) u104 104),(R (R Z507 u78 78) u106 106)⟩,⟨(R u28 Z1401 28),Z4857,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2535 113),Z5456,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3215,(R Z6646 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4226 u106 106),(R Z7822 u104 104),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),Z5835,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3353,(R (R Z6868 u68 68) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R (R Z7207 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u28 Z990 28),Z4502,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2084,(R Z5170 u78 78),Z2084,Z2084⟩,⟨Z2896,Z6168,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R (R Z7410 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z4757 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z5315,Z2330,Z2330⟩,⟨(R u28 Z3075 28),(R (R Z6398 u24 24) u88 88),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4093 u106 106),Z7596,(R u79 Z555 79)⟩,⟨Z1467,Z4902,Z1467,Z1467⟩,⟨(R u49 Z2551 49),Z5587,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4252,Z758,Z758⟩,⟨(R Z1789 u36 36),Z5034,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R Z5954 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3417,(R (R Z6932 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,Z7256,(R Z163 u36 36)⟩,⟨Z1051,Z4550,Z1051,Z1051⟩,⟨Z2135,(R Z5201 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6218,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3885,(R (R Z7500 u24 24) u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1273,Z4781,Z1273,Z1273⟩,⟨(R u48 Z2364 48),Z5360,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3128 63),(R Z6532 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4126 u78 78),(R Z7727 u94 94),(R u15 Z621 15)⟩,⟨Z1510,Z4924,Z1510,Z1510⟩,⟨(R u49 Z2606 49),Z5652,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3264,(R Z6763 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4304,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5062 u78 78),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R Z5996 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3489,(R Z7018 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7093 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z922,Z4359,Z922,Z922⟩,⟨(R u102 Z1970 102),(R Z5091 u78 78),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2814 63),Z6062,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3763,(R (R (R Z7313 u24 24) u88 88) u104 104),Z244⟩,⟨Z1086,Z4684,Z1086,Z1086⟩,⟨(R (R Z2211 u44 44) u47 47),Z5247,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u90 Z2995 90),(R Z6324 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z463,Z4002,(R (R Z7535 u24 24) u88 88),Z463⟩,⟨Z1356,Z4812,Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z5415,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,Z6588,Z3195,Z3195⟩⟩,⟨⟨Z693,(R Z4186 u78 78),Z7783,Z693⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z4958,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2672 u36 36),Z5740,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3319,(R Z6812 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7178,(R u1 Z42 1)⟩,⟨Z967,Z4464,Z967,Z967⟩,⟨Z2016,(R Z5136 u78 78),Z2016,Z2016⟩,⟨Z2859,(R (R Z6114 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3813,Z7387,(R u15 Z305 15)⟩,⟨Z1129,Z4740,Z1129,Z1129⟩,⟨Z2302,Z5291,Z2302,Z2302⟩,⟨(R u127 Z3045 127),(R (R Z6372 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4055,(R (R Z7554 u24 24) u88 88),(R u15 Z518 15)⟩,⟨(R u28 Z1411 28),Z4878,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2539 113),Z5461,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3225 u94 94),Z6660,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4236,Z7837,(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4995 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2693 100),(R Z5845 u106 106),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3372,(R Z6879 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R (R Z7212 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4512,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2096,(R (R Z5177 u78 78) u106 106),Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6178 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R Z7440 u94 94),(R u79 Z346 79)⟩,⟨Z1235,(R Z4765 u78 78),Z1235,Z1235⟩,⟨Z2344,Z5325,Z2344,Z2344⟩,⟨(R u28 Z3089 28),Z6428,(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨Z565,Z4098,(R (R Z7690 u94 94) u104 104),Z565⟩,⟨Z1491,(R Z4906 u78 78),Z1491,Z1491⟩,⟨(R u113 Z2572 113),(R Z5601 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),(R Z6731 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4265,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1799 100),(R Z5039 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),(R Z5964 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3445,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3710,(R Z7277 u104 104),(R Z167 u36 36)⟩,⟨Z1058,Z4630,Z1058,Z1058⟩,⟨Z2144,Z5206,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6228,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3922,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u1 Z408 1)⟩,⟨Z1287,Z4786,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5366 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3139 63),(R Z6542 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4138 u78 78),Z7740,(R u15 Z634 15)⟩,⟨Z1520,(R Z4930 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2623 113),Z5661,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),(R Z6775 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4311,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5070 u78 78),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R Z6004 u68 68) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3496,Z7047,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39881 ok39881)
