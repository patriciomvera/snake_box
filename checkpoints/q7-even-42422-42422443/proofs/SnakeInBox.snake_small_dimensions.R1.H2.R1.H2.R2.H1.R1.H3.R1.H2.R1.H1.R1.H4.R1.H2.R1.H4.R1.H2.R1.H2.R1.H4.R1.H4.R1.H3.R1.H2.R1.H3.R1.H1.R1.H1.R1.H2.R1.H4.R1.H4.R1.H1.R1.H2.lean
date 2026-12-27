import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s23458 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116994973108994106) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 981886979388473402) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 801715505831755784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599003) (lf 8707773037675025088580) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885787659) (lf 131948911886360) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 9298276019115222040654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126020317460381850) (lf 9002812825677532119052) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105585)) (node (node (lf 14161207443) (lf 810733699129049116) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 909808494965243924) (lf 8120705081) (lf 8120705081)) (node (lf 7449976939) (lf 7969939277134040809492) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 86322065875085) (lf 1117002666804314156) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 118753631862854) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056519836713138) (lf 882796791798988838) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1135024764781297750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 466953) (lf 981894675969933376) (lf 466953) (lf 466953)) (node (lf 64327135158293) (lf 74772159971336) (lf 64327135158293) (lf 64327135158293)) (node (lf 1711438235534524524) (lf 9003074068540780544074) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 24740957921293) (lf 102258876825624) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170917) (lf 9298276025712291807322) (lf 12148170917) (lf 12148170917)) (node (lf 1892581) (lf 7969903243938975268876) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 98966516703378) (lf 900805693018800156) (lf 98966516703378) (lf 98966516703378)) (node (lf 12550824091) (lf 90166329475108) (lf 12550824091) (lf 12550824091)) (node (lf 68726792478765) (lf 7969759141945038684196) (lf 68726792478765) (lf 68726792478765)) (lf 3342663)) (node (node (lf 270351) (lf 837765192497971246) (lf 270351) (lf 270351)) (node (lf 119310502109321) (lf 1099008059235991647) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104664461493) (lf 9002839863767970807850) (lf 139104664461493) (lf 139104664461493)) (lf 89619861536784))) (node (node (node (lf 11074117765) (lf 819734302656217104) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 1117012562409111616) (lf 59926403964941) (lf 59926403964941)) (node (lf 135254427492502) (lf 6051198665889813790732) (lf 135254427492502) (lf 135254427492502)) (lf 2072813)) (node (node (lf 5301985295) (lf 1080973869248479256) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 860285394489851912) (lf 31339772796967) (lf 31339772796967)) (node (lf 958565) (lf 738671708118220820) (lf 958565) (lf 958565)) (lf 3490079)) (node (node (lf 31338296188949) (lf 9298122869240100470812) (lf 31338296188949) (lf 31338296188949)) (node (lf 532543) (lf 105014501179430) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 882795692287361060) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 1237135) (lf 98961684168756) (lf 1237135) (lf 1237135)) (node (lf 5436432397) (lf 7231790284410349322248) (lf 5436432397) (lf 5436432397)) (node (lf 16712130743) (lf 909824986633027634) (lf 16712130743) (lf 16712130743)) (lf 113260637044760))) (node (node (node (lf 747680011046158471) (lf 810733698323546136) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1966254) (lf 9150548940839411433544) (lf 1966254) (lf 1966254)) (node (lf 16711885015) (lf 8707601870102859120652) (lf 16711885015) (lf 16711885015)) (lf 2023663)) (node (node (lf 9731956877) (lf 1135024762163740696) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 860277698176778252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 7453313349478921994260) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 12550643867) (lf 900822184887795756) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 105015709139000) (lf 1663171) (lf 1663171)) (node (lf 16175194349) (lf 1062939679261327396) (lf 16175194349) (lf 16175194349)) (lf 3211625)) (node (node (lf 417827) (lf 9298276004821570879540) (lf 417827) (lf 417827)) (node (lf 13893189774) (lf 7969732104954111623176) (lf 13893189774) (lf 13893189774)) (node (lf 141303956283609) (lf 7969903268128231079992) (lf 141303956283609) (lf 141303956283609)) (lf 131952334995500)))) (node (node (node (node (lf 1106053) (lf 136350381572160) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 8855337977568157040698) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222074355730) (lf 7453313342881852227592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 7969939303522319876164) (lf 16846250203) (lf 16846250203))) (node (node (lf 9597722763) (lf 98960341893144) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 1135024762163740756) (lf 31339638579237) (lf 31339638579237)) (node (lf 16913219740) (lf 828739302619283468) (lf 16913219740) (lf 16913219740)) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 819740898383806492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 1098959680724262932) (lf 12416630964) (lf 12416630964)) (node (lf 16040960235) (lf 6272640672762163413028) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 10537361549) (lf 117653516222508) (lf 10537361549) (lf 10537361549)) (node (lf 5973286983) (lf 1062960569982378058) (lf 5973286983) (lf 5973286983)) (node (lf 66528305913909) (lf 1062940778772873254) (lf 66528305913909) (lf 66528305913909)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 79169132363792) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 113255335444544) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 909801896888844296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599021) (lf 1098997064119550032) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321394720907) (lf 109955995140120) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622757) (lf 105015306608690) (lf 12416622757) (lf 12416622757)) (node (lf 1876131) (lf 1062926485121794060) (lf 1876131) (lf 1876131)) (lf 3408153)) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 1237015) (lf 1237015)) (node (lf 16845856923) (lf 1062939679261188132) (lf 16845856923) (lf 16845856923)) (node (lf 68726792429613) (lf 801730898323456036) (lf 68726792429613) (lf 68726792429613)) (lf 3440975)) (node (node (lf 778267) (lf 981880382318706734) (lf 778267) (lf 778267)) (node (lf 118760746287240) (lf 6272523563778688778248) (lf 118760746287240) (lf 118760746287240)) (node (lf 1117027414004498612) (lf 7748542331546732412970) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 927831143100301328))) (node (node (node (lf 13221798021) (lf 1116971880478670864) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 927851480038883400) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 666609716033650700) (lf 66526426882133) (lf 66526426882133)) (lf 1007735)) (node (node (lf 13892722831) (lf 963883575726948376) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 105012487831560) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 9002749779680795328532) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 84626873552489231146975240) (lf 900815587817930796) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1062954526560845862) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 9002893903664964468772) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 2214830105) (lf 900818887158333492) (lf 2214830105) (lf 2214830105)) (node (lf 7315529797) (lf 7748299118475156291592) (lf 7315529797) (lf 7315529797)) (node (lf 16577781943) (lf 1098976173398556722) (lf 16577781943) (lf 16577781943)) (lf 138549404860440))) (node (node (node (lf 40133852274697) (lf 927827290380009496) (lf 40133852274697) (lf 40133852274697)) (node (lf 92484965266054652776169490) (lf 9298140907827865796680) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 7231871351402665394188) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 10805715085) (lf 783712100156801052) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 882782499154460684) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 8707691946493453205524) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 12550627467) (lf 113254932676652) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 1098983324787834936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852679251) (lf 9002983975657512042532) (lf 7852679251) (lf 7852679251)) (lf 3375473)) (node (node (lf 1466531) (lf 1080963973643763766) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 6789149491433807593480) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315284696) (lf 1098979471933440056) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 95668450885678)))) (node (node (node (node (lf 1597573) (lf 1080973869248479267) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 1135009369000935482) (lf 2617548809) (lf 2617548809)) (node (lf 1089988771729391762) (lf 9002839845076273135624) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 9003074065242245660740) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 1116991671687872536) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 1135039055815114836) (lf 64324987412517) (lf 64324987412517)) (node (lf 2105561) (lf 7453367388276404027404) (lf 2105561) (lf 2105561)) (lf 3318163)) (node (node (lf 46732801155093) (lf 7379535384781250838556) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 860288694903832612) (lf 16644513974) (lf 16644513974)) (node (lf 16040943819) (lf 747687703466000420) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 10805813389) (lf 1080981565829988396) (lf 10805813389) (lf 10805813389)) (node (lf 44535120437257) (lf 129749620490303) (lf 44535120437257) (lf 44535120437257)) (node (lf 112434676543674628493180980) (lf 1098969576328790054) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 702640709660016656) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715851) (lf 117653516222528) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151126) (lf 945830694042075144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050869)) (node (node (lf 79174300680324) (lf 119852807749656) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025317) (lf 129755190755423) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891)) (lf 3522841)) (node (node (lf 12282159251) (lf 8855364982673246896156) (lf 12282159251) (lf 12282159251)) (node (lf 16980074677) (lf 1098968476817285156) (lf 16980074677) (lf 16980074677)) (node (lf 1135039063399416036) (lf 7231952429390097743908) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244369)) (node (node (lf 86441664369572614215221262) (lf 1135002771931168814) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 630578719991365640) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147507) (lf 8707836073776157229098) (lf 8121147507) (lf 8121147507)) (lf 89620666875928))) (node (node (node (lf 4764803079) (lf 8855337954478412857360) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 9298086864632337252424) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 6272631652368769122316) (lf 66526426882073) (lf 66526426882073)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 117653516222488) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 74773166686216) (lf 135802102669463) (lf 135802102669463)) (node (lf 6778560549) (lf 7748380189865518874644) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 84628054252200188107194376) (lf 1080962874132037676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1441222253865320504) (lf 105014769614890) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911055) (lf 1098968476817080356) (lf 16040911055) (lf 16040911055)) (lf 3514795)) (node (node (lf 4362346521) (lf 9298059832039456702516) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (node (lf 8121147509) (lf 7453367412465659838520) (lf 8121147509) (lf 8121147509)) (lf 927831143905607708))) (node (node (node (lf 110510650499205) (lf 98959536521240) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816619602099) (lf 963883575726997582) (lf 102816619602099) (lf 102816619602099)) (node (lf 12765696389844702937114) (lf 6789167508031340363788) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8658034801)) (node (node (lf 3422724115) (lf 927827290380140572) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 945832893937762316) (lf 66524279136281) (lf 66524279136281)) (node (lf 991335) (lf 7969876226739257507860) (lf 991335) (lf 991335)) (lf 3473719)) (node (node (lf 1286173) (lf 131948912050220) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 945863680263340100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846332147) (lf 765703201487142950) (lf 16846332147) (lf 16846332147)) (lf 3539313)) (node (node (lf 98967120789636) (lf 8043681236124437119030) (lf 98967120789636) (lf 98967120789636)) (node (lf 62127843434513) (lf 8707610875103090622472) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315055288) (lf 8707836081472738623544) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204363) (lf 1117005968225271886) (lf 1204363) (lf 1204363)) (node (lf 319497) (lf 9298140900131284402234) (lf 319497) (lf 319497)) (node (lf 64327403610195) (lf 7748515291257270468616) (lf 64327403610195) (lf 64327403610195)) (node (lf 14020102025499227619436) (lf 134148203872326) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624500363) (lf 100061195714584) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 9298140915524447191126) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 8707745985290935238668) (lf 843877) (lf 843877)) (lf 3440913)) (node (node (lf 83418980840616371454885892) (lf 85767544635420) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957909034) (lf 90166329393188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772246187) (lf 6789167521225479897124) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 10537312397) (lf 1117024657037197356) (lf 10537312397) (lf 10537312397)) (node (lf 5973352521) (lf 1062964968028889170) (lf 5973352521) (lf 5973352521)) (node (lf 139104664576181) (lf 828755794622611498) (lf 139104664576181) (lf 139104664576181)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 900799095143497744) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 981902372551442496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415255) (lf 9002956938666584981512) (lf 135804250415255) (lf 135804250415255)) (lf 2105597)) (node (node (lf 3154255887) (lf 927851479636181016) (lf 3154255887) (lf 3154255887)) (node (lf 16443154581) (lf 666607518017028104) (lf 16443154581) (lf 16443154581)) (node (lf 1990819) (lf 6789140490831622602772) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 14429905047) (lf 1116978477548601372) (lf 14429905047) (lf 14429905047)) (node (lf 16912957596) (lf 882810541465698342) (lf 16912957596) (lf 16912957596)) (node (lf 138554371817700) (lf 8707691955289546227748) (lf 138554371817700) (lf 138554371817700)) (lf 3293523)) (node (node (lf 1564833) (lf 819754092523339828) (lf 1564833) (lf 1564833)) (node (lf 1053962173196812426) (lf 6124985639985762959368) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986667575) (lf 882803388868755506) (lf 7986667575) (lf 7986667575)) (lf 100066497314840))) (node (node (node (lf 10134560903) (lf 8855401004873196158992) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1117002666804412488) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 738667309400621068) (lf 66526426767385) (lf 66526426767385)) (lf 2105535)) (node (node (lf 10035172900632860393480) (lf 138546787287064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 1062924286098661384) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547845) (lf 801722102230433812) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 3959644171) (lf 963870381587218476) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 97862910869554) (lf 581699) (lf 581699)) (node (lf 1974385) (lf 8707773020082839044132) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 1319057) (lf 8043744285419708792884) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 7231862342004387381256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955258445950812216) (lf 8707746009480191049784) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 10939269164))) (node (node (node (lf 109960357789828) (lf 113254932512792) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213631667) (lf 8043744299713359953998) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569883) (lf 7969759128750899150860) (lf 14698569883) (lf 14698569883)) (lf 17249050865)) (node (node (lf 10403094675) (lf 1080949679992438812) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 860277698713649172) (lf 3825639449) (lf 3825639449)) (node (lf 925769) (lf 945837291111841812) (lf 925769) (lf 925769)) (lf 3440955)) (node (node (lf 1279039888305635348) (lf 109956800512044) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217821735768226848834) (lf 1098986069003329604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243)) (lf 3342709)) (node (node (lf 1026919682161262724) (lf 1116992771199762486) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843385361) (lf 7453250292487068925960) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389615675) (lf 972885277557702724) (lf 8389615675) (lf 8389615675)) (lf 1116992774085738550))))) (node (node (node (node (node (lf 155655) (lf 113260637044800) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 1116994970222854202) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 7748434226463977652232) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980598971) (lf 972885277557784644) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885804043) (lf 136347495268376) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 981902372551442516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2072795) (lf 7231952416195958210572) (lf 2072795) (lf 2072795)) (lf 3162371)) (node (node (lf 12013756563) (lf 7379508363183486566428) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 81370236452884) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742795) (lf 9002956945263654748180) (lf 7315742795) (lf 7315742795)) (lf 3440961)) (node (node (lf 10537361557) (lf 1135017065582231596) (lf 10537361557) (lf 10537361557)) (node (lf 4899528773) (lf 129749620613190) (lf 4899528773) (lf 4899528773)) (node (lf 2007157) (lf 7748515307749944885286) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 1089541) (lf 1135039058432458864) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1080973869248479296) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 945830694041993224) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105067245805) (lf 1062964968028782672) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946296333) (lf 102260219002904) (lf 1946296333) (lf 1946296333)) (node (lf 12148170901) (lf 9298276037806919712880) (lf 12148170901) (lf 12148170901)) (node (lf 1925349) (lf 8707773006888699510796) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 98966046916740) (lf 7896107269240841109532) (lf 98966046916740) (lf 98966046916740)) (node (lf 16845856947) (lf 945860936114782244) (lf 16845856947) (lf 16845856947)) (node (lf 8389533805) (lf 8707628904894762926116) (lf 8389533805) (lf 8389533805)) (lf 3162443)) (node (node (lf 778273) (lf 900815587818078254) (lf 778273) (lf 778273)) (node (lf 14497161412) (lf 5460866824533992112136) (lf 14497161412) (lf 14497161412)) (node (lf 1135043461982863588) (lf 882798990822244394) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89619861700624))) (node (node (node (lf 13221601413) (lf 9150404794865009737744) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1135026961187029056) (lf 59926403915789) (lf 59926403915789)) (node (lf 135254360342678) (lf 6789068428839538032652) (lf 135254360342678) (lf 135254360342678)) (lf 1056891)) (node (node (lf 9731956875) (lf 1117002666804314136) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 860288693024784392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827461) (lf 7748371182666264117268) (lf 827461) (lf 827461)) (lf 3178789)) (node (node (lf 31337759285257) (lf 9150566931048665137180) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 91265841102886) (lf 516155) (lf 516155)) (node (lf 110620845065368920025317422) (lf 7748515306650433257508) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135)) (node (node (lf 1564815) (lf 1080962874132135988) (lf 1564815) (lf 1564815)) (node (lf 7315480645) (lf 666607516339306504) (lf 7315480645) (lf 7315480645)) (node (lf 16577880279) (lf 945853783786258482) (lf 16577880279) (lf 16577880279)) (lf 10939432984))) (node (node (node (lf 1122313) (lf 819740897712504856) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 9298122893429356281928) (lf 16107552912) (lf 16107552912)) (node (lf 136903762043081) (lf 9002749775282748817420) (lf 136903762043081) (lf 136903762043081)) (lf 2023615)) (node (node (lf 9731956873) (lf 1117012562409111576) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 738667311078342668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 909415) (lf 828743700665794580) (lf 909415) (lf 909415)) (lf 3162419)) (node (node (lf 14698127515) (lf 963872580610506796) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 101161445752888) (lf 1728707) (lf 1728707)) (node (lf 17248952557) (lf 1098968476817162276) (lf 17248952557) (lf 17248952557)) (lf 3309929)) (node (node (lf 1351843) (lf 900819985864589366) (lf 1351843) (lf 1351843)) (node (lf 130855776895118) (lf 8707601867903835865096) (lf 130855776895118) (lf 130855776895118)) (node (lf 141303956283577) (lf 8707773031077955321912) (lf 141303956283577) (lf 141303956283577)) (lf 136350381572140)))) (node (node (node (node (lf 1138821) (lf 136352529055808) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 981886979388637242) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 828737103596027912) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 9002956971651933814852) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403029131) (lf 900818886352863256) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 1080983764853276756) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 7969822179145682452492) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 860278799299035172) (lf 136351858475188) (lf 136351858475188)) (node (lf 16846266603) (lf 6789149506826970382372) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 1286299) (lf 131948912214060) (lf 1286299) (lf 1286299)) (node (lf 4899528713) (lf 1098989367538212938) (lf 4899528713) (lf 4899528713)) (node (lf 68727329169461) (lf 909818389563260966) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 927820693310210064) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 981897974504865856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 7748542312855034740744) (lf 1761367) (lf 1761367)) (node (lf 16980599021) (lf 1099008059235991632) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321394720901) (lf 113254932676632) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622741) (lf 105015709261880) (lf 12416622741) (lf 12416622741)) (node (lf 1925351) (lf 1098955282677628940) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 3691192343) (lf 9298059818845317169180) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 1062954526426628132) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389500973) (lf 801730898994544676) (lf 8389500973) (lf 8389500973)) (lf 3490127)) (node (node (lf 778263) (lf 1116988373153087534) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 6789032397843495747592) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980596) (lf 8707773023381373927466) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 89619862028304))) (node (node (node (lf 7231862348606289805445) (lf 7600959357463881646096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 7896134315027861192776) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603545) (lf 7748299120674179547148) (lf 48934106603545) (lf 48934106603545)) (lf 1007727)) (node (node (lf 11745222795) (lf 981897974504865816) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 74773166604296) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693605) (lf 6789149498030877360148) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 84628054144109948558278664) (lf 819754091852234796) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 1062940778773078054) (lf 1564855) (lf 1564855)) (node (lf 16175194287) (lf 909817289648947236) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 2214830097) (lf 8043681235024925491252) (lf 2214830097) (lf 2214830097)) (node (lf 5436383245) (lf 7969660047360073564168) (lf 5436383245) (lf 5436383245)) (node (lf 16577650871) (lf 9002956961756329164850) (lf 16577650871) (lf 16577650871)) (lf 89620667007004))) (node (node (node (lf 4899086345) (lf 963856087935844376) (lf 4899086345) (lf 4899086345)) (node (lf 92487031319406406334308386) (lf 9150666034429723279432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12765696389844703002698) (lf 747674509326467084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 8658067577)) (node (node (lf 10805715081) (lf 819740897712635932) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 76972189859852) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 9002839851673342902292) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 14698111115) (lf 5637668908) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 107758515437636) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219)) (lf 3408241)) (node (node (lf 1351717) (lf 1116992771199598646) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 7453232278088559411208) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284664) (lf 7969939296925250109496) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 900815593925050414)))) (node (node (node (node (lf 1138823) (lf 1080973869248479299) (lf 1138823) (lf 1138823)) (node (lf 319525) (lf 9150548933142830039098) (lf 319525) (lf 319525)) (node (lf 1089990970752647314) (lf 882780298453483528) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732084845) (lf 115454224498758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624270987) (lf 100059853537304) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 1135043453861691476) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777825) (lf 882782498147827724) (lf 1777825) (lf 1777825)) (lf 3326211)) (node (node (lf 46732801187861) (lf 7896044218846057807900) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513972) (lf 882810541331480612) (lf 16644513972) (lf 16644513972)) (node (lf 16040943787) (lf 7969741127546529169444) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 10805813389) (lf 1117010363385823276) (lf 10805813389) (lf 10805813389)) (node (lf 5973286981) (lf 129749620613200) (lf 5973286981) (lf 5973286981)) (node (lf 112434676557187076642734132) (lf 9002956955159259398182) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 7379400270195359711248) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 131948912214080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038939215052822) (lf 972852292208951304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050869)) (node (node (lf 85771571798154) (lf 131948912050200) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702591025301) (lf 134153237332063) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925315) (lf 9002983962463372509196) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 14429642899) (lf 9150512887853136592924) (lf 14429642899) (lf 14429642899)) (node (lf 16980025501) (lf 860280998456541222) (lf 16980025501) (lf 16980025501)) (node (lf 1135039063399416036) (lf 7453313358275015016484) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162451)) (node (node (lf 1319067) (lf 9298122879135705120814) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212802) (lf 8707493781512778776584) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147495) (lf 828760193340211250) (lf 8121147495) (lf 8121147495)) (lf 10939105304))) (node (node (node (lf 2617368583) (lf 9298059812248247402512) (lf 2617368583) (lf 2617368583)) (node (lf 11745452175) (lf 963880277192114248) (lf 11745452175) (lf 11745452175)) (node (lf 66526426865737) (lf 6567779557548658819084) (lf 66526426865737) (lf 66526426865737)) (lf 2105595)) (node (node (lf 13892968591) (lf 119852807913496) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 945860934235734024) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443613413) (lf 9002758786880050085908) (lf 16443613413) (lf 16443613413)) (lf 3260715)) (node (node (lf 1269787) (lf 1116991671687872556) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 1062942977796333610) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911023) (lf 909817290051633188) (lf 16040911023) (lf 16040911023)) (lf 3162467)) (node (node (lf 4362346513) (lf 9150512901047276126260) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 6272631650169745866760) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131097) (lf 882806687403638840) (lf 8121131097) (lf 8121131097)) (lf 95668450738220))) (node (node (node (lf 79174032212100) (lf 100059182366744) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617462112403) (lf 981897974504915022) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825607806998102042) (lf 7231889365801174908940) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8658034753)) (node (node (lf 5570207763) (lf 85767544471580) (lf 5570207763) (lf 5570207763)) (node (lf 4362543157) (lf 972854491702034444) (lf 4362543157) (lf 4362543157)) (node (lf 843849) (lf 9002893894868871446548) (lf 843849) (lf 843849)) (lf 3506487)) (node (node (lf 15944730714125) (lf 136347495432236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 972885278027612228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443662547) (lf 8707628905994274553894) (lf 16443662547) (lf 16443662547)) (lf 3178869)) (node (node (lf 125356406513826) (lf 8855337975369133785142) (lf 125356406513826) (lf 125356406513826)) (node (lf 7583965257) (lf 9002758780282980319240) (lf 7583965257) (lf 7583965257)) (node (lf 1153058410180837560) (lf 9002983986652628320312) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 819754099167117364)))) (node (node (node (node (lf 1335435) (lf 1135020366734786638) (lf 1335435) (lf 1335435)) (node (lf 3825508361) (lf 9298276008120105762874) (lf 3825508361) (lf 3825508361)) (node (lf 48933972369429) (lf 7969876220142187741192) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711438235534573684) (lf 972888576092667978) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7453250302387237781643) (lf 981884780365135896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622771) (lf 9298239994716249522262) (lf 12416622771) (lf 12416622771)) (node (lf 942181) (lf 9002893890470824935436) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 83418980840616371656237060) (lf 963856087936139292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751532957909018) (lf 909832139095752740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941613) (lf 7231889378995314442276) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 1286293) (lf 1135039055815114796) (lf 1286293) (lf 1286293)) (node (lf 48933703852041) (lf 1098993765584724050) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104933028069) (lf 828755795293700138) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 1080943082922672144) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 1080981565829988416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135254427492562) (lf 8707836055084459556872) (lf 135254427492562) (lf 135254427492562)) (lf 16980549869)) (node (node (lf 5301739535) (lf 109956800512024) (lf 5301739535) (lf 5301739535)) (node (lf 134702322458773) (lf 860277697908342792) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929278100447367282850) (lf 7231862348601457147924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 963870385950048390) (lf 8043744272225569259548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138550948823196) (lf 882796792805621798) (lf 138550948823196) (lf 138550948823196)) (node (lf 138554573168868) (lf 9002839860469435924516) (lf 138554573168868) (lf 138554573168868)) (lf 3342675)) (node (node (lf 1269911) (lf 819754093865517108) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 6272559592575707807752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 9002893911361545863218) (lf 16712130803) (lf 16712130803)) (lf 102265520603160))) (node (node (node (lf 11208302727) (lf 9298122862643030704144) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1135017065582329928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900403601495457864) (lf 7453223273088327909388) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2056439)) (node (node (lf 10035389081661512728588) (lf 981902372551442456) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 1098983321566609416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547813) (lf 801722102901522452) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 6107389979) (lf 1080963973643681836) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 1062947375842844722) (lf 614467) (lf 614467)) (node (lf 7584211053) (lf 9002920925262728740900) (lf 7584211053) (lf 7584211053)) (lf 3309923)) (node (node (lf 303139) (lf 9150548929844295155764) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 738665110377365512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775554777) (lf 9002893914660080746552) (lf 136905775554777) (lf 136905775554777)) (lf 113260637044780))) (node (node (node (lf 109960827576454) (lf 5637505048) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213598867) (lf 9298122896727891165262) (lf 133603213598867) (lf 133603213598867)) (node (lf 16846119115) (lf 6789203536828359393292) (lf 16846119115) (lf 16846119115)) (lf 2105597)) (node (node (lf 12013707411) (lf 1116978477548273692) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 738671709124853780) (lf 8120639541) (lf 8120639541)) (node (lf 991305) (lf 972858889278717972) (lf 991305) (lf 991305)) (lf 3506491)) (node (node (lf 1279039888305635340) (lf 963880277192015916) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217785703672605851654) (lf 111057050353734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315731) (lf 7969822193439333613606) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 1368103) (lf 9298122883533751631926) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 765686708812726280) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8255135803) (lf 1098986069003124804) (lf 8255135803) (lf 8255135803)) (lf 102265520652346))))) (node (node (node (node (node (lf 286739) (lf 117658683621440) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1135009369000771642) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 9002812823478508863496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 1062957271447371844) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033517067) (lf 138546786959384) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 1080981565829988436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794205) (lf 828739301948194828) (lf 1794205) (lf 1794205)) (lf 3187075)) (node (node (lf 14161240211) (lf 8855247889082935050268) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 945837291984273428) (lf 8120639513) (lf 8120639513)) (node (lf 7315742763) (lf 9002983966861419020308) (lf 7315742763) (lf 7315742763)) (lf 3473729)) (node (node (lf 10537361557) (lf 963883575726948396) (lf 10537361557) (lf 10537361557)) (node (lf 5436416071) (lf 134148203995206) (lf 5436416071) (lf 5436416071)) (node (lf 66528306159701) (lf 8707745999584586399782) (lf 66528306159701) (lf 66528306159701)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 79167790186512) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 1117002666804314176) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 972852292208869384) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599029) (lf 1098993765584617552) (lf 16980599029) (lf 16980599029))) (node (node (lf 3020038157) (lf 1116994970222805016) (lf 3020038157) (lf 3020038157)) (node (lf 16443154611) (lf 105012756471820) (lf 16443154611) (lf 16443154611)) (node (lf 1990885) (lf 9002920912068589207564) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 810733704834072708) (lf 8043681221830785957916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550758555) (lf 945846088077295652) (lf 12550758555) (lf 12550758555)) (node (lf 68727060930605) (lf 6789203550022498926628) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 221207) (lf 95663149285422) (lf 221207) (lf 221207)) (node (lf 13490487432) (lf 6051162634893771505672) (lf 13490487432) (lf 13490487432)) (node (lf 9298276040563618513076) (lf 8707746001783609655338) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89619861864464))) (node (node (node (lf 11074183301) (lf 7379535378184181071888) (lf 11074183301) (lf 11074183301)) (node (lf 1351139264859291660) (lf 1117024657037197376) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 1056887)) (node (node (lf 9731956871) (lf 1135017065582231576) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 882810539452432392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 827429) (lf 7969732111551181389844) (lf 827429) (lf 827429)) (lf 3195173)) (node (node (lf 48929945329673) (lf 9150666010240467468316) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 945860936248999974) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 7969876235535350530084) (lf 16175194347) (lf 16175194347)) (lf 3178841)) (node (node (lf 855771900466610318) (lf 1116991671687970868) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5033730061) (lf 7453151213295266594824) (lf 5033730061) (lf 5033730061)) (node (lf 16577880247) (lf 972875381953134642) (lf 16577880247) (lf 16577880247)) (lf 119857706909720))) (node (node (node (lf 1677795335) (lf 85766202163224) (lf 1677795335) (lf 1677795335)) (node (lf 1966224) (lf 8855419050058031251528) (lf 1966224) (lf 1966224)) (node (lf 16711885001) (lf 6272640659568023879692) (lf 16711885001) (lf 16711885001)) (lf 1958079)) (node (node (lf 88520417976457) (lf 1117024657037197336) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 860278797688422412) (lf 1515577) (lf 1515577)) (node (lf 843847) (lf 7748461254658811691028) (lf 843847) (lf 843847)) (lf 3227955)) (node (node (lf 12550627475) (lf 1080966172666970156) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 972882535221231672) (lf 1613893) (lf 1613893)) (node (lf 140753663541484) (lf 9002956954059747770404) (lf 140753663541484) (lf 140753663541484)) (lf 3211631)) (node (node (lf 1368227) (lf 100061195796534) (lf 1368227) (lf 1368227)) (node (lf 15973605518) (lf 9002749773083725561864) (lf 15973605518) (lf 15973605518)) (node (lf 136905641107641) (lf 972878680488017976) (lf 136905641107641) (lf 136905641107641)) (lf 136352529055788)))) (node (node (node (node (lf 1204357) (lf 138549404860480) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1080966172667183162) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 7969822176946659196936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 8707836088069808390212) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476770955) (lf 927840484519739416) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 1117012562409111636) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 8707691942095406694412) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 29139004497941) (lf 7896026204447548293148) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475188) (lf 860280998322323492) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906726091) (lf 7231871364596804927524) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 10805813397) (lf 136347495596076) (lf 10805813397) (lf 10805813397)) (node (lf 48933703852101) (lf 115455096930384) (lf 48933703852101) (lf 48933703852101)) (node (lf 112434676557187077582389332) (lf 7748542329347709157414) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 963849490866044944) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 1117005965339246656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587207) (lf 8707773004689676255240) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072827) (lf 9002984000946279481426) (lf 2072827) (lf 2072827))) (node (node (lf 702640716170477700) (lf 5637668888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187381) (lf 107764958093380) (lf 16443187381) (lf 16443187381)) (node (lf 1990887) (lf 7969939272735994298380) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 5838675991) (lf 7896134290838605381660) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1062939679261450276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104396091627) (lf 8707664933691781955620) (lf 139104396091627) (lf 139104396091627)) (lf 3178833)) (node (node (lf 516111) (lf 1135002771931004974) (lf 516111) (lf 516111)) (node (lf 6107553867) (lf 630578719320277000) (lf 6107553867) (lf 6107553867)) (node (lf 1135043461982748852) (lf 1062942977796210730) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 963859940119330832))) (node (node (node (lf 1105927) (lf 900799095949033488) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 8043708267617806041160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882121) (lf 9002677717688710758412) (lf 66526426882121) (lf 66526426882121)) (lf 1007711)) (node (node (lf 13892706443) (lf 1117005965339246616) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 909832137216704520) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564549) (lf 7231871355800711905300) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 84628054252200188107210772) (lf 98960341893164) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 1098983323579875366) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 90165322760228) (lf 16040943823) (lf 16040943823)) (lf 3539291)) (node (node (lf 4362346525) (lf 8855337974269622157364) (lf 4362346525) (lf 4362346525)) (node (lf 7315529741) (lf 8707529810309797806088) (lf 7315529741) (lf 7315529741)) (node (lf 9150697582724241866934) (lf 9003074055346641010738) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837759151358033948))) (node (node (node (lf 4899151881) (lf 1080949679992307736) (lf 4899151881) (lf 4899151881)) (node (lf 92487031301390908245950482) (lf 9298239987019668127816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765570287405265141786) (lf 8707610877302113878028) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 8658067569)) (node (node (lf 720655664502898824) (lf 85766202294300) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 909804096918732812) (lf 3825655833) (lf 3825655833)) (node (lf 16577781927) (lf 882786896194338836) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 14698373275) (lf 117653516058668) (lf 14698373275) (lf 14698373275)) (node (lf 125357748953282) (lf 909834883244310596) (lf 125357748953282) (lf 125357748953282)) (node (lf 7718199347) (lf 6789167522324991524902) (lf 7718199347) (lf 7718199347)) (lf 3457393)) (node (node (lf 3557138469) (lf 7600959378354602573878) (lf 3557138469) (lf 3557138469)) (node (lf 62127843434569) (lf 747672310303211528) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445854497302812229816) (lf 8707809059874974351416) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 95668451049518)))) (node (node (node (node (lf 1204359) (lf 113260637093966) (lf 1204359) (lf 1204359)) (node (lf 3825524745) (lf 9298122885732774887482) (lf 3825524745) (lf 3825524745)) (node (lf 8929206034056095482002) (lf 7453367386077380771848) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558125) (lf 118753162035270) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476885643) (lf 900819985864507416) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 8855419057754612645974) (lf 64325255864357) (lf 64325255864357)) (node (lf 2105505) (lf 7748515293456293724172) (lf 2105505) (lf 2105505)) (lf 3457291)) (node (node (lf 83418980840616371656237074) (lf 9150422815860589019164) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 882795693293994020) (lf 1531963) (lf 1531963)) (node (lf 16846250187) (lf 8707610890496253411364) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 1319069) (lf 1135024762163740716) (lf 1319069) (lf 1319069)) (node (lf 48933166948361) (lf 134148203995216) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104933028083) (lf 801734197529428010) (lf 139104933028083) (lf 139104933028083)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 7600761199080276983824) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 136347495596096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415315) (lf 1062924286098538504) (lf 135804250415315) (lf 135804250415315)) (lf 17249050861)) (node (node (lf 85771370446980) (lf 136347495432216) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148056213) (lf 860264503768612872) (lf 12148056213) (lf 12148056213)) (node (lf 1925283) (lf 9003074034455920082956) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 12282159239) (lf 963856087936303132) (lf 12282159239) (lf 12282159239)) (node (lf 12483723420) (lf 860285396503117862) (lf 12483723420) (lf 12483723420)) (node (lf 131957302051044) (lf 828752496758816804) (lf 131957302051044) (lf 131957302051044)) (lf 3195219)) (node (node (lf 1319063) (lf 9298140893534214635566) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 9002641686692668473352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 7969822200036403380274) (lf 8121147479) (lf 8121147479)) (lf 13086588952))) (node (node (node (lf 4765048839) (lf 963849490866536464) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 981894675970031688) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 6789140486433576091660) (lf 48933972287513) (lf 48933972287513)) (lf 2105591)) (node (node (lf 1187857) (lf 131948912214040) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 945830694914506760) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906676933) (lf 765693305882492948) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 3959660571) (lf 100059853537324) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 882810542271004722) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040714415) (lf 7748542328248197529636) (lf 16040714415) (lf 16040714415)) (lf 3195235)) (node (node (lf 10805813393) (lf 1080962874132299828) (lf 10805813393) (lf 10805813393)) (node (lf 44535523106831) (lf 6567779555349635563528) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131065) (lf 7748515317645549535288) (lf 8121131065) (lf 8121131065)) (lf 98966985670700))) (node (node (node (lf 900799099506311300) (lf 4295327768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 1117005965339295822) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569931) (lf 765688907164893196) (lf 14698569931) (lf 14698569931)) (lf 8657969217)) (node (node (lf 5570453523) (lf 963856087935975452) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 1062926485121916940) (lf 35737953542169) (lf 35737953542169)) (node (lf 8121098313) (lf 81369229738004) (lf 8121098313) (lf 8121098313)) (lf 3359035)) (node (node (lf 18143888187405) (lf 138546787123244) (lf 18143888187405) (lf 18143888187405)) (node (lf 125357547602052) (lf 1062957271447494724) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662515) (lf 801731998506172454) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 125355399856260) (lf 9150485880549023481910) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416017) (lf 7231889363602151653384) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 9003074058645175894072) (lf 2056315) (lf 2056315)) (lf 100066497560630)))) (node (node (node (node (lf 1597579) (lf 981902377450422358) (lf 1597579) (lf 1597579)) (node (lf 466981) (lf 927851479636181056) (lf 466981) (lf 466981)) (node (lf 64327135158341) (lf 8707745983091911983112) (lf 64327135158341) (lf 64327135158341)) (node (lf 1711438235534573676) (lf 1062960569982255178) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1155085) (lf 1080963973643681816) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 9298276023513268551766) (lf 101716973740197) (lf 101716973740197)) (node (lf 942183) (lf 1062926485121712140) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 810733704834072708) (lf 1116978477548437532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751532957843482) (lf 909817291058266148) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68727060930667) (lf 765702101304426532) (lf 68727060930667) (lf 68727060930667)) (lf 3260743)) (node (node (lf 1286285) (lf 1135043453861691436) (lf 1286285) (lf 1286285)) (node (lf 5436416009) (lf 1062968266563772504) (lf 5436416009) (lf 5436416009)) (node (lf 139104933028021) (lf 7969822195638356869162) (lf 139104933028021) (lf 139104933028021)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 9150395787665754980368) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1117010363385823296) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761685926038) (lf 9002983960264349253640) (lf 118761685926038) (lf 118761685926038)) (lf 16980549869)) (node (node (lf 5301723147) (lf 963880277192015896) (lf 5301723147) (lf 5301723147)) (node (lf 9002839869819446395028) (lf 860278797419986952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 738671707447132180) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 13745439023113) (lf 8855401011470265925660) (lf 13745439023113) (lf 13745439023113)) (node (lf 16912908444) (lf 105014501097510) (lf 16912908444) (lf 16912908444)) (node (lf 1957999) (lf 882795691616272420) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 1269903) (lf 900818886352961588) (lf 1269903) (lf 1269903)) (node (lf 5436432453) (lf 6567707497755597504520) (lf 5436432453) (lf 5436432453)) (node (lf 16712130791) (lf 97861904154674) (lf 16712130791) (lf 16712130791)) (lf 10939269144))) (node (node (node (lf 11208351879) (lf 9150566924451595370512) (lf 11208351879) (lf 11208351879)) (node (lf 16174669969) (lf 8043744296414825070664) (lf 16174669969) (lf 16174669969)) (node (lf 12691760790363645214744) (lf 738667310071709708) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2056431)) (node (node (lf 10035389081661512728584) (lf 1080981565829988376) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 1098953083654496264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845)) (lf 3506477)) (node (node (lf 10537361555) (lf 1116992771199516716) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1098983324385181746) (lf 680003) (lf 680003)) (node (lf 7584194641) (lf 945846087204864036) (lf 7584194641) (lf 7584194641)) (lf 3342691)) (node (node (lf 319523) (lf 9150566944242804670516) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 7453223270889304653832) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775554745) (lf 101160439038008) (lf 136905775554745) (lf 136905775554745)) (lf 10939433004))) (node (node (node (lf 109960827576452) (lf 117653515894808) (lf 109960827576452) (lf 109960827576452)) (node (lf 6863008549520194945170) (lf 9150566958536455831630) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698504347) (lf 7453286323483111211020) (lf 14698504347) (lf 14698504347)) (lf 17249018097)) (node (node (lf 14161191059) (lf 1134992876326191132) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 860278798225293332) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282196226605658701896) (lf 1062930883168305172) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 981894675969933356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 6375997510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315699) (lf 8707691956389057855526) (lf 16846315699) (lf 16846315699)) (lf 3408249)) (node (node (lf 3691372583) (lf 900822184887844922) (lf 3691372583) (lf 3691372583)) (node (lf 1728595) (lf 8707628889501600137224) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 909834882237677636) (lf 16980599027) (lf 16980599027)) (lf 900822190994817082))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119857706909760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 8043681238323460374586) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020455122562727954) (lf 7231952413996934955016) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 1098986069003206724) (lf 16846315707) (lf 16846315707))) (node (node (lf 80396297311661228071944203) (lf 1116988373152940056) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 1117010363385823316) (lf 1482805) (lf 1482805)) (node (lf 2072733) (lf 7453313345080875483148) (lf 2072733) (lf 2072733)) (lf 3219847)) (node (node (lf 14161436819) (lf 9150395794262824747036) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 1062930883168428052) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181262891) (lf 9003074038853966594068) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 10537361549) (lf 1080977167783411756) (lf 10537361549) (lf 10537361549)) (node (lf 44535120453641) (lf 111057050402890) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727597867093) (lf 9002893904764476096550) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 819734300642705424) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1135017065582231616) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327403610133) (lf 1062924286098456584) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599029) (lf 1062968266563715152) (lf 16980599029) (lf 16980599029))) (node (node (lf 3020136461) (lf 1135009369000722456) (lf 3020136461) (lf 3020136461)) (node (lf 134702322573477) (lf 105014367084580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 972854491232206860) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 98966516703364) (lf 8855337961075482624028) (lf 98966516703364) (lf 98966516703364)) (node (lf 16845856939) (lf 972882533879054372) (lf 16845856939) (lf 16845856939)) (node (lf 7584194605) (lf 7231925407792333471780) (lf 7584194605) (lf 7584194605)) (lf 3359055)) (node (node (lf 221199) (lf 963865983540789294) (lf 221199) (lf 221199)) (node (lf 14497161352) (lf 6124949611188743929864) (lf 14497161352) (lf 14497161352)) (node (lf 1135043461982863540) (lf 1062942977796128810) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 900809545336029200))) (node (node (node (lf 13221666949) (lf 900799095143661584) (lf 13221666949) (lf 13221666949)) (node (lf 1351139264859242508) (lf 1135043453861691456) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48934106603593) (lf 7453151215494289850380) (lf 48934106603593) (lf 48934106603593)) (lf 1056863)) (node (node (lf 11745239183) (lf 113255335444504) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 882780300131205128) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 8707601874500905631764) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 48932092846101) (lf 95661806960684) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 972882534013272102) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 8707745998485074772004) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 1318945) (lf 7600959377255090946100) (lf 1318945) (lf 1318945)) (node (lf 7315480589) (lf 666607517010395144) (lf 7315480589) (lf 7315480589)) (node (lf 16577781975) (lf 1062947375842721842) (lf 16577781975) (lf 16577781975)) (lf 136352529055768))) (node (node (node (lf 1677860873) (lf 900805692213133336) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 9150566955237920948296) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 6789149493632830849036) (lf 136354006221000) (lf 136354006221000)) (lf 1153058960071049406)) (node (node (lf 9731940489) (lf 1135043453861691416) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 860288693293219852) (lf 4362543159) (lf 4362543159)) (node (lf 843815) (lf 7969822183543728963604) (lf 843815) (lf 843815)) (lf 3277107)) (node (node (lf 14698111123) (lf 109955995140140) (lf 14698111123) (lf 14698111123)) (node (lf 5704851525) (lf 1062950674377728056) (lf 5704851525) (lf 5704851525)) (node (lf 1990771) (lf 8707836070477622345764) (lf 1990771) (lf 1990771)) (lf 3285391)) (node (node (lf 1400995) (lf 981884780365217846) (lf 1400995) (lf 1400995)) (node (lf 5436465225) (lf 6272640657369000624136) (lf 5436465225) (lf 5436465225)) (node (lf 141303956054201) (lf 1062950674377605176) (lf 141303956054201) (lf 141303956054201)) (lf 138549404860460)))) (node (node (node (node (lf 1335429) (lf 927851485340483656) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 1116994970223018042) (lf 3825524773) (lf 3825524773)) (node (lf 981902380672499858) (lf 8707691939896383438856) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 9002983993249698086980) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624254603) (lf 1080962874132037656) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1117024657037197396) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 9002839847275296391180) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 46731190542357) (lf 9150404801462079504412) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475188) (lf 860285396368900132) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906726059) (lf 7453232293481722200100) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 10805813397) (lf 981902372551442476) (lf 10805813397) (lf 10805813397)) (node (lf 5436416069) (lf 118753631862864) (lf 5436416069) (lf 5436416069)) (node (lf 112434528969722038816768052) (lf 1062940778772955174) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1116971880478343184) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 1135020364117164096) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366625961301253300994070) (lf 9002920909869565952008) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304224719085)) (node (node (lf 702640716170477700) (lf 117653516058648) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716973625493) (lf 115461539487826) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892515) (lf 9002956940865608237068) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 5838921751) (lf 8043708243428550230044) (lf 5838921751) (lf 5838921751)) (node (lf 12550840477) (lf 1098983323445657636) (lf 12550840477) (lf 12550840477)) (node (lf 139104396091621) (lf 9002812838871671652388) (lf 139104396091621) (lf 139104396091621)) (lf 3211601)) (node (node (lf 778255) (lf 1080959575597416494) (lf 778255) (lf 778255)) (node (lf 99740291233317385788735498) (lf 7453115184498247565320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1098971775352045610) (lf 2023543) (lf 2023543)) (lf 1116982327450206224))) (node (node (node (lf 1006706695) (lf 8043681215233716191248) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 9150512912042392404040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106505241) (lf 6125057699778824273932) (lf 48934106505241) (lf 48934106505241)) (lf 974943)) (node (node (lf 11745222791) (lf 1135020364117164056) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 909801897895477256) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 747678907372978196) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 84628054252200188107210760) (lf 900818886352863276) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441187619047669792) (lf 882798991828877354) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040943791) (lf 1062939679261245476) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 2214797329) (lf 9150485879449511854132) (lf 2214797329) (lf 2214797329)) (node (lf 7315431437) (lf 9002677715489687502856) (lf 7315431437) (lf 7315431437)) (node (lf 2039929) (lf 882806686732550200) (lf 2039929) (lf 2039929)) (lf 89620667170844))) (node (node (node (lf 110510650499207) (lf 1116978477548142616) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031319405306755432466) (lf 9298276015816687157320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12765696389844703002650) (lf 9002758782482003574796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8658067521)) (node (node (lf 1204243) (lf 900805692213264412) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 76972189941772) (lf 8120639543) (lf 8120639543)) (node (lf 135255904018598) (lf 7748515297854340235284) (lf 135255904018598) (lf 135255904018598)) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 119852807749676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 109964384813188) (lf 107758515519556) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577896691) (lf 765703200816054310) (lf 16577896691) (lf 16577896691)) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 900819986669961270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523123217) (lf 7969741112153366380552) (lf 44535523123217) (lf 44535523123217)) (node (lf 1121531563521802424) (lf 9002956965054864048184) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 963865988708352046)))) (node (node (node (node (lf 1335431) (lf 963883580894396494) (lf 1335431) (lf 1335431)) (node (lf 466983) (lf 9150566947541339553850) (lf 466983) (lf 466983)) (node (lf 48933972369477) (lf 882780299124572168) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227619436) (lf 129749620490310) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624369291) (lf 927841584031383576) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864341) (lf 9150566962934502342742) (lf 64325255864341) (lf 64325255864341)) (node (lf 17181638816) (lf 7969876222341210996748) (lf 17181638816) (lf 17181638816)) (lf 3375377)) (node (node (lf 83418980840614172431630340) (lf 900805692213428252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439015923739) (lf 105014366879780) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 9002758795676143108132) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 10537312397) (lf 1080983764853276716) (lf 10537312397) (lf 10537312397)) (node (lf 4899512329) (lf 972892974609006674) (lf 4899512329) (lf 4899512329)) (node (lf 136905641320629) (lf 7231952432688632627242) (lf 136905641320629) (lf 136905641320629)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 7895909104260166680592) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 138546787287104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441748119) (lf 1098953083654373384) (lf 119311441748119) (lf 119311441748119)) (lf 17249050861)) (node (node (lf 85771571798148) (lf 138546787123224) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443154597) (lf 630578720997998600) (lf 16443154597) (lf 16443154597)) (node (lf 1990851) (lf 6125057704176870785044) (lf 1990851) (lf 1990851)) (lf 3440925)) (node (node (lf 14429642887) (lf 1080949679992766492) (lf 14429642887) (lf 14429642887)) (node (lf 16912957620) (lf 860288695038050342) (lf 16912957620) (lf 16912957620)) (node (lf 138554573168874) (lf 7969822192339821985828) (lf 138554573168874) (lf 138554573168874)) (lf 3277139)) (node (node (lf 1319055) (lf 6863008549512073887796) (lf 1319055) (lf 1319055)) (node (lf 1053955576127045770) (lf 6051198663690790535176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147447) (lf 9002839868166017318962) (lf 8121147447) (lf 8121147447)) (lf 95668450738200))) (node (node (node (lf 9597689991) (lf 8043744265628499492880) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 1080973869248577608) (lf 11745419407) (lf 11745419407)) (node (lf 66526426865689) (lf 7231862344203410636812) (lf 66526426865689) (lf 66526426865689)) (lf 2105583)) (node (node (lf 44531361882121) (lf 136347495596056) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418967) (lf 1062954524547579912) (lf 135801968418967) (lf 135801968418967)) (node (lf 15906676901) (lf 7231925398996240449556) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 6107144219) (lf 900819985864507436) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 7969903257133114802212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003)) (node (node (lf 1319069) (lf 1116991671688134708) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 6789140484234552836104) (lf 43435743043599) (lf 43435743043599)) (node (lf 8120901689) (lf 7969876246530466807864) (lf 8120901689) (lf 8120901689)) (lf 100066497314860))) (node (node (node (lf 900799099506311300) (lf 109955994976280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619585683) (lf 1135020364117213262) (lf 102816619585683) (lf 102816619585683)) (node (lf 16846119123) (lf 765688907835981836) (lf 16846119123) (lf 16846119123)) (lf 17249050873)) (node (node (lf 10134659219) (lf 981870486713892892) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 1098955282677751820) (lf 66524816023605) (lf 66524816023605)) (node (lf 991345) (lf 1098959680724058132) (lf 991345) (lf 991345)) (lf 3391803)) (node (node (lf 10477894764999764770828) (lf 927851479636181036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834058006599) (lf 1098986074036666436) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 7231952430489609371686) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 1026919682161262724) (lf 1080963973643927606) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7583965201) (lf 765686708141637640) (lf 7583965201) (lf 7583965201)) (node (lf 8389615707) (lf 107757508804676) (lf 8389615707) (lf 8389615707)) (lf 963870386754863158)))) (node (node (node (node (lf 1335443) (lf 1117010366271782998) (lf 1335443) (lf 1335443)) (node (lf 303113) (lf 109956800512064) (lf 303113) (lf 303113)) (node (lf 46734814781461) (lf 9002893888271801679880) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065756268) (lf 8707836091368343273546) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946263563) (lf 1116992771199516696) (lf 1946263563) (lf 1946263563)) (node (lf 101716973740181) (lf 9150666044325327929434) (lf 101716973740181) (lf 101716973740181)) (node (lf 106994141370981130044981282) (lf 909804095912099852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 85771907383428) (lf 7600959364060951412764) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824107) (lf 105014366961700) (lf 12550824107) (lf 12550824107)) (node (lf 8389501035) (lf 765702101975515172) (lf 8389501035) (lf 8389501035)) (lf 3293511)) (node (node (lf 270363) (lf 6715425586424339398702) (lf 270363) (lf 270363)) (node (lf 5973286921) (lf 1098997064119607384) (lf 5973286921) (lf 5973286921)) (node (lf 136905641205941) (lf 8707691958588081111082) (lf 136905641205941) (lf 136905641205941)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 819734301314039824) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 1135024762163740736) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108004270019068054) (lf 9003074032256896827400) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072821)) (node (node (lf 5301723143) (lf 981894675969933336) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 860280996443275272) (lf 1499191) (lf 1499191)) (node (lf 893029) (lf 7453223277486374420500) (lf 893029) (lf 893029)) (lf 3473695)) (node (node (lf 31337759301653) (lf 9150548916650155622428) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 909832139229970470) (lf 1564735) (lf 1564735)) (node (lf 7584211023) (lf 7453367401470543560740) (lf 7584211023) (lf 7584211023)) (lf 3408215)) (node (node (lf 1564827) (lf 927840484519837748) (lf 1564827) (lf 1564827)) (node (lf 7315529803) (lf 6789068426640514777096) (lf 7315529803) (lf 7315529803)) (node (lf 16712130775) (lf 1098976173398474802) (lf 16712130775) (lf 16712130775)) (lf 13086752792))) (node (node (node (lf 11208417415) (lf 85764859985944) (lf 11208417415) (lf 11208417415)) (node (lf 1425552) (lf 8855401035659521736776) (lf 1425552) (lf 1425552)) (node (lf 14564384969) (lf 7969732107153134878732) (lf 14564384969) (lf 14564384969)) (lf 2056383)) (node (node (lf 10035389081661512712200) (lf 1117010363385823256) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651925142) (lf 666609717040283660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099008066820014244) (lf 7231952420594004721684) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359023)) (node (node (lf 10537361547) (lf 102258876825644) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 882806688410271800) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323242064) (lf 972867685371740196) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178857)) (node (node (lf 352291) (lf 9150666023434607001652) (lf 352291) (lf 352291)) (node (lf 15973605578) (lf 738665111048454152) (lf 15973605578) (lf 15973605578)) (node (lf 136905775325369) (lf 909828285167910968) (lf 136905775325369) (lf 136905775325369)) (lf 117658683621420))) (node (node (node (lf 1138699) (lf 119852807585816) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 9298140911126400680014) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855771) (lf 801717704855011340) (lf 138003407855771) (lf 138003407855771)) (lf 2105593)) (node (node (lf 12013723795) (lf 7379481341585722294300) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 882786897200971796) (lf 4362543129) (lf 4362543129)) (node (lf 1925227) (lf 1098959680724140052) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 1279039888305586188) (lf 1080973869248479276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 115455096930374) (lf 1646665) (lf 1646665)) (node (lf 16309182643) (lf 7453367402570055188518) (lf 16309182643) (lf 16309182643)) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 102260219052090) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033618231379) (lf 7453286321284087955464) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599019) (lf 7969903274725300846660) (lf 16980599019) (lf 16980599019)) (lf 963872585778118714))))))
set_option maxRecDepth 524288 in
private def p23458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda2668ccd10832109c2118cee99a33344210841d19e1334668084291c11225666882ff1129334645482ed13c510461b18410999b333466884291b053336210841d19993b2e0b580c303891aee38586ba9d3f056c2fd83ff08dd0dce01e83729cd7151c2a284ba8eff1e043bf4893860a0bbc18088928f7f0c1418087be9c1f00e40394e0b89ba3a7a6c9ccf31c1e106c70549eb86ae00cc08b8ea306d110462bf8410913f27ac44f4d878b8e1102669ccd31b26107c6c34411820e1042405c6791cd63aec25d47c790160bfc3e3446d82ae0ffc2364ec980860dd2763c03b1d8b016c03946d78dfa1b5a4f5c2ff05da27aa44fc89f05ce22d2761c0fd08253af675d8ebc9d8300e408f8ebf802a01ca75ec05b04153aee27684eb0ccd09b60f0826c9cd719e47354eb986c6104244ac89505ce22a275bc4d703e93ad601c8078817302e41274eb38a32026411c4eb18aa6153c25d422d83be02041164eaf8d02125a756c397071637e274ac9df13ba3a544f04eab872e130c1b44ea98cb6194c2f841f983c607e2389c74f0e2507de26e804903ed1a8e3a786a283e301040f841f9808207e2753c4d30c7a1692752c63f0b4d3a8e38a86a58dfa1a92750c4d70ac93a7e02481f49d3b12ac256860e9d37128c252860e9d33044c0bc4e9781920f8a74ac66d0bee148c30e855f0ed71e343c7876a9d1719bc1a942bb83c60aec7454e93899614140ef80811bd608ac72386c29d231b8c34f40b7816e19dc3334e8f828a109c08b4e8d810a08aa371c7870dc53a2e02281f69d13032407642c3868a0b0a743ce03079e329a742c08f07693a0e0b1815f07693a0637f86df8f321b7a70ec1b9038603b235ac78f0d691da63b48726816f17fc2fe84ba816702cc00580b6841307941044dfd811e0eda64fcc9f1c0a39ec6fe4c9f993e0f141e18ca8993f38741e78c9e9cff305c61a83c3185139f60ab84709cf70f1c1e18c929c97034c7254e77811e0ee273ac04103e939ce01f80f9004139c62fd815b063539b61a4860b1cd715143334e67869218343334e638ade12ec2de85a89cc30a4c21480f10231397e07380729be703ec6734db582e211a46cec6110911339e01f819702391cde09c85cb088117ce30186668bdf17cc32a85ee8d9f067405a46858d0a303436787371bad2d9639e87990d4d1b3e3428c0d1bca0f246f884d70d9d1cde26e86cf843e34da348c3cd1bc91a3638b870c8d0b1a146f884d51bae1a343488c8b0d430f2c6f246918016039c0ce80b68d0b1a343428d3709ba39b46eb46858d0a0efc6f246858a3639ac0f584df0d1a397c6f984bd1bc2023c645802d042635ec34886cf0d0a1b0c7338deb052236d2348c68d1bc202646ce85051cbe076c03f801309521284115824904111a367358df31cea39cc69b86a10d22375c3468e771af51a367358df31cea12a42538e731a6e1a843488dd716ca339c01884d51be2076c25e84a3094239841048d9d0492141411f81ef0d861b1c342868d0d9e08ac0428de10e6e0ee25b2ce731a6e39d425484a116ca084c6bd820904ae39c26f5c1db005a090c0f746a18952129c14c829119ce36d401c80fb00411a467358df3094e128c73d86c30d0a1ccc34880370072322c67383c50852378435083b88d2339ec36486910e2639cc69b803506ae39d47358df3097a12a425380211bd6339c2148e629bd71b24348871306ae39ac6f984bd01fa37ac20e8e639cc60da273dce731a6e00d40ed8e75097a07bc7308d9d047a322c01b80e7016139ce26b8df109ba375c7398e7501ce00ec0394e79864a071273ac05b1af639dc6eb8e751a6e135c6f88e7300b2015c0048b6501ce02b40c8c191030e071273bc4dd042634da73ac05b1cdd39ae2698e6b1be139ce1e78c8a9ce312a42538039004203e407580729cdf084c6bd4e61895212841098e609cdb0f0c1e78de1011e322a735c4d91bae0f246f247378e6e108423a8dea8e6f1cdc3504e698d1a1dd42c84e6783b612f425484a7094a12845b28e5703de339c10f8213050e011c07d8c0d1af60a0c140805b05a608241908021019607140c6811c9ccb172c09c82de9cc70e3c6f24e619af609441044e5f847e090c6ce808d19153976009800b00ed1c8e39187870d85396e0cc811e896f12dc25283749cb3108407981189caf133c14c81ee9cab172c09c843e8d4311a423a8deb06ba15a4079840686e31d9c350412780860dc2090c6af0ea21e0a03ec127001a048203dc07d001201ea729c3610a3202641db4e51856e0aa46754e4f811a094411b40f981f203dc0e24e4d8dc61e1c3b94e4b8aaa0f8a1b7c35f06dd1c7e3a7871e8ed31e643b44e4986be0dd238bc6850e2d38f61af8e3c9c8f1e1c3674e4585560c4a720c1e31c81390e34687368ec313941bd46878d0e1d82720c2b503e11b9e34686e68e331a1c38c42af83c60abc0f84e3f86be0dca71ec4d906e938ee0f181f0824b03ec09241f583c607d2366c7870d991b9637286d18ef61b4234dc1e303f114ee3b7869a826f04cc09b80208a6f14ec25185369c7304d40988020835b06b40d385f9063a187471bc6f50f321e2a1aac34106a916b605080d88b4f16b425285a69c6b057c0b183b89c6738cc6f183cf1ba138ce1e383c51bb130961c1839707263092718c05d00be0712717c03f0249) (q (ReplayFast.packedGroup 6 0x3ba60a786ab0d313b9e36587149dcb17ec1d684709dc70d4c770ccd3029d31e671c82e087b703041ed4c778c1a12024f0c0bb07160f6a4eec3551822036a13dc60702ca09ec19646b78d6e1aac0a647478e8e1aca4e2c61d0d771aec3ca4953848631da483c15b0bf60c72448cc79048636c20a8c05b0411037e06f868102a222444e28487120e073424189dd12a6055c053817b0d6a1c0410e834e9123271419e89e1090a27742fb866f12a614ac30e87950e12224476fc2ff06a13af626a836c9d2b19bc1aa49df8c8215924e9c4d703e520f603580dc8c9706f407640df81be19a44ef867b13c22714291864b107a074c1fb83550e021c143b287671d79192e4ef80df0cd2195c33d864b1dbe277c2428e950a7e274a76fc9df01be195c1f489d29dbb1bf43c9464b938a2784291890713b61c0438287650ece1874325855f07ee0fa441e89d393a63a4e06483e49cf7043c0bc49cf87ca1ac633084408297052c358874c81bf037c74989ce93b7073476d40df93be39ec06f8487120d037e4ed883d0396028c1fb80df0a761c144e28edb8cea0d5206fc0df00ce22424edc9db112139ee19e88911cf6271275ec61d0c96157a755c54b0ac9304634e870682a3304424381509cfb0d5412386db0e09395e0aa817a93af023c05a47718e121dc20a8c891120e395c4e78c1100da054417f89c48d53029c293824682a3072424189d713ba043c22a815702a205e435a86a89caf241c44881c91822276c41e89c51cae1c1c35c81c913ae043c051817e9caf0bfc1a749db8392076424b844508be120c4eb89db13ba043c096815707fe05e435b86b30e821d1c218864908dd334e3578706982339f4448806d067a27844e283130cde0bfc0e887750e0e1c0437e87651cae07dc0f98e3b09b600ec0228c11180e334c5df4e9f87fe11ba749c4f913bd093e2a0824e9d1f390c3884e8d8bee11ba745c3c51a8139f6448833d138a273c73dc9e10cde074417f83530e0e1bf438186ab03ae3984222845f13ae276c096814f00c6019c41e819d090a3a244ee89d30bee0ffc1d6846a9cc3075c24b4e5793c20674242819b18aa277465c85a713ae17dc69d861d08420f1c23546bd8e261af236bc6d70d7d393e02b80590389364e34786bc913f06c43ac48938a920f92405c037015a004c03947c7899a3b3a3dfc5490ac91e7e2fb87608f3b02ec06e479b807638ea3cccbb708422f923cbc1e510151e3e0f28ebc8f1b33446c9446d891611b23c4c0251d1d16b60e585ac8f0f122c74f402980523aaa3c0c7bf0f8d0dd61b0837481730d1c05c477b9126227a3bac3411d151dbe1218e928edb141c7464761891639f23a8c3590ec11d3e0188e568e970efc73d470b806639821d7c1e71c9d09a60f08268849b0d1c126422b83be08aa1adc35b075d0de61ac837886fb0d641be42c5868a0b120ffc1dd03fd093e1a3824e86330d0c18c41ef83b607ba137c1e104dd09ae0f0826a86a70d041a9435186820d421a7c341069d10161ae840486f70d641bd440186ba1002204c35d0811100e1ae840288e3122c23843d9891e0f62235c48b08d51c2638587088d631c2c35841b18ea206c235cc7510d711cae3a8872a8dfb1d443a5469d8ea21a72357c7510d5d001e37e80068d971bf436546eb8dfa1baa347c74f0d1d1ce63a78738810f1dbc04347678ede1db2370c76f0dc11b6e3b786da8e831e043a047658f1e1e323a4c78f0e911bde3c786f68db31e3c36c47578f321d5a349c7990d251d1e3cc87468e7b1e6439e47278f321c9a37ac7990de91bb63cc86ec8ebb1d9c3ba47318ef61cc22a1c7890a851cbe3c4872e8d831e1c36046838f0e1a0a399c7870e6519463cf86508eb71e6c32847598f3a19423abc7970ca1150e3b28542893f1d6424f47558eae127a3a9c755093d1b063a9849e8d7f1d7424f46bd8eb6127a0d8c6c103611a5635f81b08d271af40d840878d2a021a003c693000d1a3e34780068d171a2c00346898d12001a341c683000d3b660238e4886370d0c18d431d86860c72239c48b08e511be245846e88631234218442f891a10ba219c48d08650f6e24783da880f0d742034e0983ce3822678c35f19e10dce1af83729d930d7c7644ec386c63b0a0f8c1e303e13a0e1b08e829d0b0d847424e7786c239da6f5c4cb1bd539c61a18e709bfb0d846fe44b7808612da093c35f024d0abe02282ae84b70d3412d41f383c607ca119c1e7046508de0f38236846b079c11a436d86be0db21ddc36107750ed61b083b487670d841d942dd86960b72170c34b05c10b8e1a582e2881b0d8c206432d86920cb2105c1e50415081e0f28206841b0794106423983ce08e213ec1e904f90a060f48280882b0d8c20a440f86c6103a102c1e504090b6e1a582da85bf0d2c16f428583d20a1213fc1e904fd0a0e0f482828477079c11d43b786c20eda1dcc3610771104e1b184129c6b0d8471a4ed789ae39d2759c1e71d650aee26d82ba83ef078c0fb4e658696399276ac0471c793b4e3c7878d0c353a461368e9102311aae3c086aa9da300cc1b447438ea21d0a377c7810ddd3936726826c9d9f163c1b487130eed3b3607889ea99a710a44eb4ccd999a334a704c253012208da6c1c6a30eed340627685ea99e313541ba4cef8a5a14bc25d40cf819e032c010436986ae) (ReplayFast.packedGroup 6 0x2b32569c34b069a08141038f57002612ac5698b4988ea0ee2564c3c306ae13840f087530e3201361a5834d040a081c7ab804d002612ac5648acd076e0e0c1e8875089c30d2c1a684e109ca083402d8ac8968f3d5c55f4b459eae2aea5a0c1e106920d2c1a6821f040a081c5898b171656013400984ab095a13841ab839704762c3428283c316360edc1e887510e321d4c2b68b2306960d341e78ae108ea023c20983b9002a12ac1064b3f86920d3428c809904752af60a3834b069a2af459ec4a1040d2ce61a5877a966f00347244abd957a051a57ec4c105262bf259ace430e392cce24780c103612c2e41382eb10512bf62b58f7c95cb15b43604abd86960d347248009040927e62868e76828f051c57e494b802602ba1bcc4e506f1051e5a081471f022d342148b39129613545a484a308422d141e683bf15ca2cfc4aec4751ced252e0a38f81169a10a459c8427168e2574585899f1ed1051e7bb895d161600c459e894b050e0d2c59986c30d921b1c37186a30eba046408b8f83166a2d341568b37028e0ba41818b4713f2167c55e4b35967a07344a582871ede16442c7866f06060d4c59b870305361bbc59a8df504d92af67ae8abd1f062574585803116661b24389899f16720da41c78b409ebb257458580311eee252c1438f5d16653e0e4ae84c516152cce599895d161600c44a58287098a07ba7bdc19d06713d7636486a3022e050c1568b36967b3dec4ae8b0b098a252c1438b3315fa00c40f786c303b63e045a68f6f1f062ce40218cf116923d7459e835909ca1b027c1cf81169a2ccc57e842912d53e067bd8f7f833a0d2431f83389ef73dfc7bd8b3912ba2c2c678803d1ed13dfe5a48ae5079a2d027bec5d3084e163a7bdcae512ba2c2c262894b050e2ccc57e803103de1b243518f7706920f3c5a483c5167e190428683390a7205c4269811908522d32790c4d91d912bf657e894b05563c827b8c56504c13c8659b895d043a2c2a599c95d16163c84599823d15ca0d347b8895d16163da610f8abc9e4325745858f651ed23c827bcc5730b453dbe2b58f6f16693dde07980f1168a2cd47bac3490696041c2bf82849edf0d241a585670ad20a140838b449ebb14147ae8b3292bb3dbc4ae4f7389b607d27b8c0e704bd3d961a4834d1eb125767b98b3712960d2432c8663069a0adc5a6895d1eca17ac2ea8a031356089459982350466128c00581f49ecb2b944a582b515fa00ac15b8b4d05422cd47b98b37050e13047b284291ee125764a582b7169a3dcc59b834b1eea3ddc2ea82e712b93dde7b98b37069625cc17789549eeb252c15b8f730cb2198c2f54f738552252a7b8ce0b16713dbe3328659069a098476b85649ed30d241a68ef29ecb15ac0788f6504da1ba437186a30ee6045c181858e9ecb0bac1748d83822e360c2c74f61832e0cd20fcc4dd03f13d7e2ba827e9ebb0d241a684ff0a0608ec04c8b3e9eb3023411949b989b20dca091c03901fa048a4dbc4d9133f0e841b9494b933e2cd47ac894a933f26e4585834b1ec2252e1a5834d1ebe267c1a489b713722c2c4a58225166608d4119850f011a3c865a4824315c926e6783869b166a07dc59c8f6f1ebe0d2c5a68f2115fa3da401984291eca26e42b5826d0dd21b8c3518773022e163c1818f5c8d370d241a5827f04fa1294006869a9ecb3d641498b349e432d341a4834b1e423d9459a828d166e0c2e7b1830a9edf13142618b0b03ee2ce27afc34b06123d7a7b6c56b0b1d3dae31e83369ed30d241a580ef01e209f459a4f5f9ebe2cdc17382ed11113d9e1a583089ecb2d341a58f6301be0c2c2ea8b369ec719641a58663061217aa7afcf59166a0d2c7af8b0b1ec30a247ae4f5f9eb22cd41a58f5f169a0a347ae4f5f9eb22cd41a582bb15fa0a2c7aec309166d3d6e01d84db0d353d661a4834b04fe09f479084a50aea003457e869b169a0a645854f5786960d347a3c05b04091bb62288f468ca31bb437f457d8e1219422bcc57d0af13d562fc861c8397028c0e5817a9ea713640934f5183b23aba7a7c1bb09013d3606180c5004116b62d68c1198220d4a7a5c1d9092d3d262dc812f05893d1e09685b508613d1626883689e8738e4010827305bd39ce04681e71ce537d6178812b0b6e0b122ebc5d30bae37d27a0c13908853cfe2da85d892b3053c095812d12b13cf6082810103892676293852313393bc633785f71de13cee1a4816103893ce60348efe9e6f155406983e49e6b08944834f33831a03e2798c13b03893cbe37b87009e5b143c11b4e9982ae3a62795c03701593ca626985a49e4f01a40a74f258a2e08e2791c5f70c391ade35b817e9e4303ec13e4f1f82ce071278ec5f90bee285a78dc6bb02f527160aa85f9138a05ea3b0c5f70ec23b7430e4f198d76186a78bc03f01593c5606488929e2703e40914f118072393c0104f0f9c9e01ca786c03d06dd3c2e355870306a53c2601c81229e0f136c0f94f0597be084c5f644718dfa11c2781c1cf00ce0372780c35502f63b9e35c870682bf3b9c1b4415d82ba057c0104eff8256053a77ec1c505a6096a3b4c76907b1277633789dc9df7170c3334ef9875a15041ec45798af2199a126c54104993bde330825a9deb05542fc831c9de7143c11a4ef186aa3bbe30e8eed8eca1c024eec1d3014a2772775c04306dd))) (q (ReplayFast.packedGroup 6 0x2cb45948d2d05261d44136826f0e721ddc2c88f7d0b1e19ac2fc85cf0ba2279439d86a51cb2045c0ba8173027a18743c887930dde06c40d680070baa0b1239cc56901e61c7c39c840708d20ee46a78d591ac213941c58abe8ea315a407986e90dc61a8c39c87730f12163c2e789e487a3128410f822104320f4469c89bb1a290f4610c82210ad203cc25284a309420f3455d83d105061d441638d3495771294250828104161d4614d8d0a87a3086411083d10ea21b5439c840708d20ee45644751862a2a9c55d82c70412094468c43d1871601441e38ad307720edc23483d1080e2cd43a84ad39a660b1c6874ac99a9e0f1c6a54abb862a3454553831f1a112a9e2828241045927962b480f308571014203842b08d20ee42338d67078e355a35fc6bf043e088410c8c55189e26ee163820a9133086462746bf8d7e0a4c14c8c528d7f15a4079835d0432087c6278c5318c2082c10481e1057e09441368c510dc61bac28287730d7e13c42c747598eb22ed4420c21f18c51d663ac8d6b043e30fa3acc7590ef30f3461b4759879a087c6b146cd858e0a02359ce590b2205c46ce469b8b963d0234ac03503dd1a4e00c80b4899311d476143d586920ab47b540539582014a1bdc2ad0b4d0cfe15685e51d490c5e0e68f00854f03d42b68406851b2ccc3ac428b8c76134c2d542698a1a14e2114c5e50b5107fe3848784828f1bac35f41418ce604662ec87850e120d4a07dc67306a5021e23a8b3f0825014e07d8b13010e2c445878f6715c205041a4828705560ab457c8b2f01e200cc2b581470eee1a8c08c817100a60ce20a3c4cd16a9014e597856b099a00cc078828706ae2b845538029067e18442c88f650ee61ddc3bc8b0d0dc61a8c136826f0232045c09583170392001c34986b302f5001e0ee808300a6001a0a0cb4105560ab457c8429165d021e5708087169a051c5918b41066607fc15c814083ff0b9415e8159807e03f408f4147883a18fc597414195f210a47bf8b2e827f2b342d14087961e00a41608ae1010e126c26484cd16562cbc09f828b02822be209fc3490c7a0cdc19c82b902e22be407880331d21021e587802905822b841a5808715f2050409f89bb13ca0c0c15c8b0f028200a4160803f165e15ac2c781970ee6047c37180ef04d905061a482871ec104fe01482c106962262043cb0f00520b0457080f10516051c04389eb163e0d2c1fa8840810f0a2c01980f100520b045538141027e2c7c58b8055005213a41ab81dd067e0e041b4870d0e2e1b34371868306f607fc134815907a60f5411480870d2903ee560869b15c22d0407d82a5165d051e01480e7042a2aea07dcac11eea1a6c1538ae116820a1c589814701f62be41a4834b050a00340778019164610742b48ac9051a163a564c033083a1ddc351811902e202d20a3cf75164610742b4828706ae12c45648b0d15a62cac0a38b690b221dcc399840708d239dc58d850716b92da63088acc96bb00a40ee84e70d812b4e5698147828e2d72569cad316bb0a8c57c4ad389623dd4591841d0ad20a1c569877716ab16443088b4c95a715a45694b4d86923dea5a0c349033a0cd2569c41f0e72101c23483c31cee2c6a34dc2a10d350a9e2608ac10986099c5898ad3054e2dda59fc00d167b00640574adb8c8214e2566c4a5096214e2564c349069a2b32561c03f1cb52b061098028957f01441e9837a957b137473a4ab5801238fa146c5cf051913862b98eb885130354057414781e203cc5878f75164500a60a3802906960d3459e8288898b12ac29c428986960d34102827d801207d2014cabd005213142618b12809b066c19c4029828e2af40148289159209f4026821d043e3d5c561404d828e2af40268f57043e0ab456d404d9eae2d0401a835703b60d241a5834d043e08141038f57167e13840048013094212ac560823b0ad62afc55a86c30e2e1b04283804c956b0d241a6823b157e07bc11e8539156a2d1e19980b4968b134c2d184b10a612c9e25084ab0a6903ee1a4834b01f60a12572c121029900a61448b1300520a3256bc3a508cd0c36269863b0b450a361a5877b06222c42014cb1706960d341468f57157608141038b3f0012004c00a84ab095a2c3c1a4834d04762c340f08051070613941ab80290e1a1c5c1bd837d07a210ac1db8eb916362c8c2838ae480530d5c014830d165e0acc2f28af9084a2c9a186c41d08522c8c57c8413023e11d40cc8b1b078a2b82146cb1104422d12144cac9051209f456b834b165e3d8c06f85d5061a2c42144cac904fa0a24146430b88523b32146c34b0612196433185eb01be3d5c10f8adb0baa2b0a144cb4d159109f6143827d05122c3c1468b1106160a1c5a64ad789a618ec5a3428d850e0d241468f6b165d0a261438ad716aa0a245a68b5c968f0d2c1a68b470b552d761858b6896ab09f45ae8b4d86923daa185c34b06152b5e143827d06960d341488ad69683087c5624b3f86920d2c1a68b4d04092b261a4834b069a2b2459f8b41169b00541428b47895a081a5a0c34b069a081259fc34b069a2c3c56bc20500b6087c560427d86920d2c1a6827f04fa12b400a820c95a70d241a58b771ebe2d52566c08d04752b265a08ac91eae2b12564cac91eae2b5a564c3c3159a2cfc5648505168d2b261e18acd159215b45694acd9eae) (q (ReplayFast.packedGroup 6 0x5f40cf817e834b06940bc4ee3944627cc17488c09d9f067419e4ecd8ce634a2752c8b305fa2912748c305116539a619780b49aa3017c105444d889a114c4684d2983a23b8a65ecd51197a0a4c6944d179a2e351c1e58c609cbf0aa43cd457d8bee15f272dc16d065936fe02f8dbe97cb027c5f246518ce607443284c25984a306a72cc3210505395e11b8e4d801639060098078913f16dc095889e9c33179426f4df580b60164171494b8012252a59ec03f167936fe166820a87b30f1c1ec4db58116061c05a46519bea19441a94d9d864a08e26abc52312e9352e0ce80b2967b065c59e811c8d6f072435b4d1787920f3462b4cf78ad603c41374b5581e22d5266cc013046d27861fc89e088e319bc23845ad83a616b224cc03509312d360e78f388f1f3d5c3c74afd89862d32351c29315f917ce1a485f283b7076c3514cb781823be2629c15b1dc930861208c2098a3073474a476d83be1db23a7c1db0e9d31061c2838f1a7930fe19b8c37867a05841964c2f83c6079468b8cb708523432611c04313ad3086040850504550b0e2db82c29827198432e85811cd52ff61ce838518450eee28883ba97e7075406281c4977b2fcc1c58bf3177a0e1460b4bf397e62ef46094bf3872e0e746fb4bd587060e3c6a64bc587060e3c70c476f97f62ec461a876f17bd0a9e153828f05323722153c2a719fd2f0e5e18291051e33da5e1ccd9053236fa5dec38f070630825ddc57905052ee606481c4938307440a6491992322ee44e0810d11592ee6089810f111124664328901022224624f0c53f01761c1c34e872b13c203725dbc54d09752ed6292866d0abd2eb62ba85a29747025c23e83b896ef023411c4b698cee17a2238c5f71e463bc43c9819f08e12d760e68e56966f103c2528b3696ab15ac1364b4d87063b425a0c5750b490ade26d82b703e52cce156831295fb03c42b58e4d15f91de626d87788453136c1588228965f0adc7ad49bb832e3c5a2c7c03b03e913ce210858e80ef00dc073807689e30b1c1408015137507de15481f6893b00cc1b4870d0dc603c41368df513d5126624c849d09e613c47674b2b811a08da594c19700f92c8e02d80371cbd2c360208b0c96371d7c27e4b17856a07c2587cf0b02992c361548e3a95f301047b94ae18032002c08f451d8a3a13f2569c28700f92b260cd8abf855601f255dc0451c812a9e155833c93cb143c11c484180721e6602d80788f13143c299469589a21a523bcc2b103e51dde0218cf08eb339a438844c5894213123aac4d51db102fe006840e817b02f405f8682849b030412647519dda186a39cc4d70dcb0aa40f946d780763ada364c50d07651afe33e85f08be719e42f946b39e7a3ae2351c2430e9d1a7e11e8bfc8c9709bc3728aa6813f027c1488293176d027e5de829917a9008e01e8047013e008c5e746118cfa08b62f481ad8cc21592011c03d008e008c5e383cd1799008e01e8047000e008c08b8bba8047011c01e8bc309ca15a40248bb7099e076c011835d047a06b43aa86c10da21b0c11681ef062a0a1c3208336835b001c27f8ada822f1904273409f822e027c0d645d188ca3aba04fc049007a027c003850317ba0f045ef451f8ba6116a281c50d15b5139e2878538813f001c01181db013e1d3c14c84cf084215a41ae80a71cb21a7c35187770b22163c30884f10a7213fc360449f83b2192a234c2511e59027e2678299084215a4079809e835b045c003803d186e2b6c28683c1185d05ce28683b6822f00f4011800b001205cc08b81ac885716341b8c52309f90dae3408564835b012401e81ac822f133c14c84210ad203cc08b809f03b61d3c11e821317fa2fc412882370956082208bc4cf0532108408b4173807a1de461f4007808600f40248047001a002c00484a10946136426a836b000e05cc2108371187e1e6461b83bf185e0edc79b821304122fca1b8c009001600340b98371084221021b8c009001600340b98421043e35ac1e68d6282e712841ae8371179a2edc5e78ba30ad205cc1098bb904120924128876f17750dc6215837108d2087c66444698946128420c821f197e33141dc847b15f2088410c8cb9196e082c1048259059e12443334371878e0f4214ac251046d001e006800b000e0a541b8842b843e31021b8c37107a3087c6634371879a087c66042a78522336a14ac4a5094612f41ae8bcd176e2f3c5d1856902e637ac36186c71c8e1ccc3ae858f0baa2efc14a8bbd054e11a41dc83c717890a5614d8283062a0c7c5538bba82e7076c25284bd050e0a4414a8bbd177e0a0414182c7062a0c7c5dc8bbb09ce141436b8aa6800f128c25e8023001a002c0048759000e05cc5d281ad97c60f345ef41738ad203cc1ae81db053205cc5d981ad080e11a41dc8bad175e1394281849f0eba0dc435941ad8532076c39d8e430e661b2c3b9874f0b22163c2788521093d05ce14c81db02e61cec35286cb1cb2029c3a7417382e615a4079840708d20ee461683c1186905ce14c81178ad203cc6f5809f8d861b2436387330d461d742038e591b6a1642003c4bd09421afc1e8821f01e6128c25e835d000e0f340b981e10526045c3518e591a9a014404f868e82e70f3469541178eee15a42c785cf000e16447be83cd01e60d742158e431a560784278851f093d001e2b480f306ba) (ReplayFast.packedGroup 6 0x30ce1df8d0e98330e9410a4be797ce10a420f8dee97cf376c2108dd4979300fc7ce4a07940e2f045e4841d179d281e5038429083e30e2503cc1f084230624d1c41f1ac91a4e00686929223084c5f3490b8ad2164247fcd43197610846a446b78aaa098210acfed042a097432080e901c23d442438a61003a120c775863f0d6e11847e68fd905360aa470c8c128d6f0cc42a38fc304123bac2a48661013a1adc73a82a9056a0a842528faf140e23fc48589a3143e3e3c4f1490b839a244418082e713e923fe49088ff1f1e242a35bc09d0a8e3f0c1048eeb003a29842a4866109be39ac22284671f321dec7ef88a9122e287c35b89e293db30cc10f8d5e841f083c7f742158c8203a407086571e963fb410a82608437088410c8d78842b195c2aa8333003a298431f825909063bac33089ed08c23f642cc85ea841f08541078bde842b085410d8d109fdf35e469a82111815166614d82a90b32137c75849ed888a19842338ff11e721dec4f68fef07d23fce6bc821918153fc6188829b17c92c3e2a68e771d4927b650e891f149227b45278b0f11713fbe511892714ae23045358b0f13e53c167ba8f04841f083c5f64fed9dd62ef27f5cdd3072e302a6bdcd7b043230327f4c59d16d13f9e12c82609fcb086410f8d089eeb086410f8d1097eb3dd45fa838f17f53dd61ce8f7497532ea411f8ba498cb08fc632469f97661a7c5f14fc18a263f02448c23f11213c067618f011fc11f1e01984290f8d3f8e2bf8f009fc318fc15e4fdf922a24427d0c5a109bd11361a18fa0888f111c2264fdd87e60f9c4984edb8ce6055418b4ddd8cea149c76d855e9b9f379c64683c11bc5243e6ee838f070a373a431c863121d3f6e0e883031f9d2d765168a45146a29045ae8a3d07d20ffc7114fd98cca3b9679e840e90c70c0c4314a61801e006c05a4455844a0932226c44d08aa29642258a60961f043c5874b5d948a149c4b94a078cca3b9248ac1d1039a219a488c34f0e0e1bfc35c89150dea19cc488831716ba055c50345998cba19842cc4fd78cea157a35bc12b0d6d3f3632b86611e7f16742f54edb8ee23b6a629c1b5038203b2488c925122223fc79a88ee8c3b17e40aa817982f21872487c90f05d221ba4a1c1d1039a21ba48ac6fd0d723cfc499891518a6250a79fcfcd02f52f161e28dde84771994289823b178a02440e24b4d8cde314c76e8f5488b311645a64121825a048479f4fd58a463d5277ace371de93f4e37086f082ff04340bf4f01820e104a585cf01092d210e4218b0b06060bc441f4843909220bc17488429fa3119c7a8486390ca0bac4314bc387062f0a72cc6650cc20b8c0e28e590cca3d7607f8f5c9f9f19d41a94bc5812a2f12752c0c907c1115622b845114a5113645d88bd0892230a223c447089e116422a8a86888f113446b844711bd2f16289823a8507006414149c39d4a270a0bfcbc51dce05fa7e6c15702aa285a7e5c511076d3e6e0e68f9a8113022c04481c49cf319947db8f8d1cf13f2628982369f8f02540e24fc585420cb20c0c18101693f0e004801301693f0619882349f7f02d400c811e9f7b28a41f38a1e9f77079c0f488071cb61fea7dcc6730606069271bce371ea93ede2898234834b043c0d246b7821e1ada7b2ca1f021e245a2ccc5990b012f160e683528eeb2f147b241ff839a1dd40ff8f9e9f43123c62985fb1f4106960e481a506a52c3e0e8867302562c3a7dac10f03a21dd40d2c7030e0e1aac35c81a49f670bd406f4fb1836a10fa3cbc6650cba1984735879703ce07a47d34faf85be0b7409a82089f5b197433082791f4f3e9c1714fab88c21cda7d4c4651e953e9e0dd832c9f4b14242994fa383ca07a416e4b2b8a262caa0d2c1a502993e863a4875a976f142429a45518aa22eda7cfc66b0b0e17627ccc1391f321a6a00ec011003a02d27cec0f9023d3e6e33885870a461884776835288a7114c4c0888308aa2632229c45308b2115c4bc4e21875a3882229c87708a621ea7ccc57f05c51ed63d987b509751f963f187e5097511be2fd815b08dd3e5e2b985a89f2b058c2094f938bf23e462c3861a9f1f07f46664133888204cc21d4f8d812208da7c5ceb90901385670183831c2925864b0897718a625f235dc61b02f31aec0bc4f89825a34a27c3c3e714e93e161f388789bbb37741c18dd29bf737ec18182f710e137ee43a82fd12992f165e283851bf53e0e4b483e712cd3df6053810f1ef93e06087817c95cb2b942ec4f7f863e08d27bec52b02fa1aec3104f7b814623ba757c45f1d5d3dde1388e649eeb0e5c6d14be582720b8a097c12f086124167ba8be512093dd6086810f13a92f960888936854f0a9c6b18cc1052634aa04fc09f17c93dbe2ea8caa9ed72ec41cb8c929ed33da45358455151d3da622c845714ad3d9e22f8736826704cc2094f65978a381a5eacbd51a813ab622c812d1d590b0e09582c29ec7334c4e04ead86ee16d42194cbd825605325e1cbc3197930967568c249ec31dd47768f229a7b0e5c1c58d3c9ebf19bc6944f5d820607127adc0c91eb50486090814e9eb7023c1f04e339c66323464183c3190d3d060a781210bb13ce609c82e09e2f11842f84075802a01d270bcc350716385a780c1b508813be60da84969dcb3cf4209409f83d6027c5e7828f1809067e18f82bc82fb)))) (q (q (ReplayFast.packedGroup 6 0x2de41df8ab281cb3e3c0728af69f1f01145bc83cd15671d545d040e5811e06640228b79008e02d2022c0451662039410f8adc81cb0f2c57b803915660f241de8ba117160664286808f1bfa02bc06480e51f39011602283cb15ed011602283bd171606644eb4f7b8ada09b269ec34b0b82199a693c00f003602c266bcd2705320a4466b4bdb814a3dea5eccd3d17b20e0c5ed4f25864e3c92693ccbb0526349a2bbc57b0aee199a7c2c5710ade199a5b2c603065920f60e983ef1079093e060824e8863043c225814d16ca10c27c1c6b50e020d3a79cc5bd0b7612ea798c50f16ed3c9e33e8cef0b7616542f540dd83a60372780c44103820f92608c1d300ce037660880dc9dfb04b42da867306a61c0c35587410efe270437684210bb13bde0e78f268c8b19141a94e8980360ee2737c59516d138ce1a583110ef638ca123c1ed048d38ce5608b109c4716fc2204133894a04ca700c4dd1c7d37de0f2825a9b633bdc1714dad894212ac2994d7d808e0dba6bcc515076535b632e86530ac9046e33f8496822b046c000811499eb33b41c18cf482bf10a40af415983320562161c2f1058534862e58f9887b715041ed4c638cfe3ea24fac5cb1e711e061a68efc8023004463140c58aaa15241304011818a120c3c08641066603ac07180e700223c34726840f1f9a0cc4233866502de071409c89e38ef63462177c9f505de0c044f149f593ea0b9c5124ca38c7a0af23c0c6570f023d2a64fc2ff0602235a5f4c2131ad91f9669c82131af91e0632080c500223f340378661074235945f4877b0f023e8c16e827505423e843f28e6b04c11d2e64f874b1945346e6bc82131a6934666468d1907920f346414d1999120f3c6e94ca98482366a646cde71bb20f2c6464c31848634625f4cc310a8a004432080c5074215240738be89863004432080c50742039c130854f0aaa2fa671984830765254e1df8dd08fcb19843bd87811f460b7413a8eb0842b39bc69b40118cc200447f480c5042a103c726830706620ccc33281d909061184071816f0b03393c798440f801a005403c40118022152c10a80c51b3e2fa47a8421580223d4415686571f5219744a9829b018a004407382a907423e84222854b1f820aac6cf85490a8e151417280630cc20c4410a8ff1025204c4241840f0766160461887e519521662618cc9f0cba19842c085470a8a32a43da8ecd186225aa654cca312b30f2463949538ac2004235bc03713ad004615680110d6e3c34062401184c2195c0088f4a8b33254c6d88ca9047a3582008c0c50d6e393407580c70c820cc419986650906004403c801502de393a008c33106661994006800f002205bc2cc81c5086e3f6235bc6b712b2318a639cc730486090468d4c7398e608fc62b45118a220eca4acc261018a01bc0ec86411aca120c22f82a907420dfc14380c71fb2039c69082ad0a9e0ecc6d68959193d36b66fb8e2b1c4632a46d68e051ac2107411e815e9bef153c1d98ca399460f041e58e00994732641de8ca292b30f341e4895887130e4c1c48df69c27003c00b80789a07329c70d83c51c0531963c68cd1084a105c6814c638cae3d2a618cccd18ca0f2c6318c309bdf00f46784cd3829e334c1a74d9f80b63752672cfdd1b3d330e2108c9498df31741de8c5a98c7084c6314c65999a084c47f49a398c6268c6644c63883a10a46614c3198de084c63149619a82084c6c0495998d2084c62b48919122339234acc65192103160628f511bdd085634a8310818b08546f785610a9615242a286611d1225647e681d9090603b462983b3018a375417084670ef6110c7198e0b06da129478049599d1208546f785610a9615240ec848718a603b419880c51baa25621c5cbfd1c260e2c618495989060aa47e082e5088a1a5418884611f1e3c145f18c5f1f0607341a787030e0e1aac37e89611f0a0e744ac4f8f9e0a2f8c62f88ef07ce23c2744cdef042a3a242a581d901da03146ea83a51c162f42744c6571d123ea41884e89842a37bc2a58c530d2a37540628e1983b203b26d8c9531b591a5633086949b3f247c1f4892693d3076474444eb89d6081a459c9e905da22ca3b8c7711f9d319668c824118a9254e632823f12a5319662e82411a3d317e5d48c5f18ca3f925d3c217174d35ce10c8d7c9a4309541304c919a72323411e8d9e98bf090c62f4bef97de084c5f04c65848222625d4cc911751317e1088c6491232244690824118bd359e11e8d72992309041218bd28e971d2c1e683c9192133966d88cb1047a359a5f8c3cd077e32825f1cce517e22f8a672c21f19c937be10a81d904c2376e06380ec9b2701b40a74beb89f613e45474be98cc23fc423347718ee23f5a5dbc4d5176d2f5e02a8d92968f084c5d3469585360b8a0afc69509a200d40af4215842a2f5c5f483a50666308c5a38e0b17d52fc61098bf09a1f08646874ce5843234525a3c0430a9637540098b46987335dc10c8c069833337c675841d19c92fa62b08bd693d703cc20f89ea97af306461c8ec897a3376c5f48bd1042e2f5a5f4c21d17d1376e110821f0432342a616ce7f077a0f246164dd589d608226b2c4eb04b208225f4c21317d130e63208fe704c2155460c8e0b094637f45f5cc3917d6084c5f18d4397ba0efc5ef4beb97e22fb41df8bea9873087c10c8d111a2a) (q (ReplayFast.packedGroup 6 0x2dac4cf8aca808b036404283c9005a01145b583cd05110116042855d077e036402283c9098200b4247835909ca0de438e871b0e2e1c6472187310ebe0fec27e83cd01aa0a541448b7116da2ba40478498852b13041448b6d15d211d44ae8fe315ba13fc5ab858503c21d4a144c99f1d92382c14440d9808a02141e4855d098200b414a83bf0a0e13941bc871f0ec613f42e983cd01b22dca283cb6b16f60dd41b68503807a0e9a14ac38507322e0206ccec915e5021604280d9005a03be01e8e4881b30364042829501dd116e2e98a7486b7143425d4295852a00b41d3836c852b00b402282951c161ddc3aa899f0512116c210802d1c92002c4cf87550eee382c1ad804488b72ae410f8afa86b70d6c22d83c106f21c8438d86cb0e62140c5828b8516010a5601680451c92002c0218047007a012414a871106b60de4390871b0d961cc422d8503043e2ae2281c48f043e1d3c55b80a507f61564598445b95c62c941e08b8516390d6e5758b7f07822e145bd42958e6a1c641bc8acb043e2c62144cb0915c503be04280d9005a01142468ed9160e04945ce85d3084e03bc22d41259c160a241b64085810a0f2c06c8085024a0114260802d15ea0a5456180351cea2cb214ac295077a2e2214ac3ab17322acc23a84b11d862bdc5834125805a0f2c1de829515b6049424786411a9614dc06a855907f50496396871706f2049214ac50315d906be2b08666824b14345bd408581b22dd4092829515d22b3c016835b01ae2b1c36b8b15035e1c8c042435b891e0fec2ac83c10a6a14345b64085805a045c5a780850a062db20d7c02d008a06bc11e8117169d0216247848b010a141c1ad4295805a123c245829509fe14342878b6d169e02141ad87250e321c52234c67b1e950a56247848b091a14d429c8681090e02cc7a5845f090629e44fc81718a923a5a092cb7501b204940b88ed715d105c601681710a1a0f045b6417182e214e4243848b014e120c4924171891625f41e08b6d0a1a120c29c4125962a05c406c8b75162a01140928aff154e1d3c109807b1c9a2cec073846915d208f45a741258426210459d40d9805a0dfc1c7838506da2daa016c0d9005a0e741c2837f1e1a2b2a016c0d909ba01140168125052a0efc10f8b1d033a308a14ac0d9008a1d1414a4b4b9ea2352a59ac67d0ac92c6e33e8af18b7e17a23a2c045088a03640168745074e3baa3a2c04501b2147c0164295805a0a54092451f81ce352a14ac55d091e0a541bc871b0e620fec06a8d4a852b2e0414a8aca824b137426a8b2d005a049428f8b9c824b0494077c0ef0e890a261448b2c8e5f005408f451f843e2b6414ac0e7074201ea092c1250832109c5cc8159160d0a261d08294824b123428f402d8512157426a8af509ba2cb409284a3097a00b2144c12509aa137425184bd05121cba14ac21f15b10a2614483cd052a2b8a144cb2d15ea00b61e08b89051200b414c819b160d1cbe39784a3079a0efc576836f0016001c5a48af08e5f135457a83c117121cbc1b7412589aa13740928b2d079a2b8a092c4d5097a049458d803d16112c6e57a855d06de0a5614a8b09843e2ada14ac3a115d62bcc27283790ba61c5c58d412589aa128c25e83cd07822e243978295005a0a1c14c8291160e04945ad4295879a0a52397c4d50946002c0038b4917310a5626a82898d8603be38b8379170500b601681ef047a084c5a98b4b01320a5206cc04501b22c245ba83cd15d2128c1df8b6d12ba2dc404780ef033a1cd439784d1091e157426f83fb00820a22584c4d109ae2c5459a8ae907822db4251848f0c8214dc2ac8aa7035e029411e83fb169e1cb404c8b4916122dc2553caa70d852cd626b8b151a96039c0b841af8c821d3c0d74b098ad2122c24687330e22102421080f515fe2d5c0cd82a300f906be57f821d033606ba24cc19d0e2202bc2108498959f1cb4553c7170e2b0de45b546a5801601ca24cc03f15fd06be5538b5e82e3087c5634115811e02c206cc3cb01b201142688115083a1c4439a871906f20f2458c84d71705045606c8115094605c426b8b2512ba0ef458e417189460f241de8ab2822b2b8c26b83c915e9036602284d103d6137c1e583bd097a00d456184a30c8214dc2ac8acf166a02cc0b8819916120a6401a848f034606ac0d7842906d2126438a870f0d4a1a1c3978115043a087c27e83fb01b2174c7744b35897a00d456184a509462bc45768b4908ea00642094acf8ab212f401a8ac3091e03541fd872d0e2e0de4575819d0946087c59a80e7159d2cd64ae86b715a92cc6320853696132c044ae8b04822b10a414c811484d715ac148826a95ef10a456ec48b091a2954541845f07452b0e20e83691d1e1c42559caf5171225745cc4711891612342b4840089a30e3c1c28b6a81df15a4245848d081203bc0798ac315fd1176207811e808b2acc0228b090916123422e8b7900660f2c1e483bd15ee2e845c5850d12ba2e6c079841f0806390c388836909a23b5c598445d966a3e6456e40e5891a051420d845d01ca1ccc3a24b858a1a2d2259ac03d1c92011458484a309aa2e841e683bf15ee2e2c4ae8b9b1e1a0e845cf8b8508360de459a80e49f33382c10f8b3086f3123c24683789f1f00ec03c4ab3870a2e12072c48b091a03cc2014045808a03945c54045808a) (ReplayFast.packedGroup 6 0xb42b986570caa0fec1f2404582f2011401685830c9e19342458647091a2a0c2418a89010a2a1429183f307ee185c52988550f22318c7a5877f11a22a1c22283050bb102160bc8045005a123404283f910a9021601685490d621234022817909162a0c2428935090603540518085057215c42b9856f1f0a06fc0dc8aa50902174479081370ec50ae62a486b10b4611942814179808a05e424b81b5036e273a0bcc48b08be11840bc8a5509f62a320bcc46108be1114022802d0b06193c3268647090605e445d8a5914b60c142ec8ed30ef905e622f885c826f04fc0164125870e3d02022c0450c7e00b2057c48b091a28e418188da808b05e42e78045005a12342d380af0b4615c42b78125026e199c1a58a3f13f60bac3044137891a0494022848b153212144a080af02f2173c01685a70a923e94470810f057213f2092c02d02f2173c05785a30ade15cc2b88567175a169c14380450b06193c326848b0c8e123409b8485024a0b042a48fa5127a148c1fb861717322d6c41b879101ea3d2c3bf8409088a21ac2ec873b05e21bac7bd42c1890a193c323848d0cce399c1a581b91226246c48684971f260bac22287910efe3e7a092c02d02f2173c05785a30ade15cc2b88567175a169c143848b091a04943338029155e2aa407a84090e761bac13682c10c130ab45554125826e02bc02281250a0600b4391872c82ff0bac0ff41258a9202bc7d2802d02f2173c2d18573008a160c32681a90346191c4be802d0b06123446e817f0a4604920e1c4f7152904de01681790b9e02bc2d184b1008a122c24681371c92002c021803d077227a41ef88570a920fdc54a4137808a00b40bc85cf015e168c2b7857109621c542a48667038604dc556860913f20f2c5524715891612340168a95168a148c5ba83cb077a2bd473b8b88815f0114016848b091a128c26c84d30f7e02bc2428a99152a148c38f8b751cee0f72057c02d09a61efc0bc8045091a02bc27b893c815f1e5401684d30f7e13640bc8045091a20b454d88e10e3e04dc2ae810f076211d439080af0e2a13f424980c91f3905fe32681a90346191c24688dd0a4605fc35d482d805a160c32681a90346191c246897d09ee23723cac02d008a160c326848b0352068c323848d153225f446d47459c921d2a27ec02d160e0f341e48adf1e422bfa0e5c7950e120d520bfcb99083e2dd20bcc045005a160c326848b0352068c323848d02f21d1424b8e611e9606dc45e81cb09fa236c51c893b10ae2a642ce89d901460bd40bf41cb808a00b42c1864d0352191c2468483124a248c435882d1e32072a491c045005a19340d481a30c8e1234491883707ee224c49e4925891a216c1fb88931535248e2c1897c917b2a5c46f893f090625f454e4745891612342328a97090a120c246893f11be160c3238a9d1efa264a0bcc04502f2121442e874487f303241fc485d805a1c8c2684745805a160c32681a90346191c2468923117a25f42418a628e5b121401685830c9a06a40d18647091a120c3928923117a25f45314179808a122c2468a5d09160114246802d02f20fe41f98a9487f315242b283e30703134c31d826882f30114245848d01920fd442b4045805a122c02281b7038603240bc8381092e117c2308a6710ba0fe454f85491f0a0c342b245038a060e8a358c4d30ac90e0602281b7005a125c22f8723008a06dc24b844508be05e406486b1070e1cb41c0807b15951cb603d8ac6870f0e441c38b6a8d6300b42c1864f0916068c0d58647117e213c39680671e8105e602281c3036e00b40bc8f85092e121422f84610906111418685a30aca1c7c0168723019a032423a84d1015e15745538a6a815f1c545ba80af07bb0f2c57a4179808a0704330844108c2198402281c1088600b42b983dd09061c7c2d14125805a136409240458e8a1ac4222802d090a117c230872302f22494304804507c91d8e3b18137955a0f24558404587620d8401687230a9213445a28a690b4612a45538475008a1c5409b4aa7805a160c32781a30356191c2ae89271182043c1828ae494d315241b0802d0b06193c0d181ab0c8e12e42b9869b008a04dc38a855d124e23044f9810f05e22b9238acb9916ea107c1e58b07007e2bd2304c3e30c121c7c2a48fa50e2927c61528e6492fb3c6473d492589061d120bcc74509061ac43a2848508be11840bc83e48ec711ec3334179805a1c8c32681a90346191c2688929118629bc087854914d615740bc47458d62117c3588445005a122c39183e50a9213445328461117e299c3a2872d8e5a0bf415289ca8e8b122c533802d0b06193c32681a30356191c57285d9021e1df44928765090e29a42ae86168e63061408f472d85ca0bc473289f08e4b0e3c1cc8b728e4713641b6435b86c2134c1ad46b18d620f92390cb75173a105c23a8b988e3f00b426984d90e37182438acb89077a2dd2358cef90d6118261df83c916d9181632b86551e01140e2818e488b87059c010440b8816170c21d45859e9e10fa2acc11b0b7e3ec2283ceef06a513fe74484ba89fb12342458a391cc224ec27e86b50e02314227ec48b091a236c0d481a31cf62a0a24cc0a3062d0fee0e08442852b05b463b42898c0a182425d40d9899a2b0a042ca5307ea2152022c661088500b606c8085079200b40228385073a))) (q (ReplayFast.packedGroup 6 0x326c1e48caa8b4f0be418280de8b0b3f8c34d457187423c322b3c1851c9d14c61ff86ec89fb074478544d189a23a2c6a944d187820f2c69f449989320f2c1e78e2a893338441e68e06892b14341dc4471896a12a429c441b8836320c64483bd190d106e20d8dd30782374220dc3cb17890b0609d827383060712099c48503ae125c32a8273058204cc7a8811b090e110409c80e70a6e0c444f144178a4a3bc2205c1eb19ae36ec1478cf2826704cc724440787960f3c6b042c19ea2121c29b82c087f7105c2118cae87ef3a1c1e683c9192d0e1e1808e908633239417f8a4485830b0413981d7092e196432b86550cd23d44242811b090e3a4c03783a30a060d7c26c84a3094a12a40ae83b3081a039c18c836386c62fc470d83c7194d0d8e7138cb10782387a18cc0e306c6071418c82e506260cbc1c383f707f6112422b88e087f72a2422888d887ef0fdc203845107f622b2203c4f715090fee45188d3169a231a1fcc3ad08e10fde22484570b0e236c71088c8870f0d8c5ae838707ee0fe47aa8eed06a10fe654e844b11cd0c6613083631b9e175c3bd8b5d1c72026c1118251045e0b74133838707ee0c6417f88e686333c7418c43f79426112c45243199c6e0c621c3ca7515262a345a68a0e86c70e1c1b183dd1312114443d43dd8a4e14ac5484387933a26642958aa286c7112422b88e10a5621f2160c0e704e6075c24b8657090a0b047498e4107690b067a884870a6e3c343a542b983ce37da139cf51090a121c00580ab007a07fc29b8f37076a1d2a0ffcf5104c1072e1a686810a96199a0e1c5c105bd06ae13982da835331cc6d28d47047a32620d1c1a315822c4a0d1c6650cb20d340d18ac50dae3dc20d1c219005105fe0ef80810d0505e60248e0082cf07745eb413780261a92092c0f3084215a420340fb82ce0422042c7490e7d01161a685530ccd00b6247802d008a122c042848d14f2117c526846109f629f2016c085008a00b42c1864d091e06a40d18647091a121424181250e4603ec23084d1149503ee016848d0c8e068c0d4848f0c9a160c0228085090a120c09280fb123e13ec49940fb810a12142418137005a123432381a30352123c326864f0b0601140928723088a0e1c5d680fb118e233c46688ab03fe05fc1728e65112d03ee0168483091a191c0d581a30352123c326864f0b0601140428485024a05e44be8a491f7a3e1c18180fa82f329dc5408a2f060605e209bc02d091a191c0d181a9091e193402282c0824b117c0e5408585721214022848f091a02141b1892c810b00b409b84d9057239240058045010a125c0e186550ca612c42b983b70b09021609b802d09b20ae4724803d001e002c7908ed5090a120c1af80450b06193424781a90346191c0d981b50372076424a8d87010a04941448173090215cc18684bb0b7e1424333408590d220ac46780a301090ae6016813709b20114247848b1e42392476a803d057218ec09288ca857304dc01684d90c8e068c0d4848b091e1934022848d14f2392401e8ed50e463c842c18a7f07ba046c75788cb168a049209bc045005a160c326848f091606a40d18647091a1c9415c8a79149a0fdc53f83dd02363abc0168b450e3601141d98e850a1a04da1fbc045005a18ec38d8e85026d0f7646581d7125e25f453942b985720e1e01684d30946011438f8dfd026d0ae62428045005a123c24682b9095a070c0da83871b0e24b21c3cd8706c7120c022802d0b06193424781a90346191c24683dc857312142418045005a193424781a90346191c24682b908160b064968a7b14e2160c1c342b98906011401685830c9a123c0d481a30c8e070c0eb82b910361f443e0897d10290ae62468647034606a4247864d005a011415c836309060a2425d848d0c8e068c0d4848f0c9a00b402282b9038606e42c185a30cfe11d4160871b0a12199c2df83dd94e229ec1c3c97d11910b0633f81d703b206e4022848f091a24b441a85bf07ee199c2a289308573070c0eb85830906168c2ac81cb94e229ec464897d1259070e24b811b0c62168a09bc13707ba2dd20b5c16b0b8505e6087845715c904de1e683c915d1049627e8125079a2adc0a28af2824b2e740a28ad8823318f429c40af83961862042cf1b0c3501160228491057202bc022867b0d0219fc042802d091a168c5a284d90e3e121408c8a89153615743904119805a2d1423a85830c9a06a40d18647091a04643908523079224f45b88b7308361aea08cc02d168a04da057c0450cf6049417281790b9e00b424585a7015e27c408c412582f2123402286810916070c022867b02f2173c042802d0b06193c24581a30356191c15c844508be17642d1878509b21c2416088b1024a2882160c1a30c8e0d4a15cc605008905e602281790916123433f8a9682f3011430284910089046608c830305d6226a08cc8b105e2279a042c0450cfe05e4042811881f7186c77680fa823312342458a971472236c057848d0916046422b8a82823300b42c1864f0346191c08c4179808a12440428045005a18c42b984a50962195c0d48647091a1a04242853107be0f9406482b902f228ec49e849910b105e6016848d07ee148c0bc88548573216c1fb8a9a82f31c845ce8b991daa106c58341378b4e12345448a87150a28c4468852306060ab45b34085808a) (q (ReplayFast.packedGroup 6 0x1e5408e800f002e07940f18bd100f20ae40ff822508c614643bd4463857209240f481e5095e079c41c82db1f5e06ec32d832d10020c143dd41ff83c607940f3891a823b31541e58d30803f0ae425c81e9003e005c0f184a903ca079c007842d03fe0c245e8811d00e6039c03c88d10742118c2d48f090d2a07f43dc87f30ff21fd42d3858910b11a5625484b90b52078c0f28d0b185e169c3e1411d801e005c0f281e317a201cc07388d100f207fc0f4842d0572092425c801f03ce098427f88d3023a1dec65c8d371a4a342c34a81fd1d4e1a8c42c41ff83ca0ae4124801703c6003c491890d17a207fc039492383ca005c0f1800f12462f4422f8078924707940f4842d08c20c4248dc2171a111a560f181e70d2924360f281e9085a0ae412482ad121a0982489c2db1f5e06ec32d832c921b2c6c18848e1885a0c4246ec3cb11b731841098c6c91b300a410b8b1091a716fc23186be91a308740f281e7119e08f45f448cf8426319a0dfc1bf0ccd232e2168fd0919319bc7aa48c780523e1241ec0bb107922f612a87ec84ef059413b477d860e1df2304c57b0c1119a60818668835704c40d5455988c21562451c5bb1cdd227e0168b02913700b45b74899805a2b4244bc02d168522460168b6290fb00b4590486d805a2bba435c02d172521760168b8690b700b45c64823805a2e5240cc02d16f920560168b8e819f007412482b9019d203e1a2889e8ffb0d9461647f1961e3a4a3f6c5131cf11fae6208bd48f830c0c766445985e211623dbc1cd1d311946174865089ff121c00e84b9095212d4257800f090a11c40ce8e4909fe1d2a3d7c02d16b117de2fa85f70bf23eea3d6c48d091620723d5c7fd18c620023d4c2b90492097a3d3c4b9095212d425787b48f4b085c10e8d148f432d9419a479583c607943a2cd1b0d77085c10e8d1087eb004419a41d383a61aea1b3c1d31f9d0ae61b387b703ca079c15c87450a96096c0db83f5002e078c0f2800f00e63c121fac681092e11143d087a91006074c1fa880f1d5e174440b87c1102a1e5440c47a18d02125c22283eb07ce1e943d38eaf0ba21eb43d087ab0f5e07443ca47e983c607943f3c7d1168e2e923a2c2b90f6e12d425485351a4e006c1db800f0e890ae625a87b700360edc254825d018e0ae429a87e914c2039c24387eb0fce1f8429588228fcf149c29187e68fd7078c0f28be28fd3195c25a84a90a6a07647a580ed0ae21d2a3e9c2ff18211ede069855505710216042878686cf09841b3819d14c10d9e1b3864108e10d9e3e981e30952079c00787b70fd638fc0d483670fd91ede3db87e9088a1fbe7a8825e8fd31fa40e887d303c6079c448845f08ca1fb43f787950fe1206e0e780670291190e0b6881a8a9f153c12d40dd8ce60372310c5b90bde1704184461f8c42190c30f427784ee0cb241ac219043e344a416c25104c117862ed85e10ccd209633086570bd11e362de84ee8ea333443c6882d106913a6337875106a1059e2748166903707a40f3860d06591aee4f08fce8d3f13341b445d99786102a2dcc67d0bd104be2dc812e896719dc79f44a797521a7a1b0c5c105c10bae2db82eb0bb10d7e0ab86ba803b007440d84a709660d7c1b0819d10490a36247828c8d7b146c3a544e583a23f3a00ec35f06c2121c00e86410e9504be1ff812e8987130c57e84e50d79206e25384b306be0d8429c881a851b150414643db86ee0f6a42ccd3b1b4208f464748578cde0d4230dc5f70cde186a42ac593192d20e62e082dc906f0e3c70a4409891a122c204451d8a3a340c6ff83c1192d20d6682841f1c5920b62228c64904b14e43a5481b803a1d2a3e8c21f11311dae3b58bb48f2b0c0c77e47858a920f7a3bec27103851d8e2318b1a8c6b18d431486668ebf380c714842919f51d4e67f841f1c491d2623b860e8817335c205473f83b2046a396c4d30bd11c96284850b0ccd1c862b985aa8e3b24144368113111d1c6e1e18dde8d8f19fc73046c58ae6104a343c6610cae17c22cac5950b3612ea2c9c3fb195a1074659458d879a31a2061c0c901860eda137c56b04dd147628e83bd078a329a28ece1b0796328228ccc6300e5001e1b7800706d9145633f84611e9501ae28a806b00da209228ac83900ce21da216c5cb17c9102e2058d488857182c1964003879e0f340018db8880b2f6c41c437d8a2a11ec1dc43718132146411b410b8aee104a002c47b1af1000e0858003079a35f466d4003880a042c1e683c706fe336c6e08ed91daa12f425284dd1b9213246958dc3000637141d0821f1801000e21684e506b2174c20c856906e20014001837d0e3a1c5c38c875d0ebe1d4c28e858c880b0f346de43718ad21394263842d0ba6101439a87330d0e1dcc215410b8216382c1e6821f1a55042e08583cd078e1c6c3908c0106fe382c1e68571007a34ac6e28dbd1c7a132c27282a71b9237ac2e986c70d8a1d7434383710b251c866008571007a371471e84271b911c7e23a84128e370db4786836f09462ffc00580071692300a38ac2e91dfd1bae2bc82848d77029c18b46b18ad203cc6c146a584ae0822334c3210509193e2938fd68c9b19bc0ab83168c8f19b47ea4619840e08142558cd8846708cc048c0911f8d185e2e085f08c1311dc20645d799d2107c6ec45c397ce306224cc499196a) (ReplayFast.packedGroup 6 0xa8415482de93c3080401049bb8c56142c29c48bf918a22a4433864d117d09364d2824d1451236657089ba90b30ce47e2833c812b02546ce438d867a278419c42cb91b20e34165832c8c0f0cb43038858811700fc04549f1828633f2469c27106710e6e19683f4872b02347348f5882130a6c1558108871b0d243338e6d11a506060c08395183a0e3461a4395872a0e6c70249e78c8617a24f0c29b0659277e29c84e70a1a026a4ecca431eaa28024e7cd010bd61704106493d8a2e24f22bcc0ff0af126763068e5a9327022405a4809802620224bec8051f1a24f44a0c1c5127f0b44333493d864e08d249dc5771d71241619683388e3b241438e88d4926b12847d749339c620812498c65b06460b8a31cc62d0c7124be297862b125b171433349258cb60c8c16f4279866e09e461b4923860e1ac42f5482580ba082a1fac3f506711fd605587f485c30b84171829b06251a1e41286870d620c2248dc5c1060e12ca489c6771a791fde71d81f300121fda488cebb041524361678666909f2d34427472d8cb61cb446cc50b11a7181c05645c79df6171c05648d189aa139a42cc60b015909ee13d832d0c1a1032419c41f085232ba410c5770d65207e6228c4d083a312a31cc6390ccd20762e98c8a8b8b17242e280ac808b19dc12482b90bba011400e481788ae3e7a406c5dd0bc6199a404c0190275201e21c866685833ccc0c682c0900b0c9404a89e48bcf177c2f386668bfb14e42fe80ac9007190c2f54801814e029441947ff8e4a18d429c47fb9ca61d2a261c4290ad6130a3fcc5c10bd51e2626b87888fef128410547e98fd214ca3fac20b02ba04740e247f38cb6194c2f547ef88720b6409d411989a604623f4c643016d1f8e7c280ac8be7082427685f3098902c604480b08fc31afc2f784d30c851f7e07480e103891c8626c87208fbb03fc09d45798af20a0223fc7dd08fe327411e8da688ff08fc1218c74837f11fc0df47dd98b2353c1208d1c8fb705a40b280208fb3025c1dc438987123852098c13102111f5e2be80ec8fab075479d436780ce073c17f8ee106cd1f3e7918edd1d191b36067825a8aff06f47418e350a9a0f92083c1070afe1b323e6c4cd1da11f261498b548e1710a43858ea30d3d034e06988928f8b1f0c4bf85231305057e14c815e8f87149c2958a6c8f7b19ac7c847b7839a3e0c3db47bb8cfe1184578430b899a0c2a3dcc2a906791ed60248cf08b5312b42d447b383362b4a3d8c2a31be50c2e149830a85f30be417988a888e70024105442f84b6097a1ebc34f0e061c1c3a086fd036210bc1eb84728f5b12c425285348f572b0446c47a9855a27c20d7c563035d1ac62cf859701590a5e14b81430d6117b62df85ec8f4f0a2c2b247a38a461dc23cbc53f1bb90e46337852b1ec1060661d8e0d0722389a045c08b03011e5633086570bd5165608882f5089604b47b1834e810b0214097401d803a1652144c01d051105ae00e816a82bb00740ae46a3803a3c9a321c01d1e7117de00e8c788aa300742a845a5803a304a2bec01d1e9913fe00e8f428977007473944b9803a3ac225ac01d1e2112be00e8cee868f007473540b7803a02da0f4c01d1cc5047600e8e388043007401040ad803a12ea04fc2b90492097c056801f097212a425a84af013e0bb43da409f803e027c15c824904c21f6427f87cb039a0d3c37f86df049e3c543ed40ad803e1f5c056801f03ca07a43eb842d0fbe1e9c0ff87e3003e0c1422884ff0f961f640e48efd0fb9027e2be811d013e0ae40fe801f03d207943d387a90fae0d1c3ec81ff051a0b6c3f1812918a6018c3e045898d0e2cd22bec11d057207f400f87d70fc207fc27b87e283ff07a40f283071071047615c81fd003e1f5c056c11d03fe13fc19a409f857207f400f87d70b12047400f87d503ca07a425c801703c612a400d800f10721ecc2be80730f4602b459e8067090e169404f4589857209241a3825f0afb078c0f280e717a10d1e00f81e503d20ae40fe87d7085a1f7c3d9812d04920c1c130825f0fb21f8c14682190f810a362228f5083ff0ae412481e903ca12bc0f38912803f0ae4124801f0fde098208ec4ff068d007e00f82b904920474130825f09fe0d1c0ff857d051a0ce4231c6790022277a146c4ff068e0c5419886430f5a0a34231852b0f9115f60f281e703c63f944888bd2868f007415c824904c212e4254830906260cd419e85c10f2e17ca0ffc4ff0036003c05a82b9044a092408e825f09fe111400f801703c607940078347047e08f423187d10fd201e41bf886d03fe0cc4321828c868f047415c822509fe007c0f181e503ce0d1c3f48c5f17c615f419884708afb029c3e644638f761ec43de83310c8607343e48ef10f890d1e15c82250492097c27f8445002e078c007806300f20dfc43e81ff0662190c14687b10f921f143de81cd0c9a0904778428d8572092412f82611e2a018c27f82e5088a0d1c0f481e508c6173c188828d025204b417188171042201440e85af0a8219bc2be8856851b0ae41a385890d2a16d440688070f9e200c2fb866b02ae07241464463801e005c03c806305ca111423186950a32202234ac1d119a516264108f5f1009118e095812d103e0c1c3fb41ff8ffe1eec3fd812d0f821eaa08ec01703c607940078bd100e6039c03c88d10742))))) (q (q (q (ReplayFast.packedGroup 6 0x38c2261c4c506962f4410480090026017c1c48f2d17e600ae19e8339124a00aa1fac01f07ea131400d831104ba081c5e8447b8672399c24443f5803e18ac33c801b0622097450743899b6a127a1c2c389073220dc1c28df88037007c2b1825d00363d5c0a884a113763aea17dc5a7100e0bcc17d88b48037007c267807119e2133c038806f01c603ac00f85630ac20fd41a5809f0ca208d400d850d0132025c29c81c509a63c54364804d869611ec49f834b08f6199c16b832d009a130a11ac34b0ca2008408e868b0389006e1fa834b099e01c403780e301ce03ac00f85630ac2097400d86510cca143c4be8235083522266bb82131a6108d600c801f01ce038c267806f00e2006c1fa86510cca143c04a825d127a158c779856101d608d427384a51f16134c7bf8889119d236e10b821d1a19233e244819b065e102c403488981ce0874373480781be0c1418088888dcf134463743f5803e0fd43738f1502e51b9e1fa80eb099e007c07185630ac23c541d186c9012e201c40486e6900f38cc23d88069197233c62a4807900e3b2a373ce3303891a2e0ae81650671199604d815d02d20ce232ccd97190608f469844cf803e133c275c4d506e5133e275865908ff0c4c14d88ca84d70e3c267847f04d61b8c3b984fb1ed9196627589f51fa119461a585630ac214b449744eb803e393478a817307e9130e15e899d066d129e320801e88ff31fc11e8d9487eb039c188877b08350eee1a481c487370e741cb8e0486b3065c54d833c84f31964332856484df3fac02ac39d00a9089e1548312835b19540d641dd83fa194202ac38f180d00ae138832c803f007c073802b0d02159412e85451e2a07747058e7509b6015458686610f2a28020eec01f01ce00ac340856504ba06747e18dd517c501566fe8a66805709743408565003e00ac0f88011165619740ce8aab120900ae00f80e70d02159412e8f150a8a00ac6ea866501d238c40048db480572cac6fe802b0432087c6198d10805728e46a1823f1561007e340856504ba007c0158055093e19940ee822718da08645d94227844e382c10c8d8f07963612113ce0b186a0f2c60e4055803e00ac24f8c530d021594332865d04ba2f8c2758dd500262fcc7e484a707ea0cb41638221154500ae12e8f150d0215942a2801f0056382c24f8c530cca197402a84eb1baa004c5f98fc9094e0fd419682c7153d015612e8f150d0215942a2801f0056382c02a837118bd015602a81a9077e316c10f8bae835329e462e405584863c141df8aa4805700ac02a81a883bb37540ec8e308353127c32e874b01863f2c076800b03aa38ec008890482cf08646b840559f1a3862015c49f18a6199432e8ac1094e317c11084eb1baa284c1638bf30735007e340856504ba367c23f81a91c16007c6c482131a9d007e12e86810aca151423f81a91c16367c2a38f150986166401588db0cc226dc01e8e0b01d6199446e801f00220ab42f483a11c9a01e41dd8e4f02c6292a00fc661136e038c075865d0612007c19b8279186e0b2472c401f8cc2038c0758a730742007c2f4402b88fe06a4705825d0d0215946cf88db04ba1a042b28d9f08fe06a470584c306b2197454b8d151a46077402a808112820c4c1438011055a0aac14d8aa71ad6331c696856b005603c434581670dce089c13749419c16085c50948dd8782356411e8daa8987097434085651f9227ec0d4c47f04ba1a042b285470cc206a45978a8905ca17ac54141a99586166423f81a904ba1a042b28d9f11b911fe340856509862504705847f04ba3f244fdce4d12b30e847a849418986097434085651b3e151c3308941165e2adc543494184ba130c560847e89871a042b2854504ba3d442618c631cae15c455c44c39ea215c4559825d0d0215942a3866112b21e6c2c784a5158a397c3cd8b2f09860f344fd8940958b03ac2b2854504ba0dc47e48fb71cae00647578eb9052a0cbc244495992b22b0e12e8ac186e21d2a55ccab912b325642cc4ab9965e2ade72f879493f727ec3cd4ab38d02159478a8f51090615c4288874a803f007c00e4a738cc226dc01e801f003a17a403c8309133e01642528e58936f17ac4db85f094030e945398ab303e239d42508a0105de081c6b94ab3843e088469c4ab1877e2fe2557c1bb071a02a4556c0ab14c12aae0208db4920b0a844824aa9830e0c8419c4aa7897a13046b582ad168230fa552cd0f17b92a8e69c821f181d2a7e1108a1295370a8c4824a99843e315254bc2131acd29163cc8a44952b1f6c19c4a899cbe3232543c74b06e22a1c5418e5f19092a1e1208d6f1cbe085c6cc44c395060d6472f82a1056a31c46478c8318f6310c0ef850509852a0e3cd82e513f727ec3bd4a7d894212b42d14a7b843e30d253cc21f176129de3bd890e94e7385c1c2839d184d29a67f88312852f009414b43d397f20f4c5fb4a678ffa3072531c30505fe2472530c11d062129761598ce694ab0c1417f8a2494970cf419c829b13392916726811d05c128ee4fa846694732fec11f8bde9283366c64482411bcd09f6250827c86570a844ce423384660d2c49e8325128108d61a581390b960714195866684670d2c11a82330a2e24fa514c22117c1284e6488a13048230c2509cc55047e31c2507cbd10f563aec1034a01961a27ee1508fae93f3) (q (ReplayFast.packedGroup 6 0x133c2a384c506d5012e042804b01f6030c00f867d0aca0764775848918a622f452540c381f6012c042801f05ca382c33e856504f21c8c308844508c212141b7836d000e00342528413033a006c0ea854704ba133c2a280ed01863c145fe898310ee259c4bd866f08e23e2207dc04b003e3af2025c135009619f412e856501f62cac525848881f7012c09a83390cfa08b42ef8e6d010a076407d422d826a012c1164135809602140ea867d0aca15140ce80fb81da030c3a5404b8cfa15847a885df08f63d442ef84c50ac219f4042809f04ba0754025834b1a7a1c94267824d0382314c09a82e280973d4456687390ac219f4042809f06120aac14d832f033a07542ef8c531c3a012c07685e70e4a15f4307847701f508b633e833d055a08b2042c085003e3c32042c01f04ba021419e833905360b841888f5108ce172c2168df51b3e17cc1b542e1810a0cf400f83071ea2118419c8349081e038c0758581059305b4244408581c603ac00f808506220d2c7e88139030f062c0e240859ea211847a885df0cfa0cfc222801f081e393407180e701d6397c03182e50036027c12e8f15010a0d2c183833702c23cec73684b502520b2411b83b7133a1d2c28d818712ce17644a641878d2a0fe2042c01f1ea23c5400d82e500c6111472680e704ba0c241978485010a0ed435e840a82e313142b2401f98c605c41a08187003e05c46b68c6306220d2c189829b0682027c12e82e101d2010c1ca8aaf13250b8619c8d6d04ba127c629832d03b21a043f68564830f35b4188834b0626027c12e81d505c203840558187072a2abc0e242e1835a0d2c12e849f18a62fcc1708dd506d511362fc84e882e3007c26a85390a1a05c427389bb159a158c2b0851b0682318c70582e504ba006c189831105360d2c33385af0b960b3c14687771c92127c006832d1f163c14238840b12d225cc4ba894712be25bc2a0866b089911c63e883c1043e2a92205c3f90d2a04b44b18995131e2d344c243f9910a21e41fc887e8683256400f412f83a2165200fc3a5003e04bc18483371ada0cf40b0834903aa097407380e3038a0b245608c3e825f0e9400f812e8467025c010412f81ce3c5415482ad09be0a6c04f874b0d0215942d284750a21007e1d2801f066e0cf40ea85630ac2027c12e80e701c601bc0388f3b06120b2411a8233133a199478a86c8803f007c1d2408592da25544b58947010a04ba00fc2ad0ac61584038806f01c6039c0758e5f04ba11c478a8c6306220d2c11a82330cca14343648341009a3b2a00dc01f0c82006a1b0ca5511520c04461401b803e006c36b8ed718a6097426b81f31d6e00241b08209040a13b44fc4361803e006c7058ed709ae07cc15486d718a60d8415082db0ef614e4286841a86c3006c00f8eb700121b5c76b8c5309ae07cc15482b7081609742b18e0b03c6200c4e783610a1a2ef422ac8950835102e00d801f0dae382c1d243f58376026c08e42e3815202ac17143e78a5e14b42b186431006188c0d743d789a6168a1eac50f1cad0b8e1a5811d0042071408182e287a714340b98341101207121a0c16b0fb10b2e26886e718ad08962e08725124504be7a486f30de21d0c370812f049e28aa0f6c21d0fd504260958694810b07f44d089a9010a269a029c4d307aa089200dc109003e1ddc00f8109003619f412e81ed1ea20b2c02985eb0fe617045074053813a134c2ed89bb00a606ba165c01b1ea2177c08484a70cfa007c2b0819d08f507b60738109803e042426a801b0cfa07b42b089bb1a7a09741658a0e86530a0461f42cb8036007c08484d5137607b42b08e1d0bce09ae1d38ebc8213076408481ed003e129c262825d1c3a133c5e8410980363d442ef801f03da158425384c508e219f412e8e1d18a6127c07684cf0bce1c9412683090556012c2be810908c21822126c92312620cda11ec9bb0bc108964dd880c83db006c63180e301d6007c25384c5003619f412e815100c611c428d8e4d081e13ac79682250cb6197c4dd850b09a617ac2f482e5088a058c0e281291e2a05cc11e84b505920afc4918337062a1834126826b03da1b9c205426b93a2272c4e383f9137909362ec8775049a0f9c4468695137d09363f58cf512c210a4135423d881e11842c0416386520ce40b18e9a844b007c12e8e4d1e5a13ac11281af0346014c1e58b51047a2c7a112c01b044a177c7a84225803608942ed8f50844b129c00f801b0cfa09747268f2d159a158469e80eb01c6103c33185bf0b0219a461f82bd00721cc2016c7d1175d006e1fa834b0036007c28d8f5103b209743408641088a11c42628acd099e11fc26a88d1137614e41a387ff0eee33c428685af0b9627a424f800d1f163ae45e882e505963c14016834107ae0f4c33582251e462762112c7910f161dfc36f8f9f134a093411289fe87a7280c51689ab044a3f941e943d78cde215c38087651e46187c4648a170b0e282a1a0c341148628bc50289ad146e28fc1d6822507fe36a21a0c3410ce60d4438187070dfe1d0437e86df0dea0f5c53f89b508aa28621ebc3d70b4e0ffc3c386ed114d169e4d98f3514290f5e4d88f3514210d061a08a9311ce2a7450d8a811542074409685fb07fe056c1eb447f80360e9400d83f50696076412e801f0c821314267847f0985133e10480090712) (ReplayFast.packedGroup 6 0x168c2f9c24905720ce4126832d038a1974166825a8bb30e8c3c684d50fd1173600d8536816f09fc05b45c784be3aac13245a7803609822d2c41919290f4e1e982130595101e68b84068b4700442cfc63505a20b3c0e2880504b506564f28db0830f06540c3454d87c23a4c2a68ba28b3705ac2404595886e0e8a2bec2890ccd15e633f86168a830c4c184867f0a6717042f443bb930213dc4bf427f84061e320dfcb4909621c7a081c1bf05c103fe08180ff077609fa203cd41080e31721a8c6770bd5043645d89c9021a248217cc2f906a226f2289c3031f65141e489830889ff34f4488423b87c20f7c79b81b7038208ea274cdf50611130e28b851310190dc6261837086970d2c49644e79e6e1fea268c3d318d60f146c544cf9f960df4333438785fe220218cc3870631130e79b8e52845b08b44aa82ed10e912d646982bc895f22044c8844b1315129e32d86530bd1058604f807302c202b223fc4a50a6511c627c84fb1289118e0068ebe88bb017c3f7429788420a5a21cc3e90f2d0fe60e883f887ef07241fb443180661c2a175c67305d5105601a8f44881711d425183b900321294209428385420c7c25284a3050608e2014c1fb00510fe62248efc87ef04b421843e788ae3ee21eacfa309fd0f4e6c08d7f078231a21dac30510910e561fb8e0d19620f2c713438987120f2438d43899bc60ef46f3436b9ba6338c2148de886a30bfc445434186020bfc466433f9f4617da194c67d0bd50bce337850685c73b9c0be42e19e7a042a162cdfb11063ecc4b9428d868e199a13ec5c70ccd09e6103827d0409097604b83b4849f0efc60a423786460a6c5dd4235867a1f5419b422d85fe0b9c4394215906a2fba0b0c05b0f1902163398350809b010c6da404b835e1c9426986230a71007e2a285470d0d006e00d80850212012c00f804d1c1607c40f984d71a310136026804b003e027c12e87ab17a2058410a86510469085612e801f009601340b082c517a105865e88205040e09e40098015095612b40d981d5046e0a0407dc7a106790136025879b01ce006c0428109003e027c12e804d0cf203ec32885651b3e04d64658d1b079a1f9207dc1091e8e232c68d83cd0c821f92026c01f00961e6c3d580e301ce03ac00d80850212027c12e833d066e058479d8e4f01f60a3409a8d19009a0e840eecc8b0d2237c209ac5610be6232c68d83cb111200f426a89df023903ee19e833702c21e6c3d581091e8e232c68d83cb079a22243f285610ac62b34262857909d613543ff865b0b9a0cb421c88d10745021600f804b010a19f412e801b18c604d45e881fb1e2a03ec2e085eb042a2ef426c8ab503b908564b38949129e21dc4bb82f303a2093c740834e81f7021412e80fa826b318c00f804b010a1eac726840f042a04d400f867d0b8217ac04f82e10aca1efc7e5822c85c31944566872509a6131405642158cfa26dc27581ac826b039c12e80850f5619f404f81350aca1efc7e5874a826b0f541f38acd066e0ca4305813483bb08246ea84ad0f4d03ee5e8867d141e081c3f98d6d0c461312042c67d056e07cc3ca8ea0809b027c01e84eb035a2912025c04d009603ec1a58085003e09740ee81d91fa227d47bb8215099e1a6c23b8e9c83bb013402580fb010a007c12e8f510d02119c4fa8d9f02e20542026c04d04ba007c0ee8e0b17a2012c07d82c58696130c11acd6d042b09740ec86811d76133a07dc09f0cf203ea0eec3a5009b097400f804b03ba039c1a58085003601341d0828d021237946458215079a367c0a884ed1be218e426241dd8dae163c15081ad12690136038806f01c6039c075804b010a007c12e801b1e2a027c0848d19009a08d2084c10912e60bfc441410986020c1443a404d8696346420d85610ac619445668371012e1b24262835b009a0712025c01f1ea2012c2b88e0b04ba2f44102820700121284724404b810a007c025810904ba006c3bd826f12ce25244c0895703ba21da13ccbd10f5608144998009071104261d2804b8096018c7a88445010a007c00d877b121e259c4ab810910ed09360ae8a9480973d4478a80850ef6039c075801f013e278c757804b03462d841e58ae683fb34dc10f8c0c818700e422e40858cfa007c04f80c30aca02141a58d3d0b821c9409ac1190fe502167a8846118c6076404f867d0186159409a81fd056e02120fec67d003609742f585af1d7a093478a8bbd1292255c4bb8877112a04ac0fe82c51fa6093a126c5bb0cc60974071840f07aa16040c586690672267424440858f56021211ecbbd112904d635185bd0965030e2a285470d621e52042c59f0479012e07580e701c601bc038857107a6106a014c0291d75007e04281350626118400f8679010a006c04f81350612194406183350c060c4c69e85470f7e0d2412e8c6303b2120c288824d04f2382c2b8836f06da001c267800d094a10540254279845a2ef2126c87712ce253c4bd812f12f108b6073874a826b118c00f4085803e19e404f808506260c4407dc0110ca21592042c09f010a0c2400886791fd2228c2b285bd095d030e243801e810b17045b488a30c4e166c1a3891280972ff4782401f8186012c188834b0626021400f825d1ea2076434084670b963fc4267854708f5030e02583130622021400f8fd10b963fc412e81d50696))) (q (ReplayFast.packedGroup 6 0xe2641482e7104d0bc65e5842918790286050886312122194178891c8127024c1dc435983820fd2195ced717a10c7e195833c822f045c05284148573175c6f641fd9c9200340854195993e22b41828a34822f045c17f83b4822f20a4180882e81170d04455406b871237644a98dd2805700ac035873f04c900ae1d381170056022c04f87e10a1a15e40fe822d1d7a106a045c01b074e00ac0454117822e01ae0358e0b032a0e9c015845284d70234367416f802a05ba12ac01b0d02171a035c06b04ca1cfc03583a90056114c084842e84a713e44cc406b8752006c015806b04a615e435f822d0b7e301c606839310ee25ec225897884a700ac00d83a9011701ac0848453181900ae045826b0056022c2f7867f0be20ea42de856f0af207f404f835b070a11520fec73f0d8e02ca08bc67f0e7e171a045c02b0cfe022c7a5826481171624015c08b06b202b408b819f04ca1a0473084970c8206cc0da802b0ef60d6404580ad033e099408b83a70c821a0424b81b31cc206d40158561036e096c12a825303f9095626a8e3f098a11ca129c359011602b40cf82650c82045c3408497036639840da833d074e094c482865b0882111a129c08b022e196413b83cb0875045e1ac80ad011609441298e1904ca1a0473084970c820ce40da831f05b61dec6bd8359015a09541288249057202dc08b850f17a23adc26b800b03e6279479283310f121a0413e8446822f0ea426a811686b3022c056818504ca067e0ec8dda8117022c0c0826508d214da0c0c01b1a95022e056818504ca3d2c23486531d9e067419c808b054201046da80b5011a0cb2045c0ad030a09940ce8f4b0ca611a407081d9016e3f0c0c0808b09760d620c0c0ad030a09940ce8fc308d20ce47678f4b0cae03841d38181024e3d4c25084b5033e082c12d4181815a0614132846908f60c641b08527030111ee13787c315450a1605a808d050910f605d89dc84030804056443b95322eaa118c23104b510be6068dd7072e0eea081c103038907f664586a11bad06560ca81fc832f065c20ac221174d0e5612880ac869b094430c416f802605bc718432780121cba16ec5c505b90b2e0568265018e096a142c0ad04ca038412d419797560864633403f832e02dc01f411f9eba0a1201fc03f11b2047c07080e901f10b2604680b4853f207464742779816087c69a426184aa3f2212fcd9b1bce08fc69a42399caa10ec21e84ed1aa1065610e8a28831715441ef40c39cbe007e00f80b7869a02b62d3825e8147028c434401f803e3c3405b8b33016e0c4c188801f00f603ac071840f1c9a02b4008846908ce19ec24184870b9604e433381c50c0605ba056c0b70622007c03d80e7015a030c39b84470729030e00f807b003602dc18884670b96030c4168a688187007c03d801b01c602dc13080ad0622119c09c85cb030e137c70980c304b2080c25340c39a4210ba056c07b00360c4407580e3081e02b40c5846701860e14022418b82721a6c0e284790825030e189831100f6006c13080e3081e393470980ad1d721d4401c829f1082030c530832f032902de00f807b031619fc05b83090b82006c13080e71c9a3cdc267874a8317007c0b0c6410b9a01ea067c603122502de00f807b01d6038c20783070e7e11842ef85810be6062c1648338815b12c423f404594b213dc52b401f803e011400d825f015a2cca022c01f1666098400f85e5074613642f185dd04920ae402284c304aa20b427787e2808b007c2f283a309b2099412482b901c602dc2a7825b0cba154c25c86871f5a01143588336816f007c2f285dd0bc60e8c26c826504920ae403781fb1aca231c0678309016e16aa067c2ad003d02b62f285dd074600f426c8073015a165c2ba84e8815b01cc02d8463019e027c25c880d04b6145c0b0401f803e0c4c19384650c41007e056801f1ece0c420e5c3bd194902b613b825f064e02b40c2cd6d035a072a056c32704ee118c09b856104be02b401b8b231e56033c12d832f1e6102b613b832704be15842318137015a00f426a8073019e016c12d850f04720cc429c40ad84ee007c19385630ac20c4415f8463026e027c1bf8f3702e60614165829b0ca22b3475c847b015a134416583d3082a0f2c1de870d194a31f462386e30f9102b605682ca830b0614760457d934623fa23dc2cf04ae0b340c3847a894f12442be8488885f12e412d40ad8426333200fc277060e119408d867f036e099404f85b90c22007c25383a30b7616f426a878f015a143c21744d184261342193c27704c9061601c818f030a3c3a119c99d04660ecc32e8e9284ef0c9c2d14233865a09dc119432798c60c44193807100de03ac071801b04c2092479b82b91ca617640e282cd04b619740088511090a0e322f9c0110c7117660b5825c864f0c9c2d1cc6306250c9e19380e70b46176409945a398c60c4414d80e3064e01c403780eb01ce006c13085a308d217661d0874a8b47092415c85f3067209341178a61038911262d185d90892114445645d9916a112c51a45a3947a22bc22b8a308b3f153c1d94327864e006c6318313066614da193c07101d6038c00d826104920ae42d1882d0a1e09542cf85d90bce18ac19383388b3f20140e2824905720c44530859f045e0ce22d1c01b04c201c403780eb01c6318c18883130536) (q (ReplayFast.packedGroup 6 0x125c0dc809f039614bc29686290ac209f20e5cebd0d02398424482b10d023984566801b05da02cc2238497038e0f5c0e58a6f1186296451289291d2a043c17141cb80360bb414f847503950a7e72a82ef06220a7a0e5c5d31956072c64d42b180363af403d8392819b0334364429d8a1617f200cc019001608bc366428b88521f320e7c29d058e1fda0dac4d5133d01de02d80768007000c69781b5043e30120dac0031a5e030c10e8db6829f17041a84003829e36dc0da879b039e3734001828b029e36dc07381b48517099414382b519ba06744a58b3f029e36dc73a8e0b094212f42528dbb101630140258143072e082c4f58e651d72372a131ce0b009507ee6a581d38c8217320e7c14f1b6e1b5c0dac2211809053e15489d31b9a2c34001c003190104862ce8466823711cc0e240dd87f6215206dc4a5094213c206ac50306d902e626880b88177055c74f406983322f2200ec85f015a01a441888ed003a23d409682ff017623bc2278ef70d5a14ec41e8f3711e102ee034883100ce23b417f81d1003a23d409680bb06ce053c47c86ab0e060d4c33988fb08ca0e9c1d18def030902ee00e88f5089623ca034c8ed03a2007447a801b11f20bfc27287030d56007c4778c6309d1007e096844f1b25007600f88f900d223ec06a88ef18c620c400e80b911e20fc405d88ed0cea1f4a06ac06911f6035428a883081ab0dfc00f88f900d223ec23085bf0cfe007406a811b0ab206dc0dc88ed07fa199c06d85f508ee23c447b83e3075611ac3a6870909ca0b9425c40db83a63eac174401f80d223ec3e5801d01b623bc23085bf0cfe046c2ac81b90aee199c6b68ea90bd23af414583930562007a06dc4610b7e19fc35f85d10ec615942ac81b5037220341958d8707e901a603488f90d02036a034c06911d9036e27d88ef08be3d2c418801d017223c4476867307d602ec3e94069803a13ec47780b911e2117c03440b988be181419383e480d30c0c0e8853f00d2036c47e8469106101a629f83e90f45007629e801d11de048447d836304c623e400d85490a9620c447888e90176217c03481cf0f3a1a6434b86ab0e821b7c22c8ead017223ac47a81fb13ea0b9406e88ec86c7048447d801d11de0d8c478854909ea23e2090c01d11de04841b188f10a920fcc47c436387de0fb42664297852e1222090c12111f2098e00e84f911dd048600e88ef003615242a5883111e223a442f8069039e1e7434b872707b623d42308e23036a046a00ec12111f213dc00e40db8176073c1f483031fb61dc4383869d0e560f6406d412191e6006c418885f0a8a007413188f10cc2115c05983eb075a120c47e8587024223d422f8eaf1c5206d408c843f08ea0d8a090c5870cd6006c41881cf060a019c09043ad90be098c478801b10620fac00e84570a9623a447b8511075a32dc70d872908be1d0429888f4803b19843e588fb07c211942a285470b720074358833c87c323ec42f8c631062098c47888f90cc20f8405d83f105ca3c0c29d870509ca23b2131c54911f2098c274c4f711f5098e2a4855504c5134632b866108be2c2a131cc6304c5133647c801b1061130e6c0858d1b090f7e79283de89830af425a87dc897700ec0738eb71a3112e603d802a87730a4c67b420d87720832253c84b108a211c427885288e30b3c10343fb87f611c464d44958a46239a1dbc4a3076d12066318eea88ff087c5e3447d8c923e7a23dca23124e29943268a6c88e710dc35944718b26169222ac471125213dc493404597d60112229c5851cc90f461e88bcc88a336bc11f8d628883379c21ec22118690e2631b862b0c6a09641c4443b92f2149c52b442f894216a21ddc25912190e761ce8c1c84a70eec27d825284bb11f412e4325899a1d62030c06104990c8619a832502ca05a419089e11b6110b605b8992849f03b406380ac8327093c60e40b18166064c0584415816e09f2208c0c307490d066ba82191801037e1a080de87c319fc23285f084ef09dc110821d17bd07fe0ff83e087f3006c29a427f8aa609fa11bc653046d09ee208827a86930c0c1fc432b8a160d22118c67f0655032e0658230880b07543fa439b89ae0e6a1fac6530e590f862e089228243114409042378cba08da13dc10504f50f7e130866687a73f8c2068413085a095c79e434192020c0c4304023807a2a941a0821f00450e667258398873f06342b34075801a01d2081c437086a040a193c1b7092d063e0c7832687330f841ef80d11ba90e4e612839907260e7c60b43898712199a1dcc05d07c903361f280cd09290ed67ae86ea84e71184189418f831e09ca1c4c0290aad0d26314857b0e9100b678283d307960ef40164341985608446c640ff81fe0a02045c341145a0c1404542978512120211ec979143e213452d843d1491089640f88331986326a0cbc52b0b21045e19c82a31339029611f8cd480971a0408b829704aa065c0528e61009617ac2e0823c809702dc02540a584aa045c00d809f071213140cb868106720cf41a482250166029411643898d02027c296852f0232200a195c5bf1e2d0a5e23283a8830317542608296822f006c0cb81090302045a16dc32105b5065e12a832b1872065c1e58ff285db2004202404b8cfa176c02540a5832e02941c482ff05da20fa174c85f05d223aa057c66f015d) (ReplayFast.packedGroup 6 0x10405a40a599fa02946604027804e33040128bde82a3120c4cd413988163924005800d037d04d6265873b0e661b2c3b981ef0a56242a092c299098e15a421081250e761ccc3658773032e1d3a099c4dd0735017602e86a48263197c11b40498a1e3822011c049004504a60f28404822f045c19e411f837a153207fc01900f103e626a8268806311447154027804e00c45e340cb9c160af201bc03701ce0452060c0c1179e087c1108cc90196341c7058cf3079e313472881f0819703045e7821f0442332472889d281830304664821d018633aa060c03b1d6e341c7058cf3079233fa05dc0370229026e014820c812f2ec460b83c51851022e0e082df104901c63bb841080df236c44440198186039c00c806f01161b5c465808b003201bc36b8d1b079601c46788888811701bc00c80e7026a039c00c8e0b1a3101be04d808b00e2038c0758f5701ce01bc6b281e5003602b4416809703760b4c1ac82d90c720cdc2158232812f07140ae83208117026c7ab81e501d6038c0378071011607140ae87db0669022e00c834d01361e6c073801b1eae01bc1028f370416025c50980eb01c612b407f80c10d6608f421784ed00e23c4c6b28063025206ec07d8639187e194c04580bb0b860e8409940c180e2038c0758f5701363c4c3cd823d01ce01bc6b2801900363a4c0608e65069a082c25084ad09da10bc04b8a1301963cf47ab81e501d601bc038802108263b2c72485948197018c2218239025211141d085c3017503067ab81e501d6038c03780711eba0084060820b095a03fa060c0eb0272030434d409b80e2038c0758f5701360ccc7ce806f1aca006406584bb1eae19ec31c862d1fc20b543c740cb874211a204dc07100de08f41ca80e701d63d5c0f2801901c6006c12681c501362d1453e820b06b2346426c8374813701c400c80e701361b5c0fa84dd1a3102ee4c6887b0f8225aa04dc0eb01c63d5c038806f03ca093405683951aca026c1058781057a066c7ce409b81d6038c7ab806f015a12b4101809b065e047c15e82c108be04ca04dc07100de128407580e31eae079412681c51f3a130422f8502812f13b425583891b59024610e8406811711147a54019847a0424038806f01d608f417d877b16720b9405680190d36172c732813907aa09d476583d2803308f404b809b060a28f40458a6300e201bc07180eb01ce0064048809f1672018c06581c502d629042fd8195089202ea065c23d011601c403780e301d6039c00c8091062a35943bd82d9167218e419c408b847a006400d83190196022c29f809b060a025c038806f01c603ac0738091090e291c0e5876b0c8d032e03780e3003235941f240c19d963f8a04dc23d00360c6404b84f71169025e038806f01c603ac073823d0032027c00d83190ef62ce418082ff012e21bc0ae81c5023a0e5404d83ab0182238c1d881cb011614fc08484390c9e06843b440c1847a1dec04f807101d6038c59c806f06020bfc04b886f05ca006c18c82fb01ce006404880cb11be056c33a8109090e239c0ca852507fe1f3a04bc301047a0bfc038806f01c603ac1728b390ef6006c18c82fb013e039c00c80910196237c24686750686276c37f8097004204741ea8f1f0b5e172447181510bf61d5c29f8f371199025e00d823d063201c403780e301d6039c00c809113b61c143b387070dfa1bfc0e6815506020bfc1728b390ef60bec04f80cb11be123433a83150686025c4718ecb025206c407c8251013208ec44380c1011503e60b582ff00360c6433a830101360ec404581cb0a7e157c2418494812f1bd424683430ef617ec738890704ce088c04b8359075611b40ca40978ef62ce417281c505be025c2d783990eae14fc04540cb8b96399409c83d504ce0714765815302ba238c43785fb13b63cbc18d4091813e0bec3bd8b39012209c4065802101f23cf40b2813081970bec3bd827100360c640b48109105a0cc404d899d07560cbc0d580cb0602250c473841711c5032e45a88b710ca22c433880ca83570bfc1828a63148e290433680cb8a4a1d82048c09105fe0c145014091914a0c044504019847a1dec17d807105ca06ac037809f00420064048801b015a14dc19c80e701c604cc1d08f3709ce1d2c242859e803302b400c822f04e2198432e8fa6812308f417d801b002202440f382ca812308f417d801100360b2c056823d05f6004403882e50ef606ac037802101323a5c59c80e701d6038c065827d01220b742d082bd06663e72048c0eb00e20b9411e877b05f606ac03780211672024416b809908d208f417d80111d2e2ce407383a10c6a1fea13ec6d71c161fea11ec07100de14620e5c01b06320fa404541c78cb6195401484708373177c233414b8ad213ca05dc12d039202ec087814a81bb18ec08c8acd098a142418684d3053a178203ac681013e072c03a852f0c7614b44f340758396037475e8acd0d02125c0dc81b31cc2006c244838505da12e423b801b016601d426985dd04f901d600d8b1b1d7201d41c687b9072a1f9a0d3c84d14920fac11e40dd80361a0473080b3092e06cc0e3851b0ab20a3429985ef1d7a0e1417282ed01ba213452d8a531242287c4bc89ef1d2a19bc18b8e7d0e06069c37785ad04223d22146c4c5159a027c269835b052d09f604f857308ee0a320e5c4470d02)))) (q (q (ReplayFast.packedGroup 6 0x21a03bc0d51132028c05c807700dd0356000885b006a087c110887d037e224205cc0b911360354051803504e2036604f80dc81ab0e9405cc0a3008638f401a40018002024e05180351e42226a000c001083e035405c809281ab227c16180a280030004386871703c10006245848d0172100c200800109360e0c1b440b98e6a1c640f040a390da028c01a83cf10d60f141c0885c814700d4051837f113626e40bc80d4814702e4436889b01ea00d426c889f091e38f406c800d001e00f440a8899028a039442d857302721b14270818b09063de428a80a3105503d601a889f1c7a0364006803d102a2264072885b090a1b1205cc0351daa226a049c56d01ea1022043c383048e2bf201ac1db104621b401a808710b6024c44d842902b1024e41181db10da00d455e887d0126099c44f4093884e088a043c41d0842226c44f804303323efa01ac1db10da208c01a889b010e216c38887350e32010c0d0836e810f00d444d81db10da010c1b78823091e12340438a7108be1eec22d8814810f12dc021836f0172055475c817b08f204040ec820c806b208c049886b03b621b4160887d006a216c092819d078621744ae84b1010d04961e1885d08ea1fc47424035806a122c3888125026a227c14882c38f621eba160c1db10da024c435819d00820f0c160427190d6067413842c193ae2172138c3c30d6e2172111c8150ae2088a133c1db007e21b20edc823012621ac0ed885b079e226c09c83c710b9076e1e7889b01b2205420c87110e761b2c705887d03b637ac3d9889e83430dfc1bc881881b315c416040d583422262049c82303f609c406a889b10da0dfc01780d910b60f1442e850d04ce227c23a84c90766024c44987ac84cf10a413340d584e203541d082c19132087c705887c81ab135406a42719d7a226c13883c503f621b2138c85d03f6208c43682711d7a226a138c641159a099c214841d113e132442d4267805e20641c1869f048f1a341bc424588c219fc2f64223843e22620acc159113d07861c183788343087c43e417b881a3ae42428b3e8123006c598817b0032039c17281a1012205e435d82d7079a1e92048c17b0032039c0ea8091016e15fc3a5409185ca05ec0738090834305ec00c80e705ca016c3cc8f8f007a02420bdc19d03aa093a0aec01b1166006c17f82e71139055659b840c817f2ef400380bf06dd001e5de80070715054e32e837d07c503b6124801f8342057400f80ed0cea00640ec8c63049e02740a984870906055418b815709ee2a320a9cc63032a054c27b88d7152607441c884851519054e0568c6302aa073421c84f71e6e29d2076c01f0342006c0ae89af0036078454888d505fe07441a787010db21c1c35c87030dde031c00c81d901da02746318a8f07ba0e441238245151627541118153090a24da0a9c1d102f63b6c1798153141a17d4196826704e20b0c4fb41e18036318c5478673090e120c0aa835f1515007e0ae80ad0036007c17f82c111a9007e79b801f03c2074416041e19f9e1c143b38675003613e4524853f08760fa42af401f8036235452b81d1069e1c0c35581e1003e2a120f0c01b11aa0b7446a81d1069e1c0c3558a5700da07844fb8fab00890b76222873f1ed10b6e0e8812d003e113c35386ab0e7a1c0c3228432858313e445d41a182ba0b0400d898b18c60682160c01b131619d443d8edf0e061aac0e882ff12f2007c4c48515034313dc4c6415d82ba28d46318a1f003613e4519415d803613dc519415598c60682050c45f1e9501ce0508842807300e476082c100e501be061815d0dae06d4037851f05ae05541e586ba85af0b5c465415d8186057428f82dd1a32147c16d821705be0f2c1e78d8e85bf31b41e48c6a85b7057416e851f05b50b7601d83a11c010b6e10b84c282bb030c0ae857100dd057606182db02ba1f9216dc7a507921aea16bc21d042e313a048c0911a3105761e48d1a816f02dc0ae40b1816e02c2034c0b700d10b0605b839e81bb02dc06e42b5816e0f7a0fec0b703f90ac605b83ba820702dc081418f816e063a14fc0b707690a6605b893a82df02dc0b74297816e3d720c8c0b703210a3605b84ce84fb02dc27f4275816e0b82134c0b70b01093605b8638825302dc094424b816e244211ec0b70bcd08ee05b8e30847302dc3ff4237816e1f7a0d7c0b7035d042e05b810a846702dc375422f816e3b92044c0b7011108a605b8576841b02dc5dc4205816e199a0e2c0b70389080e12c8d9e83cf02dc410411b816e046a0f0c1d10e29072e0e48cbc8383108c21280c0837f15cc11441b19e6e02b20d5c0630055068e26e858e8343006c49b84f71271065e0dd82da830f13f44e0417f8c4a18c4014416581ce22240aacd1b0796232a05ec05b1082006470740839cbe30740d182a90dca128405682191b0a1fdc167805d1b7e09640c386390f71013e1cb8082804b131c2b5802502ca0a2c3e386150c261c34027870e810700cc2148164809f10c418581c90dc60ee40aa87c90ad603c40f0842900660d5c05e831d0a0a1b0402784e3101d013e02780830d0502f62db8345025603c40f0803306ae1be437d86f70dde06c43ad849d017a138c2ad85010496150a0b5c1551eaa271477a879302fe013c0d84169803201ca0b2c3250d3d02c66da87df016105767278f8e82b7) (q (ReplayFast.packedGroup 6 0x3400780ed01fa2b342628eb9053a05fa07ec0ed09aa3924007800d0cf214b42b081fd0532180420a40ed89aa3924007800d0a6e2c9c5db86370201037e6ad8d55030232fa06cc0df01fa0bf40764061837606f403040798026002c03c40a380d6023c68c409393e230d203ece7f0ffa064a027c04f04c901c603e871d0069014e0f48104805b07043af40239b02086460b4005829202b479b80230ac2014c04f800500e2024c01681b902f1024e3dd811504e500b626a80710046030c2b08739025e07ec3f3811105da1214066802c80e3001434080ad0ac2095c05189bb0c5612840b18dbf012500160118681018615840298739013e2d2c730849700ea15040d986410536131419c8215072a0cb4303800509aa1472011cb3102d605d4006800b0822135406c846506221a04038803903ee1584056818304723cdc16781730fce008c1e08f048147081411e80a3038d0526132812f818607ec0ca412d831e0e9a092c31f0671014e156863d00a60562091c4a3096214340c5411186fe01b409140bd84ba1d2a050c0bd0e8901b6036867f177a0dfc06182311c9a103c08880a101d6038c07381250e9501b65de80c3121e01b40f64125851a09742e0826882232ef401c838481433a4c48781ed177a01b4597879480db0e145de837f002e28ec53b406784ca00760338991110200744c58971025e2544036844b18c625fc17f82db1f6a0ddc4cd8125130d01b64cc88811316019c4c885b5003a043c22581c9025a01b41fb814d07fe1abc4cb8783102e0542036c305110100764b88387110200740338991025a05244cd866f0142262c257818702222544226806c8293121c00e40a19102074400e8067132204b433783530e0e1bf44c584af090a162c0c3899712a21084237806d865e2592033c88112e2262c0d78487133619bc0e883550e061c04355877f0eca06fc4cc867f090a265c30d85830b1609144a882e5060e256c09580671a52109c0a4406780da019c4bf80a1107506fe18187bd08ae11f20d7c1af0a2a09920d7c98b133200741f3897083570e8c01c83a48347068c10f822118a9068e5d5821d174906862b080cc82530134094838c833300640cac1d9049d063e01083a4831308646c8417599e210420b0c29f1fc104de76b8254826b04d41ea40f58caa03d2094c04304d5040e26c8f9681a702a409440878f4a1f92037c10303cd00e60b0803900de058400c8463026e063c0c486d7015a034c2b185610742030c02d8b23010e05d40ca8173083505d62b18561031a05d414c418f82c2006413241838ac61584114841303060a620c6c5c3043a15f201cc0190071015e02b8eb4831301bc0f280dc830711dc0bfc435035d05c66ea8171041105ee232816a82f315840d784ef053903be077802a82eb117c0b541699386144c44782f711c904f62de817f06a103b643782f51239035633f87f8809f03b4056400185260002017c56b005e0d5c14980f1009e0a2c218811306161c340ba866b027a1b8c06a83b8827719b4291861c821b016c03c40ff854a15d431f85aa80f305a403c401780763b1c02d80fe802b002400b80151f861f5a082c62302f102ee03e803500b30164086407b820a06ac606807b02d637c40828de5035630341df81dd01763782082cde5035630340738c8b020a0f2c6eb410583563034342801906e5032e0c1818d038902d6054811d032102ce0828f94804315c4010819d09263bac232845f0912010c7df82c91d92128c2508e3d1c16352c3f8842d016a3f0c34988090166004406540b3803602cc126855704b20c4c5e840b388ba0b445e84021833a02cc0218db51c16010c71e8ec91f7e1a4c07480e1095212dc7758237023605ec11d8021011e0a5422f848302760b3416982bd067505ee07484b701c2046c02182c91d9212a44eb8fc30b36197412d80ac8197006c165820b1b7e0b4c065416f8a0e0c4a0b5c3a71bde0e8a05fc16f041501de05f8bbd000e0dbc1b6840b08f200342528f8a806f312467683cf19f900d6671803519be00dc5df817b006e2efc01a8cdf007a084c665805b031201e201bc03502d6337a01ac035006e0f246744037997200dc03b40358796310c02083c9077a33a467084d7006906260c4816b177d062601e80191d8a05ac5df8ccb042605ee0d18cb882d7087c7058cb8806f338c0b584eb006e337a0b5c01902d606d40bd416b82d60e8a0bdc17b19bd05e6317820482d7338c0bc816a82f70f2c1de8c430176338201bc3bd0796338401b8c4282f30f0467080f98c8203e20b5c1fb188505665668f28822715ac14987c680b30164089886682ab062405580a9023a08da09ac0090026080419f412580223a4a091c07b1779044e08781131115016608781111205015e02b8059031d045614d88e0821733142148d688203042c14c84350512081207ec86f10ca0bdc43040f585aa13b410580150465039604f8346804b38f400684e08003000401240d5800205aa05cc6330c4e0812051c2b10621024e24981c4810f1fcc13e4077843e2efa01ac50d07f20452000c819006a000403b809301462e5c56a8087160a087c15d8b248147024c03b80a3006a205444c80870442227c44880fd14b9024e0498001006a216c44f80b91122085c05e889681730acc091409380ee2054043c093084a) (ReplayFast.packedGroup 6 0xd94009807b01860c4c11382ad00622f645fa823f004d01ee12f80751cea003a009c0ad04a2004c03d858f1fe501ee012836502ca083a009c0ad04a2030c1138f048003006c00e831903a60004007801303a6128c1138075072a020c04a80ea80eb32a46f3400180360c640e9802506ca039c0258b0d03e2136c6f48de704de302c01f804306d60a840008db28097039c0e980748063097c01883131c8a0c4414d80a5057e012c1454075804a0d9413b8b3309bd01ce073827680a702ac05a405181721d4a025c70d0dc61f246ca8dc7047e34aa024cd6317be330469584290001011e1ca874480670acc5944027872e030c61a400b801602b2009c00f0b320e543a28f7501d9002e0058184801f003c0098c5c801f00346448047004d0036154800f004a0d941578f071cbe07cc71d8c4919562ec47b584a5001a01cc18582bf050231fa007c05100660abc007403380a60122007cc4900a2003c5d88143191201d40258025195610a402485cf1762050c644805105520c3c15f803306ca1f2437487131ed61a7a03ac051001e2ec40a18779191101ce012828b04321c3463586e3039e1f2463f400f801e01440248b2f1edd0146024805100a70c1464440518092173c59980c3004a0d947b580c3176201242e78e451956001462e80251892057c2cc8211072a31aa024c04901860124644821d18ba011e00b8046809306a40128bb106ca012465580271ed601445648c4880a30094089804b98fe08640e78c6a80932ec43bc8c8902860aec6244047842e31aa009ca79043a003e0618c888017003c06581b10016011c2b0801309062b3419c868102da399c14a8493086a046c0c1804904f5004e03980050016006c02381730026397402583710a1a00143208117067a04642628125096a082a023c6410911002e24281a10f0a066c023803903f60014005801b090e01cc08881a7013e03742628acd03ae1a04242851b00a2135c07289d300ba0cbc13a84a7140e035c112405183ae0634059840d1fc6046c21a808a808f01cc00280468017158c028800b0f0a152406680531e6e027c09185490a5e18041a5809a80a7002c2a4856300a20f940688f3702e1014600280510dae098a028c0050e89002e005803d0746006c029800b807200f4002827709ae04dc0fa800b02e6025c110841a808f00e4025400f801e06aa01ec3650049003e705800f19e213540028047007a014407f807a801f1354002863d001e03ba028c07500a20e840b54051800a014403dc00f005501d629b800500a20af40028073010201d403d40cb8036014e00284b880a3014475e863d02f62d12028cebd013e13542b0805302f60142029c005194614b402940b98852107467c40a18186028410f80b9183e2f042138c1a8173070417840a181be042c6a24099818627a2040c2e50bde0bea03fc0c7046901ce391800e80cb247c0d28a4880a3135409f404d81da2ec2012c02500460134061804d05560c2402681f71e0a0b3402681f71e0a2afc065805d09423b62026ce0b014209da012c0231c160092021cbc7044200d2013cc8904422ec2012c023004a00f4086802501861d12012c277015a008c03f8bdf004e0924782825104b2010c0128287009a036c039404d9e420a9a012cd1f03be00146b08cc118ba308404086d5004a01346ae4025850e041c15380250e42040c2df80b880873c141288d1f03be00146b08cc1004e09240218d4b18ba308404086d500a2357462e83c70272354a028cbdf009b0d74079868f00a23532021cf0504a200140268599008636d411b8dbf094201ca026c01b1e0a094468f80051ac212fc124801d09ee013476481df17be00146b08c5d1842020436986d10eba0f1c6a981391aba0d74079814b0d12358c03282ad10e101362508dbf033e013411b407f800a009c05680231e0a094404c8a7b0996141423f823f043e001403f8287051e0c241638c0080ff094412481ef0ede1b0c723876d045630a403f8f37076e01ca04cc21f17f5020e10d8ff3042e2fb2039c12d024d018e04287030efe0baa01dc2ab1651008e0118d41007608746e9403b8186305c011821f1a81008e0118dd30076085c6c0403b802e305c01182211ba5008e1548e3b001607c464987791c0e0abc6768e5f182e00147028023015a018c13280c71b46314c11a8f2504c205ba011c03b1cbe305c011803b055e33b43bc8e071cbe305c0028e05026e324c1ca80631b4500ee15b8dd300761b5c1108c16807704dc3a58e051ba604dc649801b010609046d18eb301320e54131879b007606b4194832f026a01ca041cdd3035a0ca408440638106008e03180228107073c6dc829301e215ac3258315055202b43fb833704b20b3c126402f800a2e440418cfd1c5604cc10c8d8f039e00bc6e340f9855207cc0028e0b1e0e0abc07683950506062408080fd01f22e440418133005d040610c8cce81f3018c07c40fd80c60d0207cc3cf004503b600280ed1cbe382c60b83cf186903b600280c317be090c61a40eb803203ac05b40df838232ec2138d48801f00840da800f0f6a00140d1827701f20f04604821d17b9003e705800500421d540da821f0346037c00780ec81bf008410f80fd0eaa0f0407c800f01bd03f60028c551a6a0f0407c8d3281db358c6ae8d3503023302007c4d51c92))) (q (q (ReplayFast.packedGroup 6 0x6600680190001005e0078013001a0004775801700330bec02a8ecf090e02ea00bc1d30026003c00881d9015a096401f82bd002e0cc407a824c802f02b412c83951dd6006c0708aa90f021dec03687c5001a2a8a009c00d0259003e0ec801103ca0034009805d1c32003c103820902aa0052007c67f0022004c02e81d90a2a09640f38249003e003470c81d3090201a463181e50002006c036800f002e225417c81551a7a009c0ff401380221454631867f0002003400d813d005236b430480ad0492067c13f801f090200fc036800f112a005a008c00d17a1003e46080190022288c0098a6d001e2302008c067002629b446080111445004e03384871446230449381c90026000c02780a71f021ad4380834f1dc60bd42e084b31399006617f8a22802729ac51186730026249c001804f11820d847b4810f069201c40c3803514be04ac4f982a31cc9004e53588c1060a23047b4848714da29ac511804f0b0e230404281d102821c0432487650f79000e172897f1446000c24388c114da00460e8848507222992001c00314460b940278927039a0d3c38186ab00220c1c46089f3021e04ac0e5881b088a1cfc4284011924e288c172804f139a0cf43db848314c9000e1898a6b009e288c0018333124e0f9c4604003855a0a6c535804f14da161c00182ab018203c41728a23010a1c0c3bf82871022204c4bf8011065e282446085f91ed2074440b80af00c616cc2d885210a52051c1364011855a0aac535804f14da161c0608927021e2302007c1d10cde0d5438386b9124e003c7c0804e801f249c0538066801300c4074800f0012006c0f88e7500220cc419984a109462ddc1658483017d003e0078b0d0061003e00481e30062010407080e9016a003c0f8801102b6022416c824c801f00c407081e3008202d4004801b001e0044142400f801200c457c814f03a603840f18041016a027400d81eb03f20cd40cb8237023a023c03580d902d20b1435486dd0db61ae438289db123205f2004c00d001238640068009036e093a004caf90012003c0068e0b177a04b400c40098012003e154800d03e202b4629807e8013382c0068195015a0924006800901d239d42528abb006a00ac070804115f2078c030801f02362f9a004c0ad04b22aec0708af9006a00340158491001a02b412480e90056007c0378be6800300340008009161a0652004c00f000200140128365080e004c004803a802700040568249001e009400985e50066357c6608425003d004e0128365001a003c5ec8f05000200146b0801305560a6c024400f801e003401c400f843e02b4006800f00620004002801b003a00941b2807d1e6e1f142418e84802703840f28001015a0c24029831304b20cf40678334801f0004002800d14f50026000800505ca012c0094001801a09dc01680090002006c55d800f0a6e00bc023400f957600b4004800f0c82011a007c009007a008c00083cf0a4e003c084822d15f2053a017c2ff0a4e355a016c01d008600f4004800d012200b4041839506720cf409282a1074a02441b08895117e0274017402d80860adc55d80090002003401680371dae10f4293887a806f00f4011800d001e0f3c0e98440805b00f4011802d03a600dc2148498805b121c021803d004603840748041162e2be42168051005a10dc241822e808f00340494009801a010c04180471c16008c0068001015a00243fb819f15f213dc026400980120034705819f008207c476b80a30269002600485cb001a382c56b802a8013196c32a80471c16003400d827904960e940048f73033e00fc1b58044808f003470580230056173c02385c10bb61fdc026c00d15760a840268034808f0034056819f0cfe2be42f54043801a09da01dc01b001a094c01cc02506ca0e92018c00d032900661b080d51129005e2ae82b8801b030c00c800d1e1a0442006c00d03b219fc00c801700ae00c407180391f9a246c19881608073006402b848700b20be401a4017802e00c60ec801901ce074c78680b7023e02f200bc00d03a6006400d87c5010e01e407380191e1a19fc02d820304fa0df43a5400d8032074c00b800c803b13e4000400d86c2039c0068d18802f01b4006c0191e19000600d801d001a005c0028031018600e42cc803b014a038407480ad004a0d940008f0504b2087c1cb8d61008627b42f2823d00920a5c0984043803611140a283a9118100e651c8c348063005c00680c3072a3c1200bc00d0036007400b8031008e1662018c00d00e5009e2ff860b0671005e000800d04ee00e439f400d83a6003401280010b9e009c15b801701ce2aec1508043009a02440ae814f006101361b28de904de044c6d94017815a003415b80c7004a0d94000804d002e1e54273825a809b02b4006802718a6013400d800f0002007403a82a103860572026c251010500c6006801b004a0d94018809d01ce39d42518083075e04941d2811108f500c60078027004a003400082a1067200bc0ae83cf1bcd00be3be8839002e314a013c00d015a00040f981f11c763c1c3cd87f30942093c0048083093e07541058251029e2162006c01b003a02b4063802506ca00040618b0d0ef2003415782a918a6127c026824f061207cc0ea823501f20cd433b80fb005e0c8c158824102cd0006000801b003a0c640e98013804a) (ReplayFast.packedGroup 4 0x24009800f000a3bac2ae801080130024007801b000600c4775806c8013005400d800f18c60dec0278ac9006200247a580a10ca604a200ac489001e318c18880310922003c19c8a4b02da023415a82d1046d004e00e8015002e004c00782e50002231400c84e501321c1c35c809d118a121452d8f811255007600a8017001e00041f4801d0e7e1214222801f013203247ad8153018a08f200fc00f05ca000400d88b914923ed4672401d80020fa4006801d13d213dc527401d802a121404e8017122a007445d800f05ca219c7cd88c2803b003c1728fcf0e0e1ae400d84551f02011200ac0010026005400c8017001e0b941f488b9149a07441c8897680330fa45284017800222a41f48a1d002e3d942428015802a003a00bc00f00020fa450e8099033a003c00083e9143a02640068b0d013a004c5138523115207640028917039204ec4fe8ea50756005c510816d041a0f4400780f7055638ba00bc1570f3e1d1c0bb4013801e120c00980158fe20262009c00107d2121c2348445001e0b9445c8a1d0cea0192008c001071e0004006839c801f00240ec800d049e00440078013002e3d4c00c80e103b2007453e801501a602ac02f80b0802b003400a800d0056119c53e87a904150076006802b03b2121c33d81210906189400a84530495)) (q (ReplayFast.packedGroup 1 0x6440548aad001d00060068195000211a401080050222000a002c001001a063c2344003801e006c009800280030034000812d0332000600681950002) (ReplayFast.packedGroup 0 0x58265000200346318515000601dc3048006800300c404f80e10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23458 : (runProg 6 (evenMask 217) (s23458,get4 s23458 0) p23458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h38 h52 h76 h84 h86 h88 h94 h96 h99 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23458 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R Z5658 u96 96),Z960,Z960⟩,⟨Z2104,(R Z6811 u104 104),Z2104,Z2104⟩,⟨(R u127 Z3153 127),Z7746,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4949 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,Z5837,Z1285,Z1285⟩,⟨(R Z2347 u111 111),Z6970,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u65 Z447 65),(R Z5104 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1412 20),Z6139,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2701 49),Z7158,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3615⟩,⟨⟨Z702,(R Z5380 u86 86),Z702,Z702⟩,⟨Z1819,(R Z6583 u99 99),Z1819,Z1819⟩,⟨Z2961,(R Z7355 u104 104),Z2961,Z2961⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z990 20) 52),(R Z5712 u96 96),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z2146,(R (R Z6849 u99 99) u104 104),Z2146,Z2146⟩,⟨(R (R Z3203 u30 30) u46 46),Z7817,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z261,(R (R Z4991 u76 76) u96 96),Z261,Z261⟩,⟨(R u94 Z1319 94),Z5868,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u113 Z2525 113),Z7011,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5150 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1479 94),(R Z6207 u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2762,Z7197,Z2762,Z2762⟩,Z3651⟩,⟨⟨(R u15 Z728 15),(R Z5443 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1859,Z6711,Z1859,Z1859⟩,⟨Z3009,Z7433,Z3009,Z3009⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4831 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,(R Z5745 u96 96),Z1086,Z1086⟩,⟨(R (R Z2240 u99 99) u111 111),Z6884,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,(R u110 (R u94 Z3223 94) 110)⟩,⟨⟨(R u15 Z320 15),(R Z5018 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5978,Z1343,Z1343⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z7046 u104 104),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3465⟩,⟨⟨Z577,Z5182,Z577,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6266 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7250 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R u79 Z751 79),(R (R Z5535 u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1928 38),Z6738,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3051 127),(R Z7605 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4907 u76 76),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5777,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u112 Z2274 112),Z6915,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u88 Z382 88),(R Z5046 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1392,Z6034,Z1392,Z1392⟩,⟨Z2594,Z7110,Z2594,Z2594⟩,Z3540⟩,⟨⟨(R u79 Z647 79),(R Z5353 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6466 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2889 88),(R Z7276 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5586,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2025 u99 99) u104 104) u111 111),Z6759,(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z2025 u99 99) u104 104) u111 111)⟩,⟨Z3109,Z7662,Z3109,Z3109⟩,(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4546 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5669,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2109,Z6821,Z2109,Z2109⟩,⟨(R u127 Z3164 127),Z7754,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4968 u76 76) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R Z5842 u106 106),Z1290,Z1290⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),(R Z6975 u104 104),(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,Z3321⟩,⟨⟨Z455,(R Z5116 u96 96),Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6167,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2727 113),Z7173,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩,⟨⟨(R u110 Z706 110),(R (R Z5397 u86 86) u106 106),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u52 Z1826 52),Z6623,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2981,(R Z7368 u99 99),Z2981,Z2981⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4740 u76 76) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z5725 u96 96) u106 106),Z1037,Z1037⟩,⟨Z2156,(R Z6856 u104 104),Z2156,Z2156⟩,⟨(R u110 Z3211 110),(R Z7826 u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z275,(R (R Z5002 u76 76) u96 96),Z275,Z275⟩,⟨(R u94 Z1325 94),Z5903,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u113 Z2529 113),(R Z7020 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3433⟩,⟨⟨Z512,Z5155,Z512,Z512⟩,⟨(R u94 Z1483 94),Z6225,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2771,(R Z7218 u99 99),Z2771,Z2771⟩,Z3683⟩,⟨⟨(R u15 Z734 15),(R Z5459 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6716,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3015 u106 106),Z7462,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4857 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5761 u106 106),Z1129,Z1129⟩,⟨Z2245,(R Z6894 u104 104),Z2245,Z2245⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z335 79),(R Z5030 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5994 u99 99),Z1370,Z1370⟩,⟨(R u49 Z2547 49),Z7052,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨Z586,(R Z5317 u86 86),Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6286,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),Z7256,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨(R u15 Z759 15),(R Z5544 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1936 38),Z6742,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3062 127),(R Z7617 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4913 u76 76),Z159,Z159⟩,⟨Z1256,Z5782,Z1256,Z1256⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,Z3264⟩,⟨⟨(R u88 Z393 88),(R Z5073 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1400,Z6063,Z1400,Z1400⟩,⟨(R u49 Z2610 49),Z7116,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u79 Z658 79),(R (R Z5365 u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,Z6490,Z1736,Z1736⟩,⟨(R u49 Z2920 49),Z7286,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2033 38),Z6767,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3118 u116 116),(R Z7672 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R Z5692 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2133 u106 106),Z6828,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,Z7768,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z232 65),(R Z4977 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,(R Z5851 u106 106),Z1297,Z1297⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6993,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3326⟩,⟨⟨Z475,Z5128,Z475,Z475⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6186,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7181 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u94 Z711 94),(R Z5405 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1831,(R Z6645 u104 104),Z1831,Z1831⟩,⟨Z2990,(R Z7382 u104 104),Z2990,Z2990⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4752 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5732 u96 96) u106 106),Z1065,Z1065⟩,⟨Z2212,(R Z6863 u104 104),Z2212,Z2212⟩,(R u110 Z3215 110)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5007 u76 76) u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1329,Z5947,Z1329,Z1329⟩,⟨(R u113 Z2534 113),Z7029,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3439⟩,⟨⟨(R u79 Z550 79),Z5169,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1533 94),Z6231,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2800 u102 102),Z7228,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3691⟩,⟨⟨(R u15 Z741 15),(R Z5493 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z6724 u104 104),Z1912,Z1912⟩,⟨(R u63 Z3019 63),Z7481,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4865,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),Z5767,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2252,Z6902,Z2252,Z2252⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5036 u76 76) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R Z6003 u104 104),Z1377,Z1377⟩,⟨(R u49 Z2551 49),Z7062,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩,⟨⟨Z591,(R Z5337 u86 86),Z591,Z591⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6322 u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 Z2849 127),(R Z7264 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩,⟨⟨(R u15 Z764 15),Z5550,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z6748,Z1977,Z1977⟩,⟨(R u52 Z3073 52),Z7644,(R u52 Z3073 52),(R u52 Z3073 52)⟩,Z4158⟩⟩,⟨⟨⟨Z180,(R (R Z4938 u76 76) u86 86),Z180,Z180⟩,⟨Z1262,(R Z5817 u106 106),Z1262,Z1262⟩,⟨(R Z2319 u46 46),Z6934,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),(R Z5080 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6079,Z1404,Z1404⟩,⟨(R u52 (R u20 Z2656 20) 52),Z7132,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,Z3577⟩,⟨⟨Z671,(R (R Z5370 u86 86) u96 96),Z671,Z671⟩,⟨(R Z1761 u102 102),Z6547,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7300 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5612,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2040,Z6777,Z2040,Z2040⟩,⟨(R Z3122 u116 116),Z7680,(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5701,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2139,Z6842,Z2139,Z2139⟩,⟨(R Z3199 u30 30),(R (R Z7781 u99 99) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4984 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z5856,Z1308,Z1308⟩,⟨(R u49 Z2509 49),Z6999,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3394⟩,⟨⟨Z484,(R (R Z5141 u96 96) u106 106),Z484,Z484⟩,⟨(R Z1469 u30 30),(R Z6199 u99 99),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2745 113),Z7190,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u110 Z715 110),(R Z5415 u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u52 Z1835 52),Z6667,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2998,(R Z7425 u99 99),Z2998,Z2998⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4789 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R Z5738 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2225,Z6873,Z2225,Z2225⟩,(R u110 (R u94 Z3219 94) 110)⟩,⟨⟨(R u15 Z308 15),(R Z5013 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1333 94),Z5959,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2538 113),Z7041,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),(R Z5176 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z6254,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7236,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3704⟩,⟨⟨(R u79 Z745 79),(R Z5510 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1922 u102 102),Z6732,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7590 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4891,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z5772 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2262,(R Z6908 u99 99),Z2262,Z2262⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5041 u76 76) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,Z6023,Z1387,Z1387⟩,⟨(R u113 Z2575 113),(R Z7098 u99 99),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3528⟩,⟨⟨(R u15 Z632 15),(R Z5346 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6423 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2859,Z7270,Z2859,Z2859⟩,Z3771⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5572,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2001,Z6754,Z2001,Z2001⟩,⟨Z3094,Z7650,Z3094,Z3094⟩,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4944 u76 76) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1274,Z5823,Z1274,Z1274⟩,⟨(R u110 Z2328 110),Z6941,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z437 65),(R Z5085 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1408 20),Z6102,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z7152 u104 104),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,Z3593⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z5375 u86 86) u106 106),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1786,Z6567,Z1786,Z1786⟩,⟨(R u113 Z2953 113),(R Z7336 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩,⟨⟨(R Z915 u86 86),(R Z5636 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2049,Z6785,Z2049,Z2049⟩,⟨(R u63 Z3128 63),(R Z7736 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4522 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z5661 u96 96),Z961,Z961⟩,⟨Z2105,Z6812,Z2105,Z2105⟩,⟨(R u127 Z3154 127),(R Z7749 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4950 u76 76) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5838 u106 106),Z1286,Z1286⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6972,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3317⟩,⟨⟨(R u65 Z449 65),Z5105,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R Z6143 u104 104),Z1413,Z1413⟩,⟨(R u49 Z2706 49),Z7162,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩,⟨⟨(R u94 Z703 94),(R Z5381 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u52 Z1821 52),(R Z6595 u99 99),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2965,Z7356,Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨Z35,Z4726,Z35,Z35⟩,⟨Z1023,(R Z5714 u96 96),Z1023,Z1023⟩,⟨Z2150,(R Z6850 u99 99),Z2150,Z2150⟩,⟨Z3208,(R Z7821 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4995 u76 76) u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 Z1320 94),Z5872,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2526 113),Z7014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5151,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1480 94),Z6210,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u38 Z2767 38),Z7200,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3661⟩,⟨⟨(R u15 Z730 15),(R Z5454 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6713,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R Z3012 u106 106),(R Z7446 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4836,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5746 u96 96),Z1095,Z1095⟩,⟨(R (R Z2241 u99 99) u111 111),Z6889,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z328 79),(R Z5019 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨(R u52 (R u49 Z2544 49) 52),Z7047,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3488⟩,⟨⟨Z579,Z5185,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6267 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2829,Z7251,Z2829,Z2829⟩,Z3722⟩,⟨⟨(R u79 Z754 79),(R Z5539 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1930 38),(R Z6739 u99 99),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3056 127),(R Z7612 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4094 u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4908 u76 76),Z141,Z141⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5778,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2276,Z6916,Z2276,Z2276⟩,(R u127 Z3259 127)⟩,⟨⟨(R u88 Z385 88),(R Z5049 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1393,Z6035,Z1393,Z1393⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z7111 u104 104),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3553⟩,⟨⟨(R u79 Z648 79),(R Z5357 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6467 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u88 Z2900 88),(R Z7277 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6762,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3110,Z7665,Z3110,Z3110⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4548 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5688 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2121,(R Z6822 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3165 127),Z7758,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4969 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R Z5844 u106 106),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6977,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨Z459,Z5117,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u96 96),Z6170,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2731 113),Z7176,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z5400 u86 86) u106 106),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u52 Z1828 52),Z6627,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2984,(R Z7370 u104 104),Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4743 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R Z5727 u96 96),Z1046,Z1046⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,⟨(R u94 Z3212 94),(R Z7832 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z284,(R (R Z5004 u76 76) u96 96),Z284,Z284⟩,⟨(R u94 Z1326 94),Z5907,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u113 Z2530 113),(R Z7021 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩,⟨⟨(R u15 Z518 15),Z5156,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,Z6226,Z1493,Z1493⟩,⟨(R u38 Z2773 38),(R Z7220 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3686⟩,⟨⟨(R u15 Z737 15),(R Z5462 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨(R Z3016 u106 106),Z7466,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z87,Z4860,Z87,Z87⟩,⟨Z1148,Z5762,Z1148,Z1148⟩,⟨Z2246,Z6895,Z2246,Z2246⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z340 79),(R Z5031 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5995 u99 99),Z1371,Z1371⟩,⟨(R u49 Z2548 49),Z7056,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨Z587,(R Z5327 u86 86),Z587,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6287,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7257 u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R u15 Z760 15),Z5546,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1937 38),Z6743,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3063 127),Z7622,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4915 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1257,Z5786,Z1257,Z1257⟩,⟨(R Z2316 u46 46),(R Z6925 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z396 88),(R Z5075 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1401,(R Z6067 u99 99),Z1401,Z1401⟩,⟨(R u113 Z2633 113),Z7117,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R Z6535 u99 99),Z1754,Z1754⟩,⟨(R u49 Z2921 49),Z7292,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩,⟨⟨Z864,(R Z5606 u96 96),Z864,Z864⟩,⟨(R u38 Z2034 38),Z6771,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3119 u116 116),Z7673,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5696,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z2134 u106 106),(R Z6839 u99 99),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3182,(R (R Z7776 u99 99) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4980 u76 76) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R Z5852 u106 106),Z1298,Z1298⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6994 u104 104),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3327⟩,⟨⟨Z478,Z5132,Z478,Z478⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6194,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2739 113),Z7183,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u110 Z712 110),(R Z5406 u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u52 Z1832 52),(R Z6647 u104 104),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2991,Z7387,Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R Z5735 u96 96) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2214,(R Z6864 u104 104),Z2214,Z2214⟩,(R u94 Z3216 94)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5009 u76 76) u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1330,Z5951,Z1330,Z1330⟩,⟨(R u113 Z2535 113),Z7030,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3451⟩,⟨⟨(R u79 Z551 79),Z5170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1545 94),Z6234,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2801 u86 86),Z7230,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3697⟩,⟨⟨(R u79 Z742 79),Z5498,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u102 102),Z6729,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3023 63),(R Z7571 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4867,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1158 88),(R Z5768 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2256,Z6904,Z2256,Z2256⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5037 u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z6006,Z1381,Z1381⟩,⟨(R u113 Z2572 113),Z7067,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3522⟩,⟨⟨Z618,(R Z5338 u86 86),Z618,Z618⟩,⟨(R Z1629 u30 30),Z6343,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2850 127),(R Z7265 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5564,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,Z6749,Z1978,Z1978⟩,⟨(R u52 Z3085 52),(R Z7645 u104 104),(R u52 Z3085 52),(R u52 Z3085 52)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4939 u76 76) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1264,(R Z5818 u106 106),Z1264,Z1264⟩,⟨Z2321,Z6936,Z2321,Z2321⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5081 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1405 20),Z6083,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z7136,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,Z3578⟩,⟨⟨Z676,(R (R Z5371 u86 86) u96 96),Z676,Z676⟩,⟨(R Z1762 u106 106),Z6551,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2946 113),Z7305,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5614,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u38 Z2042 38),Z6778,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z3123 u116 116),Z7681,(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4646,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),Z5707,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2140,Z6843,Z2140,Z2140⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7798 u104 104),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z244,(R Z4986 u76 76),Z244,Z244⟩,⟨(R u94 Z1315 94),Z5861,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u49 Z2511 49),Z7000,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨Z485,(R Z5142 u96 96),Z485,Z485⟩,⟨(R Z1470 u30 30),Z6202,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2753,Z7192,Z2753,Z2753⟩,Z3645⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z5416 u86 86),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1836,Z6671,Z1836,Z1836⟩,⟨Z3002,(R Z7427 u104 104),Z3002,Z3002⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4796 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R Z5740 u96 96),Z1075,Z1075⟩,⟨(R (R Z2236 u99 99) u111 111),Z6876,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,(R u110 Z3220 110)⟩,⟨⟨(R u15 Z309 15),(R (R Z5014 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1334,Z5962,Z1334,Z1334⟩,⟨(R u113 Z2540 113),Z7043,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R Z562 u76 76),Z5178,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6255,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7237,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3706⟩,⟨⟨(R u79 Z747 79),(R Z5514 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,⟨(R u127 Z3045 127),Z7596,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4893,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R Z5773 u106 106),Z1181,Z1181⟩,⟨(R Z2263 u48 48),Z6909,(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z377 u24 24),(R Z5042 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1388,Z6026,Z1388,Z1388⟩,⟨(R u113 Z2576 113),(R Z7100 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3531⟩,⟨⟨(R u15 Z634 15),(R Z5349 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6443,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 Z2860 52),Z7271,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5575,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,(R Z6755 u99 99),Z2002,Z2002⟩,⟨Z3100,Z7651,Z3100,Z3100⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1280,Z5827,Z1280,Z1280⟩,⟨(R u110 Z2329 110),Z6959,(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u65 Z440 65),(R Z5086 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1409 20),Z6103,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z7153 u104 104),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,Z3595⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5376 u86 86),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1788,(R Z6571 u99 99),Z1788,Z1788⟩,⟨(R u113 Z2955 113),Z7338,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩,⟨⟨Z917,Z5642,Z917,Z917⟩,⟨(R Z2055 u48 48),(R Z6786 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3140 63),(R Z7740 u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4530 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z5662 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,Z6817,Z2107,Z2107⟩,⟨(R u127 Z3162 127),(R Z7752 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4951 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z5840 u106 106),Z1287,Z1287⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z6973 u99 99),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3318⟩,⟨⟨(R u65 Z450 65),Z5112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1414 20),Z6147,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2707 49),Z7166,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩,⟨⟨(R u110 Z704 110),(R Z5391 u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u52 Z1824 52),(R Z6599 u99 99),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2968,Z7360,Z2968,Z2968⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4735 u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5715 u96 96),Z1025,Z1025⟩,⟨Z2151,(R Z6851 u99 99),Z2151,Z2151⟩,⟨(R u110 Z3209 110),(R Z7822 u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u38 Z263 38),(R Z5000 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 Z1321 94),Z5879,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2527 113),Z7015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R Z510 u106 106),Z5152,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1481 94),Z6211,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2768,Z7215,Z2768,Z2768⟩,Z3663⟩,⟨⟨(R u15 Z731 15),(R (R Z5457 u96 96) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6714,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z3013,Z7451,Z3013,Z3013⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5750 u96 96),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2242,Z6891,Z2242,Z2242⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z331 79),(R Z5020 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z5990,Z1366,Z1366⟩,⟨(R u52 (R u49 Z2545 49) 52),Z7048,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,Z3489⟩,⟨⟨Z580,Z5190,Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6270,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),Z7252,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5540 u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u38 Z1931 38),Z6740,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3057 127),(R Z7613 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4910 u76 76) u96 96),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5780,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u112 Z2285 112),Z6917,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u127 Z3261 127)⟩,⟨⟨Z390,(R Z5054 u76 76),Z390,Z390⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u52 (R u49 Z2597 49) 52),Z7112,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3557⟩,⟨⟨(R u79 Z656 79),(R Z5360 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z6474,Z1712,Z1712⟩,⟨(R (R Z2906 u104 104) u116 116),Z7282,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3820⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5601 u96 96) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2028 u99 99) u104 104) u111 111),Z6763,(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R Z2028 u99 99) u104 104) u111 111)⟩,⟨Z3113,(R Z7668 u104 104),Z3113,Z3113⟩,(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4550 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5690 u106 106),Z969,Z969⟩,⟨(R Z2130 u106 106),Z6824,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),Z7761,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4971 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5845 u106 106),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6980,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨Z471,Z5121,Z471,Z471⟩,⟨(R (R Z1443 u76 76) u96 96),Z6174,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2732 113),Z7178,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R u94 Z709 94),(R (R Z5401 u86 86) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1829,(R Z6631 u104 104),Z1829,Z1829⟩,⟨Z2986,Z7371,Z2986,Z2986⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4745 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,(R Z5730 u96 96),Z1048,Z1048⟩,⟨Z2191,Z6861,Z2191,Z2191⟩,⟨(R u110 (R u94 Z3213 94) 110),Z7836,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1327 94),Z5915,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u113 Z2531 113),Z7022,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3436⟩,⟨⟨(R u15 Z519 15),Z5166,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z6227,Z1499,Z1499⟩,⟨Z2781,Z7225,Z2781,Z2781⟩,Z3689⟩,⟨⟨(R u15 Z738 15),(R Z5463 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1873 38),(R Z6722 u99 99),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z3017 u106 106),(R Z7472 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4026⟩⟩,⟨⟨⟨Z88,(R Z4861 u106 106),Z88,Z88⟩,⟨(R Z1153 u24 24),Z5763,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2250,Z6900,Z2250,Z2250⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z341 79),(R Z5034 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z5998,Z1375,Z1375⟩,⟨(R u49 Z2549 49),Z7058,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨Z588,(R (R Z5329 u86 86) u96 96),Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6290,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),(R (R Z7258 u99 99) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩,⟨⟨(R u15 Z761 15),Z5548,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1940 38),Z6746,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3068,Z7632,Z3068,Z3068⟩,Z4142⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4918 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1259,Z5787,Z1259,Z1259⟩,⟨(R Z2317 u46 46),Z6930,(R Z2317 u46 46),(R Z2317 u46 46)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z5077 u86 86) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1402 20),Z6071,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2635 113),(R Z7130 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u79 Z660 79),(R (R Z5367 u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6539,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2932 49),Z7295,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩,⟨⟨(R u20 Z875 20),Z5609,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2036,(R Z6772 u104 104),Z2036,Z2036⟩,⟨Z3120,Z7676,Z3120,Z3120⟩,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4622 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),Z5697,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2135,Z6840,Z2135,Z2135⟩,⟨Z3188,(R (R Z7777 u99 99) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z237 65),(R Z4981 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1303,Z5854,Z1303,Z1303⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6995,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3366⟩,⟨⟨Z482,Z5136,Z482,Z482⟩,⟨Z1447,Z6195,Z1447,Z1447⟩,⟨(R u113 Z2743 113),Z7186,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z5407 u86 86),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1833,(R Z6651 u104 104),Z1833,Z1833⟩,⟨Z2992,(R Z7416 u104 104),Z2992,Z2992⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R (R Z5736 u96 96) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2218,(R Z6867 u104 104),Z2218,Z2218⟩,(R u110 Z3217 110)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5010 u76 76) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 Z1331 94),Z5954,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u113 Z2536 113),Z7036,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3452⟩,⟨⟨(R u79 Z555 79),(R Z5172 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z6242,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7231 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3699⟩,⟨⟨(R u79 Z743 79),Z5502,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u102 102),Z6730,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3024 63),Z7573,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4883 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5769 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2257,Z6905,Z2257,Z2257⟩,(R u127 Z3249 127)⟩,⟨⟨Z353,(R (R Z5039 u76 76) u106 106),Z353,Z353⟩,⟨Z1382,Z6007,Z1382,Z1382⟩,⟨(R u113 Z2573 113),(R Z7075 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3524⟩,⟨⟨(R u15 Z621 15),(R (R Z5341 u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6410,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2852 127),Z7266,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩,⟨⟨(R u79 Z786 79),(R Z5569 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1984,Z6751,Z1984,Z1984⟩,⟨(R u52 Z3086 52),Z7646,(R u52 Z3086 52),(R u52 Z3086 52)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1265,(R Z5821 u106 106),Z1265,Z1265⟩,⟨(R u110 Z2326 110),(R Z6937 u99 99),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z426 1),(R Z5082 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,Z6095,Z1406,Z1406⟩,⟨(R u52 Z2664 52),(R (R Z7138 u99 99) u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3589⟩,⟨⟨Z682,(R (R Z5372 u86 86) u96 96),Z682,Z682⟩,⟨(R (R Z1763 u102 102) u106 106),Z6563,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2947 113),(R Z7325 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5615,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z2043 38),Z6783,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3124,Z7687,Z3124,Z3124⟩,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z985 20) 52),(R Z5709 u96 96),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z2144,Z6846,Z2144,Z2144⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7801 u104 104),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z247,(R Z4988 u76 76),Z247,Z247⟩,⟨Z1316,Z5862,Z1316,Z1316⟩,⟨(R u49 Z2515 49),(R Z7007 u99 99),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R Z506 u76 76),(R Z5146 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1471 u30 30),Z6203,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2755,(R Z7193 u99 99),Z2755,Z2755⟩,Z3647⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z5417 u86 86),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u52 Z1837 52),Z6683,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z3004,Z7429,Z3004,Z3004⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5741 u96 96),Z1082,Z1082⟩,⟨(R (R Z2237 u99 99) u111 111),Z6877,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u15 Z315 15),(R Z5015 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1338,Z5966,Z1338,Z1338⟩,⟨Z2541,(R Z7044 u99 99),Z2541,Z2541⟩,Z3460⟩,⟨⟨Z567,Z5180,Z567,Z567⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z6258 u99 99),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨Z2806,(R Z7248 u99 99),Z2806,Z2806⟩,Z3716⟩,⟨⟨(R u79 Z748 79),(R Z5532 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1925 38),Z6735,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3049 127),(R (R Z7598 u99 99) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4896,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),Z5774,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2264 u48 48),(R Z6910 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z378 u24 24),(R Z5044 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1389,Z6027,Z1389,Z1389⟩,⟨(R u113 Z2577 113),Z7106,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3533⟩,⟨⟨(R u79 Z645 79),(R Z5350 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6446,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2871 52),(R Z7272 u104 104),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5579,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z6756,Z2019,Z2019⟩,⟨Z3101,(R (R Z7653 u99 99) u104 104),Z3101,Z3101⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4946 u76 76) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1282,Z5830,Z1282,Z1282⟩,⟨(R u110 Z2330 110),Z6963,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z441 65),(R Z5087 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z6106,Z1410,Z1410⟩,⟨(R u52 Z2668 52),(R Z7156 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3613⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5377 u86 86),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1789,(R (R Z6575 u99 99) u104 104),Z1789,Z1789⟩,⟨(R u113 Z2956 113),Z7341,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3859⟩,⟨⟨(R u20 Z922 20),(R Z5653 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2083,Z6791,Z2083,Z2083⟩,⟨(R u127 Z3151 127),(R Z7741 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4534 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z5667,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2108,Z6819,Z2108,Z2108⟩,⟨(R u127 Z3163 127),(R Z7753 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z218,(R Z4964 u76 76),Z218,Z218⟩,⟨Z1288,(R Z5841 u106 106),Z1288,Z1288⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6974,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3320⟩,⟨⟨(R u65 Z452 65),Z5113,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z6163,Z1424,Z1424⟩,⟨(R u49 Z2719 49),Z7172,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨(R u94 Z705 94),(R Z5394 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1825,(R Z6603 u104 104),Z1825,Z1825⟩,⟨Z2977,Z7361,Z2977,Z2977⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5716 u96 96),Z1032,Z1032⟩,⟨Z2152,(R Z6854 u99 99),Z2152,Z2152⟩,⟨(R u94 Z3210 94),(R Z7825 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u38 Z267 38),(R Z5001 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1323,Z5887,Z1323,Z1323⟩,⟨(R u113 Z2528 113),(R Z7017 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5154,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1482 94),Z6214,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u38 Z2769 38),Z7217,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3680⟩,⟨⟨(R u15 Z732 15),(R Z5458 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6715,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z3014 u106 106),(R Z7459 u99 99),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4849 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5752 u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2244,Z6893,Z2244,Z2244⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5029 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5991,Z1369,Z1369⟩,⟨(R u49 Z2546 49),Z7051,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨Z581,(R (R Z5316 u86 86) u96 96),Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6274,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),Z7255,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨Z758,Z5543,Z758,Z758⟩,⟨(R u38 Z1934 38),(R Z6741 u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3061 127),(R Z7616 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4911 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,Z5781,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u106 106),Z6920,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u88 Z391 88),(R Z5056 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1399 20),Z6054,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z7113,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3559⟩,⟨⟨(R u79 Z657 79),(R (R Z5363 u86 86) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1723 38),Z6487,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2912,Z7285,Z2912,Z2912⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5603 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2031 38),Z6764,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3116,(R Z7671 u104 104),Z3116,Z3116⟩,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4558,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R Z5691 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2131 u106 106),Z6827,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,Z7762,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z227 65),(R Z4976 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R Z5850 u106 106),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6981,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨Z472,Z5125,Z472,Z472⟩,⟨(R (R Z1444 u76 76) u84 84),Z6182,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2733 113),Z7180,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R u110 Z710 110),(R Z5403 u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u52 Z1830 52),(R Z6635 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2989,(R Z7381 u104 104),Z2989,Z2989⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5731 u96 96),Z1063,Z1063⟩,⟨Z2211,Z6862,Z2211,Z2211⟩,Z3214⟩,⟨⟨(R Z295 u102 102),(R (R Z5006 u76 76) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1328,Z5931,Z1328,Z1328⟩,⟨(R u113 Z2533 113),Z7026,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3437⟩,⟨⟨(R u15 Z531 15),Z5167,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1532 94),Z6230,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2790,Z7226,Z2790,Z2790⟩,Z3690⟩,⟨⟨(R u15 Z739 15),(R Z5491 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1897,Z6723,Z1897,Z1897⟩,⟨Z3018,(R Z7473 u104 104),Z3018,Z3018⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),Z5766,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2251,Z6901,Z2251,Z2251⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z343 79),(R Z5035 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z5999,Z1376,Z1376⟩,⟨(R u49 Z2550 49),(R Z7061 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨Z590,(R Z5330 u86 86),Z590,Z590⟩,⟨(R (R Z1627 u24 24) u30 30),Z6311,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 Z2847 127),(R Z7263 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨(R u15 Z763 15),Z5549,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1943 38),Z6747,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3071,(R Z7643 u99 99),Z3071,Z3071⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z174,(R Z4919 u76 76),Z174,Z174⟩,⟨Z1260,Z5788,Z1260,Z1260⟩,⟨(R Z2318 u46 46),Z6931,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z406,(R Z5078 u86 86),Z406,Z406⟩,⟨(R u20 Z1403 20),(R Z6075 u104 104),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7131,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3575⟩,⟨⟨Z669,(R (R Z5368 u86 86) u96 96),Z669,Z669⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6543 u104 104),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2940 113),(R Z7298 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩,⟨⟨Z889,(R Z5610 u106 106),Z889,Z889⟩,⟨Z2037,Z6774,Z2037,Z2037⟩,⟨(R Z3121 u116 116),Z7677,(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4626,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z979 20) 52),Z5700,(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨Z2138,(R Z6841 u104 104),Z2138,Z2138⟩,⟨(R Z3198 u46 46),(R (R Z7780 u99 99) u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4983 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1304,Z5855,Z1304,Z1304⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6996,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3392⟩,⟨⟨Z483,(R Z5138 u96 96),Z483,Z483⟩,⟨Z1464,(R Z6198 u99 99),Z1464,Z1464⟩,⟨(R u113 Z2744 113),Z7187,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u94 Z714 94),(R Z5409 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u52 Z1834 52),Z6655,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2995,Z7424,Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R (R Z5737 u96 96) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2219,(R Z6868 u104 104),Z2219,Z2219⟩,(R u94 Z3218 94)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5011 u76 76) u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1332 94),Z5955,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u113 Z2537 113),Z7037,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3454⟩,⟨⟨(R u79 Z556 79),(R Z5175 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z6246,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7233,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3703⟩,⟨⟨(R u79 Z744 79),Z5509,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u102 102),Z6731,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3025 63),Z7577,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4889,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z5771 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2258,Z6907,Z2258,Z2258⟩,(R u127 Z3250 127)⟩,⟨⟨Z366,(R (R Z5040 u76 76) u106 106),Z366,Z366⟩,⟨Z1383,Z6022,Z1383,Z1383⟩,⟨(R u113 Z2574 113),Z7097,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3525⟩,⟨⟨(R u15 Z622 15),(R Z5342 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2855,Z7267,Z2855,Z2855⟩,Z3769⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5570 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1990,Z6752,Z1990,Z1990⟩,⟨(R u52 Z3091 52),Z7647,(R u52 Z3091 52),(R u52 Z3091 52)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4942 u76 76) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1273,(R Z5822 u106 106),Z1273,Z1273⟩,⟨(R u110 Z2327 110),(R Z6939 u104 104),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z434 65),(R Z5083 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z6099,Z1407,Z1407⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z7144 u99 99),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,Z3591⟩,⟨⟨(R Z693 u46 46),(R Z5374 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1770,Z6566,Z1770,Z1770⟩,⟨(R u113 Z2952 113),Z7333,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨(R Z914 u84 84),(R Z5635 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z2046 38),(R Z6784 u99 99),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3127 63),(R (R Z7734 u99 99) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5710 u96 96) u106 106),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2145,Z6847,Z2145,Z2145⟩,⟨(R (R Z3202 u30 30) u46 46),Z7810,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4989 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1317,Z5866,Z1317,Z1317⟩,⟨(R u49 Z2524 49),(R Z7009 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5149,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1478 94),(R Z6206 u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u38 Z2761 38),(R Z7195 u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3649⟩,⟨⟨(R u15 Z726 15),Z5418,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u52 Z1838 52),Z6687,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z3006,Z7432,Z3006,Z3006⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4827 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R Z5742 u96 96),Z1083,Z1083⟩,⟨(R Z2238 u111 111),Z6883,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u110 (R u94 Z3222 94) 110)⟩,⟨⟨(R u15 Z318 15),(R Z5016 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,Z5970,Z1341,Z1341⟩,⟨(R u52 (R u49 Z2542 49) 52),Z7045,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3464⟩,⟨⟨Z568,Z5181,Z568,Z568⟩,⟨Z1553,Z6262,Z1553,Z1553⟩,⟨(R u63 Z2814 63),Z7249,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3718⟩,⟨⟨(R u79 Z749 79),(R Z5534 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1927 38),Z6736,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3050 127),(R Z7604 u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4905 u76 76) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5776,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u112 Z2273 112),Z6912,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z379 u24 24),(R Z5045 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1390,Z6031,Z1390,Z1390⟩,⟨(R Z2593 u116 116),Z7108,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),(R (R Z5352 u86 86) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2883 u24 24),(R Z7273 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5584,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R Z6757 u104 104),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨Z3107,(R Z7660 u104 104),Z3107,Z3107⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z4947 u76 76) u86 86),Z194,Z194⟩,⟨Z1283,Z5831,Z1283,Z1283⟩,⟨Z2340,(R Z6964 u104 104),Z2340,Z2340⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u65 Z446 65),Z5092,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1411 20),Z6131,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2700,(R Z7157 u104 104),Z2700,Z2700⟩,Z3614⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z5379 u86 86),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1818,(R Z6579 u99 99),Z1818,Z1818⟩,⟨(R u113 Z2958 113),Z7354,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩,⟨⟨Z943,(R (R Z5656 u96 96) u106 106),Z943,Z943⟩,⟨Z2084,Z6810,Z2084,Z2084⟩,⟨(R u127 Z3152 127),Z7743,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4490⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23458 ok23458)
