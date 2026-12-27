import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s33190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 1044957722250641476) (lf 57349)) (node (lf 1269903) (lf 14631067738) (lf 990902974870536240) (lf 1269903)) (node (lf 35738222010417) (lf 1116978477548535836) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 630578720997998600) (lf 1990887) (lf 1990887))) (node (node (lf 9739988966106397196292) (lf 3277149) (lf 7231970428395444469768) (lf 9739988966106397196292)) (node (lf 57727649128487) (lf 79169937670160) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 7084369475098456277038) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 945860934504169484) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175837705) (lf 85766403489816) (lf 6789203541226405904404) (lf 26939175837705)) (node (lf 62125695688745) (lf 783718697226534936) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206032956583854226) (lf 9298023806540972556346) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332411) (lf 122609103093796) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214797333) (lf 1116999921246863400) (lf 936859778536783908) (lf 2214797333)) (node (lf 11511308769138242404392) (lf 981901273039798296) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 115455096930352) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3440961) (lf 936859779543466058) (lf 1597575)) (node (lf 4362346513) (lf 119859854393420) (lf 7453376416366379712562) (lf 4362346513)) (node (lf 680003) (lf 6862972514117985091624) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 860290892048072712) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033517067) (lf 3285391) (lf 909804095509135372) (lf 5033517067)) (node (lf 128104447402121) (lf 783705505100316688) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300559) (lf 9150449847353957941294) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990867) (lf 105013292957716) (lf 1990867) (lf 1990867))) (node (node (lf 7674566190327676371080) (lf 116561319460888) (lf 8117414150532183326740) (lf 7674566190327676371080)) (node (lf 11289920815357025861650) (lf 95665028186136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227422780) (lf 860288695038050342) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 7231970444888118886438) (lf 12550627475)) (node (lf 33539064422427) (lf 1135043453861691416) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 981897974504865868) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 945860937054306354) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 1044950569250971730) (lf 4630683653)) (node (lf 1315073083908046852) (lf 1135020366734786638) (lf 8117477220718175928376) (lf 1315073083908046852)) (node (lf 47834057990151) (lf 8264979106917989695528) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044840) (lf 1004423672310235144) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 6936804511016068513804) (lf 9887797105876965343236)) (node (lf 15772016811) (lf 864770300809052176) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 9150539919346505515054) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 909832138022010900) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 846770192460890148) (lf 14161240211)) (node (lf 1548473) (lf 1116994970222805016) (lf 1548473) (lf 1548473)) (node (lf 6510272597) (lf 8265096213702441074752) (lf 6510272597) (lf 6510272597)) (node (lf 1007711) (lf 1044926379995160614) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 102265520750650) (lf 7231970447087142141994) (lf 86322065875085)) (node (lf 68723839311901) (lf 7822203199355556839452) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520916) (lf 136347495825484) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3424537) (lf 945857083193573432) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3227987) (lf 828737101985251336) (lf 2617434119)) (node (lf 127005875314855) (lf 1135026965952036954) (lf 8560226102284798001212) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 138549740404776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 122604942131212) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 10939924496) (lf 747678904554389524) (lf 5301723147)) (node (lf 61026184060967) (lf 9150593946049359642640) (lf 61026184060967) (lf 61026184060967)) (node (lf 63228026216531) (lf 9298023804341949300790) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658034793) (lf 105014769303588) (lf 8658034793) (lf 8658034793))) (node (node (lf 14295408773) (lf 783718705078321192) (lf 945853783786012708) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 15033171992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 16643981388) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 1044940128319766570) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 990893079265738800) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 9298023790048298139676) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 8265123247394833252438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326245) (lf 891820491177246788) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 936857580520210502) (lf 155655)) (node (lf 1564823) (lf 917539) (lf 1044949469739221040) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 927827292662120476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 105012487553032) (lf 1925315) (lf 1925315))) (node (node (lf 9740061028098951421956) (lf 3440993) (lf 7674728314962298044424) (lf 9740061028098951421956)) (node (lf 31339370061861) (lf 7084252365015470014480) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132727140365) (lf 9150404811357684154414) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323209264) (lf 990868890211549196) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 82209907429028706310520840) (lf 100066497314840) (lf 7231952420594004721684) (lf 82209907429028706310520840)) (node (lf 35737416572945) (lf 11274616856) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933445) (lf 123157785346106) (lf 5704933445) (lf 5704933445)) (node (lf 16980599003) (lf 115455096930340) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338296188937) (lf 13087653934) (lf 1044949469739221028) (lf 31338296188937)) (node (lf 16711622839) (lf 1135023662652096536) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 123159932829786) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248821441) (lf 127556167467056) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3547567) (lf 990902975072010314) (lf 1335443)) (node (lf 12953329821) (lf 136352529055820) (lf 7674692312553558081592) (lf 12953329821)) (node (lf 1728707) (lf 7600842277067709333544) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004410478170505224) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3482023) (lf 8560036924712169029644) (lf 13624254603)) (node (lf 127554691580040) (lf 8264925050528321617936) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 117659421818926) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 801722103908155412) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155217544) (lf 123156241842200) (lf 8117450179329202356244) (lf 936836693155217544)) (node (lf 12550824083) (lf 864791188308672536) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 12885819456) (lf 14832803989) (lf 14832803989)) (node (lf 16980598973) (lf 882810541465698342) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 100066497495094) (lf 8560172046994641551398) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 7084306414808068325404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 1008922871206674508) (lf 68725718491165) (lf 68725718491165)) (node (lf 3244301) (lf 1044957721042681906) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 1044957723861254236) (lf 13221568645)) (node (lf 1315106069256880132) (lf 116559172206676) (lf 7305793462074738245692) (lf 1315106069256880132)) (node (lf 12027736550504384708614) (lf 8265006128515753967656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355080093864) (lf 860268902083624972) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10537246859) (lf 3506559) (lf 7674674273965792755724) (lf 10537246859)) (node (lf 102816082649227) (lf 116557896908816) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418129) (lf 9298167915131978907694) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986667575) (lf 936830092729516052) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 107212853313564) (lf 103358119936036) (lf 15944596496389)) (node (lf 1499191) (lf 954868679756480536) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 8265105220901695832128) (lf 6510272537) (lf 6510272537)) (node (lf 115457138689183988937637950) (lf 882810541734133802) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 981891933633462330) (lf 8117504234619358806058) (lf 88521223348365)) (node (lf 1423205656265465884) (lf 9150368772665060474908) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232471708) (lf 8265096221399022469198) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3473693) (lf 1044936275599810616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 747672308155727880) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 1117015865977405536) (lf 7748569367438147846212) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 1116985074618302504) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 828739303625916428) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 954870333050617872) (lf 846758097832935444) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 819740897712504856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 136351656640566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130793) (lf 105015708942372) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910023) (lf 837761900606865448) (lf 990893079265738788) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 116553870311448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 119860592590926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 105015977410608) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 1116998271643877440) (lf 909830483788398640) (lf 778273)) (node (lf 16980091037) (lf 117658213859356) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976714698912) (lf 9298167937122211463254) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 909834883244310596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1004418178912763974) (lf 1106053)) (node (lf 8191210140627507527822) (lf 16644595832) (lf 7305739413381651562546) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 8043744272225569259548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1089999768120737954) (lf 860280996443275272) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 79174032212100) (lf 3539297) (lf 6789068428839538032652) (lf 79174032212100)) (node (lf 57728185999397) (lf 6420223621556246741008) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 7822257252446690033710) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161131920359472) (lf 1044957718492545036) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 105564055535640) (lf 7748461254658811691028) (lf 79724190736521)) (node (lf 11215908654132681310224) (lf 1116985074618007576) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820741) (lf 9298113878533520130106) (lf 6241820741) (lf 6241820741)) (node (lf 16846250203) (lf 122610311200804) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 981891932828155950) (lf 846767993437683750) (lf 1269787)) (node (lf 12953526441) (lf 1008926169741606936) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605901) (lf 15033303136) (lf 68725718605901) (lf 68725718605901)) (node (lf 3219847) (lf 891817741525762098) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3260741) (lf 945870277333106768) (lf 872488965)) (node (lf 15101075617) (lf 963883580894396494) (lf 7305793459875714990136) (lf 15101075617)) (node (lf 11953940561512599404548) (lf 6863008542915004121128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 909832137216704520) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3449251) (lf 891789696731316236) (lf 13624369291)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 136351119769646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980533461) (lf 860290892853379092) (lf 16980533461) (lf 16980533461))) (node (node (lf 5570453523) (lf 136350381572120) (lf 828753594659684388) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 981884780365135896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151175) (lf 981890277923455040) (lf 5839151175) (lf 5839151175)) (node (lf 17249050813) (lf 909832139229970470) (lf 17249050813) (lf 17249050813))) (node (node (lf 51129237020685) (lf 1008913531129298998) (lf 828755793683021866) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8043537106642709839900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 981902372551442508) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408145) (lf 891817741928415288) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 8117197971152999383048) (lf 882786900221427845)) (node (lf 56628540203047) (lf 1008923975214694486) (lf 8117450201319434911804) (lf 56628540203047)) (node (lf 1035945575865442498) (lf 11274911784) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 76972189581324) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 7748479264659274694668) (lf 10537246853)) (node (lf 1548459) (lf 9664593936) (lf 1548459) (lf 1548459)) (node (lf 15034097870) (lf 9150422830154240180278) (lf 15034097870) (lf 15034097870)) (node (lf 16712130743) (lf 1004418175557320724) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 981891931620196380) (lf 114354578391076) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 105560632983576) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868889) (lf 1135012667536048192) (lf 8120868889) (lf 8120868889)) (node (lf 2105567) (lf 891806191083634730) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 107214866874426) (lf 945853783786012720) (lf 103914386137229)) (node (lf 12685107357) (lf 102265050841116) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 9298122896727891165262) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 1004410481660166204) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 828737101985349640) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 138549404860528) (lf 8117504252211544850506) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 9298122875837170237480) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 882782499154460684) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 6936741465019331723284) (lf 11745222795)) (node (lf 131403384938639) (lf 85767007469592) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092925651) (lf 9150539923744552026166) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018041) (lf 107764957872164) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838921751) (lf 13087604776) (lf 909830483788398628) (lf 5838921751)) (node (lf 66524816023607) (lf 7516815384) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 138552290541646) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 122608700391472) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 1335372) (lf 909834881834975280) (lf 778255)) (node (lf 516155) (lf 136349911810076) (lf 516155) (lf 516155)) (node (lf 843877) (lf 122604673818632) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 945863686705791044) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1044943978019749958) (lf 1597573)) (node (lf 6509830173) (lf 116553870311459) (lf 7748479285549995622450) (lf 6509830173)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 801715506838388744) (lf 1892455) (lf 1892455))) (node (node (lf 92368641532036) (lf 3178857) (lf 76969035464716) (lf 92368641532036)) (node (lf 57727649128457) (lf 756683909751963664) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 864786791067549742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 860278798225293332) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697043081) (lf 10939367448) (lf 7305757411287486660628) (lf 114908697043081)) (node (lf 32439284424723) (lf 864786790262095896) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785989) (lf 1116994970223247418) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 860280998456541222) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 6936777503711955402790) (lf 10537361555)) (node (lf 1116998273120780456) (lf 1117015860944044056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057749) (lf 16912449648) (lf 68725987057749) (lf 68725987057749)) (node (lf 3318163) (lf 909824987639660594) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1044957723055947856) (lf 1409392645)) (node (lf 417827) (lf 1008919579315667022) (lf 8117450199120411656248) (lf 417827)) (node (lf 13222035588) (lf 9150404808059149271080) (lf 13222035588) (lf 13222035588)) (node (lf 66528037642281) (lf 945830694914506760) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143932939) (lf 3375485) (lf 1044912086343614476) (lf 42333143932939)) (node (lf 10994736874783047434250) (lf 105562780467216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412365) (lf 1008901980485681198) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072825) (lf 1004410478975811604) (lf 2072825) (lf 2072825))) (node (node (lf 14161191059) (lf 878294296783290396) (lf 936839987327189028) (lf 14161191059)) (node (lf 12685041813) (lf 1135007169977434136) (lf 12685041813) (lf 12685041813)) (node (lf 999917328870719638) (lf 1135012667535753280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980353213) (lf 945847187588923430) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280084) (lf 1116999922186387510) (lf 1044928579018031146) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 9297915703657241051164) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 1008926169741606988) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178773) (lf 909828286174543928) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 6936642379230459625480) (lf 2617319431)) (node (lf 100617059377319) (lf 1117010368419266646) (lf 7674755365147364638780) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 119858042454056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 1004393985764278284) (lf 1958123) (lf 1958123))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 8117450174931155845132) (lf 1140973575)) (node (lf 1433647) (lf 79172354015248) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 7896071254737473241142) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781943) (lf 1044916484390510612) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 107212853608476) (lf 882803388063301668) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 13825064984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449786155032) (lf 14362001484) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056415) (lf 1004413778987139114) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 12885450816) (lf 891813885987192880) (lf 6936696433977169445004)) (node (lf 1581245) (lf 7822284264148849655836) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 8265123246295321624660) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 909830485197799484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1044909887320358920) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 783705503086870544) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 9150593959243499175976) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 1004411577950584844) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 882786895388868628) (lf 13892968591)) (node (lf 1071961176664227982) (lf 1008892084880637976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 864793388137316410) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 108858027065380) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1008898686447255592) (lf 1044938474622779428) (lf 14429642887)) (node (lf 35737953443865) (lf 1008919572671741976) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 14227996756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 111057050353712) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 14228414548) (lf 1044942872669356080) (lf 1319055)) (node (lf 1564859) (lf 963856087936237596) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 105014501302310) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 990899676537126980) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 909835989198389318) (lf 155653)) (node (lf 1564827) (lf 14631329882) (lf 1044946171204288560) (lf 1564827)) (node (lf 70922862567473) (lf 1134992876326453276) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892547) (lf 860268901815189512) (lf 1892547) (lf 1892547))) (node (node (lf 9740061023700435124228) (lf 3318163) (lf 7674692286165279014920) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 1008885487810838544) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 100067235512366) (lf 51132458688525) (lf 51132458688525)) (node (lf 1076488969238724782) (lf 945832893937762316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44533509398541) (lf 107212852920344) (lf 7231925398996240449556) (lf 44533509398541)) (node (lf 35737416622097) (lf 819747494782369816) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 12482871354) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 114362027737124) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 864786796906020910) (lf 1044946171204288548) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 1008922871206674456) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 53332555817045) (lf 14362214486) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050817) (lf 122609640030256) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204363) (lf 3473729) (lf 945866978798223434) (lf 1204363)) (node (lf 6509830161) (lf 123156241842252) (lf 7231970454783723536440) (lf 6509830161)) (node (lf 1614019) (lf 7084333443002902364200) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1004406080123928584) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3375473) (lf 936825693676011532) (lf 9597722763)) (node (lf 128105521160329) (lf 7822203192758487072784) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967751) (lf 9298023799943902789678) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990835) (lf 81370236190740) (lf 1990835) (lf 1990835))) (node (node (lf 936828446616682632) (lf 117658683621400) (lf 8560136008302017871892) (lf 936828446616682632)) (node (lf 12550856883) (lf 1116988373152940056) (lf 12550856883) (lf 12550856883)) (node (lf 14295916693) (lf 117660629778496) (lf 14295916693) (lf 14295916693)) (node (lf 1711438235534327868) (lf 1004403883113906214) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 7674692302657953431590) (lf 14698111123)) (node (lf 67624059232299) (lf 6420223628153316507676) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556749) (lf 1008919572671742028) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 1004418177570586674) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 1044957723190165586) (lf 4630814725)) (node (lf 1315106069458231330) (lf 1135020368882270286) (lf 8560199078488010473528) (lf 1315106069458231330)) (node (lf 12027736550504854511682) (lf 9297996775047603634216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 1044940126038065160) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 7231952416195958210572) (lf 9887797112474035109892)) (node (lf 12550758539) (lf 9150449830861283524624) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 9150566940944269787182) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 909808494965243924) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 10940022812) (lf 936842186350477348) (lf 14161436819)) (node (lf 1515669) (lf 1135009369000722456) (lf 1515669) (lf 1515669)) (node (lf 8120885333) (lf 954868681635692608) (lf 8120885333) (lf 8120885333)) (node (lf 974959) (lf 105014769352746) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 107214866579514) (lf 7674692304856976687146) (lf 121506572230805)) (node (lf 1423172670715281436) (lf 7895990175650529263644) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1008927827197329564) (lf 138546787516492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375389) (lf 1004418177973239864) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3277139) (lf 846751500763168776) (lf 4764917767)) (node (lf 100617059360903) (lf 123156241973344) (lf 7674737355146901635140) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 963862685006004264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 860285394758287372) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 89619861962768) (lf 81367081975828) (lf 3154239495)) (node (lf 25841409253391) (lf 1116971880479064080) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 12214435894) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621024313) (lf 12818186276) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 954848892909928580) (lf 878297596123529256) (lf 846777889042399268) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 917528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 16912449612) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 105015306240048) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 1008911880586788928) (lf 1044936275599491120) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 10469605404) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 9150566962934502342742) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 891820484734795844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286727) (lf 3211577) (lf 1004417079401119814) (lf 286727)) (node (lf 1826967) (lf 1335408) (lf 1044956066809086000) (lf 1826967)) (node (lf 96718788228421268288176160) (lf 8043735265026314502172) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925283) (lf 74773166325768) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454791) (lf 3473761) (lf 8117504215927661133832) (lf 92918464454791)) (node (lf 26940786647049) (lf 85771570872336) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 9297978763947629002798) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488242360368) (lf 1004423672578670604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82209907429036952849072140) (lf 107214597963800) (lf 7305739396888977145876) (lf 82209907429036952849072140)) (node (lf 62126769446953) (lf 92364077334552) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 12483166266) (lf 5704933397) (lf 5704933397)) (node (lf 16980598971) (lf 122609640030244) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797321) (lf 107214061273134) (lf 765703199339659302) (lf 2214797321)) (node (lf 106115288719529) (lf 981902372551442456) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294605) (lf 14630649946) (lf 51133398294605) (lf 51133398294605)) (node (lf 1157563659344150720) (lf 882810542271004722) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1004423676739420234) (lf 1597587)) (node (lf 15100813469) (lf 138549404860492) (lf 7748479288848530505784) (lf 15100813469)) (node (lf 1613893) (lf 8264925063722461151272) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 891817738707189768) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3506545) (lf 828739301008605196) (lf 11476787339)) (node (lf 1044936279962468488) (lf 783705507516235792) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 119858445107246) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980582643) (lf 1004400583371014164) (lf 16980582643) (lf 16980582643))) (node (node (lf 1204243) (lf 123158389325848) (lf 8117504222524730900500) (lf 1204243)) (node (lf 16308986035) (lf 12214255640) (lf 16308986035) (lf 16308986035)) (node (lf 14295802005) (lf 136352327729216) (lf 14295802005) (lf 14295802005)) (node (lf 2105597) (lf 882796792805621798) (lf 2105597) (lf 2105597))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 7674737338654227218470) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 92369446043676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105180088500219139439820828) (lf 116555749425228) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293453) (lf 882810542673657912) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 5460866824533992112136) (lf 10000375941)) (node (lf 1368103) (lf 1117009268907638868) (lf 7453367414664683094076) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 864783494948585512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638249640) (lf 666609717040283660) (lf 15638249640) (lf 15638249640))) (node (node (lf 86321394720901) (lf 3539327) (lf 8117396131735627300876) (lf 86321394720901)) (node (lf 129204361715851) (lf 117657408552976) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 7084387493895012302902) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 1004417076045676564) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 107756703318052) (lf 46731190542357)) (node (lf 31339772796967) (lf 963875879145439256) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 9150566950839874437184) (lf 8120885273) (lf 8120885273)) (node (lf 2105595) (lf 882798991828877354) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 1008908582051905594) (lf 846774590507466800) (lf 121506840682645)) (node (lf 12953559227) (lf 9297942725255005323292) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1044957721445335096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 6789149491433807593480) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 1135030264486920288) (lf 8117504248913009967172) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 1134999473396219944) (lf 120410416439435) (lf 120410416439435)) (node (lf 2072811) (lf 1004403881369075724) (lf 2072811) (lf 2072811))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 1044916484390027284) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 837755296490422296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 138550679928886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130745) (lf 101161445556260) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691192343) (lf 878304193193394216) (lf 1044936275599491108) (lf 3691192343)) (node (lf 1515577) (lf 117653516156952) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 123159127523406) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 103360468844592) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1116999922857476160) (lf 936852081955274800) (lf 221199)) (node (lf 16980091037) (lf 119857237147676) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564941984) (lf 1117015860944175200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 1004413780731969604) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 990900782491205702) (lf 1138821)) (node (lf 2214830105) (lf 16912769148) (lf 7748461271151486107698) (lf 2214830105)) (node (lf 9445602264933595545760) (lf 8265105201110486532124) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 105012487651336) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 3162467) (lf 6936642381429482881036) (lf 756683911430455428)) (node (lf 57727112224777) (lf 7084306408210998558736) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806795) (lf 9150422825756193669166) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990771) (lf 105013292859412) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 107215269134360) (lf 8117396136133673811988) (lf 114908697059469)) (node (lf 11216124826914795094032) (lf 1134999473395925016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241820693) (lf 8265105217603160948794) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 127556167467044) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 882796790993518630) (lf 3959660571)) (node (lf 16711688377) (lf 1117012562409111576) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 136354475212896) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260675) (lf 891810589130145842) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 990906280049344592) (lf 1409359877)) (node (lf 303139) (lf 963883583041880142) (lf 7453367412465659838520) (lf 303139)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 1004413776705437704) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3473785) (lf 909804095509233676) (lf 13624500363)) (node (lf 32438747488267) (lf 819734304535265296) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125265038) (lf 138550143057966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072819) (lf 1004406080929234964) (lf 2072819) (lf 2072819))) (node (node (lf 10134659219) (lf 136352529055768) (lf 846767993437601828) (lf 10134659219)) (node (lf 12685090995) (lf 1008906378532012056) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 1008911876090331200) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072797) (lf 1004413778718703654) (lf 2072797) (lf 2072797))) (node (node (lf 51131384569877) (lf 100066497790006) (lf 846770192460939306) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 8264898035527627112476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 1008923970718318668) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457297) (lf 891813887665029176) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3408207) (lf 666607514057605128) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 1008923977362178134) (lf 8560172059089269456956) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 113260972589096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960491) (lf 122604942032908) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 878287698908119056) (lf 8117414146134136815628) (lf 702640716170477700)) (node (lf 1400973) (lf 136349106503696) (lf 1400973) (lf 1400973)) (node (lf 123159329751184) (lf 105565330604086) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880279) (lf 990873288258060308) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 1008895937198424092) (lf 115454224236580) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 1116998268757737496) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967193) (lf 9298276011418640646208) (lf 8120967193) (lf 8120967193)) (node (lf 2105535) (lf 1004411579963850794) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 1116999922454822970) (lf 1044932977064558640) (lf 121506572181645)) (node (lf 16980091067) (lf 9150422815860589019164) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1117005965339525198) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 891817742196850748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 846751500763267080) (lf 11208417415)) (node (lf 1384489) (lf 138551552344176) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 8265123222106065813544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 1004410478438940684) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 801722100888240148) (lf 13892706443)) (node (lf 855780147877691534) (lf 954848888546885656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 9298113876334496874550) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712016057) (lf 107758515421220) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159251) (lf 107213658619944) (lf 936852081955274788) (lf 12282159251)) (node (lf 31339772715033) (lf 136347495530520) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733373595) (lf 117661971955796) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 108858027065392) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 1597516) (lf 936856480001851440) (lf 86441664369572614215221262)) (node (lf 516151) (lf 138548935098396) (lf 516151) (lf 516151)) (node (lf 876645) (lf 105012756471820) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 945863680263340100) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1044943972181205062) (lf 1138823)) (node (lf 2214797329) (lf 116561319460940) (lf 7305793456577180106802) (lf 2214797329)) (node (lf 565315) (lf 9150593952646429409308) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 860288693024784392) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3211625) (lf 801717702841630732) (lf 1138699)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 7822284274044454305838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 1004393986301149204) (lf 7718199347) (lf 7718199347))) (node (node (lf 114909770817677) (lf 13086851096) (lf 7453331363877431509012) (lf 114909770817677)) (node (lf 63225878470707) (lf 11677319192) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832804051) (lf 9298276008120105762874) (lf 14832804051) (lf 14832804051)) (node (lf 1711438235534573660) (lf 105014500917286) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 7231952430489609371686) (lf 10537361547)) (node (lf 1531963) (lf 1135030259721961496) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 138555109113976) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326211) (lf 1004413779524010034) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 990907373118521426) (lf 2483134469)) (node (lf 1368227) (lf 113260637323342) (lf 8560172056890246201400) (lf 1368227)) (node (lf 116561454579844) (lf 9297978760649094119464) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196226605860044900) (lf 1004418174752014344) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143965709) (lf 3391869) (lf 6789203536828359393292) (lf 42333143965709)) (node (lf 10994736881380117200906) (lf 864770298393133072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434573) (lf 95665028431918) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040021) (lf 891817739512496148) (lf 2040021) (lf 2040021))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 1044926379994693668) (lf 12013723795)) (node (lf 1548467) (lf 864793387331960856) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 7896134310629814681664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056879) (lf 1004418176765280294) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 1135014320695902262) (lf 6936777505910978658346) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 6862972507520915324956) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 1135026961187029068) (lf 123709890928797) (lf 123709890928797)) (node (lf 3277077) (lf 936853738202202168) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 8117233999950018412552) (lf 4764803079)) (node (lf 96218610196615) (lf 1135024766928781398) (lf 7748542341442337062972) (lf 96218610196615)) (node (lf 1663051) (lf 123156577386536) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 860280996711710732) (lf 2056427) (lf 2056427))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 7674755338759085572108) (lf 3154255887)) (node (lf 26941189349415) (lf 1116971880478769168) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034097808) (lf 8265006136212335362102) (lf 15034097808) (lf 15034097808)) (node (lf 16577650871) (lf 1044957719029415956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 1116999920441557020) (lf 891810587452260388) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 14227767320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248285167640) (lf 14630469708) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056383) (lf 945849386612178986) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 909828284765110320) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 8265006121918684200988) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 1008922872280514644) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 990895278490615868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3539291) (lf 6936804508817045258248) (lf 1122313)) (node (lf 57727112241189) (lf 819734300642705424) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140427) (lf 9298167911833444024360) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943791) (lf 909832137485139980) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 909808493555744788) (lf 1187857)) (node (lf 8781505959233624260750) (lf 85769423388696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 7822284280641524072506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615707) (lf 122608834625572) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1008913530189774888) (lf 909834881834975268) (lf 14429905047)) (node (lf 66524816023593) (lf 1117005965339246616) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 136353669906516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 114354578513968) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 14228676692) (lf 909835981346619440) (lf 1564833)) (node (lf 1564855) (lf 981870486714155036) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 127558314950719) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 1004423676336767044) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 909835982755938374) (lf 286725)) (node (lf 1826971) (lf 15033720928) (lf 945870276460675120) (lf 1826971)) (node (lf 70922862534705) (lf 7896134290838605381660) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 666607518017028104) (lf 1892515) (lf 1892515))) (node (node (lf 9740061028098481635332) (lf 3375457) (lf 8117414143935113560072) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 79172353589264) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132727140421) (lf 7822239238048180518958) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 1004418175020449804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 107213658325016) (lf 7305712375291212873748) (lf 44533509398537)) (node (lf 62126769446959) (lf 837761893560287256) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 116560715481146) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 114355585286180) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893641) (lf 878307492130979886) (lf 945870276460675108) (lf 1677893641)) (node (lf 12953526455) (lf 116555749425176) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817037) (lf 136353804124246) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018081) (lf 120959097602096) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1004418179181199434) (lf 1335435)) (node (lf 6510092321) (lf 123158389325900) (lf 7305757431078695960632) (lf 6510092321)) (node (lf 1630403) (lf 95668786282536) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 882810539452432392) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3408241) (lf 1044912086343516172) (lf 10403029131)) (node (lf 101166412513416) (lf 7895990169053459496976) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 11677564974) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 122605479002132) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155233932) (lf 117660831105048) (lf 7674728321559367811092) (lf 936836693155233932)) (node (lf 12282388627) (lf 1135002771930857496) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 119859653066816) (lf 14832804037) (lf 14832804037)) (node (lf 2072827) (lf 860290894061338662) (lf 2072827) (lf 2072827))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 8117414160427787976742) (lf 12550627467)) (node (lf 32439015923739) (lf 6715371533333206204444) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 963886874261880908) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326217) (lf 1004423675128807474) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 1044956072647655516) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 963886881576763476) (lf 8117504242315940200504) (lf 10773348921001831055364)) (node (lf 12027664488512300269574) (lf 105564391079976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 1044909887320743944) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 86321394720907) (lf 3383707) (lf 7305739392490930634764) (lf 86321394720907)) (node (lf 15772115115) (lf 9664299024) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192781) (lf 1008901981559586862) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1004413777510744084) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 97859890708516) (lf 7748434236364146507923)) (node (lf 1548437) (lf 12885426200) (lf 1548437) (lf 1548437)) (node (lf 5839167513) (lf 9150539929242110165056) (lf 5839167513) (lf 5839167513)) (node (lf 974943) (lf 1004400584847409194) (lf 974943) (lf 974943))) (node (node (lf 121506572230797) (lf 927843788759089210) (lf 8117414162626811232298) (lf 121506572230797)) (node (lf 1423205656265465914) (lf 8264925057125391384604) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135030266232520860) (lf 1135043453861691468) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3391773) (lf 990896933730746424) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 936823494652755976) (lf 4765048839)) (node (lf 127005875364007) (lf 123158389456992) (lf 7674755369545411149892) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1008898681950797864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 801717705861644300) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 801722100888141844) (lf 5301723143)) (node (lf 61026049810471) (lf 756690501989793816) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 123157516910646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121032761) (lf 105015306240036) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237015) (lf 819747502097350696) (lf 882806686598234148) (lf 1237015)) (node (lf 9076653869361651925142) (lf 16643981336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 116562057658446) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958079) (lf 105015708942384) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 105564055928896) (lf 882808885621522480) (lf 270363)) (node (lf 1548445) (lf 113260167282716) (lf 1548445) (lf 1548445)) (node (lf 123709890896033) (lf 9298140915524447191126) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 1004411581708681284) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 945864786217418822) (lf 155659)) (node (lf 1564815) (lf 917571) (lf 6936804531906789441586) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 8265096193911231774748) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 860278797419986952) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3490145) (lf 8560226073697495678984) (lf 92918464454789)) (node (lf 57727649128485) (lf 7600761199080276983824) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249052440094493458444) (lf 7084387489496965791790) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161132323012656) (lf 1044940126306500620) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 102265520603160) (lf 7453313349478921994260) (lf 82209907429036952849072136)) (node (lf 62125695639569) (lf 1008898681950502936) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995625029) (lf 136351925076026) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 120959097602084) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825410057) (lf 927848737299611694) (lf 801731996492890150) (lf 3825410057)) (node (lf 136902151184567) (lf 1008923970718318616) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 136354072559706) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 882803389875388466) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1044946177043005514) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 138551552344140) (lf 8117414170323392626744) (lf 12953329809)) (node (lf 11953940565911115702338) (lf 783718701655769128) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 891787499385962504) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3539313) (lf 846753699786522636) (lf 13624270987)) (node (lf 1044936279962468488) (lf 9150368766067990708240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 123156980039726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712098005) (lf 860288693830090772) (lf 16712098005) (lf 16712098005))) (node (node (lf 3422724115) (lf 10939662360) (lf 8117513229723985657876) (lf 3422724115)) (node (lf 102816619585683) (lf 100060658843672) (lf 102816619585683) (lf 102816619585683)) (node (lf 990909030104334484) (lf 138551351017536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249050845) (lf 1004410480183771174) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 927848737836482614) (lf 8560199068592405823526) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 756690504405811228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 1117009263874179148) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326221) (lf 882806688410271800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 630578717843881992) (lf 13221601413)) (node (lf 30239724216359) (lf 1135023667417153620) (lf 7674728343549600366652) (lf 30239724216359)) (node (lf 127008023109831) (lf 9150449844055423057960) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093864) (lf 1004384090159480844) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9731940485) (lf 89619861536784) (lf 7305757406889440149516) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 119856431841296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502292496) (lf 7822257256844736544822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 945860935041040404) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 927848736091652124) (lf 108856349163556) (lf 10182728842672787832836)) (node (lf 31339772796951) (lf 981890277923356696) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120967253) (lf 1008911877164236864) (lf 8120967253) (lf 8120967253)) (node (lf 2105591) (lf 1004410480452206634) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1008913531397734458) (lf 882803388063301680) (lf 121506840682637)) (node (lf 12953559227) (lf 7084369465202851627036) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 963883577471844430) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 882810542942093372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 7674593206973476683784) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 136350381572208) (lf 8560226106682844512324) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 8265069178910537269288) (lf 129206509461643) (lf 129206509461643)) (node (lf 2064618) (lf 860290892316508172) (lf 2064618) (lf 2064618))) (node (node (lf 11745239183) (lf 981874338628845584) (lf 6789149498030877360148) (lf 11745239183)) (node (lf 96218744414351) (lf 864776894657298456) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 963870381587398710) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775456441) (lf 105015977410596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 864783498371137576) (lf 882808885621522468) (lf 5838675991)) (node (lf 35737953558569) (lf 119852807847960) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 13825343566) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 107764957872176) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 1135012670153392192) (lf 990895278289027120) (lf 778267)) (node (lf 1564735) (lf 123155772080156) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 9298276029010826690656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 936856487451033668) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 990900776048754758) (lf 1204357)) (node (lf 2214830097) (lf 16913031292) (lf 7231970451485188653106) (lf 2214830097)) (node (lf 1153027620231151776) (lf 8265123215508996046876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 74773166424072) (lf 7047258149) (lf 7047258149))) (node (node (lf 92368171745412) (lf 3309923) (lf 7674512144379207122956) (lf 92368171745412)) (node (lf 31339370061833) (lf 92368640737296) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806791) (lf 9297996778346138517550) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896979) (lf 81370236092436) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697059465) (lf 1335320) (lf 8560117993903508357140) (lf 114908697059465)) (node (lf 11216124835161333628944) (lf 819750793317302296) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5704818709) (lf 981886980865081402) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 127550328922148) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 936839987327270950) (lf 6107144219)) (node (lf 16711622825) (lf 1135026961187029016) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 138553498501216) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 1004411580500721714) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 990906273606893648) (lf 2483101701)) (node (lf 319523) (lf 981897979403911246) (lf 7674728341350577111096) (lf 319523)) (node (lf 97926681115943859833552900) (lf 100066832859176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 936823495659749384) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 936825693676109836) (lf 7453250302387237781643)) (node (lf 10994520702000933650442) (lf 7084387473004291375120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 963865983540887598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990869) (lf 882810540257738772) (lf 1990869) (lf 1990869))) (node (node (lf 10403094675) (lf 138551552344088) (lf 882796790993436708) (lf 10403094675)) (node (lf 12416606357) (lf 100063074762776) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 105560633081920) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072765) (lf 1004417077253636134) (lf 2072765) (lf 2072765))) (node (node (lf 51131384569869) (lf 107214598438966) (lf 882798990016774186) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 756690506821730332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 1117010363385823308) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490065) (lf 1004411580903374904) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 666607514862911496) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 117660831318102) (lf 7453376421863937851452) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 116559507521576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266891) (lf 860278797688422412) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 756694357259911184) (lf 7453367388276404027404) (lf 1171471)) (node (lf 1548429) (lf 138548129792016) (lf 1548429) (lf 1548429)) (node (lf 14027440272) (lf 864791189114060854) (lf 14027440272) (lf 14027440272)) (node (lf 16577880247) (lf 1004423673115541524) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 127550328537124) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 1135012667535654936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272724) (lf 13825065036) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056439) (lf 909832139498405930) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 1135014320964337722) (lf 846777889042399280) (lf 121508719730837)) (node (lf 12685107357) (lf 105563585773596) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 8043744303011894837332) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 891816086688284732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 882780298319101960) (lf 13355901063)) (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 9298140890235679752232) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960495) (lf 891817738975625228) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 89619862257680) (lf 828743699055116308) (lf 11745222791)) (node (lf 1071961176664260774) (lf 963856087935844376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 8265105215404137693238) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303956185273) (lf 122608700391460) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 927848736896958504) (lf 945859281344233508) (lf 14429642899)) (node (lf 66524279136297) (lf 138546787221528) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 119860995244116) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 122608834625584) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 13825761358) (lf 945863679390810160) (lf 1319067)) (node (lf 516143) (lf 927827290380402716) (lf 516143) (lf 516143)) (node (lf 942181) (lf 122605479125012) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 1004418178778546244) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1044957722384859206) (lf 1204359)) (node (lf 4362346521) (lf 117653516156963) (lf 7674728338052042227762) (lf 4362346521)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 828737104602660872) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3309929) (lf 828739301008506892) (lf 2885787659)) (node (lf 101716168335497) (lf 7084333429808762830864) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 8265006131814288850990) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023667) (lf 860280997248581652) (lf 2023667) (lf 2023667))) (node (node (lf 114909770817673) (lf 113260637044760) (lf 7674692292762348781588) (lf 114909770817673)) (node (lf 11289668611578869858322) (lf 95662612267032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330785941) (lf 12885524544) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711438235534573628) (lf 860285396503117862) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 12550643867) (lf 1135014320159031342) (lf 7674674288259443916838) (lf 12550643867)) (node (lf 33539064487979) (lf 136347495825432) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 954876376337989708) (lf 68725987057741) (lf 68725987057741)) (node (lf 3350935) (lf 936853737799548978) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 1004423677276291154) (lf 4630618117)) (node (lf 1400995) (lf 113262784806990) (lf 7674737348549831868472) (lf 1400995)) (node (lf 116561454579844) (lf 7084387486198430908456) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040680) (lf 990896930509520904) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 7231925394598193938444) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 7822284257551779889168) (lf 12550791339) (lf 12550791339)) (node (lf 44535523155985) (lf 1116988373153185838) (lf 44535523155985) (lf 44535523155985)) (node (lf 2072789) (lf 891794096455729172) (lf 2072789) (lf 2072789))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 93461709930532) (lf 14161207443)) (node (lf 1466517) (lf 12482723864) (lf 1466517) (lf 1466517)) (node (lf 1108007568553853078) (lf 9150512907644345892928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056863) (lf 990896932522786854) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 864793393975787578) (lf 7231952432688632627242) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 7084333436405832597532) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 123152819290188) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293461) (lf 936849883938816056) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 747672307484622856) (lf 2617368583)) (node (lf 127005338443943) (lf 1008926176385433690) (lf 8117477222917199183932) (lf 127005338443943)) (node (lf 50033081294923) (lf 11275206696) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925323) (lf 765688908842614796) (lf 1925323) (lf 1925323))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 8117477196528920117260) (lf 5301739535)) (node (lf 61026184060971) (lf 954842293356625936) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 864791191529979958) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 105014500835364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 909824986230177828) (lf 117108525670533)) (node (lf 101717107957927) (lf 14362001432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956272664) (lf 15033172044) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023663) (lf 1004418177033715754) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 105564055633984) (lf 936849882931986480) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 864776897878818844) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 9298167936022699835476) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 1044940129527726140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 7674674271766769500168) (lf 13745036271623)) (node (lf 31339370061863) (lf 864770297587499024) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921869) (lf 9298275998224501112872) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 909804096918732812) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 936830091722620948) (lf 26939175854093)) (node (lf 35737416622121) (lf 1116978477548142616) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 864793390553235514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 111063492804644) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 92369916395560) (lf 936856480001851428) (lf 963870385950048390)) (node (lf 66524816023577) (lf 1135020364117164056) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 138552693194836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 114362027737136) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 14362001443) (lf 936857579513495600) (lf 1826977)) (node (lf 1564847) (lf 1008892084881031196) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 127556167467103) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 1044942878508122180) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 1004413780866187334) (lf 90119)) (node (lf 1237135) (lf 15033983072) (lf 990906273405468720) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 8265069172313467502620) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 1004384089891045384) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098951421958) (lf 3408225) (lf 8560136001704948105224) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 6420169578360718196752) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 819750797209681966) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323209296) (lf 990896930777956364) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82208726765350394861289480) (lf 107214061027352) (lf 7748434233061047418900) (lf 82208726765350394861289480)) (node (lf 62125695688721) (lf 864783491727163416) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820755) (lf 117660227125306) (lf 6241820755) (lf 6241820755)) (node (lf 16980599019) (lf 115461539381284) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410069) (lf 11678277678) (lf 990906273405468708) (lf 3825410069)) (node (lf 12416639145) (lf 1117009263874179096) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 138552827412566) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018049) (lf 120952655151152) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3522881) (lf 990902981514461258) (lf 1597579)) (node (lf 10805813393) (lf 10939662412) (lf 7453331383668640809016) (lf 10805813393)) (node (lf 1663171) (lf 783718699239850024) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 882780300131205128) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3457393) (lf 6789149493632830849036) (lf 11476770955)) (node (lf 127555698237606) (lf 8043564121643404345360) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 116559910174766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 860285395295158292) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 119859854393368) (lf 7748515297854340235284) (lf 936836693155233928)) (node (lf 16308953267) (lf 837769590141796376) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599005) (lf 1004406082137194534) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 13087719478) (lf 7674728331454972461094) (lf 14698111115)) (node (lf 67623924949035) (lf 6862945485923151052828) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 981901273039798348) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 1044940128856637490) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 1044956066809110620) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 1008922877850550356) (lf 8560226100085774745656) (lf 10773348921001831055364)) (node (lf 12027736546106338197510) (lf 864783492532666408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16644907238) (lf 1044957718224109576) (lf 16644907238) (lf 16644907238))) (node (node (lf 9731940491) (lf 3408255) (lf 7453313345080875483148) (lf 9731940491)) (node (lf 15771984011) (lf 113259361976336) (lf 15771984011) (lf 15771984011)) (node (lf 53331750395921) (lf 9150593962542034059310) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 936853735786283028) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 89620667269148) (lf 101158828245028) (lf 1220629)) (node (lf 103366442500244) (lf 105558217064472) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967255) (lf 9298113881832055013440) (lf 8120967255) (lf 8120967255)) (node (lf 909407) (lf 860288695306485802) (lf 909407) (lf 909407))) (node (node (lf 121508719730843) (lf 927848738104918074) (lf 7674728333653995716650) (lf 121508719730843)) (node (lf 1423205656064114716) (lf 783712104586002460) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 7896161339924160348238) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3440925) (lf 1044940129259290680) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 1044909887320260616) (lf 9597689991)) (node (lf 127005875298439) (lf 1117015863829921888) (lf 8117477227315245695044) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 92366493548584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 860288693293219852) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 828743699055018004) (lf 5301985295)) (node (lf 91277957943850287122169894) (lf 783712100156669976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102157552558725185994768402) (lf 12214730806) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259417144) (lf 122607492284452) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 878301994170105896) (lf 936849882931986468) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 16912449560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 117661569302606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 122607894986800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 107215269527616) (lf 891816085010481200) (lf 270351)) (node (lf 2072765) (lf 116558702215196) (lf 2072765) (lf 2072765)) (node (lf 1153045214564942032) (lf 9150593984532266614870) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 909834889686761540) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 945864779774967878) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 16644333688) (lf 7231952437086679138354) (lf 1826959)) (node (lf 869299194305118368) (lf 9298113862040845713436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1004393985495842824) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3514795) (lf 666609713886167052) (lf 756683911430455428)) (node (lf 31338833158153) (lf 8264843985735028801552) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 102266258800686) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 1044912086343999500) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849055752) (lf 107214866432024) (lf 7674674278363839266836) (lf 82209907429036952849055752)) (node (lf 62126769446929) (lf 92366493253656) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 138550948364346) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315707) (lf 120952655151140) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 963877534318641198) (lf 828753594659766310) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 1117010363385823256) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 138553095848026) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 1004410480989077554) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1044957722653294666) (lf 1089541)) (node (lf 15100813457) (lf 954876381639639118) (lf 8560136028093227171896) (lf 15100813457)) (node (lf 11953868503918561476612) (lf 9297942731852075089960) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 1004411577682149384) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3252619) (lf 882782497342357516) (lf 11476885643)) (node (lf 127555698237576) (lf 7084369458605781860368) (lf 127555698237576) (lf 127555698237576)) (node (lf 8191291231262545068174) (lf 11677859886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2040051) (lf 828743701672427540) (lf 2040051) (lf 2040051))) (node (node (lf 5570207763) (lf 13087146008) (lf 91262686642212) (lf 5570207763)) (node (lf 133603213631667) (lf 954863182198259736) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 963875879145537600) (lf 1761367) (lf 1761367)) (node (lf 17249050845) (lf 1004411579695415334) (lf 17249050845) (lf 17249050845))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 8560226090190170095654) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 7895963154052764991516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1135023662652096588) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375377) (lf 1004410481391730744) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 6936606350433440595976) (lf 13221666949)) (node (lf 30239724199943) (lf 981902379597906006) (lf 7748515319844572790844) (lf 30239724199943)) (node (lf 118211393151111) (lf 9298023796645367906344) (lf 118211393151111) (lf 118211393151111)) (node (lf 16644907176) (lf 105012755988492) (lf 16644907176) (lf 16644907176))) (node (node (lf 10537279629) (lf 107212047581200) (lf 7674692288364302270476) (lf 10537279629)) (node (lf 12684976269) (lf 123154966773776) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573265) (lf 837769593765707830) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130775) (lf 945837291984273428) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 111055640854564) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 1008911876090232856) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256153) (lf 9150593972437638709312) (lf 6510256153) (lf 6510256153)) (node (lf 2105583) (lf 891817740988891178) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 102265521045562) (lf 936846584397054000) (lf 121508719763613)) (node (lf 1548475) (lf 7822239228152575868956) (lf 1548475) (lf 1548475)) (node (lf 778331) (lf 9150548944137946316878) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 882808887433527356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 136352529055856) (lf 8117513256112264724548) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 8265105207707556298792) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 882810539720867852) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 8560036929110215540756) (lf 13892722831)) (node (lf 131403384971431) (lf 10469212184) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 1116992771199696950) (lf 120410953392339) (lf 120410953392339)) (node (lf 17249018089) (lf 103360468844580) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691175955) (lf 878307491728326696) (lf 891816085010481188) (lf 3691175955)) (node (lf 35737953558553) (lf 123151745384472) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 136353267253326) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067553) (lf 107758515421232) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 1135012667535679552) (lf 891820483057057840) (lf 188431)) (node (lf 532543) (lf 10469900316) (lf 532543) (lf 532543)) (node (lf 1153045214564843680) (lf 1135043453861691504) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244331) (lf 936856481008582724) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1004423676470984774) (lf 1335429)) (node (lf 4362346525) (lf 113262784528460) (lf 7674692309255023198258) (lf 4362346525)) (node (lf 1153027620231119008) (lf 9150566931048665137180) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 860285394489851912) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368641532038) (lf 3342691) (lf 747674506507878412) (lf 92368641532038)) (node (lf 57728186064937) (lf 756683907336044560) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 105564793733166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896947) (lf 122605478903828) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 1597464) (lf 7231970434992514236436) (lf 88520417976457)) (node (lf 1466419) (lf 837765192095219736) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 9150593969139103825978) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 127558314950692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 107214061568046) (lf 1044926379994775590) (lf 6107389979)) (node (lf 136902151184553) (lf 123152819290136) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555767885) (lf 16643981424) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293443) (lf 909832140035276850) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 1044949469739343952) (lf 4630585349)) (node (lf 352291) (lf 1008919577168183374) (lf 7748515317645549535288) (lf 352291)) (node (lf 14228693186) (lf 8264961092519480180776) (lf 14228693186) (lf 14228693186)) (node (lf 1908841) (lf 945860934235734024) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3219847) (lf 990868890009862156) (lf 1155085)) (node (lf 10994736881380318601250) (lf 102264245534736) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1712209) (lf 981880382318805038) (lf 1712209) (lf 1712209)) (node (lf 16980582613) (lf 882786897200971796) (lf 16980582613) (lf 16980582613))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 909818389160312868) (lf 12013707411)) (node (lf 1515699) (lf 1116992771199516696) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951430) (lf 1116998268757835840) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980353213) (lf 945860936248999974) (lf 16980353213) (lf 16980353213))) (node (node (lf 85835946946058649289785356) (lf 1116992774085738550) (lf 936842186350526506) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 9150341751067296202780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1135024762163740748) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522833) (lf 909832140437930040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 6789068426640514777096) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 1117010366271782998) (lf 7674737350748855124028) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 117659019165736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 747674510333100044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 819744752043212816) (lf 7674728317161321299980) (lf 1140973579)) (node (lf 12617859212) (lf 1008885487811264528) (lf 12617859212) (lf 12617859212)) (node (lf 123159329751184) (lf 7822284278442500816950) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781975) (lf 1044940126843371540) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 89620667564060) (lf 828760191729549348) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 622616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634328) (lf 14227767372) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056431) (lf 909820589593149482) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 12886237248) (lf 882806686598234160) (lf 121508719730829)) (node (lf 16980091067) (lf 864776895462899740) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 8265105231896812109908) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 1004411581171810364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 936823494652854280) (lf 13356032135)) (node (lf 31338833174565) (lf 702640708586242064) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 1008898683024703528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 891789698409218060) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 107212048302096) (lf 846758097833033748) (lf 13892706439)) (node (lf 1071961176664260750) (lf 981870486713761816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 105565599039546) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315186360) (lf 108864469516324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 963877533915988008) (lf 990895278289027108) (lf 12282159239)) (node (lf 66524279136281) (lf 963883575726948376) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 123159530176596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 111063492804656) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 13826023502) (lf 990899676335603760) (lf 1319063)) (node (lf 1581247) (lf 954848888547278876) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 122606687084582) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 990899682979577924) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 936859785985917002) (lf 1335431)) (node (lf 6509830169) (lf 117660831105100) (lf 7748515314347014651954) (lf 6509830169)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1004403881100640264) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033271307) (lf 3342697) (lf 882782497342259212) (lf 5033271307)) (node (lf 128105521160359) (lf 95667175669776) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967755) (lf 864786793483468846) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056435) (lf 1004396185324437524) (lf 2056435) (lf 2056435))) (node (node (lf 720655664502898824) (lf 113262784528408) (lf 7748479269057321205780) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 1008901980485435416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14295916741) (lf 113262583201856) (lf 14295916741) (lf 14295916741)) (node (lf 14020102025499227422780) (lf 1004400584578973734) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 8560118003799113007142) (lf 14698127515)) (node (lf 67624059232307) (lf 138546787516440) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555702301) (lf 963883575726948428) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211529) (lf 936846585403932722) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 1044950575089516626) (lf 2483200005)) (node (lf 1466531) (lf 1117005970372755534) (lf 7674755362948341383224) (lf 1466531)) (node (lf 1630279) (lf 102265856147496) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 990866691188293640) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 7305712370893166362636) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 8265006115321614434320) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 954858786031042606) (lf 62128917192783) (lf 62128917192783)) (node (lf 138555110080724) (lf 1004411578487455764) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 828755793682972708) (lf 12013756563)) (node (lf 12685090965) (lf 102262098051096) (lf 12685090965) (lf 12685090965)) (node (lf 9076798001593970114710) (lf 7896161332227578953792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 1004423674323501094) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 13087752250) (lf 7674674290458467172394) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 95667980976156) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1117015860944044108) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326229) (lf 945860937456959544) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 74770012209160) (lf 4764852231)) (node (lf 100616656707719) (lf 1117012567442522202) (lf 8117504244514963456060) (lf 100616656707719)) (node (lf 58829979639883) (lf 136350717116456) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925291) (lf 105012756086796) (lf 1925291) (lf 1925291))) (node (node (lf 3154239499) (lf 864780748316999696) (lf 8117504218126684389388) (lf 3154239499)) (node (lf 26941189316623) (lf 1008885488885170192) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834460741651) (lf 9150449851752004452406) (lf 47834460741651) (lf 47834460741651)) (node (lf 2039929) (lf 122606686879780) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 1135014318951071772) (lf 936846584397053988) (lf 14295474325)) (node (lf 135802102669479) (lf 14630469656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 917580) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1004423674591936554) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 927847087293972544) (lf 945857082320945200) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 9150449837458353291292) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 1117009263874408532) (lf 6510321745) (lf 6510321745)) (node (lf 3309861) (lf 1044957721713770556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 8560117987306438590472) (lf 22541666230281)) (node (lf 26940786663433) (lf 9663873040) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688581) (lf 6863008546213539004462) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 936825694683004940) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854089) (lf 1135014318145765392) (lf 990873288056373268) (lf 26939175854089)) (node (lf 26941189333009) (lf 1134992876326060056) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929188018558074372242) (lf 9150449853951027707962) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332443) (lf 111057050353700) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910037) (lf 107213658914856) (lf 1044942872669356068) (lf 1677910037)) (node (lf 66524279021593) (lf 963886874261880856) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 119861129461846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 114355585286192) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 14362894422) (lf 936859778536783920) (lf 1269911)) (node (lf 1581121) (lf 85769423781916) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 860264503768612872) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 1044942872669577284) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p33190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c259436387f60d8a1b3c3fb06cd0da61fd8368876f0fe41db43b187f20ec21d7c3f9075d09be11d826e84d708ec1354271847609c2281c4290a0513f621484fc84d308ec1344457884a115a29fc5d90a7d14f62ec853c8a77176429d436187f60d821b2c3fb06c94a3e078928e866308fc19842cd847a0b3222ac42508a91146212845088a710942294473884e11ca23ac42708e9140621485008a6f176429b45398bb214e2208c3f70821104e1fb8412881f0fdc20745eb8baa17aa2bfc5d70afd15ee2eb857a8af3175c2bc457d8bae15f22f4c5d50bd1179e2ea85e68bdb17542f64459884a116227dc42909f54c8e1149322a583176496052c787f64b1a9bfc04d08714df6027884a9163049c037826c8f8322c43e042f784d209bc31782f6a6f70bcc07a80ed011d4de60208432900b22c4402537780de08429bac2bd075d4dce03f9070a6e306740ec536f825a30e29b6c22908294dae0d3809888b301dc31a8458a6d303d4078802c8867106c21953678b7217aa8f6d0ff23da06bc85b534ba6ce4d2c584836f18694d2e1bc934aa6cf2d146698373188913fe21484fea6cb085c1dd819303714d8e0748210a6c3086444881b90f9b20a43e650858e160ec221dc0490875416e315864ca0a315442a685431719413e8279051160e0dc4581505186fa0ddc619504f86fe0dd41bd8b28a097413c82881b3036a412a828d05b035e4142827d059209e06c4842535f825220aa61cc41b00820544995843289ff1aa427f4b3798722cda66fc19b0192076227fc14309fd313621386690c210ece1fc83b2987331341bc836f18713136626837319bd2cde59b8b1106da2d4a9aec1390a014d6e00c8021011d4d66035826e89f7175c2ec84faa6af18cc3178766a6ab0af41d8431f84720c7a9a9c429027213fa9a8c70b07654d3e3c18412a69b10a427f534b96560db45a253498c36016c31f8085268f22743d1c8830f45218e11d862b04d51fce43187f2a68b036c17543b587f20ed29a1c3f90e160ed29a0c227019e049217cc3fd05f14cfe1fb8229081d4cf6309863ea6770bd499cc67f0cf618422adc5310ab510be20d842ea66f152c2a48d92882f1e2420b53358c2610ca933c489090e11f49335333996234ac1818ad2a66343d40c29070a65f1d543a586f6a65b1db438f47f1883e195c3f882bb846e028415d4833910620ca3dec8830f794cae41a87bf90361efa94ac63525291c1e31587068963175426780ef09614ca61fb87890462104a993c78904621052174c67307ea0c1c06d82e8914b22ec45e88a4a64b03b4092532387c64c863c18414a63f1dc4204531d8b9a1de426585e0a63708b420a5279819e032493c806f00594c6609487b8a62f1c1c3bf8766a62b10942ed85d908b14c4e11792fa8bdf1e242f753118dda1bd43b347f781420ae2094c8b50fed048e09481f902454c3e180830b153917be2ea82310bdd4c360778120a6171844355866ca613050c281435787e60d5a983c79f10594c1601b803121ad4b861f792e0a607109403880f908b14bae0548470a5c70fbc3bc92e325d62074980c8c50fe54bfe0fd820d02411f1644388bd0f894bf643188508e0f1c1c3828610a5f703b409352f9a2a2465413c907684db08ec13652f7815211ca94ac23b25294bd61fb8416a5e71bcc32452f183d6042a977c1950ad14bb633983010d1d4bae339824d05d54abe2ed80f9255d4ba60548474a5cf173411292e10bc24b96412888d911e2232971c3f306da4b86112840ca5bf0fcc126867305d607bc1ac52dd8baa16ec2f541e38bae0fe438a876683c307840fa81e2848f185412352db8c46019422452d9815e181430185ff059a068401652d784f24b5612292d381064b463ec879f916e1e7a967c11901a54b363c7882aa5970a341224249846600ec12445c783aa171a964c23304914b1e36d817b06c9210e42188b510554b1600d80132587046404852c18db605ec29d52bf82a64af63ee87bb91421eea95dc6e90dde1d9a95cc1f903ee0be43ae836681331c242bd40978132004404b52b78baa17ba95ac4270cd202cc23952b38e260ec2958c13502660842957c68109614ab61fe82f6a557176c34084b4a4f307040e480c9042204cc11d80d3005a07040e49278a55301d401647e98bb612c23cec79d0fd14a9e3f3883f910620fa431c8c5114520de45a88428f1f1e3c41b4005800a000430e82549097108c42547eb916a1faa422c83910891e563ca88629137186c22347918f22226a3fec7950ff920e63c888388fcb1f9445b87f88fe3118c3ccc7990fe14a9645b87e4909714ac21e42f387fa0bca21cc42308711e663cc884aa5471f9445b87ec8fc722d43f152a18ff61fbe45787eea53f187431f529d91161ece45487b2a53705d40bc802ca53305dc0b9802c882b0fdc20a529781b60c0c086529580ee09ba949c80f118a22e2205c3ef08154a46045808d00594a3e3a9874f057e0bda946c54f0a9a15045c7528b83ee07fc0ef5241a51648e42409240a517120c2459232a5132dcc6df85491b694a1e11d80210c0609c2942c1f90402077a122c23304894a06940927d250735742658ac4a503357c93fcd91098e2b4293ec4c5097635aa93dc06f24f301cc1085277809a10f2896c5090a2244b293ac41b0a2a10ba939c2250811) (ReplayFast.packedGroup 6 0x514e1ab945190121d229ddc76f2775513e9b482f8a89b03e417c544b833a0772a24c8850bc121663e88858a88f068c10854458e961d3c2be82010fd150de1c592f50e9a1d3ca1b54438f9a06eaa20c7cb102950fe0c986fd278206eaa1ec30d00fe4a72a1dc2bf255950e61f8880f0f360eac0b2831706c9506612c82f505e61d74a0c543784b20be4a0cc20706cd0f361e69418a86b0af49c2c0f9270950ce31f94318f2220b2a17c047261e00b2a16c201024d50ae0cf85b103bd4e661129398a85308bc3c092b6a84f148c04c542590ea221aa11c40b037650863e58824a83f4f7c219541d8ce2037497353b98f024ee2a0dc1f9256d50669f882bd082a07d40fc93eca82f1d5c9e3539d8f024e720b4c2bd2685059e0b48167063e1ff43c953e983264fa20cdc199033600b29f4c3bf27d14c861169320a82b067c0ef541390ea214aa08c8a30d19503e0cc815703b942de85b90af08fe42caa06c6d30ecd502e22e94098cee1262a03c63f280b1e443ec54038e9e0be29f7c19d27dd50060368090a7ff4ffc245848323e14ffe8fb848124014ff606d867325cd4fee15e93c704024d0a9fcc193077606ea9fbc3c10ee2102a9a2c21527e60efc9a253f581b60c0c08553f38b421dbc2f053f1857a1d2c3a783b504024f1a9f7c2bd27db4f1c3ab83b4a7d7064c9f4c6fd07594f9e3b893e588164f8e39093e19142207a9e5c1eb27954f7e3f08834a7bb1c0c22e8568a7b702340668122a7b34a641b353d7896e179a9eac7150afd4f4e16a8122a7a30334063802ca68b1bf42d0876f26894f3e18180db27954f3602580d2a797102c9d0810aa78b19cc18293c4a79303b49e3c2bd25594f169d293c3915a1a329d4c76d0b52065437d845d0e424ea42b453c18e421f363e688c0a77f065c38183aca77b01ac13653bba68a1782978d2f103754ee611585bd0bd94ede31484aca76b08ac95b53b3896e17ba9d8c19f0af94ebe31a8456a75b080409053ab8df615a29d4c81b117d4e9e0d487150af91cee0a581b88d231d7429e468b8d221cec34553a5842e4e8e3bd840aa7431ed4412539f81da4ab29cec5bd27194e6e3be840aa7331df420592e5a5ca17829cbc8a70d1d4e568fb8487216d4e4e0dd87c50bc122b641388aca72308bc2f5538f845e4ada9c6c22b0bd54e2e9878092a71317849c3c88d11554e1634092aca70719dc17553818c5219323dbc10d0f6e1a3a3e4c10f0f661f229bac79510614d9e37d8566a6ab12048be53458e424cee4508886a53b4a740865335850e455220bc3f7082d4c7e11492f4a61f019c0348210a5df07cc44a52e782161a343dbc7b711594b8e37d88aea5bf037408652d7902e2242965c2b107594ae605b8122a4f3012c93c42f784760bda94bc3fd267549d618092dea4e700d496b4b3786164b8a465c3ef25cd23261fc9374918f17549b348c5806e4cd23f8c0a10fe1230e1fa9344917b0ff49aa48bba09e2cda45bc30d261d1c1e11d8706916b0fbc98f47f78cae1fda457c5cf25dd22a60fd92b89137107444d42478466091a447c61525950c7611c831c848308cc120440d87de103215bc237056d0ae611b82b888cf107c233488384424a5a2f0c5cd0bc1110e20e844288931074224435987e60d6212bc23504ad094e11a825284ab08d412a42eb87ea0baa231c41f08c50d6e1f9835a86ab0fcc1aa43a987e20ea2173c3f505cd090e1198242856b08dc15a432184720c8243cc3ef24e510261f78408880f0fbc2034431883610c2414c04124e910b620d842c886b106c21a44e9884213a2222c41d0889111e20e84468897107422544e588421392276c42109d9139e21084e68acb173c2b245698b9e15a224cc5d309311f4641487d0904f20a441348179052205a404c82910111ede41487b683e7223c0f947cb911e1f2a42bc88f10ad206e44788788f6b223c3da400f9036003a3f0c81b0fc11eb640d87ac8f4b206c3d24801903620023cbc8830f2d21be441886e8f57220c3d5486591062192453c8a9114d21564548854914322f445d4875917a21d2427c8bd109d204645e881091272314449479b918a1e6a439c8c510e521464628850901f23144074803918a200a440c8a1110121b6450886c9033228440c480d9142203243fc8af10fd216e457885a908f22bc42347f5915e1fd23d4c8af0f5121ae45b886a901722dc40545fd916a17f23c6c8b50f19217645a885c8e93232c3a44897918e1d2244ac8c90e91224e46187488bfb224c2fe47d5912e17f23e9c8950bf907ce3e981f28fa31f540f947cf8fa207ca3cdc7cf03e5003e3cd800e8f2f1e5c00747938f26003a3c6c78d001d149e027852708790eae1f883aa875b0fc41d645678b9e159a24bc5d3092d126e2e9849a88c3107c2304465883e1192275c42109d544b628a912ca6d7175c9b5508587f2421221dc423087502662eb8098a69f0fdc9a744178462105a9acc23b26b149de2119276989b08f4626535187f24d429aec42926b94c76111931ca5c31df497042bb8cae0aea975c42725d54c263549308a5d3109c97452dd84564b7297bc42725ed4b6e20e92daa5670fe495942f587fa0bd217dc3fd05f512d62ed84b48aef175c2bb443d884610f221bc423086d11de213847688e3109c238446f884e11ba257c5db095d12b62ed84ac8967)) (q (ReplayFast.packedGroup 6 0x15ac9744d0180da115a1e2c0a10cae1192071c3c50a0a145407149ef8fbe1ef467d43c59dba00fc1e289ef1e7a34043ef87bd02a2054c3eb812901be0fe439981871e420d0419b8f251e3a0eec1e083211a221a6c28d8f369a8f1a4c1904d019dba00fc96486171e5253fc6a349ef878a3b7401f89ef1c1a351c3ef87bd02a605440d981831a01351e7068edd29fa53aa680cf2506823c824f7cedd007e53fc794861713de1f7c96449ef9dba0f1401f87bd13de054a67dc18702a12f6603692c295870d0415349e187f60ff41fb831599020ddc58c40df862a0f1476e803f028e0fdc06f85f50c2e3ca44f08ac302a61ee442e8cfb1a8e2f6435e8d009a8f07ec101937f03b5340679e875303f60fdc5ec8be10a3e17ac79b8bdb0b0e13aa67dc1fb04060fdc55a852517b20f940ec4ac39dba037c30b8f29062a27bc79e8a9d8a4a10da4f7c1b10366395416a8f2493c3037c2828edd0c2e038e21b8f2881bf3b7418a803f25921f7c3ee8819153a037c56180e307920f9c79240e38a0a1cd479281af1caa49dc28a8f2881bf1ef41e28edd007e08cc6fc83f907da0fec1fe83f702a2054c10980e31a8e33ec64d8cd713c21ae40c9816b1a8a037ca5440e38f7a3b7401f83c502a6054410982331bf20fe41f683fb07fa0fdc35d86bd1aa627bc6808ce1194652a40c9816b01bf201c0f980e301be1e5a54ec719153a2b0e76e8315007e4b243ee880d0fbe1ef41e285050a2a3ca478c814d24ee2b0a78dc6a10d7d3c6628281850a2a383421d8f289587395428283151dba052c0d78f2506823c8428585151e6e3ca435086bf0dbe0e0c147843b1c192a7676e8315007e4b243ef88330f7a0f140a88153153a2b0c72a81af1e4a0d040c38f2095873b7496487df10662ad42198f28956b149493b4a9d862a3b7401f8f3d036216a472a84352a290f16097812d1e6e3c741cfc3f907f6050c3548330862b3a641a28315067a3c7218acf251dba0fe41fe83f7062a0b4c32f8e551e360b3401d809b01663cc41cf83c50fbe1eac9be8f290902030c0da83bf1e7a1ccc69c43c59dba090414483431e410e7e1fc83f719f2120c24095111e790c567928315008e3b7478c839d08723ca430b804325921f5c3ee87eb10320f1218acf1b1dba383401a8f251bf20fe410683ed03f60fec1fe83f7051609043ed87f52a32395408f810115262ad45578a9d062a0a941cf8673072a29f456186c729521dcca2855199dba383401a828b04821f7440c87d70fd63c941698f19073a0f1615d83c51e621c64a8bc65d0cd954569bf8f28aa273c942008f1aaa23149c79447a98f521f6aa87c03f2a1b054495e8246aa17186c02d8448aa1300fca83c151257a0912a82c7530ec21bdaa81c61b2679540634d813109d153fe0248438a9fb0a2c78d54fb8d424d72a7cc3fb07fa53de0358268a8b719cca2d54f587e21bf444954f390062072a78c8270e9153be021842d27be0912a76c23d04760bd2390c6fd0e4150ee0169369287553ae01f8240a9d302ec10a81baa9cf4ab417c82c104ba1842a72c5eb0e9a14f2a71c4cf29c31d3c95b54dfa56e53760fc87e8a9b7197c336540981ce5022a6cc88d103617840f28568a9af0214a6ad2d104894c1e02c8037010a4c1c21752a9842204f495454d381d203ac01654d18b76533e3c2938ca99b4e8420654cb8326532637e83aaa6870f5c9a154c78ede161c2f054c58b0a117425c9270a987135495b54b9845a52ce1cb94b8a92b08b4076949529664ab2a60c5a103754fae1df93eb2952204e4028812a97f16a4a1f54a5845a5292a5ec28f22a94cee30b84328e474cec39154bb872652e63c392f4a87f0efca1f54b7a96e52e48b5828b23c552e614c8293228d52de838907f051a4182a5ad299005a0c941b254b38e9e5212a58c329076552be94d853ca95708b4a5554ad8aa6151c29b8b5ca9570e44a5254a986ee529e0b586c706b152961ec840ea947152c2a88dd6a9432d84a4fd3371b015226a448b64a93b05ec29f549b8b0e2bfaa4cd4971b0a154c5ae54978a8e15245b25495a8fe524e160866c8283154c944413d828204f41084c198b3a167c2c28c18a92313bc29b548fa91e16742d08af0a91f2dd42cf8afea91b057c0ec548b8a9e35eaa44c54d16b5303e2ce859f0b2e303aa43c22d290b0f6420a54838026006c04a4d158dfa1bec68a548187221d3c97a547f87ba4c82a3ec19d07a20762a3dc22b0b7617a2a3cc3f9033a0842a3bc5b10bd951d60ce83b4a8e72e842c38b92a8e31a0407c84b2a8df0eb4408c811103d50cea198430a73708949cd546d8972131c5634ae1896e4ee4570934101de36fe6e98deb24fa36fa6e9cae31b8212e46e94ae3898a3582570d46d15c22b8c2628adaa8db51b426384cb1b8151b66f584c91b7d0ba611082e90ef64c0440e840ca8d708543b680bb27f950464499410a5e308543da87cb25e105a60ce8168a8d30af41da541d8ef2088ca0e546781ea098c17c546589de14ea3e4c2150f9206da3e3c19307e208543e381b701fa04043e787c1031d1f1e3e387c30f821e6c07f818ea89b1a04a26546385e6081c1b454618f1217aaa2fc219098a4fcaa2ec6fb0e41516e183868c9803300460d85a91b7d30062d0859d180151663aa86d50db64d4c2bd5457808e0242a2ac17b0a79) (ReplayFast.packedGroup 6 0x3ad41a18f918dca3eaa73ac0df0316062479e8043048a1f7c3ee8833103210cc21892ff1cea3d3c8068ebb067a0d14aa58f911fa6404c1ce85a50b460f1a806c50f0a2e4034aa29012a5ff037c0c58189008609143ef88330866145406f818b031254d430d8043048a1f7c41984330f461f5c3c792ff2a22380ca9b86e51d5954461a1954b0a221b947e252ff80b654ec2a284488fe70c1ca2d87f3118506267788f130836544497f954d03121e3c41595491d260d0caa58ee91e1a545470485111189062677895111e264bfcaa68f3d1dee186c0c48e930082552441a87bf0f4a553c78685172a7e09ccaa0863caaa70c3c1838c9aaa833c3474983f907f60ff4aa982710bfe180433687351dda06ccaa08152aaa709cc7868e931e7a3bdc0fd820307fa014c0358e092a76020c0c18ee906823bb40ee8ee303660c1c5e0554f9de2544478992ff2a5b1ccc4f0c6bf0dc7181c33641899de2544478992ff2a9a0624aa58f0c83134bfcaa78f3d1dee186c1fd83f7068654b477488350f4a5454704805b0536111ca81863d2a76020c37184c30ce20ddc1be818901ba278466a830709164b9aa8acf3d1dee53e41399514aa9f3cf477b861b006e3824a9b8ee92a9e0d14776554d9e7a3bdc789861b113222743c788332a923a4caa6952d1e19554632e92f6aa5b3cf477b83fb07fa4a1c11d8343068a3ba4776954f086610c4286847f09163c1c77e8e4f0d4204e432e80a90096184401680532a59553e79e8ef70eb6080c1fd83fd07ee000401e80370892393c704852f00d63b8c13884010c0254b49a98efd0afe3c1c23f85611a61553644e88332a923a4caa5c3fb07fa0d0c39986bf0c0209ac138806b055d552602084332a8f143c28b8f071e1a55163508e0ca5ff3cf477b83fb07fa54fc13992ff1c1201ac13885ff2a871af43365541825604b41988ee4a5ff186c02d850508362314415878f089220b43c888350f4a00dc97f9502aa7f0fec1fb88bb07323ba2a88cf3d1dee3c4c1fd83fd2a0a54dc1ca8e0904d209ac676801b003a17fc3008ee50d760fe41fe82cd1dc208e402d861b083654fc415878f088e1124247852f08e64d3477e8f070cae5442a9fc41b118a0d0ca9ec5151d2554d60219535048954ee02d8084a9af00fc0c1828f29ad400e08080829ceb0b4c71e8e750902400aa9cc6a10272148c9a65537853a53e2a9ac7d90f22540aa99d41f048933b61fc83fb07fa09a4135801d19d954c64198432aa5f029c166552d8bfe186497b848f088d54ae04e80c09137226c12155158dca540aa02c7df106610c297fc54b010938f61fc83fd1c6f19a405982cc9137501431e418b81be3cf410483fb0ec20ff444d818b0a7a4bfc71b937d26fe10e4008804904d238ac7218e031bfe545471e4e378ec23cf4104853d07f60ff421e8011002a013c02482711c0638ac300934d1c6e14c42858da4a80f4a246d9814116d54bfe06f83fb07fa4bfa7d0c6150522501a0c5c89b01be3e840c55529861e0c1c64c552796e65486a908cee9f433cf41fc83fb07fa4df421c843700220054017850504d209c413986010c560cc4a938fa12031549e0fd87530a622d5c2a481851aba3b3428c85eaaa4b2aec550830515b14a2629792890a8e152c5b755238bfe11caa90c36f06ee34da97fc62b04e234be008843899db1804198418b87f6226c3b080df1e7a082429e83fd16d6062c0c2818d25fe33b421e8da500221544697826899db1d8406f8f3d041214f497f8b6b2a1a33b4697c3951b6933b61fd876101be3cf4104853d19da0fdc697875303f61ddca548553100636cc40e88c725ba10246db83c117f14bfe9be8eac9137037c97f8437113610e2a8fc5531bc154763ca883caa371854a03d407048d546601a8246aa1b0fec1fb950caa2b061c70d8f3d1c56186c01c80b70a0a09cc7048615048a1f5c3ef87d90f1e1ef43c8863f0a96112429283410012412c0a94e3d816e38f4a8a851f1c6d54560fd82030a622bd429281daaa27174c07381f2aa1b1aec1cc54fd8f4651460c280849c6304b4a86489b8a0a3cf41fc83fb07fa00440098015005e013c024804d04d209c413985ff0c0218643158331113638c480c8e2b1f433aec77b8f910c2a04b47aac2450fbe1ef4763c18502a138c67188ed71d8e380c749861500b609143eb87df0f1e1e8c2238083091e03ec26a4e3187f20fec19885051c62382470b812d04821f7c3de81531c7b06c42928e3c9c630fe41fd833107fa0b34a2884751c62120c04f94fd0466016c20e83f907f60cc47aa878f0f1a1124097812d0a5e140c7d054fd8a4a3c3244dc3f907fa0b347468e751bfe393ca7e805b08e6091c24787d70f1e226aa88c69b0bf93d563eb94ea9c633b048018f551c623bf47cb841d046e027402d812d28da53aaa7ece8d1c9239d47318e7b1bfe393c72d841d047204b402d80a1048e51b63cb87dea5ff12dc10687651e7a12cc3a981fb0872012402692ff256e51b46b584bd159d51463ad82030a3e14942bd4f3d87f60ff479bc63500ee09c2798c65d25d13ca60488f218036034a74cc0430c2e10d441a87e12591038e0c6808481bf038c74c80df06860d14a898f209e4b074c0b14f1d813e1f7c3d580c29e33127495a4edd8c2a010c2848e55a83e4b22706c7330d7d37e630d84429a23))) (q (q (ReplayFast.packedGroup 6 0x9d47b652d181f600fc06f833706763eac7e68277048a1f6c3fa8f6d250e385c7a4500d807e0e7c7f8812f01be0fe41fd8f6d04ea09143ef87bd25a23d24053900d0c0e0cc400a80d3035a142c0a952d181be3db413a803f048a1f5c3f5823505b61fdc7f380a9084e3db41cf823f0eb60fe410183fb07fa0fdc19d86a3066e3f341988fab1e62197400a84010af618440698c230e6619142da86bea50f0b6c2008310a08b09d413b8f64a07f0dc41be8b14a01b0fe41fe952e9d9b037c12582a486270cf4189839f201a3b34284804301be09ec80cd41f048d4036189804301be09ec12390038fbe20cc7f6c51508650c4e06f827b048639bc3eb87db0fd61f8c3fa90031c4a011470b8f491fda3db406f861d04f60b6c12a831300a603ec0484fed9c2e3d2406f861d04f608d47b6868505b63fb412a87f7023201947f38fe1093a1352801c7d70fc639bc06f861d04f6016412a8e171e7b3d24715c2db1ed9385e1fc83fd0cbe54ba708c56108c933b66768037006239ba676ce25007a37fa422ce5b1c7a39ea3d0c7a7106e118a3cfc84508c51886183830f1631100e96894ea87871a849a6418b87f20ff45e040ffa80a091206fc0df07f60ff40c580ff10c60a84201879f1c560f0c02180371c110f0e1fd83fd0c5609c400d801110c60a841fb83c31dc60d1477684010c421e8407d80d303a6384468e47a187f60ff443182a10c5609c400883451dda0cf47728e090036014c13983f907ee020c3d0881919da385c67c839d05a63b8270bc3fb07fa18ac138801d0022033c708852902c538461fd83fd250e08ec3ad82031e1a11fc77e8f310cba15ec350861099db0fdc0698abb035a074c0af83c91e1a168c55e46219dc61004704820d03f60fdc08f8ced15710f0e30b83fb07fa18ac138805310c609cc15082450fbe1e8c1e180e31c250f0e30b83fb07fa218c13982450fba20643ef88330f460fec1fe862b04e2014c43182730c4202143ee88190fbe20cc1e14621831a0f0e1a283fb07fa218c150833d1c2e18ac138801d0036004471084011c420fe41fe84330a0a058c0d683c3073a18847084ebb99a60ddc6954e2b88060fec1fe886304e60a8479e8fe11de2389401a900d04811e7e20183fb07fa18ac138805310c609cc1508e2b1de2389475a8035030602143cf87d9048138ae1fd83fd10c60a843158271003a014c1398f3d1c56185c02190031c063aec122900d8fbe1e8c0c6953aa007010c30b82450fbe1ef43d18515030e05440968e75010a385a73ac3f907f6390e35183309c570fec1fe8863054209cc79e8ef71c123a4c01b81832a761e843dd8e2b0a2a0542715c12d025e3b941cf8f069a0b027404f8f491c7a3f9a676cee30202393a66cc0432a652f0616b86218cbe0b3230fc7392a2d100e1fd83fd0c5609c400d80530022218c139829f05423cf47748fab1c36185c02182450fbe1e8c041840301f6034c1fd83fd10c60a7c1508e1b1dd2010c1398f3d0c2e09143ef87a3106610cc201861f03a614447e2461f87f60ff4431829f0542386c77480430c2e18ac138805304e63ab4a7e87df0489137e14d8037106a20b43d28791010a0ddc99e44039f623d94733805b20050e863d1953a81ff062c07f8189831218543098ef083133ff430b8f1281ff062c06f8f3d031208cc5e08ffd2032010c67695371c86016c68282450fae1f7c3d18833010a020c2198f8904361e3c3f580df1e7a40640c58ffd2a6e390c02d836b083637f41fc83ed07f60fdc07f81011d1a0b4c16a8f611fba0e8426f8395186630f40b58e2a8743086c6fe83ed0606100c3fb902d0cba4bdc2478447088a17dc30f862102da0adc1d183a125dd137e6fe80df1e7a08241fc83fb0ec20ff41fb8e7519960e747d3839f19020acc29f903f0f1a137c66c4e7587f20fb41fb816b1c56154467f4e2b873a0e841aa87cf900a1f3a682ce4305163e22676cfc719da09cc14794f91c8533b67e380431e7a40641fc83f7048a1f7c3d18ced1c86016ca6b80831dae0cf41a28fa71fba3e24157810108023a3461e82d31a0933b602182450fbe20cc1fd83fd00d609c4300950519d934161ce8f6099db10cc28285111c1a41125e0c0df031606245e086df19da1ae46828e751a0a0fec1fe95351c5601ec8068619055e09aa715cf3d07f60ff4715806b25ff09c4809c5ff0cd934161398291052653e470d4ced81be1b7c1fc83fb07fa54dc1ca826904d633b400d85ff0c320b34809900d0526385c70886bb06860d047018e210a2a0e74682500d80864032809c0df2a6e062c71286b9052639d2806c2450fb21e4499e4f9187ce19b25e0c0df031606245e085051f223f4e0218e549f23062c06f86bd1cea09cc14994f91c4939d606f8f3d03163f8430d823307f60ff412187d70fbe1f643f5878f0f461e4431f863d0ee619b42ff865d0cbe09c47f38f4900a601ac3fb84471c4a19cc24880350fe6020a5e0c0df0316062473a8bc1113e1f841214e7587f60fdc1398291052653e41cc8e1a9783037c0c581891e7a39d47f0861b0c7e18f47c88e25006a2f027c8c0df031654dc7c84bc181be062c0c482430fbe1e8c3eb878f0ee63cf47f0861b00b6020c22384c30ce21fcc5e081471fa52f064f087331fee1cd47e681fb04060ff475a81dd0366144c5e04fd38316) (ReplayFast.packedGroup 6 0x398a3f7d37508691f9613a8244856f0adc1a28e6c856f0d0c021861725921f5c3f581290fbe20cc15b87ff0fca396c71e87e301be1d6c1018e67069609dc3f7831f0d261a6c740935d0afa211632f87fb8e6619b23f7c23d01be002409882571d02186421486a10cbe18423f2c39d057639ec28885091d0e3a0435087d58ad64d723e4c04326750ade28285230a5210d47408e870d3604c423f8321073a2112159c5051ca909461c082b304a214143ff42b384a20e041898e6f05aa3e2c06f8eb505660d2c7d5812d007e3f343e492c90be617d470b8f49073a53ac190824d0ff61fbc15b47c99f9a3e2c75a812d007e14143eb87df0fb221743de879102a605440d98ff72a1a09cc096850501be146c7f8869b09d206142a58e250546062494f8ffc8567037ca02803f05663f34120812d0a0a1f5c3ef81290f7a0c7c0a9869b03663fc428d8ff6856700fc09680df0f92094a128c25105661e5a129c7d50fae09142fa85f1063e1f9412947d58fc604a46ff47c9859e3cf23cbc2d51cdd0ace128838105aa39241898e6305660b4472d42b3825a37cc30b80430836145415983411ccd0ace06f823507f20fb41fd83fd07ee0d2c13b8ccd190a335c12283a505b60b8c15983e507ce1f7c3cb8bcf19e6018410b93f70f362072275c21728450ad609882b4878f185c18dc04325910ad634d84ea84a30e041288fcd1d62010c30b900301be091413a8f6884a30e0418980df056a39bc7318e490086185c09692c90fae1f7c3ee87d90fc204a43de88190f220d1c12883210bf21a4c18d86df0de63a3413d933c8637383435f8e870e3206cc1e34251825a094428a815284a30e7472d812d08360fec1fe83f703660efc1dd8e870e663384651831b01be08d41fc83fd04a2093c3ea878d0ca2026c16642b587020c4c15a8eb51f160d1c3e48e171e920e747b6812d01be0fe41fe827505b653ac61087d7072a04a46a386be8f933ad406f83f903f6080c1fe8e170e663d247fb81dd073a06cc7158bba856b010c30b92c90fbe20cc15a8fed1d4d0ad6021861725921f5c09487eb0ffe145474e839d0f920adc15a85fb001a0c823e4c7c901bd1ffe30b8fd28f930b6c750438186263bc472783810f921ffc74983431dd11ffe7768ee50ffe06b4020812d0a2a054c3dc87bb025220c470b8ee1073a0c8453dc5f5086521960228bd88fff14543ff480b8eee10323ffceed01be0fe41fe8e171dc20e743ff869b1e0e3b8c16d8c911776146c0d98f0c8fff3bb40968e171dc20e7402083210ffe1fec40087bd0fde202c0a982bb1e0e06cc77e8f0d0ad63cc2405ceed10ce13ac405855f0e663cc478685611df9202e06f83f907fa0fdc70b8ee11dc60e7416d8c9517760f0464647c985aa393a1c0ce4f0f922c5453d85051dca037c1a5836b07f20fec1fb8eed068e0e0478381390d42140440588651dc1202e025875b040638f4792857c8703037c1a5869b02620c7c3fc880b1dc609f42008380962b0d14a9e4ae98c0e1afa53dc6df0a0a29ecaa38e9294f73b9470b8ee101be0d2c1fc83fb07ee0d1477688659dc60e742008cca8f933b9406f834b1c9e1d6c10187c90bea29ec5748b151d26380c7568f070a5204c4786857b063e3cc43ff8efd10ca15842754b15825a01040a89319063d2ba670b8ee101be0d2c1fc83fb07ee0df45748cca94f7385c7708a7b15d30e7416a8eec94f70fe41fd8cd10d7633323e4cee501be0d2c1fc83fb07ee326c74987c914f6335c666837d19e20d1435c8eed077a33ca53dcee519363a4c3e480df06961d4c0fd83fb0a4614a478385eb0d3604c418f87ff10ca13a42a48ce48f933a4c06f834b0f9204c47018f068f933a4c06f834b0f923ab429185291e0e3c3434d8485063e4d7c21647c99d26037c1a58e4f1e064a1c73a90451e0e00dc34d831f0ffe21942758ead07f20fec1fb815f162a2c9c5948a7b15d2065c1dd87c8a50f0dac06f824b07f6046477182a504fa2c0a822c0df069639d4783869b063e54c43ff4ead87f62cba73ac0df0696380e1fd8523165d326e64d8e4e962b0fec1fe83f716522c541818a7a9bff094c2fc831e9937051c1cfc36b05aa0d1a189c3f907f60e7c1898ef11c9e3c1c19e86a3066e0cec74983311dd23bb42878015003a385c7708dff1dc6037c1fc83fd07ee0b6c2008c8d19362ef41df86bd194537fe7768e171dc2033c7748e9301be0ff41fb8dff1dc60b6c2008b189bff060c0488e0899f71f8c12a4313873e037c18986171fe20cdc19e8fab1d6a09dc01f8e7529d61f7c3de89ef8a1633ea189c39f01be0fe41fd833d0626010c4f78e031d023924097850f0d460cdc1988e67002a007413b82450fbe1ef40a88183012237fa701ce03208a0cdc75650458a2a3362794c0451e513efe00a802301a53ab682280de9c073ab416a80df04ee010c75882450fba20341fc83fb0d460cc400a801d1d4210047df86df070606340488e029f7f0dac06f824b07f60fdc45d8091054927be189833d1f7e27bc72480df04ee03ec021833b048a3ac43ed87f51d424a1c74ece171d3927be7df83130a2a39d406f804304ee27bc1224e75825639d2806c3bf19953efe189833d201a3ab4021839f066e3efc28795329d5b0cdc756500d81be09d419b8f6486270cf41898ffd1cde3ad4968900ca80b)) (q (ReplayFast.packedGroup 6 0x158450e8507181528767628ed5208a3b442b084830eb2351c2ea85d70b3636e2210c2b308423b54762809f09061414598885d1d2e185401d8a1d0fbe1eac41980c3086a06d475c8eb30a3e0cec76884931d552cc63eb8e97143b185412444938ac20ad2210c2b30a0a14ac29184931662027411b8a1d207a40ac7fd84210cae184c01e8481086a20ac41a885d067a3e94098869b09d2003c2fe853100a62e6e30c9315202d287615985050a56148c2498b31013a08dc50e90251fd6184c01e848b086a20ac41a885d173617ec6fd833d1f3537ee2919025084214142ec85db026213a4007853100a6114c8034b9b90ba108404e8237067a3e6c098869b09d2003c2fe853100a6186498a9006943b195c5cd8ff50ac228725cdc6570906184c01e8435105620d441b87e11c223c2c4478f8296633d347ac8f5d1ebe184c01e8561172a20ac42e82b5067a3d1250ece1110921e5415a833d1f1d124e291852b0a0a0acc2498ef51e223c2c7808613007a2e042b1c5611056217415a833d1dcd124e15982d10a0a14ac29180b70bb207f410285d703be124c7fa8feb1ff63f442b081b518221aec59844938076185472a42b3a7ca400478b861709263a4401e82b3275d13ee2eb85db25d5124e9f29001275e13ec2ea85d70bb63ea482485291db6061472392eb205e124c23c935d2071124e9d78fa920923f7c5cd90fb0bb6175c975902f0b7e4f9480085291db6010428d90430a0a13ec6fd85d90b964f2c6d88db7143a367c415856309252e6e9d78fa9209213ec2948edb030a391c28d8b9a9fbf3ea48248fcb8baa175c39985c49f534f948009397279620d43f08fa91e2e010c9ff4fa989f64e5c9e588350f7e16049f29001275e14142ec85d71db614b4020818708524c247e58fa9025a0d047ef81b302a54ffe9f290010c2e4ebc105875103fa1d7c1a2833d06861aec1228fcb08260d9413988baa7974f9480093af0a0a4f2c2175397a7ca400423f9396a7cb4ebc27d852b1db60614a7f8e46a7c317542ec85532945400e55a85d503fa08142eb937d20054ebe9d7900127c24df476d53e1a75e400427d81850876391a9d7d045208614249d753cb80863c5a223c0650c46111a249c6fb0ede152410f885d084204bc0bf84e916f61a543e888910e92124ca6353af89f617542ec93ad9ae615246bb535d8232134a98cd31909a505062ea85d902811e4e3ca8792828305046d952878baa17642eb854b2a3d42de0369314a03b147c8224e6d8bb2176c7814b9b8bb2176c5cd9042982f17542eb90b6973714c4781901c8b831ccc2ea85d70a5217025cac48108692e4605b8b7d8baa07f410285d70b863c340ec4b318baa175c60a8547182d2bde29084fc90531d443af86f689f72cc438c84fb0baa175c2e085c50a0a06b457b85250a52146c8008edb20860104414812f26b92bde2eb84fb0baa2cc438c85c1250e3cf481786bb15e717542eb8af308ba2bda579c5d50bb62bca5bdc0e101ca1e32598c5d70bb63cf48178b31172a2df422e8b7496631ccc27d4af396f2151c5bd44fba09217542eb84fb15e62cc40fe820517220d0c0ee4b9186822cc25c4d3e10e392e0e2ec85d71fe12e06245843495ef2e442a38b9295e32be45788af689f72cc482481fd040a1cd41a181dd09f52bc62c28af0969b0d941b3832704c21842598d0490baa175c59884fb15e739b45798b910b422e52579c5890b2a2e6a27dc5d50bae1af435984fb2086141c5c08b830b122bca598cfcb209207f410285d71662077c0ee815f09fa410c798902f0a0e15845c04b31841617543af85d707d20cec1ed836517122e445988b4d172a0dc42cc8b930d762e025c4c5d50bae2e245cd8b4f166616341b88b830d762e625c4c5870b062d5459c8b8906e21aeca3953979e7a40ba87dc5d90bae17546f085db1b9636cc97590faa70f16146d2535f88ba3692964d2c90bc14d76995814ea677155c435882ca633083c0fe94ff26fe047a94fd29f08194b463bc84cb263a4b269c3868ea53f4e5c41152878bb617645bb85d717163cf45b590fb88ba40ba7e9d4d5011139ae36f85d50bb2154ca4f4e619d2243ec73086e5068639aa776c2db04a9398687d92871cc23a443098eed113a20cc7e98432a50f141428484fd1d0939867308e90a1f73a4472680410c26145421988350fc20c6c72950b78e66170227ec5d90bae13f2822c6a109f5400e0ec85c289fb04e427e4ff188524c22730ce53051a39827f6c349063d39e673c84591cb13f4e0218e529e7b175c2ed8f258cba11ba786c5d50bae3c1e39c85c09e0701b42294eed8c2617642ed95031cf2116494f8e589dcb16a426480bb042a1db41e0830f2796508a770c71503520ed2758c3c1077e2cea756c5f108653a9e3b886fb27c93a769ff90b69d27423c87d848121f13a0611d82a69cf701dc9d74e7587a64d42736caf729362be2731c51f0875396e3098e498dca0a1431f4e2b83ea4eb270bc06504a919d612a82570cea1b1ca294e11813e120c7084e038c5211526ffc4e9001211226a3c4dd0b02351a6f9c7090aed351e2bb85610906369a679c1af257e4b22678c65d08e533363348474993717040cf85c8992b067c2bf4c9185265462642c61b00b6111a5ecc35d04dd2f3e36d949c9653006c2394b15858606941d742b7856e) (q (ReplayFast.packedGroup 6 0x2fa22e0c4fb1e6617642eb8ab51e7e398c79d85310ac235fa2ccc2bd2685110628584410a0a411428a8ff48883137c2204465907e1f7a220c505208a144c285903c8417082c2ec85db08c9082e31b82570b32082c3fe8293088200d430a8f54888304bc096844110661aa43a844d38c2a14545cd420b9cda17e47eb8efb0caa402c10585ff0bae176c31b84d301f604642e08f75017e00e422387df0f5611bca7f82d1200e3f947a984812a55134e7368655201617542ed84d28bf339b477d8655201617542ed85f926ba170232ace6d1df639b47ba8685085a1854146889a8bf3082c30086370c2a02fc220803f19e6166628290450a1620ca220c5d90bae04ac09785031065082e85b8efb04161d4431b8441067a305a220c20b0ea22e0c41984410caa00fc1488615048a1f7c3de8563825e27ba107c50f1729082e85b8f2f00d61d8c107820b0ebe0c5c2b1836504e24ab42cc814705a20d1a2ccc637017e0b4c2e04563a16e3cbc2b18efb0b323cbc14e806b0bb2175c30a803f1eea0a3412287d7025217e4349869b1066140c00a80948b333cbc31b8599182d1d462ec85db172517e61a4835d1f2a04b418f44419cda3cbc14e806b17b110b622087510c3618742f885f90c3217642eb842d106610a498484fd208a147c3508b311432140c020812b003a10cc61c9315105606147978e2f1f2a04a46974151807e0542216c84b09ba11043a8861b0c3a17c42fc8619041608141a18337068210b45988145007e04bc5c781510f721eec09487dd048a0a4c3fe8e6d1e5e3e54697cfed0ac52e3e01f84230ec6083c0c287fd1cda01247978fd704760a7403593bd19e600b42e080a72559212e50c8edd0859110630d861d0a0a411422088330a122862220c5050c36187431b90451066142c28380bf08822ad42e047518c36187431b8751017e17045c788331096141c2848441156a2862425c61d0c36195431b8751085a0a4460b80bf0b82012c2f88b9b109628625cdc04320312e3e31b875109fa305a3a8c61d0c361954372875f0c6e1d4437b85d90bae176c0c38933171e04bc096883326122e4e7ca84591e3d2e3e30d861d0caa061c3af86370ea21bdc37285d5173217645c785410bae2e4c2f88c3914324a242c284df088120ce2ec85db1e7611648084829852209123fec5d90bb638bc22c8e0e8cab17642ed8fb508b23c8a2e0c5d90bb639e22b1c29d26b110b62ec85db0ca9095e60b80bf0566175c27e82571e16394c798937d0b823c0477a8f110c2611fc286856308591fe63d2884084af095c60b83431051095e4198b9b1a5e305c159937d0c2a13f450c8ff51e5a0d0c7d7833d1f1e1a6c098834b063e1fe43fe92a50fba095c00082449737305c27e883317364df47fa4b9b8bb6176422c88331a8e305c05f8b9b26fa3ebc9be8fe50bae3cc47f582b30b823fec2b085d90bae1b942988de2906734bc1598615182e13f405f85d7008639841228f310fbe20cc21884330b82142481e847f2049351e1a18c1689fb148c27e4d2f982e0acc146829106863d9a60bc0bf0566393474b861526fe3ae40218c17106a1f844478ea4982f175c7988ec5086210cc23f8505182e3b525cdd37d1ce52e4628d904496fb50c421847d380b249ca361c8350f5a54aa05fcf3d017d111e01d888e8843124422340bf8842170405f46758c3a016414382548cab187430d84659dbe116477d416f890210c205fc4211d8a02fc05b8b7d02de3ae424085d90a363b442988d5882df11940b744df8baa175c2928f07200511962ea85db263105be765847d092217542ec85db1b3e368c2988ed10a8214646ce40bf9d7e02fc75c85d90bb634bc22940bf88422e442108733084202dc2ea81fd040a175c05f81d90b8902fe7628481007a0acc3098505086a20b43c888350f5a20ac41b88331d7e10840b785db0bb2116474d8235013e107c5988df50baa172c2eb84650fa6118c37f84df0b8a18fc31e81ad0ee619c405f84c3105a1e4441587e30c7e1b0c44a885709360394073825489bf09ec74b44658cae0b4474f416f813e160405b82b30baa07f410285d70bb63f2c0d681d907722e6c75c8613007a12040b785050b7e10d46dc8da11b7620ac41a88370f5a119405f86550982088c9dd416f9d7e07f410280b71f9607645cd8eb905661d443af816f1c0e01b498a86010e6e1afc1a086f682df120401e86130bb6176475f84591d3608d404f841f166237d42e5828700b210c4415882d208a1f8c41b878d0f223b4412b846502de04c431f863d09be19543b98674973714947864b318bb2176c30e861b1d36116475f485990b2126250ec5fb0bee37fa50cc5d90bb6187430d8f2d08b23f923acc28d1ee11666023829d09c701ac04a44e18bb2175c2ed8de31b9e11746da44418bb2176c30e861b1e7e116480b4421884228749be8e110b323fec240803d0566184c822903d013e107c2ec85d70bb61d646d28da71b3a286421a84e109c6117c415878d0bfa014c2208b9a8eb34114284903c8b3338442cc8511090602dc6fd45998906411405b87590baa07f410285d71fea15846a38db90b32166c6dd8b3117f5384682280b7204a40ac7f5848b0a1a37ee2ea81fd040a175c6d38da90b0e16246d78bf716631cd40ef4a1da08a02dc0fe82050bae3b5476281db1da2) (ReplayFast.packedGroup 6 0x83a5cdc613173505be01e816e972b00fc71847f38ce61fca5c9c6132a692e46261941c971f0864a604b8b899251aa5c1c77b27892e0611093ce96f718942ed4b75807609125b7c03f04892db601e8b949663184c9bc4af78c3a396a57ac03d17012bce1fa951295e3154ca4542e9861e0ba2533c0e72815295e1ea93ee943b065c9ee4a1984424fd2416c617105913f60bb84fc93fb0efca65416987ae05a24f7c22b28ed249610b93f6924708aca1548cb84324fca462c781118d226e20d88c48fef08dc3fb487986ea1b1c93a484b8efa21e2419c52329f520b60218430905307d410081248ffb52dc144829720cd1fe62b584748f77184c02188288ebf1b6ca2a47598c4a189c3b347518d8e0d5a391c3d50dff0af477046e1814e028c95646a38ef21c8ca2f46998046005408d81cd01a51a560cf857a8d2708ac2f4463b8c06191a2fec1ff03ee076a2fcc66108ed176e32c86108baf18b422a456180e2084227ec25f06cd13ee26384cb1abd138614a829b2979137e1c4839504d50ade15b8e6e8937037c13c82751c25117e2ed80ef0421112649189250c21110610b8221043a29da21fca570a92299a216c5cd0ba2379a20ed28d17324a342a28de684af19a405985b708e9082e33c861083fb1d5c3f441818efa232a0a9c0dd098619c424d414f846251820a0c6a30d7d02fe058857308e902062eb9446809b1c2c19183d3076607fc1b04039842e4fe2005c00b203a02fc01c84df207900e605f820b009a002c21686370a6217640fe820509be4df460b81db010200e4a7f8e41030a2bd2040cc170bb253fc720818516d500e6745803901760204a7f8e408103016c0c284490ff2020205fc20b009a002c2ea85d903fa08142eb8581017e14c49be81db0282053c6d985931bc1053e2ec85d70b3e16246d841418baa17642eb8bf91822161460940bf8b020134005901d03fa081431b8e85017e051c0ed81b10baa175ca7f85f91c75013600594ff0c6e002c80e820b156a4df40a081530302305c026843d0baa175c71d8185029e2db49448b6f0d6e161c5ba414f8c6e002c105901d156a4df460b81531c7600cc0c28141030213ec8128af30dbe3c2c0a786152691060660b85d50bb2175ca7f81811c75054e80e8ab526fa050460b804d087a13ec29894ff0baa17642eb81531c6606060c28b6b171616145c641538baa17642eb85611bc236c45c5859d250e379435b84e08283305c27d85d90bae176c81e902b0a6253fc720818516d62e2c22e8b76801718dc005825680c714c4a80400b89fa184c2208041086620d43f0800b00c62e0c0a0812f1e16091c14883371f85050622086131871018e00584fd0882184c61c812b00c604bc0968fa280c717642eb86a10a05002e031815300d613f4220820b0c260104219882d0f2217642eb800b0d42140c00a8e6b012a09cca81405f80d60242005c4fd0882082c3098041086620b43c8800b0a9614c40a79502801710fc031815300d613f4220820b0baa17646c081470c260104219882d0f220604415878f085a110c224805f0d2614b4005841d0bb2175c2a995030c7609cc33884bf0ef21784442888710a2228424c80951afe01142ea85d903fa08142eb845f08ba17f437f81410d6e36dc2e2932d07720762349c613085a17542ec85d727c237546eb863b097e1de433885e1110a21449af84988b830c34086443f89fa11041058613008210cc4168791106221b40a385d90bae160429693e12a0610fc2aa93871ba910fe1058531029d054e27e84410c26010421988350f7e051c2ea85d90b8210fc2c081530a5a4eb20a9c5d70d421764281812b030e061470f815303660d04711443f8b8210fc5c881851c8110fe2e0820b09fa11043098041086620b43c8882b10ba1e3c2ea85d9030a38ec298812f1b02087c21f842d0b961d7ca5681850a9218ec71d8df1088613a433884bf0ef21a5434c88932891170622085d50bb22d745ad8b610d76525a27ec20b0baa17642eb84fd08821704714818516ba2d6c5af8b610a62525c7fa86b717222d9c2c38ffa8b8313f42ec85d70d263fd435085031dea04ac00a84410c2a00fc2e0806300d6061c7d7829d01291a4e27e812f1dea00fc30a820b0a6211042ec8d730d76361473585c18eb2541a27ec63704ad125601f92bf0489053e785828d1f05018e10585d90c6e018c796814f08821704707818516b62d74298851f1e75053e2ec85d70bb602fc60b8e5915ee13ec79d8f330a62359c6bf845d1ab1018e105842d0c6e184c3498063182e3b7c119814f09fa3cea0a7c41d0a621424219882b0f1e217450e85fd0d360cf478f40638d26184c1058df7083a10b42ea85d90b96176c2208433105620d4418882d0f1e21743df886d0f221d4479f87fd17223cec29884e909ce27f46b38d8108921a5437f8b7b00c61eec0a7855b0dc2065410c81f30f36225444284950bc11ff62ec85d7025e04b479d8ff11e3d1eee105842d0baa17642ed8e6b0c761eec6b38d81097e134479a47bb8a622e4479d47518baa17642eb87511afe36042c28d588ea3082c30984410baa17642eb85311e7610a498490451e3e04b461c86bb266d1a4e0218ede8cab000421945f9830a2bc22e0c0490b82149421e45c18416051c2ec81fd040a3cfc2e08e631cb2076c79d81b10a62))))) (q (q (q (ReplayFast.packedGroup 6 0x464a2a87330bd94d461f382d726be20a4a2f9350a8c73b147194b15879e0c8c58a546185620b5a6fdc19d1bf60eca762c74f1da23b12a2fc23f05860ca494854558cb219b2752c7650ec604ec75253f99e02508a9b1c7650ec6507499b93629bcf0b0c6f353f5845e03bc2678124a66f02bca0e52eb9c763b1676292e50aa64fd2762d3f91c664fe497593371d89514e2a98a04a89308fc09f9290933329b44f483051331511e302860b0d05510e3bb8408a6bf1094a214f3f8272058a660c6590eca1d3c660931b045a0b546d88e0308be4d7a660c6590e9e1d7479f9391271e133c81286830cda18b42d785b91e02330279fcfdf0eba4f947d492e51c5e3cfc09193db2022031c29e853b055201dc279823b00593cfe7ef875d288e380c29e862d09463cfaa23c75d019a031c26882a9094608ec9f0435582d60d525e8c3bd17a14e1e9c38d1c89eb13d42bf5443884e3fec07784aea8770e743f854378eea1ddc6a644f58afa13d42e4543380b64b5601a92d4a5a700d49698240a75f01cc94953979a52365c1be8b6299834e5c9d79379283e365c2a28cc0a863089410c821f15d950b627e94b4a85714f49f254238aa2152c6b9541f96b62d742a18b64a83b198c166541388be1342a05c75f27c9501611380cf023d4ffe9c884d0a7fb18b42284e0383ee380a9fcd3f91739351615482af070e4a4a660cd45060a33029fccb53060a2c8a9fbd3c517a94fd65a283051635324e1828c92a7e72d841be8d92a7df4f849f2d49929414f867d494aea02307dc8084bdb969e084c5ed53dd8aa6349a9afc6831fbe4d7a9e7d3371a554b9669392e51b214f2e3bb877b1b2d4f165f793bd860a2efa9d7d3790a864eb66bc8305194d4e5e6918d2b0a8634829c3cd5f060a32929bccd83060a32a29b0c62526bf18bc154535d99620c146cb5337860a32c298cc5a90b2a36e27fdc6031ff54a4e3b287570ec61d3c94953158cc211ca984c0ef09a14bae6f58d4f060a331a972c30519594afe05280a304214a8e0388454a5274d5c138528d83ea50b2944c3231cea4a1e0ff836495e32bc46c952798046058a93ac201076d49ce1e59326a01707dc80551afa5261c8287dc16506d142de1c88410a0db0f749934df187a20cac6f849a586d60a92489c91306ee2692824c23d047608fca3150458726105a821c857104940f6836828b227138463168e10a0731894325502f803e1152815c23b0549409630086070d0540761ed932690eb174c50e870310e940660fb853aa02f0d941b1817704d940461038126a017081c092500783ea1052801c5a7037140060ff80989ff718243414ff5833a0f447f8c32307653fb611d823f06c53faea7a86fd077e22e438f487590ea225a7f2c6250c913f7e3128646841719f41054fd786560eca7e9c23129653f461e883b29f97067473a4fb5870e09647da4fc38096058a7dac32706c53ebe29d853702f211527d4c429084a14da454c38b286e09644544fa587224bd27d1c39107ba10427cdc32706c93e5602280948acf1c0c0cb85669f1f08f411d8de489e313c429b47fd8ffa0a54a5b4f83877a1c82780c53d1e0214da63ecc7b0aa631f27baca1d1ee3504c5334f678afe07fc29f47cd8df606540dcc71f0f9a06e27afc45d24b13d765ab84b916b13d662a98c689eab154c6584f538aa632f27a6c17b04e13d16146827520dd125609784949e7f38446ce82a89e7b3cf48c48275235d22c69de88b09e7b0a3414091389e770a6413f828b22753cd62a98ca09e67052c0de45b78b6e4ec2797cad70aa62a02796c17b06d13c8e9b085e09e3f0964153483f907e385a78bc1f50af53c466cb8f0d8aa235e2785c47f21ad3c1e113845e9e0305d42804efb870e0a9a76fcedf05320a348324ef582d61d42773c553160d3b7e8c4828b21193b762cf8dc090971df4972884a9db734ac693855316893b562d7857c9da30e446ff4ecb8c36546a21ac04308693b162a98d2a9d7f133c9c74eb9806a3f4a759c38704e13aae11794e29d4b04fc1084e9f8c46112a703ce0704893a6e01a8c9100b64b4a74bc17b06cd3a461c884169d17010c1224cfb99f61f5a742c01d012103fe02180fe9c0f381c3eb4e178c46385a73cc217078222d2714c11f1c52048a739c03b2a561ea63d4824483cb0654a21945c837f08bca7041bd837a07940df4e6b896e4ada731cb571a3a0df46b04e619a52339c1b78b629cb70a5c13e913a9cb30a5413e905c9cab16b40a74e0f9c1e2d8a6efcd831b2215245b14b85970a2e746ef854f1bd5394e2a48d829c9b06a41db4e4780ee09b2720d05d0502419a71dcb631c67365c707c5531b21376e3bb821d1c1d2e166ed8b970a9a2e126edc5530aa2376a718c5531b2d38be57894889c5308bc2684e238e9e1d7437b4e1f8d8e05ac9774255a546095241fc7e7107e4b6a708c4a300ee11526dbc0131b6d383ea5494f30811381e3f587f69c07081c08f4dff845a4bd2281c13d0a0537ee19a81d89bef01b47014df58726193a6f8c19d0765379e1d9813b2521379607682f28d0f222c45386869bc70bbc3414db7803602426d8c1f50402047a6d0c22703b1367e24f92f69b3b01b422a4d47844e047a31ec3070c7934be11d927899e7184ca194c17a9da50ea608d33929cd2f6618393fc856f0c4c15b420f8082) (ReplayFast.packedGroup 6 0x4b4c5ce46878ef21a1c2f04de38c5e378a9b5c8ad29e54cd696993a29227244c6af52d3915a16f27a2d36b19e13cee11683dd269d390679d8f451c8137362a48dcca0ff0a2c969498386020c2c4c1506f961631a41be8c46a0d30a3c8345067825e143c61c482d878e4f7c416505da93241bc833905d050a4182837d07f052209dc837507fa66a41faa4cd49905360a0c147913aa9335264898828722d552661498279233d51ae317826ca66b09ec8354d4d8c3a09eca8d4c9d8096147479f499798ee41e44cb905e98ef31dc99a912e98ef0a4c13c919693cf41e4148905e932f0a4c13d9068930b0c0458c497f9a9a0c0464e496f98ee0c14615496392c625bc4f38301130925be18582fd132d258e4bf8963060a25baa2fc75d26bd2cb635e8b2d0d722bc2a29cc25188a0c1462e543198a2317425d8c52a847153c690541f9b0215145b04ed187763b426fdcdfb1ab94fbe4f88a05098a282a964c77925914f3e68e837916ad4d861cc83331e594d7e9f78a0f28a624529a8c4b91ad94cde62f8c5b0aa62c2296cc5b90bd93a9662f8c550a9a316a354c23f1d49050e3548142a357185c7394ffb80b601648d546838d06365a5edd4e117b53c366948d1d098a349a6d3c5891b4d2cd659a8d969da3064c2754bdba8622f6a59ac37106fa2cd2571cae31b2d3aaea0f94231af615146c24e2f8d7a2bc26fdd27d1b21379e5f680391a113516112821d125127ae10e821715dd176e2ed89ea999f333c1b78b3e95e338bc5788b60998326c451c8955144a273452e86c70b2621d25cec77b081903fe30b80fe965b1d3c9e74913897e35523b1c37106fa2cb22edceab06fa244a0dfc1bf1f1e19fc35e85db0d721d745088fa92846245a341cf0d16c516f63bd868c87d328442a98a06837f1ae434180cf1bce0fa416b8227037e12dc3a78ed10eae33046a2808b25263f7c153836b1bf61d8c99b928b291a16042de8af129fa06045b046838d720f9c0df874f1da233046a2808d023252cc34184d10946379c5ce8eda9bcf0f9c16b94b3295a528c013941c973b3f7c3ae9499173a009c9f7468387ce06fc6a2811905ae52cc08e808d011619643ab875d099e1af48128ffb0d06175c95a935f28be4b646f38ed5283a008c780817c9a8b19643ae93610d06133c2518fdf1a8a004400d801f27dd06fe32c81bf07d24d0406780e902460b5c9a882cc837f1ae40df536393d2154c488535f8eba0e1c7f694a2837f4d7c3a78ed1037e3b6a9afccc126be1d3c7688fdf2a1a4d8ca3594991d02528aa35d4e10cde0dac5ce946b0efa4b8441188a72a0e1a3425f84c51aa951ae5cb877b081a208c453868d24fa35725cec36b29c219bca35877d25c2208c5ce88a729ce541e33794e106d64b84a838b9ca8d72814359820aa6c70f9c117946b05ae402c9a89362aa1b4f6c3ae8d4505524a349b0801b003e097c03b9377045e4fbaa73c68d098a539aa83c55316c553f65788e2f169d53ee1be837112112e5e7198b96a9e71dec3444edd8ef61a2445693a2969b0e1c7f68b4c824307dc1038120973b208c4538b9d1b261df476e8ae30d193b7676e8c1c973b20944468d930efa17845718e331739539e2a98b56a9c7154c577525da4ba121423d924aa4bb497423c9250a9c350c410e821715f1535e15e819d07aa0ed20dcc6fd032606e2195c3e7057a0cac84254d5816e0b5aa65c119271d176e35985daa5af232c96b93e8a98351942e24cd196820dbc66844f5834613d24f5c9eb12651d8e3b287630cc60b3499b80ab04214e4e1119392a97b16c49c653938176167c9c954b3847a0b5aa57c4c1268952b61c39286a87350e444254a38eca1d5c3b1874f0d66176c5bd93571df54ec60af81e08e77169c39d51afa35e4fa2643c1f70bd52a6e6438a9a9a8716c49d84cbf808a034a56ec5a91a392af6aa98abd1a852a2610e821315112af61818cbe95472af456e8305154552861e783b4a93f154c467549d855e0a9c0358aaea9330abc153806b25254ebe450871a990f52641878c869d4b3a9401653778eca1d8c9d7937704e1050e0a18500a933526466e4abf8e9e2afca4dc3d9216d4a1e3ab875d079e3a7e191928707652ace0328e9e955f01140484a9b955e2a6c5595499860e3202a45c8f5060a237a643c303190d2a6e1828a9a80f3113c03c4adf99760c0c69a4abfa8ee330453ccab914f22b42542cabf150a0c3ca4c4abf957e2b7aa3bd48b28ed2a166a68303198929e61828a9e8c432a143108a7d060a29e2a4cc30719392a165a88a8506062c82a4bca7f16c60c1c58d4abf95520c1455f4af19c5e2bc42a88d76a9170c3c1838c96a913005c01280d29e4300447905477995e0c0c694547387ca0b5aa31c3e502aa07627b3c7570eba3d9a9fccf5d16c13b1659d8371164d3aae4898371121527ae4f5836f137133067ef86591d8a330475586830c5e3bea9e7c733272133067628cc128d6330432c93f50d06511c7fd90250116175c117808d0eae1d3c3ae945507ce0b5ca2f92d9256a379c76a941d00464e440be85b91e013b169e78ec516c54f3ea3186590e9e4f3c788947327214f3ea318cc1011651ac9fa90250bae19643a7875d279e4e4433685b90b5e4fe29e7c74f1da24f3aa39c5b90cd9517e046808b0eae0b5c9b192d928be0ecaa35c22f0e9e)) (q (ReplayFast.packedGroup 6 0x12a63aa8533095115d610682070b9612dc3b38575084a11342e68a050e1915d629f8575095912ae01282070eba12ac29e46d38b4e4f0439d40258b9e173425b86d3004a1d744c986a10a7607dc95b8d8893271d747d489930415009636985cb096e1fa425995cf089a00924c9c5cf14010096213802491c3109cad046d38a0a172c2e684b72b8e1fa4259842708d2113421b86d32b9e1844626823b05f623847a58f2b1426264c16d8f6e9427179c2b590191c1923863a081e90b9a12dc2428a050bde179c9c793b50b5e261c4eb88e11286284c18195a2ab9f55d435095d08da712dc259844d0fd211a421385cb0b9a573c4f886110da6574634e82090a75573e21386a10ad618442f38a22ab8f12dcae786a10eba3ea433c867d2b8e1842ae7c75d2b8a14ec25381fcab8f12dcae385e70b5e5152369c70d0ece1fa436984690c2157366be874103da1cf41e093c129d1572e3008605089a57220d1c1a3005913de27b86d31f5d572610584ad096611a410395790c2107f60ff820703fa15faae3c5cd140912a610084a90afd571629c8537040e1d742595019aaaa1b3c80c55c3a7c61022ae0d5170fd1009632e8024ab7f50842044025804a1842adec5cf0ba235faab2c7812ac956ee2e78d751b1a15445af55b99b1656e46ad55b78ba6173cadb8d691ab603bcadcc4c9159956de2e78d8aab6b173c2e68d88ab6753fc09155b1840e14fa9eac1a927a91c467b384ac8e1b1c343888610ab5f03bc259443d809e10f2a8ed51d088956b62e885cd1b0156ae7ef86470c5212caad4c0b108e9569e00b802902c549e600992789b9f174c2e885cd1b9e372cad2c7850bcd21c63f08870ab470f049f355a18cba1842421c03d08c2210c218559f8ba6173c050865708cd56763c085e6ab3700740b155998b621a4a230c5d30b9e11823eac51d0fa9565e13980feab2b4dd42195593815200b2ac8c5d10b9a061428585572b122174434558f90da20f26fcc5d30ba237e2ac6c86d0aad118604f8460ab1706c42d555898b9e174409784e690fb118441b887cab0f04e4016558580b61112ac1c783082114362868e988fcb185c3f240318062020aac0c7790bc1212e112884aaaff0fec3688766aafb1b043ae835904960be2666c0b3199955ee03b957aa4f749ec138557b8c6a1152abcc6d70a7951060c993e90d4f5104a7446a58d4e1a943b355778da61d9c353853e8a33146421b485b96ae2b1403f8c50905f216c41755758d3e1a743b3557382aa056c9b455719bd20ef4689538381ce4e0a365c6cd0d961842ab7c673118555b63358610aad70e5415755698f0e0e4c98f55678ce2130c3464dff844237fa97ac22f0f124bd2ab2c5b90bcd518e110807f061237fea66810c98970c3c5ce4c2d8f0e37fa55ec2271b421ce40ed4025804a11d254cc0ef2681022605b8250810f1b3c29e4001811200040434a91952230b454c830318952a8e55e8aa2a32f518c8cb8291050a44baab1c671278555863188766a8ef1d643234a93aab2193a53cd47714f12a46549830f060a2a42549cc23060e2a4a9fece7b05f21a049fe555f8f0a17aaaaed4ed005a4da403582f8a33f09d4144919eaab708ec17d52bd84424cd2085d4cd0215053601f8245257a0532aacc2a50c56191aaabc6010c8d40be302902eaa7f18049514e439c860d1a049c09300ce01b42595463a3c654fc8a3446f83f208040678da128c6056ca6942b38cca11ba005c00b056555563c292b6a7871dec9e18406aaa718a4325546d846609e402c8bb5a8da09025d1cba3176a0c145d4554f825e04b490f554d877a2e9aaa5cc9b1b421722aa4c1b1036a43daaa3c3d9264d54be61f8bab07763112a58c0b31c6e52c40164b3386f20db4599546b9752313c1df8c3c92ff0bbca35496f92fe25ba901cd951a4e0f045f650b9a3f242e4240920282df184c0b74b8b860e2e2aa70c2c329c1378e3318de2993b074c64e52d98f024b62544c21b151150de3b994369dab1c2476a4fa38f063e8a7cdc6d51f353ed636a8fb49deb0ddc77a4df18e1e37c22dbc7090b6d3a5e36d8e969c8f18d47234d9f8cc2367a954c425255121662e9885882cf05ac0b34d7b808a02540368069285510766bd952f0839465e8cb827722a9551625185d6aa8336446c5858917dd54fe13d918e984f0c2c1828c26aa6b54ec6e0506fa0de54fca9a8d36aa7f0dec1bf8b46aa7b08bc2f646c38d8610c2a9dcdbd0aa62dc2a9bc48b090a4322a9ac37916e554ce00a801d012910fea99843f126154cea9989290a962942a99c5530a8e1122a98c48508f647c2a97d0511af735dc6bd85471ae5547e330846ea947317462d84c518a13cf679e94a286570cac99c5519802e007c04a551580da175aa89d1510ffe47ca496c54f1259514ea299513195e0bf4694551386020c2c64b4cbb85fa32eaa88c62d094e3672a35c06b28d554360ff857aaa0f21fc41754f388fe436a6ecc5930b3e3762a73d0a308f24282a70c1a5294152b6244848b23e5528e8a8920904f646525ccc37b1731526610b92d2a8272f945f784bb17c54f7e076811ea71318bc135536ba6d62e7266dccdb06e62d3a4bfc97f05fa0c2c6624e418ef24e2434649979c82265a9d1cc4518be0df45844b0f824636c4701941292df25bc6244b01961e2c1c1828b00a5a7) (q (ReplayFast.packedGroup 6 0x2f611e955a80c31b441b2405d83360762002c0051eda0fe41fe805d14a2197c16982cd1cde0184778803b01be09d412087d70fbe1eac19b8f8b06860ff41fc8a511c6e3f9c04f841f0772037c11a81fb07f60fdc75a8cdf035e04b405e878d0606093c5e6406187f20ff47b6805d14a2197c166802305a639bc00283b907f6390c7b680df1de209d401d80051f5609043ef87ab08020fe41fe8a511c6e3f9c04f83fb07ee018405e81b51fee0cf47c5834b201a037c1fd83f706961ccc6704061800a3eac7b6840101be0fec1fb8307067a3e2c1a58cdc80bb3db406f8ef1000a0fe41fd83fd07ee01747a48e370cbe0b4c7f382cd1cde027c03083431f561004640834b067a3e2a030c03b01be09d41dc83f903f60ff41fb8eb519be06bc1208bbd177601841878bc680c31f6c3fa87df0f560c441dd80bc80bb037c1dc83f907f60ff415882d7016e0c4c1288f8b073a31fc1a583431f5500167b680df1f9a0b447a48a51000a389402c827f05aa39bc676891d1de100167b68fcd000a0b445288f4901be0b547378ef10bee00ec13a8fe70fee1fac3eb8240800b3f3406f824b15863f343cb8f6d01be3ff41408fcd05a229447a4805d1fce1fdc3f687eb254a1f5c7788005111d017668280b71eda037c7fe828107f208341f681fb07fa0fdc22d8e3d1e9229446108c231de200ec447891d0fae1f7c032806100ba1fac3d58fe10572194c54880fb024a02f425b849d042e064c42c8c288bef38f4778803b1a0a037c7b685f700ca28c47f045f79e92037c52882750bed28c6546955316d60fec1fe82a314623eaa5b5cf6d14a2554c16882a31f9a10047d54a8d8c5210943238a8d14a208f432f930a951b0ff41fb8c9694a3037c16d8f489463320c1b78b1a945f0db4126918e9427552484781b3215927be5fb8daf0b4236a211bc237013a1e324efc4c52b01264e021804121c9247604e85f78bee17cc2f8825584aa0ae22fbc2450e5a1f5c2fb87eb05711cb667d82448d3f391c07c957a8d3b067c11585b103b91a5636785368b971ab430844f787fa19fc3b344a787224ca20fec33b258d069e4f785e90bce07d43c289930d42147c35f4025804a174c2e78d69096e1a54acc80250e82174c0f681e90e7a17440d386010e5a2f9425b869513de17bc01287410ba607b40f4873d03fa13bc6b28d711a3e28045ac41fd896e1a544f785ef004a1d042e981ed03d21cf42e88d3b1ba22ddc1e08a011b8e16b46e7837d0d39069e25b86952b3227bc2f780250e82174c0f681e90e7a17440d3869f0d4207f469d8c0509ee16b425344f79ba2284c6e341fd804a13da0d3c4b70d2a27bc2f780250e82174c0f681e90e7a17440d3822b0e5a07f45188a41129624744ef84ef140228ba0fec4b70ba21cf40f481ed0ba61d0401286950e5a10a40d381f513de1c3430885cb0b5a07f24f7c7810b5e179a2e5c4b70ba21cf40f481ed0ba61d040128695034e07ec2f785cb0d7e1e144f786590ece1b3c6e38d3b1ba2284e5008b7693df1a54115822f004a174c5468bf509923022396c1a7045607d42f7872d132616b435f90191b8e34ec6e88b77140230124c9c57b0e96179a396c5af0131069e95b85e92aaa1cb42d686be8347069c0d14711808a564a34ac5cd0ba600946b544a9aa0e16aa0fec70d11c215f2012c0250e9a1c447d484b70d2a12a40fe874f0b9a572c502861108d21fa407789928e231a54ad6469d9712510a34ac4a9004a1e0425b86950b5a5114234866c8d2b00943c0878513c1050e9638143258112ae116840e8953173c2e68d89004a1e0425b874f2b6e57020fec02509521e140fe86b52b7512a62e689ef03fb1a84012874b0e9a17442e681fd0af61a540ff86b5095212ac29d8dd71826169481d850b0a123b4c9be8ff8895712a4012874b0d4207f42bd81ff0e9a17442e6853b1b6512a601284b70e961a840fe84a78af607d42f441fd804a1cb43714025896e009425584a90d421a7425395b503fa14ea253c4a90d4212ac2e584b72b9e129cae244a9896e12ac5098711004a172c2e68a0509511c462148427084a1c42254c20b2b965724386861108d21fa410684a90ecd284e01295b493df173c6c448c189de35da38fc70d0c2211a42be44abab5a009625580fb27ae173c01285ad2b71009625b93b50bde12ac9eb8581004a173c5f38d751a4216bcae68d5689574f5c2e784b7095616b49c78acc8957009425b938f1591009625580248da715445b541e38d3e1a8434a4025804a41440f1442d83521c541d941e38956173401285d1171a0094255842d0ba217343698c1314a2294c2e78de10e82172c0f681e90e7a1ae435795691bd2082c6a489ef1426078c689871f117223044078827075622d418b836b06f20dbc6378cf52afe0d8c130870c8e3f1c7c2d18db294271b4467a8db306de168cae149ef8ba217345288a530b9e37841dc89ef2ae11b4e2e885cd14a2294c2e78de10e8207b40f4873d0d721abc6f4820b0da60ee41df8d1313df3b8416286cb03c512ae01284ab096e27bc3a081ed03d21cf42e885ef0bce16bc6918be916ba361c500c3c10da515d63148d00895756f4012c4ab0b9e17346c4802503f239aa255c02503f212dc95b8025041a172c25595750b9a12dc2ba84a9095a109c50295c89327357456784c91b21) (ReplayFast.packedGroup 6 0x412e8258a690ef229ba825c7730eea2992785c423085237ce0af852c87c708a41f1934e9a6b4c8c11a494993b6009c00c80d312912dde3c38b7692e725cc5354a2d8982132c51e49c3877e34d24b9c58914c125461c99328929346b42118427129208d44e183e1264e135c4b989510176436c78590de9387109c2148df292e7131c25e8a38929346b450b894912e628b41e69547138652bc512497392924ed44b9802b0042009c00c83dd26b6223c03f904b0d7a058a9dacfa304692546213894d12922554a6289508f9b29744e683bf0f994e869d085950b4229729d0c9550b0e25429c5c0bb19b94d8615892d6a5570af416b41e78b0a079a8d6c681084a109c07c84b4a2f71b3c7d44f4983ea17aa633c5530a92319c52586cf1489319e2a48fa914892db607c92aa94370c8c030469f8902286a1c6c38d082106660cc815503b9175e2628e4085034a54a26417baaa601b4140809701da175c94a817b07123e54abd869f26c2025a0bdc281012e03b49fe806d0bae4a540bd957b270a0b047a44aaba35a319a2ebd44d0bae0be234fc42505022aac11d869f0c6a39ec94a817b0c622db429d500d8e5e1c9c3b34e6da98217225b6c6a123512aae14083fd1cda01b4a2685d705f208040fc80ed271601140248aab201a13545b642818502025a854c301153d2e5e24e8cf096db3cf4081848715892b06352850088c7118c0ec483598ba0c1c61242819c8e01b407d93a1215202547ca802f00922e5c8bd822d2782123c0778125093a0a049da4463833a2f02140caab201a2b0404f848101821e9c3d68281106e20d45b685f308c54f068bd947f00da404c22a53b58bba4cda8bdcb970bba4e848bd9336a74b0c8c1b446318c621b6c6804b97972e514a9b0d3f5266d2e5e9d09547266e4e84aa3936106022e5a9b0d3612a8e32b29b0cc2522f701b4a418f9521524e847238e5b22f63c0c9fa93e4a2f70e6436d8e2526c20c8c5e04c0b8b0a167c2cb8c0aa1534e849c050a18b4208649dd4fd79fae428401e917a9faf00ec02190d49f5718c43678d009cb73eac72d8fd6a12f403456084811557425c13a8aaaa12f42a41469096a04f122c2409026a7432a34a295393845e55529aac97d12c20c144b6533386620d1a5bbc3d916ed4a9632c865b0ecd490e4b688d5060625828d7c1f7040e500c20a51ad95760c3c54b4c27857a309a8d4d3390c22197c956519f87ca07828c1c77f0ded45ae32c865f273d34d63b785a1235d311ea26931522d52b66185830915b12aee55d8d35188d0b2e165867b273d45fe0fc874f255945ae95a82f4a2771e149da51378a2a336289ac4f302ea39ba877ce37079e52c2875c6a10a013db60798f6ca1c31aac30850ad8a0a3fdc2e450a58e9a14ea847c22f024941a699986210aa22a8a828d44d25692ede5d98bb70aa62b9256fcadf15b10a0680685150502414414b828d1fae0d0c8705051850244ec87783431f550a0613e828104ea3f5c1a190ea89eb13d42e25019813e0302806d00d226a0a048bf500d851a09d48d44ac195820a3413a91ac9583460c140913695570a0485248b7916e2b045554ffd93ca0c3446f4d35861a34d264fc1f905f12b0617f82fd15812aae5558309193d3fde1ed933e97370a345cd4fe781de03a42394fe1a48e11e49214f49884a08ec31a8f4925293f5e7d59131050245aa7e6c55316153eae146919e9f171a844704b73819249e25a4cb7316913db623687e89e933e6c3084f2d8512336630b8cd89de300f404e80c10f4e1eb43f58835057217cc21844599c8e4a549c292c708b13ad63c286cf0ded3a6e07682f89cdf1b3c29d4e6b843216242f04e4f898a167c7204e498f0a3afa452c71b114a1a22712c6db1e5937a630e8e4881c7016414180e29b4b146c6d24de180c24d2a2b8c6650ae211d26ebd58d107902b605684a108e10ace2b882b29ba3011c03582a10129373e24e84390022004ca9184549b8f127422a4db580b614c4a8e84e687430e843ef4dad891e32126d2c6a10ad6140269dc25905f1344e10b8c4b1046229c187877b2acd34169d081088f9f05ac3e78ef499f7085405d8bd899eb0eec9d24ced86de0c149694cdd83260efc0dd41e58b2a079265dc2931d352ad60ee8ab503b132669be80049907027c0da8483018530a61f084148017002caba45698bb2503224cc30f09864cd20f3c45d0e06065c50e856910ee079c42a8498984f0f3c16b4721877e1c82611c481085d1bfe1e786fe821f011cac341098212079c0874c1387e605ac3e84c0981be382413f8ee2980b07fc1d94bf58ee206542ca84ea979b161422e8568864f1b5419383688ad31784a12856897770eec9d2819328dd2e363c38397170f0f642084b7387b22dcc5c3878716ef0e4c2084b7387b21b7c9938af096d71304465470f8e1e3f5a5b4c4c727252b0e1f09582951b08b4a5d4a518eda1c82518c385081d28be13b827920e1246e834918e92331b4437b488f9236246401647ed8fda4d548c047ed88fa121c8bd47978cba11d2369c2fd145d194e32286108bef1d541d942b7856e393a2a1c543188e32641808d348a87309c65d8c66883f181432343ed8c2e185491d431386260fb46da854516e50fb62a186d286272da46d2854b1b59093e30286488483182c33642358c1219b20cdc5ff0c8d)))) (q (q (ReplayFast.packedGroup 6 0x10a4429850924320cf488f488998ce248242bc5410a8a24aa429c4230852142c28a924e90a3108c2128429249e14c492447ef8fde281a40bc4c919f5204633983050bad1fbe07387b88f9f109421490cd0a6243423dcc9ff0f6f152448b4751884a109c21492550a62496a073c0e722f628421abc54f043e319c2df8a2914ea12e4a6340e7841e1094214853903ee07fc1ab87510aa6153449080e7291a240a073c581035a039a3a8c20f06ae1094214853903ee07fc2c0892b0aa2291ca4680e686af45ec306875106ae1afc24bc5bb12890d5e7d4874d084a10a429c81f70d822f3c8bd835b02ca0dd41ab8803103a201c0ff84270eaa15fc103875d092e109421384b5005600840138019111e288450b8213032a14bc579898a8ea316e43db44979f521d3421284290a7207dc95b84b70d822f3c8bd835b02ca0dd41ab8803103a201c42b881b040e109c3ae84b503fe1d542bf8581092e249c49a8413123d125e2128427096a10a42bf82130a5e125c3a88e79264e276a3a8ca4314ce2982297c16d1cf2510c1dd93c713a9125e4ce898d1322104e22e92e286eb10942148bcf134d0d6e1b5841281cf0d6c21284290a72081c2138fa90eba12d40ff87550afe2f3c2a989551362289452e8a39042606541f98ef50b9e1f3c40380dd01ce206c4798995143a4f244e6435b884a10a429c8207084e3ea43ae84b503fe1d542bf81650d8245ec5e7852f005600840138019124e242c499891f120624ac44784b9043206543ba845d0bc22f3444488850e7e2014428875106b6299c24b8375107d1ede4fd87b3922e1ebe8bd85511421176e1478cd889d320444fe420f8bb60d141a0833b084610a43d7820f0a621ecc8ac90bd2206483c01d954f0ac6061c3dc885d09d217d4a84828923991ece3d789930f6644048728f2d21e51ece21387ff22ae426c8ae85632656308a107c423084a109c910921b22b6441485f92111326185c107932b0ac51ebe2118429243e45849098f2d23a1176e21485db0a1214541a2833b220d176e2118429068a0cec881850b243d081610287668927010c30b847f0fde124a1b1c6171d150c863688362857704c41ce832125420aea0ebc1d7259d13b62e885cf09d9104e20985da8ed3185ca7747038f0e4c6a2e0c03b123914fe596939e87bb1e1c20843db86460d8c1b0875518090e36966843284df396c8cb423194ce1174429884f091905c69d0897312bd05b60b6949513b505b64ed88cf02da05c4118838d0b0246b41ee821b04de25344af89590eda0f6c49c807f11221edc1c9895a87b70e4420b89550aa62e344ad426f871a16041ed956904360d248d680210c0610942149327267e4db482583910e9a1d3c13791af05f214fc06a8a07145a178444587b30b82154c53745c18b8225dc2a389808b83086c03f85c087bb0e342c091ad120655a41ed891f125e24cc3389327267e24ac1c88905061a1eba118d32312060e342c091ad07ba1e0c20a8fa3046105c60b689db119e0e342c087030ed21e0c1ee8171115246b41c2823108251da62128429102e2f3c45483850ed2256452a95690a9629ba3b4d1ad0ed2253451995690a9628fa3b4c76911223fdc49c48918986037410d807f061a043444887b3111617823b4c7690eda4c7c4af48918f6e2514ab483db265229a2118c21b045208c44a6893912aa256406e807f145a1de444885e0902f086c8d6893d135a26ecab483db13721dac99f839112ce01fc4da87b781ba130c338830d0c721eda381c70312151ebe31c92d08e0705b448188e913b505c6991893c82db276c467838d0e0605c440b84250852551c0b689bb14d62f3c2a48a5a82db0f648d688d3077e05b44d688a926b625d451e807f061a41ca0b6c8d303260fc4aa382150ba60374a5789b102da22a43cd897b14ca1ebc03f84c30b81234eaa383cd042a46b44e389a1139a037445484c112d62744a1e88ca91230c3494e481782e20f341c682150b0246b40108603084e10a41a483f302d60f64aa388171122271c4e685d301ba130446588850f3606440ca89c90afe1d2c3ab949b082a09bc64f48918b0246b44fb819302d60fcc10a85d301ba1e6c0f987c3102a33749f480b728c1205e10a8a4313aa29ac2e980dd0326304c448931d14e505c61c691ad02e2037448f4171a35a1f441e6838d042a16040b889351216243c37e83bf03260f64aa38385082224ac497874d28724c720b8d1ad0fa20f340b88193121d1f462e9891e82e346b40b88891123e24d4aa38b6b125505c61f98349079a085430680210c12180c2128429102e1f440b2817111a609bc49a890f08924fa429f82b10eba0bd2469c60d0c12180c2128429089214fc3a6949a8e071ccc467416d884a10a40b5816d13622f3c52946c98d82224a1c6c38d2a8e23ca1c6c8f71292234c10c91ad11ce16043388779097e178444688ef11f61e1c8d688e70ba6109421483cd11ba0fc438188950d820f641c6841511b207dc364853f11d523be3bc85811292234c10c91ad11ce12fc2f0888d0ce2174c2128429079a23741f88703112a1b1c36288d9179e23aa381c42708521be437e870311fe23bc3c183e1200e15fa4a4d569293e23ea474c22907b628c2467c9db129234d40a788f3119e153c35d88e89a6b23ec0a7949f11e525264ed8d351291) (ReplayFast.packedGroup 6 0x12fc47248af8b424e6205ec23f047a0ebc1d882010eae02f244ac74b271922461108026911f0de4a31488981f21a0405e487b930e3e3ca76823b289a08f417981f90e9e530a2dec671097e16f243bc185172921d616b80b703c92166262859f2731215e06794b290ab08f4413948905ad204e77a881313f9214e11d919090a31af41f195a6904f51fc1204807843601fc0c7469f83521a7a1e9c23f047a0f4c84247ef92da25844be8969126e0eec5c147d18fa2142428591088fa3444428a92368f9f1df41848dfe8657003c19547cd8d024c523dcc6170fa51ede31582a126b11ece1c88ff68f5f365498c8bec8f27185c3099154880f1dc49f184068f0f1e1ca98920108f247da3c3d1ff240e11fc8f9476b942647b23a8d0cf24be06c488e469f847e08f438a83b68c775224a59460d916e2a42304c57f0af21c242e4460395762b6455545658ef64a7a2a6c2230a8f132c5ec452f8b2e060224cd2872791125e3c38b86892745445c991f2889328bc48d44298da20d9a213d2412195109699f84ab01a5108e1b5841688330df410e8c4a87d3081c25a4375844e033c9ef435b8eba12d2143c0ed1a75083e1e78323068d05c612c8efa81c30f44a254019a75e221a007c423084a109c214800f00322f3c7d4853922f61d343aa81f70bd615dc070820f111214b414386bd068a0d0c0b8835b24721ffc8b442878852003c21180e1041e37cc444420f81c200648bd841881c3109421480190a7207dc0078fa90e9a17ac8bd892b14d21544070820f0d7a29aa107c00f0852108c00c84250a7207dc7d4874d0bd624ac8bd8a690aa20384296833d028e109c3aa857703fe1c643b58f0b02e225541a2821307661f320ebc7831851039689691290a1649ba015c30b0301009e33884988033003c30686090c061ee4013844914a60064a678f0b14b215445224019801e1ee40138a53029e276c30486030c1a112421184270852253c00c85050a5a1aec52c86bd06860d1419e837d14b60f049119227241a48b48b1849324550066013894f0c12180c3068449001e00ac2118019085229140b1814b225a44a401cc507224d009e01386bb0d3d009e48b854b1421003e00789ff0f6e281c00780e513fd003e00781ad092e0fa2010c47923b5003e1f4800f03ae3ea43a680270032034c98d89db084a10a429c81f7179e45ec1ad820702ca1d741ba80b7256e04643d98021278e55f440387cb0b02083c01c89be804345ec31d842508522f3c010860304e20aa42128429179e0084301827122f618ec1cc896323c641c48c7828712e1075e21284290a7207dc7d4875d0e9a45ec5e7800f0042009c301801901a60b3c9cf82710a5e4adc0eb863b0552265c4b8452f9f521d542138429084a14e40ff857f07ce171222ed14701fe475a1f4d17b07d2245a15dc69b057510662a7854686af134426d823581de12d2073c7711bfd003e00780e7140d003e3db800e82db1dec182868e81cf003c072c69f0b7208d2007c00f13e503866338a46801f10944ff8fa90eba109c2148539040e12d40ff87550afe0dd41f9816522f62f3c07385810832108c070904b01ca0d5c3a881ad042617140b68a6914be28fc53784c51cd611744428fd710e6003a0b6c1ad084e10a42bf83170aa628e453286711cea3302072d17b0a9903864ff849713fe039c18b87930f5e15944ff80e7062e1e4c3d78fa90e9a1094214853903ee4adc10381650eba0dd48bd858101c2039410984b707e61064211842708ba3f5c007887710f62154413940902da0ddc297898882db29d44cd8a6f27520f040b64793884a3ea43ae8427085214e410384b503fe1d542bf837507e61b048bd85811266249c48f892f0ee619c443a890f07660ee49d48737126915962dc89fa81cb1094214853903fe109c7d487550afe280a070c4251f521d7421384290a72081c25a89f6801f065411c88af0aca1cfc098950110b2219c07080e5001d1d4611c84190846109c4958933124e247c3e887750432065425c845d1cd63f5c44288730f36159407080e502621e4ca80454d8f5e24ac2a3c54d12650d5e2128fa90eba109c2148539040e12d40ff87550afe0dd41f981650d8245ec2c083571256240c4908933124e247c3e887750b7e12e422e89350df6536440388950cee241c0b683712af90d5e21284290a720c5c1ab855312aa291c0fb81ff07ca52321abc4251f521d7421384290a72081c25a81ff0eaa15fc8bd858114d2256c52f8a3f06ae22144398a1d1fa2274a24bc7b3041f125c4fd40e781ce27fc107875110ae083c3a885470f9e1524490820f0ea2151c3e785490d7624ca3e7ca690d76291a2a3c54b0a8e24aa3a8c4970d3f245c2a289fa841f083c34f854b122d1a7e07389fe841f039c10787ef0d3e29643c28751148a16e42d68a1f14b6293c3e7885114664ea452a4851a35a3afc4c788eb171629523e7c3c111211d463e7875111211f3e2118853111e485419e91168ea30f0435c8a5a8d3f1fbc107869f0ea221444ed83c10f9e233c35c8a4c919f151435c893490a34ca41c987cf9496151449947518d3e1fbc10785b90ea205b44ed93290f121f3c1c98a2913364c6c5378b8b11f51f3e1c98a748ea30f0450a469f841e1d443e7885109021a7c35d8a28912325444ed469f90a2223c34f8750911f)) (q (ReplayFast.packedGroup 6 0x8ec4d7899f11ae259425f80db09960a1463b87ce872f06fc120939d04821af41cb435384820b7411f823d210a009c1a989cf13ca23d4181823f047a474c1ce91b886a706fc120939d05ba009c1d1830506a50e8e4f189110aa61ae44f44353837e09049ce843f047e08f484291d323720e7405e89bd133e24341b7835285bb090435c82dc872f298c4968a4886a70d3c01342dd848206fc9ce86bd29fa090435e8241037e4e7431b80bd004e0b6421f9069170a0b741a7c67326d50b76a7d860f136d06fe4a1863b048206fc3c082dd29664e3c0f380b7045e1e042ea802705b200a411d8605002e133c08c8439288e191c15286ed118e4e440b1825120190b761a782dd104e09040df8781047e08f4842802705b252cc05b835312d24d544b6897d0fde064c3bd84b709d61604a9e4353a96606fc120878104760aa408c87332a790d3e16e81bf104e09043c0823f047a421411d834f0552532ca59434f92d20eec4b642dda96609cc0df82410f0208ec0f394cb132d079e302864a837f215401381bf13c627943ba8673102225b44ee8851098a1a1c46986371d0106fe11f823d048242140df88cf03ce0eec34f41e7847e08f41209085037e233c3be87750b9a079c1db802707ea08ec49f8957072e0e741d18673060a4634a08834f25a5079e16e81e7135e278c1c286c085bb079c42a89a305ba20444b642dd8c0a16dc1c386471d01079e0f380bd1275079e11f823d048242140df83bb06a506fe05e887b037e24ec42a89a3004e26cc1828859135106fe43d823f047a090484281bf127e079c42a89bc83cf08fc11e8241210a009c4e7830510b227020dfc3b7004e08ec0f381bf05ba46420dfc23f0476079c8cc83b7074a21ec0df87750c7652cc07d8827016e1b244a0885113ca06ec3e289de8d93277441388e2837f08fc11d81e723320edc1d383a510f6214c3be823b1e4e037c3ba85cd0482009c1fa830505fa18eca5980b712fa255c51381bf0b3e06ec8d287c30d9240320f3c3b710f61dd4260802705c60b942e683f5074a079c1a84775844a088c10c8941104e23420f3c77d0eea1de44f281e714d921ee05e83b7047e08f41209085004e0fd411d89cb12a626bc0c984c10c76209c4f18a631706085c3bd8673060a00948c882e306a121464a0859f13b92046013894113ca277410c86730602393a360c241047e21441a343dd8b9a009c1fa823f04761df49cd8825103a07cc1ee8892876f09041db93210c750ede43d802705b20edc4a0896d13c627944ee8219130619cc72743b7847a21ec36080270476222440882250776255c4a383b7126e19cc262913d231609dc969488990f61b0401382d9047a254c4b783bb236521ee3608027047a21ec4f18953077646cc1828a6290f71b0431d8241004e08ec11e94b310f625044f289dd043219cc2cf84c50d0e18dc15481190e66472243dc0270476089440883bb12ae251c3398305098a23749698119134920461208027047a46cc1828957144e167c39991c48d8308fc11e8241210a24fc4e5823f047a090484289bd0d3f086411f823d0482421401389c1139e167c408460f86de0dc4498460b806a51b22dbc23f04760e3c19044c1804e08fc11d823d2376472c16d9198897f08fc11d823d23160e748c6443f9a8a278c10f891087bb1b0487d43b7804e0b6417e92432966033c49b4397898a251a1a9c0bd133d0d363b88f82849f0e5c1ee422984525052013c987047608f46f2802683cf55a411f8393068e1aecad340bd8c1e08fc305823b0c0a389405e8389087d02f611f823b1c4a183c3058605064210fa013c027130e222443d84d6804f261c46c80271f1e12fc34f84c111e9009e46c824f130e009c444823f047608f47c794ed05e623543ae866f0e9e1d5c47a80d5040207e482483b71f4a1de446f822511b6235c2e680bd03ce0f9c47e834d07ca23421a6c6fd044a0fcc2e6819311961684442884b101e1e6c1a683aa83cf0fcc11f823b047a485c8e18353234502f646f88db11ca0ee445b83bd296623f4aa888e30b6e079c4764027804e093c4c3823b047a53b4179874f03f202f4a42896c817b261c01380bd13ad234e1ca9362817b53b411e823b05e607e4a40402791b2088c2e68987111208ec11e80bd1416239c01394ed05e61d7433780d52092234c4d548e7817a282c18788dd847e08f48e7839d236d02f64c388d9017a08fc11d823d29da0bcc3ab9275139d1a7e4448a3a817b088c444823f061e02f49cc8027138a1a7c51a85890b0e252c7e58a40817b22241dc80bd138a52cc05b8b9091b321ec4c38889146e093c4bc8a630ce2174c11f823b047a3e3ca7682f311e212fc3ae874f0eae035410081f920920edc4d789cb11a63e944f148d387e608fc11d823d061e1dec11091cf236e46541a9c3a506a30e9c1a8835325dd093e4c388891f1e236412784bf11ea130451d424f930e08f411d82f303f209cc79e824f297623644c394ed0eba412411e823b05e603547c788d311ea27944d983090efa0db497c807b1bfd234e4c38f8f11a60c2c7fe48d38476261c11e8273002e234a46cc9871f1e09cc43d823b047a005c53188f1061a12fc469d37b25f112fe43d89871112234c25f88f091a721ec4c388890996130c51b48cf92a60eec4e548b791be236c1dd88d0897f) (q (ReplayFast.packedGroup 6 0x4de09b802c931b068c2bd498b965a20424c4c1fb041a04924c3cc2d0c9d224e3868576815f02bc44947a98f5201a404847a988520d9c31386468f431d6c2be4103820617cc3d04103820600ec3d489808f43040c04f87a11301260e09d8210930300ec80c497d8d9e3eba4bdc30b0602328a3d3d16723ba09d48ce4237aa5608dc3d3497784fa0a2489c41a5834a068401649758a3e10da4b9c36f06fa33ba4b8d0af23e611f48f8496da6fe56ca0a2c173028925ae1c7941892d303cc07484d8812756bc04942c9859206949f649678a22155a4b2c5ad28ca1d342f545338a6615b42b787670ac2551221ac6170869258e039806f042125861498cd892bf185c9b7495d838208424adcce506ee2d824acce471e6e0e3c96349578d6a236245bc387116d1c1e383866c92ab0bbca0e495386a611524a8c951031a06148734951a0c2061c82945d5aaae1afa2b0c5d50ac118b62ea862c929f1754952494d8baa2b024a5c5d5201913de2ea84f692931754abb49478baa51da4a2c5d5257d1a962ea86a492831754aba493f8baa49ea49ec5d52afd1d662ea87589277175495449398baa51e209ec5d50279214e2ea8852926f175498749358baa4d5a413c5d5104d24ce2ea93109023175440849318baa4aea497c5d525611d9e2ea87668423175410844e186d613843fe89e6925b085c1dd95bf26c9140e2ea86a50a0515065a78541169524ae2ea856108a9241e60c890692531aec9f2491f8782212a48dc6010c9517660c38b7e8bab175448f86bb123517562ea85d9124f507c2a0854f16b9248669185491689247e2ea85d9123b35dc6b9854916b5246e2ea85d927c9245e2848cd8921700d402c82790109156e485958f0ab524460c38c38921f18ac325490d8b0e2ec2485c53125b524164828bf292130c1499a4907920e300c2c38bfa920f16242d08dba8b07160c2cd8da68b072fec2c18bf68cfb16bca9e46798cfa19e43f7490597a22f52481ceb115d60ef457641fd868207f247fc4bb2ac523f6723875e91f719cc76e48f991de090247bc01f11f223dc1f388fc91ef23e400f83e507ce23ec4ae8a7111ee28aa47dc01f07b20f9c4f648f98e32090247bc77b003e0ee401384c901762e0247ac78529bd23ce10a85a9271523c6277853891df0f9c00f44139ee2104a2b0c0750ac123b605d92f091d706a438a83cf1fe123a607b802c91cf034406487ce8b6713bca3285b3200123963b6945c846708cc5da48e38b5a17ac0fb94648baf16742eb48df87d607823d2c62b0542192a321c0372a16016c420878f0f4a226404285512a05190632185f10c81237601994508c5b18b4ab048db8c46019416d844b254e385a007c00f21dd236600791a891af003c87048d5801e513a087c00f021d194e00786528b97003c2e54711801e1c42469c00f2ad91c7e007871e8e1b003c38641a3801e068a02ec00f00b92346007955c88df003c23746cb801e1b2a467c00f2ae5233600793d88d53003c35448c7801e2d3245bc00f2859224e00794488417003c1054889801e2dea441c00f182d21ee00794d290b3003c6084857801e52d242ac00f2671214e007942e90a3003c9e84843801e4a5a413c00f1a5d1c1e00787069023003c98b47ef801e4c2a3f2c00f25311f3e007929a8f8b003c948402d801e00b2308c00f0c21059e34b81668f8708fc11d838906410816101820488271644209416d8ce605b23bac3d727f51cee1e08bf48017037c00546c984ea28ba360c48110851a8e02187e48d3f0e2450d449b89363022343c221189518ee33c8f6c8c5f00947644621804a3dfa307c0251fdd18160128e348a9b009481b4547804a40d2275c0251f3d13060128fbc897f0094782443f804a39fa1eec02520410ede0129030874f009480443a3801e0b640139368872f0fcc70f41b9877e06e211cc2191e45059e11c81668607084c39d42e58b3a1a8a171c5a51bb108963179376837f0dbc6ed40bd889244bc8a3828320bd007e1cb81bf04824c8c00f8027017a0c0c18389e4817b522c013401f847a06fc16b801f0482009c11d91b323220b9405e88f511be238c1129335096e13149dc88f0844b06fc1208225273a23c205ec1bf04820b8c111822101790b8e11d801f232208f48d984c11ed602dc0df824105c60e8c3bc877b01790e8e0df824113ca1df49ce8a6285c7009c17183a3074e0b941d2801f037e09041fa8351076e27944d98b8107ba12dc9dc8a62876f06fc12080270a8e4b9c25b84c92772288a1d1c23f047a090484281bf13820e5c46d801f004e273c9918673060e132495e89bc803f007c1cbc857037d0d4e07787e8803f06fc1209323003d0b763bc854c817b4e744f1401f837e090401382d9273a007c54280bd0c42154c4cc40bd8d72090200fc39706a606fc120939d05ba007c11d8017017a278c1d1896d011e265a1d1c8d31d0102f60df8241273a08fc11e9085004e08ec05e8e8105520dac1ca838700f610fc5ce8821104a20143da83a3076e12fc4e588f112520ba41ce8ef4897f009c2a988cd0996220a1dbc1bf0482009c570888311f10e8e48489b70aa626ba05ec1bf04824e7411f823d210a0edc05e83a2876f08fc11e8241210a009c1db89cb11b625a406d8b36876f1dec01384bf049a25e446a8225296602dc2a343a3804e) (ReplayFast.packedGroup 6 0xc4e04b88fd06262ea41378c50975353e403594f722d603b417b8f91057a292a51cc2650c210c4e47e906f14260c4c72d8a38862708ec837809711fa284c0bd85430ebe03b41328957062528e674b8a3891fb23f41cc8341012e2e6411783fb0f022314596939106261b6c4a54b998cda197c16b48fd86820e6419b82d70cbe501c336875f1c4a23f435986350f330bb446c46eb8ffe1bac8a743c58fee1e641e246eb8ffe120484c45cb8dd6253c2e54b9387b20e6256cd1db215612048eb447d83ee0762081c47d020523665ca88d893a708745c9405d803e0172472c4b713a51c1e32d870691ab1644472432b87a60caa42cd4ed11a9210e2d48ad888e32e5442c42c9972a210a13bc27708e103c607882c88cfb1e0433e4b959f1e23da49ac24b126922963b688a494031dc45004b938ce633b25c5c30f25792b661df944090af3fb442b4a6194d62b646064a1394c2451a4b8ca1312e247fc24090b497130b449c2400f8cd229340074b87a29a453c8979151014244f25c2c3091a3906ae7ca9533035624da030c38900c1267e4cf9063053245e25c0d20721160a2c8c34b4f9a7216845eb47e586ca3fb43f24a2394462d3a5bfd1eb22e60a349304a4193a649c486f848124d5274e52089d296f7475c74c914696d741f4145916696470dec1bc8b229447288c1bc837f1a9d2d3e6248c7906fa2c325a6d16719b248d2587c28d248d23367f688cc94df366c5b3837d1a59122651d8b0f0912430a09fc13f042129661bc890314dd09f652c8c5b1096311213bc0df04ee09f47714b2f86f20db4597447188e2037a5a5cbab18c20f046224b379466347257fd1dd23ae121c8554ae195fe2b82587ca3b2471292e9ac86012a66138c0238a4a949329245aa4a6f86f229bc5a149b993722c4a57fd46b07820eec6214ae1977255345d44ad98b4a16a46ee4ac18342214255dc329075d2aae10b8a8e95230ef4547c7712b852a163b88b8911691c3e3878e3694eb1f3c29d4a738776343a535c5dd181e29aa538c9150a9e27e24a6c13d129929be1dd8a1a94db16742d08be28edf16742cf8be088df50141f2846e80331dbc00c4a5da04e3a1a00cc0190bc1274e52e926713a528965128b5694d7523c2a789ee94d3047408a82108ad315a43b349638496037c035928d12c5299e8af91852302450c15d91728d9311248a3906104fe44c2224c4490d920a2c144906a945f1b2c4bbc7250ecd11c67b282751dd102c605884708f4f1e9c4bb8a2e94cb0314065802c94c70a343ff923a94c320b48eb428382aa056c016427981be09e414182771c1109e606f8e1b04f23ba252fc0472a66058a49ac0df126923f647e8e248caf195c5a2837b16c92976935926721b1296e8d991e523d646448f3842123d129666308c5b0b422eaa3d0c2030f4129560ff80b50fc9294e3758a46949f489483d9163197648ba15bc2b704a129360d195a894970e649994a3d8fda28f484f4a49989e0dcc67049c59c562712523c94f0fdd29165868c4906de30da521cc711626152463d4a41891211ec24290d48b1f160c6dc8da90b1e2ff22c1cc0b0b0528fe2c985891ab9138627094b68d7f250435f4949929255e430849f782ea27da51ec7ed29cd28eea9b9245090e432a51ccc691616152c6314a37a16212048fd4a35873209ba519cca518a21b4c6714a31a2a247cc87e9137145f45448ca827723b928b61d881aa94571f941cc4a298c021afa513c37f06f22f7a3cfc0a90ae611c21b4c33506d1195e1bf83791a55108623c80a18cae0284248879f084128962a48d5894472e645a74a2198b62c242a48c56943f1aec21b4a1d9aba358c5f185a11aba4e6468e4a1b92062bfa387c70f1899285650a8b6516560dc45a24a1786521f12483c6cf02f91ebe48387ae942b3aec1b7837d19d1284e4b8848708f242ca508c87b1a8d281e02090e294072d5c6ae85531ac125ce6868cb11b1a3dd46b74763aa4e25cc3b18b4692e725cca9049ed822e27b24ffc187031a41524fdc21b151d24fe49f82a493ef13cc29c49f398821bf463d49ed822224bc3e249e9845a0fdc587493f8c5624fa4f3c2ef0549279608782510279278e36d88b693bb18a4abc49db8ec2082429e415982b200b24eac761041250aa4e9c47921b9274638a8e4c939f1b3413849cda58e39ea4e5c1fb041a047a4e4c997266d271e4e089450355271611381da9383046c0898210937f18540a649bd8daa1d9a0e6c01b03990cce1b3833306d113d627a802c9377428c66c90d693730dbc61d49b798fa2c4a0e6c011039915a62b486d70c2115062a08b491a7e15246a045418a82153c2a28d48936b334c69594a7168926ce1ca8af093631c4c308498387fa18b4981497392e60ddc66a44558c5a115236ac6d90daa1842332c6650ecd02be0578982935f1bac3788766935b197c30849219242349a398c7290e621d9a4d5c1fb041a049a4d4c7c510f602d24d3cc8906de2c8a4d2c0b119e1268e00f820103f2233c0ec49a1a4ba2684926482f8496037c10887e5127d073600e88d0838b07340e282108bbf100462244cd86de3472217c5df0a221334417842e9343497492f847f24b1267e146828b210d267632386cb1021266e3958940933314145784995845a04924c9c3871e6d264664b8b1b06fa32c24c7c47901fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c08c81ab272602547ca8069012e06ac0368087023207345bd86ed144a319c97b8787182e125a0e6c0951f2a01a40228097035601b4043811909c6546429841ab804202547ca8045012e0cfc08b806d290606ac20a93271621008604a937f0042025404b8119272607323afc097012a011427194530af70b4c6f241cd8042073404a80971f2a01b40348087022e52ec49041cd804202547ca806d00d2021c04b81190222011427195190a62246c3798bfd1462073418945319442289479e81cd0cf256ba0e6d3f924fa1d7c6fd40218042025404b81190bde008404b94a5012e02547ca806d00d2502ca15874d0a61024e57888f127c9008601081cd012a3e5404b8119022e024a0e6c0951f2a01b4022948328a6517c0e64093a8a64adc3a781cc804302549bf8097012a045c7ca893700da046402284e32a66520c32b857b256e17a43a6874f012623443cf81ab23ae2d248ee8021166d06aea8c80951f2a01b4a418045012e046408b84e300d215ec95b874d27c217a40678399274a06ac2d68eaa8af7193ca058a35266d109e00f81d12b4d0bf6386857a827f2c042138b2105fa2d4209dc13b027d31de1fd88bb1ec909be137898599b2451a48cc7851231109e185898485ef490421382f708fe431a4a7c94f18c52df63099503007a2df2633d0392aa656ba631c6b70cd9199681289408cc319843324c4f81de265261cd0d709064992611c2970512462260cc2bd1bc9303e3558855145d248651089210616377a602c8110e62007a512ca251ab92c3ea3f866c92932c3c8b346f187f61b444a745cb8de2172a348c69112910256a7f80948ebf12e46e642f7a482430a0fec5bb276102560fe8095012e1d7c61682f728a5292e32e87ee85ef025c076875f03fa302417c939f05a20bda3afc09703fa529404a875f28a528de2b48eaa8ebf025c3af8c091d351d7e04b8bcf012e45ac0fe94a52a320b4415e8c0f14951bae2cf8bf283fb30140fe449796f619b20fec0970ebe02540bd809703fa045424b83852a8e14c4268874f0969140e62b8c5f0a962c2224bc09528a6025ca8c916b0dd507f604b864f012a05ec0fe8497070a5254aa394f7212e4cda24bc399092e514a199c73f27cd02560fe8503012a0ccc60c8c23146d30665bd86b90cd90cce04a85030666520c0fe8b971f56554c74e91830dee1aec5cc878507ca1722588c74d26bd025604b85030666520c0fe80951622197467884cf1c5e19b2588c64f146d025632785030666520c0fe806d172e025456c90b91832011c1488e930dca061c5884503980a140c04b875f8cba5464375c3410cda1cac60785308a0730140fe8c39012e0ccc08e81151812140a298c39917264c6a281c64f21723a7425a84d12a8e178c1cc83fb0ebe3aac28285ad0dd6140c8f791f50a62360c6c2863918ad313624e95231b3930e61999483172e3014199809703fa3a7461c947f07b22e6261cc09707320fec3188c171872312e2f1845e987318c41fd88298f16117e4a7866c86670ccc0fe8c2312e10cce0fe833315fe025c8058989290625c4678882908be08b432b4333980a025c8058989290607f44b88cf11052117c11693f50732502c04b900b1312520c0fe897119e220a422f822d07321974a8c86312a22303c1688333273e391a617c1f90969276e4ed8568937b0fec4de4c29a4be437c0d7912a96730de41b68b3898471ae4a8b4a3795b242e43728c190522185412187d90f2218fc30d8a3723dd306684c914b0902453a5e6c6cb230515f66238a1289eb068c2be80b509e90a061409470974719ac36a8c16927324e45e6830b1745305e596894a981f0fec5cc872b0e4a1b54596876697a31dcc40b49b99372292251cc2c114712f1e368885696f717fc3254b49a906138c4664b2fa79e3142509cccd085a38da49ccbc717b9244e65e8cb90aa62c7224bc0ed211e502a189c9131ab907f61898c19092e07f4a8c809712720b5c32f82f70a863a6c4bfc67f0fdd0bdea999483012e138c02383470d5e0bda49cc2d10626306424b81fd17a2025a2a0c541189d23f658283bd16251b0e6288d1d0616357a2a0c305185d0cc65978cd706e62d220fed5332906546404b83130d5e1aec0fe8047068a297c04a84e310f6089c0348bf512722f020fec31303fa305a17bc2d712fe0bdca7b93c906610bde16b83230f322f020fecc2318320cec18986bb0876125c0fe8321142507f604b80fb18320b4418986bb08761abc24b953305ee1b440fe934d0d861bdc2a0878511fa28841488c0e8a832dec37b87850a8231541bc8b5a98472ea43254c19980a0c4a60bc6b91731304e1e08cf69823475c87a850f23bd303e8a591530a1e438a605cdbd061634ca604cb2d28a928be3bf8a2e980b1ae4601c341173107660fd81d894274d2c5094a538de2294a189c3132a8e280a0a0c141068d2ff610584b297eb215417c4be1a2a220b48f94ad7a29203fc8f24a8195022b6c2a98ad697bf31446b086391abd2f462a18bcfa2d64e7c596866c8caf195c9d14bc797460bf45e34bcd97460c045de4bb58426052c2d381b89763452441691e4975317fc7c84b87970e20b48f791f1232647cc05091b491fb47e441691548f3309943cc43138c9e53fc18946c3a3ae42ac8f191b10c2600f436142f7a9f201aca7b80ed05ed) (ReplayFast.packedGroup 6 0x12bc26d815d13564a042c249ab847a0a043588a388b0b1614a894829895e20a44cb8ea4905305742e5c23d169d161676f858a895f057411e82a904ba1acc469435fa29647e4149907482bb057416a801f095e0d7c2c289ab09ae12bc2c28b2d179e172c41489930dbb56bc189cdfb062613149a845cb895e05745e782d506be007c1b5852f969e14ba2c2c35f02ba12bc16a801f06d612dc2688113270a14bc4c984df06d605741af84b709a24e146a5852f8552265ca298c5518a231142978c5a86bf057425782d506be033c28286bd0b0a26ac3719013003e172c470945506a61b72414c2a9132e528a36ecdfb1b7e154c9fc44df8dc6404c470945509690d7e1b5815d095e033c25b86bd04fa092c06f811320260b5400f811b09a24e1406680c7105e137c4c9835f04e2007419b81ff0dc6404c51686dc84fb0aa44cb827c8b0b16141d844c7920a2ec2257c36b02ba02dc263824b01be0b5400f8d4f095e135e8098a5313c112be0ae8d4f0dc6404c26d836b016e131c16a801f0a0a135c53c899309be544c1af928104e201bc47084ae89af14140ae8d4f0dc6404c26d836b016e131c12580df05aa007c9c284d72af64a042c280c901a2544c76f858b072a0e1c12d802d13ee1b7636e88288b0b241490186ed1dc216142e28b8119dd353e1b5815d016e353c263c2a9132e131c6228c5d18b62a5411082dd061e4b4c612866f05e9353e0ae8d4b85aa352600f8b4e9a8f03245bfc0d100590d7e12580df06be20a25a7c7250e561acc5e84a1b8496037c50d49939326391a2c5ca95188a0c3c62e45839cf64b0479b42e38b06162c17144d785b24e1426b92812aa22dfc8b991c32106498492c80350c2a381a3b7c76f169d16162c2859f17d5351618683091a5135069c2957b059254fc17948df8b7e237a69fcd3f272a481a69fd4ad215e121485a4a118496037a0aec34105ad055e0ab815d142134f676f915124120a4c83b4c1387464ab2539ccd922a124164828a7318260e6c1df89049a7734a46cc83c117dd34d6699916d20c643a48ba8613030a419a699c7ff1a66420490a8877222d34ce3ff8293210134be8bc87ff24a5305683287ff21112e8676d81811b2230546564afd9742168457e48e981e623a2691cd1d19ae2f8a67dd2831abd33be9358cd9230d2e0e6af8d1d17c62e0c6524ceda7fe1352674cf451e492f4649a88d2964f02fc5934b398ce64f0a0e5cb390a75070e0e581c304212d266288a9518ba2eac62f8bd11849299e1d88a6719b22d225d1c3fb1745338605a87ce880f0ef42034cdd96a62e841e08afc91ff23fc6294cd78776340a66acad51b32130c6b84ccb95aa13246cc4cc19a5a32cc6cc8ceb13a62d9a1d8d1730ffe49321d7c3b1075e1d2c7a44c17982e169c2d28c6a982f2ee42d18bac94e729cc696458f982e2e72171c58305c6163a64fc74d18cd32268bb87ff24a131f610e8c158ce64b4a345c6390d15298631c92ec8b17163c2c585a5182927be53089ee98f30044acd4c678eaa1d742b44c398176042260bc8ad0d153036849848122352d5635887250c5a234a516c53d11e21d545164b49a38e487493282bb24d12d1e01e90a296731d543ae87610ad128763768a1c8aff1c342bf427d969609f2594d1d520f60404860492b8ac2084449580f300590dde1bb8cca88a3114422985ff16512cde8eb8921a156122c8f046cd8d9a2482593c4a104212c863f484ad01ee115a588cd2d16ce0dbc675436d86da0de41b98cca86db2cec1b68b26899b1334671407982f201e22bec0ff213102ce059857c80f303dc03c4b01a7e6349a555cad306fa29fa00cc59d00312a0e5778bed0aa62fc252ac20714a929de10a8a8294bf088c10c8a76921b16844864a498aa63652520cd371a66154c5a34a3b9e4209b251ac6b10c2128c606880c9119928be62d8c45175631642c48180930b26148eb49dd9d5618a431389dd1e0214dc4ed81f70ada17aa510c2c52941286e0aa8826924f0a2414a9064923b249c48e49ff840e39ba4ded22301fe458a481c90314362d541dd8b429373292459c89b8926f4cc4584473799b2488a364c7370b91198e11e86630fdd11268a89077051e477205ec0bd0d92112472c44c798a22a542638c5a92431b3c22b48e593fe4cc2431d01710c5199e5b1863916c9198e3318667126123464978fc28f3f559c97e815282c308745ce415982c205623afd24720fa0a4c8b34489891228ec91a44ad841612b2072cb9d081a50dc6f54039a25a039428980388ddb358c68e83c117c514c669586391a51138e1e08aaa839b239452081cd18710b8e1718c0c88fb068c05844219a7a32846a58f7519fd0286210882d2492492c8d080a1238110868b7914122da44cc2109170867f19ac517426f8a2a142488f41cf8e561c944de41cd891653ca0e3c1ff08f902560e781c70421008601083fd07ee514c01083fb07ee02549a58f64812b008404a94ff035702dc1a18250804302540d58f95012e008408b8937038214ac52f41ab812e06aca5281cc8357025c04a81ab022e09bca5d875e84df008404a8097067e045c0e68415264e1d346bd8094839b1d7c0d5c021012a025c08b8f95126e070452f86bb0356008404a8097022e3e5449b81c114be141402284e30c9e0734a528656839b09bc8eb41ab812a)) (q (ReplayFast.packedGroup 6 0x1e042f392b703f614ba0abc073053a01b41b58585155e41b425b84d5093a055c16b82b104fa1ccc74e452f8e72007c29743e184e629ca1d8c0730cd605ec14e83e120da1c0c1d885bf03570f9c0d5801f0412080c117866b27ea262416b818b1b3a3c0c78c80230c023b543c088c50a02072a2dfc78100da16fc16a872927ea11522dfc7810cd6007c297939087631e0447b864914f214bc2c283b105f10f86039817b053a1c0c2df807302f60a7438185cb05a20f846a08a788e0705eca8a944d157d172e38186490b951c0e03986f580da2aba349c72b16a919261fb83fd14f1172e47b85cb00e605ec14e866b1b6e280c324869314f1192617c8c470c920732349c783216d1926393872f0ad2260a2e5c07302f60a7403684db2a8a16fea3f858b9d364baa297c7270e5e15a43168d00895f1e049c8445385b61cb21ebc0ed270a38a219acd411e6d05a69fe80f501f2114a039c169066a01ca0b4c07307ae0e5403981690f021ccc13581fb0bd50ec60fc85ec874707e42f5416980e605a419ac66d092e0e540cd425784fe09d483241b3836606d484a416980e605a46fa839102d305a41eb807282d305a41fc80730de609aa0b4c07304ae1bcc0b4426b8e4a1cac4a3416982d201cc32386270c520334063935e84af01cc14f81691396048c26886f31fbe191c31486270e6202aa0b4c07307460fac13583f90e1651d4169816907623f2c1fc86491fca189c4a5833503c105a6135870b07460faca3a82d302d209cc26d84c714f247cc8a880ff1a7e095c4b8426b874601cc13583d78de6193a135c4c709b609cc14f83951fbe191c313826b05a60f5c17a8a7922a247cc9038cd90a2e0d0c87e426b872a0a7c1f582d704d6191c314862709b612bc94581cd0a7a501a257c5bf15e10f5e05b894b03a60942055d44d05ae2f0413580aa875f1e1c5c3415b82b61f3c0e143a380e60e8c1fc870b075e193c1d8d03912650ebe1ca807304e60e8c38583d707f2136c26389470e5e4fc453c91f322a2481c3ff84af01fd0e8e039836b0746193c325890f09b6131c1ba86f51efa1d6438492f9145d0e8e26384db00e60e8c169829f06d60e545ed8fdf05ea29e45d09513095e2f821d1c4c709b601cc14f8273072a0f9c32382d70c5209ac4d98505076226ec60a95131a463fec080907f0fd909ae8288e36815702ac25a407380e6551c03983d904d50e4e1d182f284d701cc1c9931b0e9e51fc809870313d20b4c9cf8391070a09ac4e4439380e60e4c0398391098e136c4cc83ae898f33ec93f84c9098a2b3a1d7d5131dbe4cda1b4d2b505ad055e16a83b90e720fac74e8b8280e70d0403940bf9a5a36641828cb280e7055c05f836b00e60da45cc82d3019e0aa44cb8de52a2e51542588c51188a31745a5945311fd0da603981570b960b4c4cb82a906d61b8c164852e86bf27ac5478d150df60c1465540738b960b4c1d780731c8e092c06f8157048202fc1b5901309ae19b419b826d0a0a4acc03784df06be08ac06785bb0d250d7e809826d098e08bc4b184b706d2514c482858b06bd01ce1d7824b01be055c12080bf0b9601cc11580cf2026135c1c3899304e216ec03784df0d2713542f440738b960b4c1d7824b01be055c12080bf0d2608bc80984d70cda0e1c19b834304e21414959801d00e6258c4e384b70b5a33044828d2f1706322469985a921d2418c0c28aee8d27404c7908eb28b97055c5cc458b8ffe4522263d01314750ebe2e5824b01be055c3ba82d7270a090405f8bcf066e554426a83750b160ebc3498787098d162e1a1833709ae19b428285bb0a364acc482858a8eeb055ca6d470f845e4f7a2e5c25d02ae090405f85cb0a0a1ad419b834312ae18440fc82ed01da03e495984d528f617a4482851b0b15172e12580df09ad162e69a8d2e8b0b513474d84d48a5f3174628836909922a52195c32b0ee90dd62c58d4515a20c2c55c4369a8a62c246228c5d18fa3092193d385199a2db20abc3e7003e02fc9ce81571a920c9c35c836928520dd21b4c0bf02ae0c9c9ce878107320da475f8375932e2d22193c7810cd60ff4a268c0f07321b541b485e7256e252c0fb832710a90da626a8ba319d90d6e6908d79061e2b2213ecac51abe34741748ca482af0f9c0ab415d8e66179a0abc01f169e0aa205fc58506ea057411e82d105a602fc13e815706b6380ca29865f05a60b4411e86b707322a0c36a85cb17460da43b5437582ba02fca6d82d3024608f42688b4f289909f613e815d05a602fc32f823d06d619b409184b70a5d09f60ae80bf06ea0d6c1698123096e380c1b5882904fa2bc448e870f010d20a60ae80bf05a6272c32f823d181e2bc2387c38925290d6e1ca835a82af36c40ab8da086b71c3c0ae80bf136620a41548993070e0aa416981231c06404c268827101de006c9f288f10a7a1e5c1ad482981da0aa412e823d12ad1c3e0ae85cb0551165e3598470895f16942cb8bec817f0574158836b095e1c3c41480bf132d20a66228c5d152a0ba4612470f895e057415480bfa9b6092c53c865f05a60b4426d88291a7e25c4393872f017e24d43874829958a35746af8d1d19f632943be87f2895f0574a6d84af02ba0ff432f823d181d1616a6d815c895f0574a6d815d057e0b4c26d84af0b0a265c623858b12e231422c2c8290a0a) (ReplayFast.packedGroup 6 0x23e43e2863b0fdd066e8eb8769228d003e01082a1046e0da4268811901160234a26841f0336191c7ef866d0c5208d47c8800f05ad0da6a7f819b046e008415082a304e603ec3238fdf0cda186431386292b5e0c4c39687630ff60da43c395511a7d0da63b1866d161e56bc4ea873106d226842008eda8ec72c3c3b1472da3ba3eec8ce923522ce48f4398894b00ca1a8c021861706d2491439687df247e0b6c3d5847f130246fc16990c88ec7502c3b14237846e107caab819b045e191c7ef866d0f0223144ee49779cce122c7e242378042191411b841b847a197c3f742378f0a25dc2678ced00420a846f28df729fe0464151841704e603ec16b87392a2e09045398a670406037c002872f08360adc095803d14ee01949c382371e8529de7a791ab1ded29ce010897702321e142678ced05ae1ce4a8b94ff04e6299c0028345056e120476091371df9299e4bb81190f0a133c67682d70e7226a6336865b28aa24c212ac62304a925dea14866d2726066a486c64f0c96189c3bf89768b1316245d98c7b18de13bc4d44589921a16842c48c7109de31d2486cbaf177213bc4864a638c52371a52fc13d1b49238e2d684ef11c617ac3aa8f1694b705a45b64a539abe2b142618d5494770ff41fb860c94731af421b4a2fa9fe01ca516c06d28ad28865108a29a6fe01ca29ec44d0a7928860398341086e1af45cc43f387e60fbc6694a01845e4b624fbc22f01de133c09349ef96c613145b049e992da01ca4f2cd2917de362c39d8d9893b73d742a98dd293af03c4016425585b6019412a41e78c9e2dec0f39039092e1b2c4a5425784ae40f2316c62d08ad27261858bd68c1313e4304493f927e0aba4e3c23b00ee00b24d9cbef17da13145f1463386c20d9431988b08ae7316c4d98d92816315cc05849bb896e4c3418949b5936a048a2a1c9390a86167c4b749b5a612047a4d9c6391b2126b64288e029357214408f49a98b2a168463949a7842629da4c1c98323e51e4e3c9914b0c2a47e2279c02309e629d2249d209092647f24ccc259289915f62be90ae92a7254c138444188822bb24c1c51521f9249e2e685d10ba6372a224c449124e2daa4a4c983184625224c1d20922a20a448ee4911980224446e2496391ae1b2c27b4957926a09c24a9c6d10d210ebe8b191d514c60eba499ca291e3615fa1b4d2f706d1041e11094cd020d24466008c1f0b3e37b2485c185121523fe5998cda8ebf1d7c47f908d0522419247fc29b051e4622441d2791e7e02643cb482f981a445a3e1c7c30fdd0576790815c905308ec5a7482787122f1a3f6cb9517e91dd63898a20826f08fc09b43f1847a26b21a8c3f106a11d4601489e48e6f28544da472f811a26a2217c485085d1ca611d882e8e4f2e544ab47118a2a24421e9c3d311a51c0e10e8a008823269c650440f882245fc20746d58822103c3a794dc840f07fc1038ce0823b0474614469194aa0d92324c21f14bd172e12c8e968b7f519c131875d1199162e12580df104d118e66f84628b0b305c4f744d7964632821d8d1630ffe488a1d7c73722c50d7e36a88c683671d3464341aba6fa237a08ec1b30ea102ae12d888280e701cc02e80a18546008202ec07300420e4403983af011602341a183410142033c113805c81430d0400f8337068601cc1d7808b011a0a74139811d01560dac0d580b705a6046406381170222214412889e51bca404c336951709ae137c1d892b30a0a299c4828d2f2826296c0508685017e16a41af8d28875f162c039852f0686161414e811d015606ac05b804505a62abc128839300d2019ca8b8a79038a0eba2c5c0731e5206aa2c2c073015604741a0852f173223dc02284d511d2137a297c0151d0913c65628d1d061e357a229c06508a512e68fc8cd922a902ce05982d687c30f049de8d3a823b047405594548763068c2bf427d857e0e4a0ebc06d2a890476039811d00da02ac0eb90132a2e254a0ebc11d00e604640d5c0ab1805055e93c8f3f14e90476039806d01562abc601400f801e1c2c71b40ab815601cc057c395004102ae0558b2d02ae02ac057866b0e9e1d9447b811d0d66082a08ec4d5256e55940fb86911d5502be055807302ae02bc0108abf165a136c26383b0815f2e5442a875d15e213c49f240ab815e1e040ab866b015608bc9c888c50e721c9c00f81aa81574e74836878100e60dac08e80ab0bce4adc39c80211b6e3ca40fc82d7053a172c17c82b104f902ae26a80730f0223dc9ce866b00423ca414e86bd01561d6c0d5c9db1d5502ae1f388f70f0219ac055870b146d04761ba8a79053a0be42c2941a815f055c0d583e100e6008450189d5015e56bc08e81d723e502be47780ae87c351fc0398021053a162a08ecdfb097249f46b640af80e6134408c811d022a02ba1d9c02714160c144eb40af896a0084045808d053a19ac52683e701560b5c38582c3076602bc3e241ab80e6136c26381ab076347cc04b81d795e214141f041ab82ae192426d88f70cd601cc04b8db7053a280c0d58a790f06075c0fb869127c906ae33582f505f2311c1698207039a50ac9f2872f18cd057647b8fbf0e21055e0398021072a0ec4717815700e6057459685be82bb055c0d5807282af01cc0ae8157004105763c0806d2a8a05720abc0730cd6055c29745cb92e234fc2d787968a5f))) (q (q (ReplayFast.packedGroup 6 0x4ca46ae859b0b4228fc6ab8d631ab64d3c0fa9426882b4ca46ae877904465604443888b1142229ca2d8ca5079a3fdcac18d0317c61c846b141cba6fa2a7408ec1e1023a2f8a0d5c07326fa4dfc39783d913e24c9c16b84c709b6197c33681ab0f062f8c20a811d03ee14640e58a248e5f0f64396c22d26361e242558073145e4dfc4da46eb8dd64624309917c8dd7185430b926c8d570e54153469995a232bc17f8c5c8a0334442b58607015a140434c813c8cf304640e245ed8f9e394a2e3c2730041038e6f4934701c50a6e14d86e5031a4d2224dcf67192a12d43aa95b0883f107c2d4859d17d9107e3758d94838b2abc794806700d207121c0d2b313a2171a0bbc17706c109e6a92952915bd08361398021093508261a18f6482af107c0ab8343041a3f1c77480df1c363d9427a8c9882af082410683432a0a055a106c20907f60fdc10686f307310836106800f01f6082406f80b704f2033c9be80050702010c1b187df0f461ee470d8157068a037c1fc83f701c61ae45708e20841b08241fd833d01be0ff41fb820d0de6107c13c860d1eca3d8c709834b031a2c0a20fc20900410836104834307fa0fdc3068c7684130834291852903f61d4c2f582090ec214ec494420d8686037c125820d03a60a940b1c04b02c619e4297420d884e0834025841f1d9a0464048806d18f2017426f84d4883f4df43558ecd03f61d4c2f68427000a1cb481984c7083e19e600786788e5b037c125820d090a11fc80f95510cba545c15384cd2b551aae9be800504e602dc07f83808cf3045c08888d11422106a33acaaf00d6106a331c0ed02d918f628a851121fd05a60b494708c4f189c1bc837f19fd189e5a0837b16751876a0b88bc8c33335c68e43718ef60fbc1b886c729e21a1a118c5930461182664f8536829b0fec1fb8a1480fb002403e814c8b870da431580bc8b830a7401045b785164b5227bc0fb10a2014c96a44f58c3a1a8c3ec87910fae1f8c30b82750cea18f43e944e985a63502018c05b006111be37e83bf214110761878d050d0d050e0a1841c86cf28c49458366838f007c47381c6840b007c237405d840a06ac0e7805d08a720a4153441f896e0c4c54c84c6840b00840e781ab00ba0abc9ce8205098e06ac0e7805d09b61d7c33583eb003e2f3499b4205a73a089c06789b4839f107c1f5801f273a19ac399872b0e4a114c26d84c7035601cc1f184cd0c8e3f7c4a3862709ee073c10281fb01be3eec0ee833d1efa3e741a58a9a899b1aac3294453819e003c9429404883f4e740d5841f019e01cc16983e32072136c263890f05ea18347be890c883f193c9ce841f2072136c263890d14763df220fc3eb0cd6089c3bf801f0e661c943f781df04061d620ecc20303b106ae21b937f035501e603c84d488370a9c0104133826627021f8c03b1e3a2dd21b4c27300421382171c02100be0a9a16dc7330d7d095e12b92f8854724f4483425586160de420642378ce212ec9694207811600820bec021024505b6010812682af0fdc1fd88ba822b13a4492400f8042023421c800e812b0c140b688ad2735003e08a8b5702ae045404a8021001e52e4266415782ae00840078645046e0a8415185b71d2e15d436883fb09a230244c583f0822b00840078645022a0da4a8b4115801e04544d4817d02ae046439a82d6822b23e4103823702ae13443b282350aea04540be8119040602d401080050412003c397913504aa18242e182e314b909560078157023200840458abd021e39ba103c23702ae13443b282350aea0014101817d022a0464010800f01160234120872f05ae44d41f2875b09ea17243d78a5c82fb0084007864508350256010800f0c8a106c04a409d8d561b8a04ac09d02ae0464010808b054609cc04a80df000a399c7748f471eca0b6c24085c11f6e01945318fb0812b095420f809d02ae05f408a8119004208dc04682a328aa545c120823505ee0b5c2ba8207012a39b220fc17d001e1d747d583f1aa2e08d212ac09d02ae05f401082a3001e191408c82550eba3eac11a836991de292a12acc05093e0b5c39c82f6813b055c01082a3001e191408c808b04e603ec12a809d2a8a3eac3778369180a117a1b4c0051cce3ba48d58f46813b09540ab802105420a8c08c827301f6027212ac17d04aa0da43b28e3d04690da6010800f0c8a198a12ac255047a055c010800f0c8a022caa28fab07e20014408836887e3565c010425584aa05f21b4c6e307e1095601082a1001e52e41519147289a4e1a0bec157046e134204ec369013a03fc8de409d82fa17cc30b90c3233648c48eb809d04a90da68a3909d2262459489f82db1de105f673990ab2186429c86280430c46114a0abc021001e055c4c486450dd21bbc47c8a4682af003c374841f004208dc04686bb02fa109c0ab891c82fb003c35d8117022202dc0108237011609440be813d0c3221420bec021016e094400786ef0dd219140be8029148d05f6010800f0c8a0da44be8679004202dc128800f05421aec08b823701160234151832102fa251430c802c8cf30084045823f10a1107e088934086d30084007808b011a03bc20f80b7022e1ba41b4802300521d4453a85750d5e2ff230cca711409107e010800f13120da401486e90dde107c1a989410cc2194a20fc0290cf10da6010800f0c8a) (ReplayFast.packedGroup 6 0x2dc1708278897b10541a2825304a202dc17080050902037c1fd83fd07ee01cc25e8a9b069625dc30f8fb6897b09440028481097a0cec7cb44bd8cba3e4220ac345082a12f41284415868a3a840028ee3082a3a6226fc3631dc512f6002848b09023e1430f8f7685c3003c4e54253868a037c0028f891e261a8c3eb81291dae12f401e83e507ce037c7c48f1304ea37f412583fb07ee0cec1a08fa7054e3f1c096834b063a094c18f8ba5186630ec1708697036210147f544bd89763a3215bc2b70977055c12844b18c56218a246cd5d1aae153c5ab427f80b6188c13f8eec88b706bc85a442d842e202a20ac5150009104e0d78f6887eb228c1f1d301100621e2175c67305d50ece1c48428826b3f0c099c13502663efa1d2c15713d90d4633188b084ab087412a42df802a13ca05fc3ff017d0b7636b853c8343068455d42198432269a162c1c902ae2572161c3a506a108c61058b2081cb4b840724213801e1ea20ddcfed0d2106e612084de83530ffc52c417f80162f3a0b3c1a90e2a52820a1c4c9097a35b205cc0bf0286059c05c8a79192e514c9c383e1019e34945ea80b71a5205fc59681b91a3e12ec11841b987c2031c3cb84b082ff34941f080cf17aa06545a28213018e02dc2e78d290ce60ecc696876d297e1bec67b83f90372347c4fb8e4913da08f40bf41b98976104a0bfccd307ea2d1469586c7072e1d2416f88090e6d050e53c8167045e02e405f8b451a520ecca2983e1016e033c5ea9387042605fc696876d297e33dc1fc8ee1085a06a44758143066e24fa0bfc3e1018e1e0433e87090b5e133c08c937f00e633c43d0866517a20a920b3c0bf168a4b94a1180bf02ce1af46964167817e059c67b871914f22d14972821f1a521de405c851907c22f5405b85a1270e3c342f08887109e123422d817f1a4a1bec00c417fa74e4f5428d85c882cf29e405f8b4525ca087c6948779017214641f08bd5016e52fc9c340b987ca02fc05c83e71a5902e605f8bd515ba02fc68e80bf17aa29e405f8d290eda2d1410983b9192e19cc1fa89d9079e33dc52886fd032606e4a1f88bf117222840a480b70172223440789df13fa4b949fa8d1f0ba62bcc0b38896817f29e41d982c5043a0b0c9e5935d06fa0f8c05f84150a320b749e288b50aa2152c412881f275a4de43e588a1270e16a40dd93f507c20f3c2be8caf1a1635b40c9892d02fe2bca2bec30514a2323a0ddc22f058a087405b80cd018e06ec3e7819512ca32ac1828d8a8a33033c1f283e0882b0b14161935d0aa64b921f1c41507c61af49d643e394f20f8c9e285a5270d105635e8a7928a60b0c20a834308a6118e00788290835114eaac82ae882b29e416283e3278a4eb40a58733086e0f9c890840100e6444a161c6b905850fae39a873322410f8e06783eb07c10b0e16192e5058a1aec2a793ac87c3002c16b42dd87c202fa161c2dd14f20b0c00794530f0a1ba4152824b01be117a1a7c6d1116d0b761ca94528587514c1ca82c2858b2c6c1828b62858729e4a2982af01160a9c156c7850dee24644e7423d870e083a114c551194d088e3b9876d1b35073e1098215042e29f20e5cde30559050e11e82c3142d002e32f866d03960084045808d001e197c11e87330e4a1cac0e78611146a235c350898d0446092c14e800b05de378c94982d327ea050a111c1cb047a197c0e78a350876003c0d541cf8e561c940e5800f126a53fc0d541cb8396536c395872505a6272c32f823d0d72302451b41cb8cbe550a0d5c0730835013608e8d1d0446072c0d582c5039e243c6918229009a28ca162c9f10cd6047468e822303562f346af8c51061635845ef864f06f6478a111ca3900e5072e08e8d1d1abe27c433581cb06164e1c1878c51158a03b45ab84710c021c141118d610efe258a111c9f10aa228d46ab41cb87ce04748ea8b2f04e628e456b41ab947201cc0d58273039506ae08e8d1d0c6e073c5f18217069e0b1416e822306d606aa1a7c11d1a3a357c4f8866b270e0c3c1fe8ac501da11c43008c0913390b7608e8d1d039e2f8c10b86371abe0b1447d8ca48357073c139811d1a461c2ca7081ab10520a920d5c1cf001e32fc0d542c5823a34740e78be3042e18dc6af89f10cd60ff41148edd0cde19c44ce8d550c565132114c11d0656348a111cd1d1abe32949c3834e8397114c62841ab9472017408e8d1d1abe2b1418783e703962b5c08e8d1d1abe2b141878c511442348c19581ab08b9072e08e8d1d1abe2b14187857c835702dc6af8ca50ce6072c510811d1a3a2b14187877b077206ac12588c32602228c3448637044608ac157846300d6515a111c11d10521bb20d5c11d039602dc5108d1d04464e74691804d0355088e1dc811d1a3a358c1de8d0305ae0b1433641cb9442047468e8d5f158a0c3c110877b04e6357426384db23ba088c65280db0ce60b74a2d87f31716390405b88ab07721ed40e5810d23e6063428893068447047468e830f23ba3574110877b04e60b64111944d232a35545c885bd11221e7c05b88ab0772019441f8e170f6a072c2a487e725be1e8c98280848447047468e82590357338c1b78b56823b1cbc56283d91abe06ac9948d5d098e136c1118779082a047405b82d317b2103c652411d8b024ca46ae811d0a322f8c1f182291ac6161c6ad45198b02)) (q (ReplayFast.packedGroup 6 0x3812344c5d30ba217342ab886910da1e3c41886888d7f22044188435097d1a962e78d5a8d4752443a688e28d33174c2e6892709de372234bc5d30ba22aca33ec09f0ba6173c241887d0cf91a4e7a5959f1fd11a460e786208d131954222467d8b9e1734241958a8cf3061c436855888cb10fc2a3848b0c1d112e9668df8848b174c2e8958480cb186c2e985d104f601941228465089509d62e985d104ea236a332cb6706f234b2102c3e50409197e007937f00e60a9431586470e0e197a330c65911ae515232fcc0907d518b63ab8d9f1a85054e343904302a5042e110810a8c4717248f0417f82fe329a280c76d297d0bce0768259070e05c474d82f3001e279a1d5c19307550e86648803507410aa61548993055d0016002850082670014099461f800a3c1a135c00504d50b6e00282da8c130014304461d800a267230cc0050c59182e0028a5e8c07001446841e7800a079a2dec005127d056e002815a8b0f0014349457d800a312a0e1c005038515a60028b26867f001419f4561800a24aa22fc00508bd04ee002813a8a830014330453d800a253a299c005129914c60028a6889e700142b444f1800a1afa26fc005138111560028454897b00144d744bb800a266a220c0050a6510560028560882700144a243fd800a1a921fdc00512810206002808087f300143ac43f7800a24ea09ec00502790fc6002885287d700144984399800a24ba1c9c0050ecd0846002821086bb5194277950c865b01fc5a24309800a070414181c90ac10afe42a939e84fb25ec2a042798a623112137c3a5004104d60028134849f03bc0b641fb8026093a0e7c1cf02fe13c40e781fb072209ba13bc6b30c2105360768b95029909be7d183d92926103a129caaf05ad08ce119909c84a30964a0c82bf1199078611585bb19be503c5bf81e0849f008c13e40ab81562162101c3d9081d07ee10181fb0dbe193c01087fd18a1080e00281fb0dbe073c5ca825304de180c076802107325014101822f0e1e0334063864f145606b4108826504c6069469182d50611080e13781cf0c0603b40109405040607ec36f839904a60dac128827706ba099415b8d2304f212dc18483e7049e0824520430980424bcc4cf427984de073c301827905c3002c9c24279839e07ec36f826f0c060e6413b80ed004250141ae82b71a460944129827907ce276c841828b22e50ade1e7861c84f309bc30181cf01da09e4a2a92ac84f309bc0e7860303f61b7c3c5839904ee05f40638955000a25043cc427783f61b7c129864f035909be12981cf292a551c0fd953b061a3cba129c6c303f6551c7e68c648413168448f41fb98a207ec5628b8516ee0822127c24f1a71080e1018bac84a3302c632424f9b860c2c635420d8d9e5192104cc69039e082456d830d1b8108266e0830b292a34da101c9c917fd07ee62881cf1abe0c2ca4a8d1c83b3002c9cf41cf8172073c5bb95472a69073e0e780b916ee551c48941cf81720f640e7830706022a5c05c9327049e2a020e7c1fb017207640e7820316ee54d41808f531971080e0fd80b903b2073c6328b771eb107eeaa380b883b352ac05c41cf96e22c741808b0a802b005419687e482af0e541e78156838b09cc34c830d215106b61398021132d062600287fb0e665154809865b1262191a08ec28b01fd00c6018804d29b6047488b937f05ad0476018804d0cda43dc215811d00e612ac8b580b8823b00c408e8188831725b45624189806243dc5628d1d061203fc874403180624164a7f911703161ccc018905929fe445c0c4818ba242122c23f84852126446c88e80a91e62046465f869d09b50626874803120b253fc0c4818b2a2e20ba0c5c0050062416400781c483130014018905921ee448c0c4868520261b8c88e867900624164a7f801f11c220ba0c4d12300624164a7f90f7031243dc88b828d06c61f643c88b9b0c8209bc36f8f1a8313448c88b8505173500c6018937f05ae536c51c8031a22e43dc874828b06c6336401887d70a0a09bc28882d30fd60fac8788f1b16ee02e416c93850fee554488d4031a1ee445c87483630fbe1e8c84982d7105e04042438031256a447424e911882af007c36883db1d3e098435789b0829b0af495682f304b61d5c9558ac10769037e12d839281871bcc7ef409b839e2a24220400587fa0fdc05c814d1d42030c7b2800507f207ec10183f706823da455a94ff1c26061448186bd24ee053410181fb000a2ad475080c31eca0cdc7b1812d1dc6037c72f818b0826026c480860a829b0824061c36b000a037c1fc83fb07ee053413b80c329fe384c0c68b03160e1ae41a588fd1ec60cec7b440c3829a0dac00280df04960a9435d843a800b001415b4089825a1c42002c005007a022406f80c300e63d941428ee3048e1f643c88af681870ff41fb80b881130adc061808904a600141fc83fd05ae38dc32f87fb204d022612982510112055c7b080c31d1a0ff41fc8e37205a3f741fb820d1e26062430c83f082af030c17083fd07ee09e2061c0b70975022612882531e860ff41fc8e371eee001404481571cbe00f404f81d9035a030c3d587df000a083426f41d99ed20fe41fb8d2281133da41fc83f71a4602240ec4251882a0ac412994d504a11056158825302ae0b5a209c4131d41094e1298345082a12f41fe83f704a2) (q (ReplayFast.packedGroup 6 0xf1a0edc2dd06ba0f1400f87330c5e14a4350883306c63c6c2b681db0a990f76284809e878f0f1c25f43c5868a18ba1aec09f0856119434842dd85ba0edc350809f03ae17442e683c50a9a0fa428d835d1c1a0f7436f86f30902118426088490a2a19e21f4c1d7013e10ac2e785cd08ca151c28b81b10d7e16aa1e2c2dd076e027c21581d70b9e1734309836308ca151c28b81b109522bd21b1c09f0c26075c1ae86c107b90d7632e87f90046369216ec1d7013e0b7439986910902545c1ee42dd813e143cac4886110fe10ac0eb85cf0b9a1194ac5854685b73c3c33e8efe858b197421b951718c609aa0f1c65d0e1e545c37787ef0e4a0fe20edc88907d5070e315823b0c96191c32e84cd0cd9069e3a5835c81833eac37b409f8182027c0eb85d30b9e17442e681a71afe36046b384cf1ab22b2c05d8be90b62067c11581da834f027c0d38eb70182075c2e985cf0ba217340e181e31ff206c45f28bed17d6250c5f184cf09063fa423495170e561c2416241e38386027c0d38eb70182075c2e981e30bca178c15a82dd05b6355c75b8be302962d5a16ecebf1aca2f940a58b5885b7174c2e788f705ba02ec5f28beb05b62f9a16ec8f70ba6173c5668ac9158e0b6e28582db08823fca15ac5d30b9e16b45f58d691ab6133c05d8acc83c7070c04f81a71d6e075c2e785d10b9a2fb46c481af1f9e078c28284ef1fe6562442f886b0aae061c1a08fac83c717340d3809f1d6e075c5f681af0d923f3a0e1c09f034e3adc06085d30b9e17340e181e3056a36246b58a050b6a35dc16dc50b1fe61a842b58e0d04160fa404342b58b9e16c42dd8b5f1aea06140c385511c4e3eb40578d8c83c7174c2e781e30bca178c2d885bb1ad235d425184a50a1614cc7f941e38ba6173c2e68d891ad628142da84a3089a2d8457881870e1a12f47d641c3834e03040eb85d30b9a3fe40e181e31ad612747f484831ab9078e0d38ff90182027c0eb85d30b9e08ac0ed819f1ad212746ad84831fd1070e04f85d30b9e070c9ce822b03b608040cf81b91ad1070e04f85fd0ba6173c2e68d891ad628140f1819f05ba1c7a0d3c0c1013e174c2e785d10b9a069c0e18581056a0b6c6c48d6b1b0228140f1819f0e3e082c0ed844d185d0b6e0d385fd0456076c0cf85cf0ba235fc21b8975214a4b7215ac1a70b0217f42e785d11b9e0ad411581db033e35fc4ba8538856b373c0d385810bfa173c2e885cd086e36244788d808387027c54e81c28493182434a8ae883873b4ca7f8e3f12ea070a0d3c1a703ad07a62898068834f53fc54e8437087225d42828017034e07a47028ed31d9e06d4018824906763aa2124c5d30b9e04c415a8db510c23af44238dcf1d86120c23041e9836238fc0e1d5912075069e54e85d30b9e17442e68be517da2fa45f586a3089a373c44940c1813e075c2e785cd0c1e18bc0608a9d0a8e06c45f681a717d5030654e919e813f0d8c0eb8147013e14a406087410ba6173c0f681e90e7a17346b48d6b1aca16c42f185af1aaa2f946b880bb20062b1c1dc83c12636347a060c5290492173c2e885cd093a129439980c11b1228146c085c9193611340e185350afd03069be85290e66128c2ea8fff0bc615f416d8fab0e21027e0eb937d1de600ec124937d1ff2174c2e6809f1fd212745cb9517134a35ac81780130b0e4e74441409f80e6173c2e6809f0906118442687ad190603047e782d11e9635047b783c501720c1c20b8d908e23389c382c5d10b9a0d0c7d68ef30dca063464888710ab9092612485f3a6fa3f8a124c24906c74df43074249a6fa0d8c27682491fd21974a8b87fb0e4a1cd4395801f07f23e2c4708ce9093e12ea276c697048a3cac3d28e2686c74df47ff8df910821f841b142499076211c42087e10ba6173c04f84670be6092477943639ffe3dbc2238ef2858b136c26a939d093e13cc5f441f19bf2091472241d783ae392c0f8937d1ce107c672881d71c9607c474183630b9e185c02184331056217415a833d1cc907c61b18e5103e23a24382883710561f220f8c1d71c96148c1b182c503e239da1b1c5111d12142474182c51cee075c7258705109a1f841a18e691ca21eec1b18e8f04e6554a162c1d71c961c4441d8847058a14442848e8909da3a0a162c7110f1e20ac162471183ae392c34b82451bf2395c7008dd11d1d1c160eb8e4b09db1a843ea8e7d2b3e211472e443f8d3604c427641d783ae20c443687051d1210fc73885d10b9a259c03981871cd11c3e32e826b0cd9075e21f8e7103ae14141624705887e39c402081d70a0a1c12383c61308651c160c4851b1d1e3a0c30995952b1110fe0eb85050a3e3a0c097958910ce1efca7f8e0100663b1a0f8c43f0ba61c120ebc1d71d1210fc2e98513086e39c40f88e8f09e239dc382cd571aca11fc24e8e7c83e3075c7448513004a1d1c0f481f10e7a1734382800f1aee2b240a78d791a420c3c973470583ae3a242898e01030a2d6a0ebc1d7153a39c20ebc515153a39c43828e0103ae39dc399870709e23a3a383d4550ba913c62258b3083af10fc0eb843f0ba2173439985d51ae635dc2f180731d6a13c22eac5d50cda196e32d83ea8e0b2a7473885d10b9a06142ab886d10620b163e48e5080d317442e681851bae0912033c06900ce0b1236bc0a9014e1a4a361c0370082) (ReplayFast.packedGroup 6 0xedc029d03b03a604d2001c5d1000602c4032805303e21e3c415805f1c72410444d864305263c2202fc0b100a6019402f854d0c0a01a43098037053618bc03cc343098101a602980650162145403484f11c89017e02f805300ca02c403c86131db202cc722407980be014c03286c3016207c43c7882b086614547028ed905362884757405f80a61a8404f804b0a464d4c2138f3f038201e43e784df00bd01e65b9809e80bf04e4025805f00f200b2029c0b10006027c2e985d1008a023c05690410a9a3b6408c813911ee043c2228053258a00b2087c0b1013e02b40478f151db2000c82080650f1e20ac3e48c9d0a22411a056c0651bf21e3c44c861b011e000c0eb8ecf1e12043c05641d780ca37e43c78899107a21b430d808f03ae076c0f18eaf0dca4cf414b8ea283c7027c2e885cd1dd632743728f0f0a2215520edc3431d29075e0328df910821f84309831a821f1b94148933c811f0194058851509e23c54032851509e202c430b87c90d1220ac0c3878f1f921a5c2e08f4080cb02c40ad8003013e3fcc3078fff1bf220ec42380650a3600147f4959f05a63d2a032c15b01623ffc7fc80651c4e07a43828eb680cb056c30780b11ffe37e441d8847013e1b5c0018ff3023223dc65f80651d6e019c087406582b6000c7f980b11ffe37e441e886d013e20ec42386d7011e3cac7798615007e0192047c60f013e046402285d10b9a017c0358eb70a26155c0c3808f053a3eb2058c0b10d4207560ea87350386007c44441d58482404c07941c384d61c941f540f39112191c32d86108167145403440b1800602c471c82451076211c420879d013e0b4c7c08f5b04fe567c79c81c3204502c6001809f05a61e947ad8f091e7209d47c040ad86863f0202fc1390b164f32001c00300be141428580ad01e610fc058405f8006027c059885f10721a5c079815b0c1e3adc79580691c4e011408c805e82b74dfc04f40f390be20e4001937d1bf213b47ff40b38006562421f809f016603cc07bd37f1d6d03ce295833d1f1902ce05680b1867a4df47c640ad813e49dc75b40038ba6173c2e88509015a139c272800301e502b62e985d110be1e5441c8831088611142f88654813f02b405881e303ae027c01e85d30b9e174428480b309ce1394079c0090bea0e3422240b3813e02c40f180ad0a12075c01e85d30ba2217c3ca883910623ab422140ad8162076c07b815b01e6179405680b3013e075476740b183b603dc0ad80f30bca178c24e80b105660b72056c56b015a182a0f1c09f01663af40eac51501e6076c0ad85e303ae173c0ea8d7525ba0ad20eac0f302b603dc2e885ad0b5e15ac4fc82491ae5056e0ad81d7013e02cc0f68ed309161a920adc0b303da03dc079815b03c63b620adc1d7013e02cc0f68ed30916056c07b80f303b6174c2e881d51aae3af40d3849d1acd07b60ad80f701e6076c04f85d303da19741b182db208e13c480a849d08a23c944718d6485b703cc07b865d06c64e340ad809f03ae173c2e8848b03622fdc5fd81a717f107b607b80f303c7197433681e3095e23da0eac09f0c26075c01e844b0861056e059816f013d03de059809f02b603dc0b7c5150a223b4a07bc1d702b60e0407b8461106e20ac059809f086a0b6c74a40f782b60e04059809f03ae173c2e690291d8603dc0d885ab110220c421a8efe82b703cc0ad85af0b5a1604059809f03ae07542408461039e20dc415816f03da145475141ed83ae027c24081cf0e8e1d046d788a51b550756079815b0b5e076c07b80b31d8616b404f842b0ba22784039857d1f721b3c2ec415b83b603cc2e785d102b61ccc0ea8dd513c21b3c2be41d583ae076c07985bb0569056e0eb809f0b9e03dc2408d5a81ef02cc04f85151d8503ce2e785cd1b1217346ae81db09a203cc2e68b6101ee075c04f848101663b0c0a587ff1dfd03de07b84690ff503ce07985cd17d903de07985cd17da03dc05981d702b607540e78f8703623a8a0eac09f03ae122c1c08fdb08d23e4207bc0f30166027c0eb85d30b9a301c6d18b7901ee122c0a58ed2836b00842e1415b8166075c0d781b51da503de059809f0856174c2e686990a5a3722079c0b3233e173c2e68d890166076c2da873309b60f94aa540b383b607b426883c703da02cc1e283810e66326c2e4839d2b5a075400f80f30afe113424d40f38e66075400f89330d9e1a842b6820b01e6056c1c980b5058e0d8a079c0f701e60a0a1e2c1ed07890f1e1ce81ed016617442e685290a460e042bb85790eaa07fca328db2873b173c2e68d8903db02cc2e781ed0a520e046ad85d1034e35621c0c09f03ae1204245902883db02cc04f81d703da12042459029068a3f640ed873301660cf47cc85d10cda536ca96857d07023d5c367839d1a0d07b63a085cf03da355c6ad8b57078e16c42d78be31ac60d0c20b83e8878f173c6ad80b3013e4e9c1ee8343068a105c1e343e98e0634721eec8951a850f1e691882d1ddd0f162e68d5c834f238c3a681a6836714dc0d985388167197405983638e5619b2059c1db06c6127c05995ad0cba545c39a8725003e13ca1b1d2b5068a0b5a059c65d03b60cf4267866d11ee1e0439a87250976184449a80b286bb1ccca8b42dd882a11520edc2dd0c5e027c2e785d1067a13ac0ed83b702620f7427388670fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x72404b8db703a253fc0e5910921ea527420b909109161204889910d0cba1fe43cb87d10b5a0d6a0e8c1d1221e003ca7f910900420a8487a81cb039e105c23c80b9221a074e0fd8c4683a3003c26d84d50f4a513487a84170171041688a910f020a0a6403d896d055e2a5208ec11d2211072e26d84c7221d07260e790f4838302ec0e741b1849a230c3a1835883370a2c14a90e682ef3b141be837682df334467f415b919e236209cc8ff148904d612f81768267104481f831482630c5c1d540f78c72034e010907881871a046a09515039502ce582836f186102c632f864a80eb18943a780c31fbe003c3ab807520561982056c54108da1e1426840a78c7a144c87c40a58eaa1b3c30c40a39cc6066a033c0671e51028616c80b8813f4e1405c408f839e066a03cc1b121f901d61fc864a80e30a9c157806b12ad01a61a182a68007000c1b8406580060b0a02fc003072d014e00194f48083000c3e34037800607ca012c0030f35007600e8a0722950076021803f21f1003609280ef062500265358d9517da169c6bb4005939a0cd2001c01d004a3c5400286f30386000a002c025001a00240028515028e173c2e889511c1656445af8b5b16ba13bc7844025801a009470a8009004a003401b8e1d030e000c00e8e45000a14542e885cd051253ac3ef886f0ab21b7c0e140378006007400680251c8a18a400480050a2a1bcc326827319b1009600480050a2a0614059401d801a00240028515004a06147058b9b1c290036006801d097d009600480050a2a01042e885cd26761c1a006c00d0012001428a801d0162153200ec09f10ca000a006c09f008a003ca008003800600347168009000a145477c80b3030e3ecc050808f203500360018009000a14540c280b31df10016001809f000a4dfc7f1400582b60014713860f10ca027a002c15b1ede056c779800d1ffe00240c281c30de63eb414786df0066183c04f85d10b9a53ac3eb87df0fba20dc3de886f101a158c2ac83831fe6141428984011ff23f3c00282cf0d2500360ad8ef31922056c00495911fe61a840c285d10b9a1f7c43785570aba141428986df1c1a3fe2004c09f001203dc004809f001a032404f80a70152012c93c80250a560cf41a28ff31fd23d2c7c682bb1f9d003600e937d013e012c0128ff3067a0d0c7c6800d1f5900962918f3e801b183c006809f009604c434d843f10ce200418f834b0266271c795401d801a027c0e8801f0611003600185f28013000c04f80090d420034025852326a6009401b801d0826014c29a8fd503a23cfa00ec09f0a461a849a9801d11ee012c01b8c9d1e7e17ac184874d27c1014e04f85230d424d4c00185d30152029c19e84130a6a32747c990151ea2401423f943a806f08ac79f4025813e148c0258037004a072479f4037813e148c3509353003a23dc09c88330096000c05188e9005a1a640388511193a4052012c09f0a461a849a9801d0096009405281c101a5009604f85230d424d4c00e88f7009608445b987ce803b04e40258f3f084e07040e48a6510f605e4108400d8012000c04f862f1d7a003408d8113027a0074012850502de0f0c875856f0a6a137a012c5cf0ba217346c088c11b11007604f8113023604642e985cf0ba227dc6b38d6913ea033406384ef07ee35942b7816e801b003400e8025085601ca012ced91c0a17442e68eaf031a1b945ae8b611d6a2d9200ec00d1c0a23dc0018ebd0c5e174c2e78629003a3abc0c68b5f16b21c3425183eb038500760018ebd0c521bcc323400d80063af437a809e8013000c04f80091d7a003437a80091d9e14240018ebd0ba21734361801d1db202b431485550dbe193474a8273122d00760048e050d863b3c2848065003a0634757401d913620ac42e843f066e3aa2006c0091d9e14240018ebd0c5e027c2e885cd02321b0c75180ad0aaa1b7c0e18ed917363a52004c0030e8a1cf42e885cd00d200dc30b805300ea063409a805f0f9220ac418883710ba21b42aa86e71166007436f88a701f601e40e98003004a1d1c2e985cf0e7a174427384e5001a00242fd85b708ce3dcc7bc868f093a35b200ec07500be014c0c68079026a014c03a818d006e000c2e885cd0f9220ac418883710ba21b42aa86df003a074e80781c38c52191a00ec003013e174c2e785d109ce139400685fb08ce0d0c7d98fb90c520074531413580a601d40c6806906863f2203ac06900ea04d404f800f0232153209ac09f0096000c72286051c5a046c08986290732191c32586f3054a38442c186e1138d01d6001809f11ee01d472286051c5a18a400e954503861b8c079401d8036007203ac00328ae01b409a83a6803b23dc9e68075003a012c0e081c90ac104d604f92c5197e019e0339456821f003c5164053806e010c04f8065076e02cc282851100a502ce2e885cd26761f22032c5d10b9a14240568556806f12fc2e885cd1e1214240598e0b006e02b42ab818d00c902b62e785d110d221b442e883114f61392034c069015a12fc059c003013e04645168ef8815b01a404f804b015a171c48b40ad8006403c1db806d015902c65cd8620815b4b0c04f408f97363dca034c0691c72142470587c91056217421f833d1c3101a630985d10b9a00dc02f8433106221b42ab818d12c201961a18eea80bf027c28285090a22) (ReplayFast.packedGroup 6 0x2e6c5b18bef10a2052c1cc809e80e7008431b8a29054d013e28a809e805f30741be8afa802f0d0c04e8011002e004c141802f0096013c023804300e6138415780b321322eac628810501762a52059c0b3005e011c270804f0086004400b80130506012c03982af105a2c245d58105152a02ec0c6904c820b011c02583e11c06529419c8de10cad02ce009802f0096013c023804300e613841579075031a2c22039c4e120e2475c8a391e3048e03fc3eb8aff15b21e3c5cb8cf11b5a4762021c04b00860d141f04043808e010c0398b7701660dd415286af03e502ce1578374810b0db40598c3c80e7010c008801700260564023845306ea105c5784043809e01ca01dc085008600ec86b4085968e45f203ec61b19e501e61a083e080cf03b41dc814d0b2e241202cc6d1079e4a1c19183db1d3e4f24258932e80ab105c01fc22d007e01541c88057896e05b4077943080ab00fc25b822d04e605b407785ef062500fe02a80570eda00fc5bb83d9264e364c1c88385292a316c6728cad07ea298202bc03f28fe0f649938d9480ab00fcaa38d90807f00fc5bb85dd28fe08b41ec8391070a52541f080cf00aa2d945b18b6715de2c245958b1b11960f8c4424055896e093c9fc403fa8fe2ddc10f8391292a154c6cd8d971ac2317c65886730602175a019ce47271212ca00fd2b50cd215a2003c1cf000300fc019920900c6007c87e91510c2a000400385050a3e481409783371292542201fc067003e43f40c281e8800f018c21d8033241241dc00f90fd030a34f400091510c2a018c19d927723d642d40428eb9035e01f2000d15100ce00cc9048063003e43f47bd91cf025a00fc8ca823b00f2041483b8d3d00b2061464889bf0a160e843eb87df240a47f43f581290f4649dc35086351c8e4a5446e8001216a184416c8349000e015c02a8215035e194415c831d063e1c0408e4105a39e041403cc0670a0a008402cd1510066482400f90fd20ee34f443b403f8066482413d8059003e43f40199209007e09ec12387df0f460414485907680cf019c13980332412018c00f90fd22a200fc30a810f20ee01e40c291eb048e1f7c3d188dd000201f493b845a821f019c082c43b00c501e60198341055d019e0338033003e43f483b818500c6147c902812f0a0a09cc904950f22a1019ea7f806280b300cc9048615003e43f4031851f240a14949038505092a4dfc03c4033803e43f403194ff20ee00cc02c91dd22a21124a7587df0f7a158c4ba920480b31bcc02c905b00c653fc83b86f300b24e048fe805b003e43f40c2915104ae021202cc01f21fa018ca7f9077030a4544139829f232a0164042406380c6007c4c191f322a2171c66c4063803e43f483b8185130647cc8a8895f239e0cdc2ed91dc803f4df400f91f322a2018c66c8273004234f200fc06723e6142490295390d42144490391510086018c28292090e660cf4706834506861b7c75a86cf003e35344a48493232a14d44ac863502b639b2033c5050879018e082920500c6142428381c323e5018e8a8806723ba0414902833d239e018c8f9824d23fa176c087907680c7018c0e1c527240d019e03192070a4e01ca031c105240a45449be91f300ce1f24415885d0de60cdc8e78063038647f2033d15126fa47cc8ee80670bb641da033c00f26fa47cc082920522a21604033850c820b0d0c082852108790416082920723e614448a88cd904e6243c3d341058d4214740828e0c80cf019c69f426b929243f48a891f309a64822118c7e913fe08c2126c06326ea1f22124c36f156109165698d97061e34aa120cce319ce1314672421193de2d5a0fdc7c5022204ea0b9c2f10eba08ec131836503ee05ca04ec1d5013a555a0f9c62b047603ca0b9c173135507c68a391d7182233620f6c0dd0239069e2d681a680f301e485a41e9804241da0f1c3f90c8d076e701853a8393072421b4085807e100c04241d79436233c17c41d182e626b20b7c17702dd072e7ef93b70c8d04760c98037102a0eb208dc3c1115d040e02482e2813f040c8848a9d013d040e87a81d721ce072c82b811d222a0a4c30b82d5003e040c88790f5055e13d487682d3033603ec08d811309ee50cc09d84592215066e26d841706e9047687381cb20ae43d40cd809f19b21414a9681058e661bbc374845e813f027c848911321ce43d40829115051a0474884848b0a221da208ed0e7013e424487a8105222a111c3eb878f222610e40e78013090604748864105a1ea027c84891130206443c0e58105087210dc0e78013002e120c886865d19e2545c23a849f0942237c561861d0e12180431583f90fda0a943c08542820b072c82b90f521ce027c8488105222507260ea86b10dc504760e590570206443c6e78cf11b5a442a082c11d0916442204fd37f2212444c87a81cf08fe4434aa8865d0cda0b4c561809e8207040c84881c926fe4422081c1030396415a081d0e7020a445487a807b0392442414582c5221a040c2478491221655ec1529552820b072488484b70c6e041487a41c9a1ce0724848842b21ea072c82b819b01fe336423c8485221a444c32e8d110fa1072624381c88397074488794ff2212072c08c90f503af42440e7848b0902444c1ae910c83a353fc88481c9090e11e487a9091221a0b5402282d32aa202a4212809e8397)) (q (ReplayFast.packedGroup 6 0x3ac04680010c1a2b0c24b411f944248d401d80eb011a00049368297106a2a5208cca21055d03ae075803b807602345108105013a19d2082c09d055d03ae8be8001144248d4144803b246a000416a82d3249a103c2ef40c3a0720b4c48782f4807728848be8001246a0a2401d809d24da1b949318ecb24d90236000917d0e5e023413980eb020a003c08b926d0076288491a82a70186498c05c861b04b2546c36f8a14818704140078a21018604647118105001e023451082a72af60d4c06181190c6a3a0452540c394420414046800f0186076208cc105001e023451082a71cf655ec74080eb022e00041f0822f03ee4f6c3978f37157e18c4963835313c60c8c7cd83e70c7611ac38b878b07250416510808d055e197c09140eb81d645f4027872f00024c9405c40eb80024bec39780b8809f033c02740a3a51a4bec2de408d8e5e0004010817d2022031c0668a21246a0234989822f027e05b40c180eb026e05649c988ba811b00040be81cf019e45f4010908905160414935872f05aa002c399924d0b8a059c57040798b5204aa002c11900f2118c005811f0042003c0458119054e0f8400289e10d6a058c5d48270800b047c4f080210232047c1f0800f054e098478f800b067600141dc83cf2956146404684391d02022c13985050d6a18444708659046a29540dd83570a621d340d193910b0204ec0e780a2827700840468439023204ec05c8ad882770084046843904e612dc007813b084202e437284b8827704ec1be80b913d6095209dc4b712e5047e010800f0116023408c86af0016058c35c8e812026545c1f0833b12a60a9a04cc11f013223dc17b865d09122cdc26d84d50cda105c24f8781017204ec0e9411f813212240cd8b3681332cdc17b865d1fce002c04c83d7023e08b405c409985ee197424480990016003c0108e8101160234526853104c6133c9c28b3701723cec616901327ca3d3415342638132122417b8cf109a2105c13a826323ad09d620b8cf11242098e05c928f2721026617b809904c509a65f78a8b061e2f5204cc48905ee026426d814f093e248405c81d309b619741b1814f06ea23dc53c813b84ba04ea04cc2630942127c26d814f0cba19b43c085eb1b6e025c0fa847501320ff423880b923ad098e6db8cf084af1b145ae425596ce2d7c7538b44849f142c2b34183a112060c892424d89ba4d9a123c6b9013a20a420d8452847f0974a2641438286294a0a2cc49028a30aa10cc2190c9227ea118c4c325bd01be2a98c5e80670a04134806f0065029e31e80a723ed03ce32386af01e5089606880c9104d02ce0c980b2843f20a4a26401b8022006c13188cc842b07648b5897e83f70f3c1f041f38c0e0cbc16641f19b2e0df469441e98ce624220edc3d107b63fd413087130f85075637e8406839716a447641c3842a02ec2804135820a017409a85a318c104d662a86bb026a4cda0d2c15f07ca1a7209acc61020a164462c94d118be069c584854b18ad04165d581050b523182082cbab0b4a31545d58593026a1adc08241358b3e2eaa082cc5b020a140a025c3cf064608f458a8135009606942fb885681ab03540f592cb05f506be2638000831b12dc36e418b802216fa006c4b7001905d63b98a6081bf004406f4163972a0afa0aec03f130d027e04f8020802b008c00a415b8ef60952014c02905bd0566331863282a3073c50e414d85460e4a0a5c5890b0903961ff80e4828b0c1459c413b87f62382097c5a302570ccc99a41298b3a4eea087c7d701b2035c3c64105834e3162069c6af08e102ce49283c128420c0a054c6cf0b65029635992890db20f4a040c4db000101ce25b83132b5e131a031c4370d76018c9be81c929fe073c5108417055e1384837893680c7018ca7f937f087200444ba80730e9a1d3c39590132a2e136c1ab81db08ad01ce03184390022134421b84db01de280c35b853d014a06e2031d37f00e6062c07d81cf26fa2a7404086e300c607545ef885b01a502060e7805d0e6a1dac5f14073886e062c07d88f7039e000463186ad0a3e17fc32c865d0462294a031c96d039e000447b84c714a653fc21b956528aa1b8ca6d951711ea12b46a081cb055100e601c8aa2809f0084027836b001e3a040398063018e0e92039c36b001e3a0408b808b022204ec4284063873e013a016c0450152057400781110116046408b809f1d020a9c01683a500c6333495a8073010205d40b44063800a018c3e692ac80c7018c2ff86070e522ff423e4063805a11cc52695af028a0892027c02100c6057408c89e9009d027e08b823f03f501ce1678a12809f045c08c808b0222003c0548273008a3a0401681fb074a04ac09e807326fe027c1f68b6f0fb21e443ef87bd0fae21743e8804f169a054491d920f246e1a14a80854b0c8101ce139937f03e1018e7948119001e018c010937f001601cc0e780b31fc248ea059c29d007e379405c407380c6003c51491e2809f013c66c40639e524dfc010827300e6018c0598a29131e475a059c02126fe01cc03181170116044431b81cf0d0a11e423d8a0b10a20e645148bef16c648e404f82d50e66052c1d7872d1a75018e08c827300c602cc5a692350a0a058c02740b3853a00fc2bd80b880e704640398a29247d01ce08b8021011604449bf807304760a748ed92330d0a) (q (ReplayFast.packedGroup 6 0xf64696801b016a004c1ec8bdb0772014425b80278dfa04a40a0401b87b20f3c67b4005879e0ee40178051000a12dc03a808f041216841b59399060a11bc00d808d054a02b458b836f18fd006e25b8051077201d404785a127320f64237802f060a009c104836b079e00ac0028c21010a1b4400d81d106760182047c075016a004c1ec8bdb079e0ee4028802b096e023c5d386fd023d023e1dc802f00a202d400284b7072a55ac1528637015a02545df4075877200bc0158051016a001425b807517720e54ab582a50c6e02b404a8bca80eb0ee40178051000a12dc03a836b011e55ac04682a50c6e025405681131649023e1dc8075079e0f64028802f0ef200ac05a8013096e26e462181931626061c52185492582052c11c40758056014425b884b0b3e166c635802b01d60e54047402f8056014405a84b718ba52ac05880ed07720f3c017808d17de3664104846f199d00be25b8075005e04dc2378b3f0aa6346203ac4b701ca01d2076c02b00f23172072c84b0aa6046a058c05100563174a5580b5096e35445ee846f19fa0f3c03cc00507c2016651080b08057004c01582e109a100ae02880b5002612dc03c805901da1cbc5ed8101061603940158823114e1a2c08dc013122104063bc8013096e2f6c3b785e11116229c080811b06023cd208dc4b7023604042a98ca10ce6175c69b411b9aa605d465140ed80b201e402880b5096e0daca5280ed0ede12dc05a805100f201641b594a501da004c5ed87790bc2222c4538101144e0dfc26b8d53060211bc31383cf0271040658c817516a503b6185837b06f2337457e939880b301e402880b5096e03b4080830b06f20164592811b15cd0166076810106f201e4185836b016a004c5468bdb04e6014425b867316ae523c2eb9399137201640d4410181da02d40098a8d17b601e402884b702620404339813b0cca175c67c814188de2f8a09dc101026203b4546807900a202d41e7866500262f6c3b781398ce6175c1cd8779096e17849648885050a4c0443982eb27060b9c0f582b10fe23b849d58d30820303b41b580b5151a09cc02884b7177a328c0808b18826303b41b580b5151a01e41398051096e0c0413e813f127204061b98c8100b211bc64640ed816a2a340288079096e040405c81811a5a12dc0098bdb030203b464b410194da2fcc2cf8d6281db19cc2eb815080f312dc05a805102762a346cc8bef16c634a41bc820880eb2bec5cf820916a1014639780131a4e004c6ca8075028202d400984b700f22ecc1e08051028a03b403a80b5002601e45d98051078204041e78a2123a904060768051002601d403c80b51766050425b89f318822eec158938502023192076c075016a004c03c8bb300a239e440e880f1042201441283c102820c145108075002625bc07687cb161a02d45d98159026230dc09c8317056e31040c983030d7605fa09ccb0d06aa27f41258c19188104c603a801312de25e405a8bb302b20014368801b03a21a7c03089f302623102028c075002601e44bc815901d600141b581390da2059c4b7801b03a20ecc0308265064a214402882cb0fdd059e03a8013016a01e45d983c102b205045ed80b5002612dc09586bb0b0901e60a080b500262f6c25b830b02ce0de457c8b57078201e20b3c30b002612dc969866f0ce60764656415982b2004c76d4159816a050403a801302b20c2c99b41598026288c5ed84b702b215cc2b2415980262f6c5118b9d0e7e19bc3398159198e4f249cf8d1705622eec60d415980264cdc41188a7096e1a2a056c25b015901d603a8a2100ef00142294075800a0e5415280ad00ee55ac03a80132a2e0d5a056c08d000a55ac1ca82a50c8a09c407680d2811b00141ca82a5205603ac00986d104be074403088c7064a21446d88051058e02b404641418026364209dc0131c7504de6f78553173d047e0948be2816b0014102408d92d202d2028c827011a0142089c36f1915040609a8181161a040463640eb944200140e482af0026287c1b49336802712dc02a80eb022602e40098ca5099e355433b8d5f1a3a2d5c10e933507720f82009c055144200140098105045e195c9a5955f03ce2462009c055022602e4009843900224df421b81c91442044c1178005118a404c157826d20ba24da009c01300aa044c05c8a2101d62b62009ca2101d6133c678865d002610e43fd8098822703ac117800527bd040610e823681d728840758055099e12dc067810102260da462e8c4517562c24629821d0ce24cd4a4c952f169602949a5411381d608bc089410181d608bc08081138c9e079caaf410180aa040427480b8820303ac1b482d5019e002c02a800501f6040405c8a4f0a7e2d2a080c0eb00aa4d2c06680c700aa044c11780050172002c0ec8de503161aa40b940eb94420014058c2a5055e18ac05840e385160002046c017026d01b604e803ba4da00ec046800101c60b6407590d7144248d46a0829705a249348be86eb0802090c3ee87db10321fd41888101211205ec03682a7023e1c640e083c8823f0bb412e82d11442515c39380d3028103ae07184e90075038e071800101720f64510803b054e3cdc73d92c72af60984157806d011a23dc12986d51b6e07cc47040e3a4da00ec000817b1c8e42248d38a21246a45f4375803501c500ee08f8a210076) (ReplayFast.packedGroup 6 0x2b0a021c0371a522ddc0218d9920da38ea021cad1006e34a40288c5d038a0f3468582b116ee365c0218bef1086073a021d01d1c1d00de47b83ff017e0dd40218221061e01bc0368077010a36640468037101e207445a8093058202540174037811a010c18783ff06ea02fc47b803700ea19ec33f806728321fbc59a406785de019a049c3ff013101d647b80bf07fe0dd4021830f00ea023401b806f00da01dc0428d9901260266a0c8e6081271bf415882cf27d20ea45f7831703ae0d1a01bc3ff008601bc036830f010a366437e8077017e024c1d682b1270a35b406e80bf07fe0dd4046804300de01b41878077010a366437e809304421dc4204882507de00dc0174093811a010c18783ff00de01b403b819301262fbc6c883e509f6136c9144037806e0eb40b582b12832339a049c08d00860c3c0428d9907fe01bc03680770326065c5f78d8b07ca16c434e81cf245a057c2d1835a811b0ffc021806f00da0c3c0428d990dfa1dc403b822106ea02fc1f7836b070e0e54204802f19ce0914412881d02d61b1c0df880f00a6092c7888e330a9619bc6c180d5034e00dc0cb8d8a80eb2884021830f07de02fc1ff8375044201bc0368077010a366437e809304d201d404c8ce7011a064c3b88a0d141209cc0178e6102d6102485d909d0082209409694eb0292043c01b409984b22664a0c83611ada0ac40b281ec81270ffc021806f00da0c3c0428d990dfa01dc1ba8273017e23dc1f29473005e28841608093012b39840f881711f6a194a049c221151e2ca42c094ff013226f2046c1c10085021602183ff00ba09a40e083ff008601bc036805d04d2064c1f3830f00ee021416b804d056202346c585930d4e4efa046c043061e0ffc02e826900de01b40c9807707ce02140268a21218210145b48d910b5e1af486985a506b502161ff8375017e28840474077877a0eec6cc805d17dd01be021830f07fe0dd405f88f700de0cac03b8d3a80870ffc05f8ad1010a1dec0218269011a2adc19586ff184e2b5456680b707820792047c5970d7203d45578452811b0ffc1ba808d15aa2884123408d87fe010c134802f15a21dec37e8bb506b6073c2d484e30d760df4122404387fe0dd405f88f700ee2adc02181ce80ef309c06880768087288402e8ad5077a1bf41ff802f010a0dd405f808d008605540af80ab06b61d742d1825104922a3a046c05d15aa0ef437e83ff07ca00bc568877b010a0dd405f8347062e1c7454288b906fa0dbc407824515620ea4158896a810b0ffc10e802e80f315441ad4077857a0f3c0d080df13ad01d618b83bb0326532440a87cb11e6073a037c30f017e01bc37f8d8a80df0f3c2af83ff00ea09a418780bf286a35b415e822101e201dc1da8201255a17e40374077857a1c2c6cc877110e901d618780bf286a35b41ea94d70e4603c438984771b1601be0e784d502863d7a036ccf7061e342a033c09d054d0186399809880a3019c02893b325010146028806100de2e34036405180c222a41c5841700a101be93983cd00a101b603080671d2213646848d930f663e8c1c883d912b62fb46ca83bf245101865bb806700c201b4a4b40618bba4a041e68061167a1ecc7d1806f15dd01862ee9281079a1ecc7d1839107b2154c030840f17e24d846cd406f88de2d9a033c7b31f460e4420b8b7700ce525c028806d9eaa01b41838e3080db154c5694067a86a019c5b38a491b35019e9c282b1289a092c4cc80671b2634245f68b6127d63392033d3850562131c03092d729c62fc2030cb3d0aa63432028cd91159e0c1c656402f968a2d8c1878a7e80273a5c27f8320800f0014017807b02460014017807b27a60014000872d000e02e432f80c2800f1cb4002800722e60004067802f00f634f4002928d0172019c0284007805e0014071802f00f600149e98007005e001407d801300c201b49308cbb24ae0004396800b1a8202e2036c13503ce497a030c02f00f60162009c02f00f60164002802f019e004c03d928d0e5a014605c952f0b322d2a017c005005e01b4a7f801b000a00bc9bf806c805f00bc028800680ab04f4016405180a2031c04f8021001e288416a8e8104de0d1a028ca210b8e0154028800f000a0084740900b0002002c32e8fe7211e265405c8215273e4e14049951e80a3171c02a9511000a014400081d90171015600280010856073451e800b0e661b8c0b180b919b201548564051800a26546278fe70bfe4a8a003c005000d00be00290650c2e03ec51093d320fa112425590830002100412187db0fea0284188402b94422a4a00dc0050245004e0008005800a1ae435e801315e100160028079016a00ac5d5802b18c2014425b85a100360f049cc81cf00a2006c1e082e5005d006e015801b151a3112013c6812791006e028802b0036317c3978ee6803700ac00989b7005602d4009801b07822eda00dc3ff0056014462f80b5096e154c57282090b420dac8279399027e006c24c80748037014405a802b00ed00161dc80b500260f645ed806f00a212dc017802b079e001400d802700c101de25b8c5f0aa611bc572406f800a00ac028807700de2c4a03bc341000a01da030c07500c2346c2a98b4280eb01bc582406180c22f4c10485a102de4e641798c9280c3154c57582090b4205dc9cc82f3060a2c5a002c0050037)))) (q (q (ReplayFast.packedGroup 6 0xfc20b8d2900aa366401d821d00a639841bc86d118ba076c27e8d0b044a0ef401640558d72014e0058682809f0f945f7800b1af200641f383cf1b3202cc685402f82d64e746cc8b630f0a4e342c0802e807f2d8c6c8800b0a9e35e2017c785043a00643b8840d104a206c41087c1001635e489d94bd096e00146c58ad1100e223c28581eb26cd00b60058d790032248c9ce8d8b1b321634753400b805e00fc00c802f0016006e2638080801734a400680052572006c5b1802d009e00ec6cc8bef005e55046c8877d00323b44685800b2685013e003800d005e089c06789ba807f013c01f8c2d1c75013e0178019035e00bc26d4031800a136a017c04f1b3216e40278d990f02357c2f3802f2a8e34a40168d8b00622fbc2c98d970032013c6cc9397085a20943da87cb032a12dc0028ad129d202ec1dd88c51432342c0fa8599195d013eaa38d2900622fbc0168d8b0032165401e40318b76013c5688005001a00c40a380cf1389013e0178d972a8e34a45b1821d00324e5c405882510361ed441087c1273a36642dd802d1b16152c6c192dd28f61d3425b804f01ce04240f581ef016e063c0a38d5f0bfa1644126853a809f2d8c0c28031aa8e34a49ce8d990b7608ac0af80e107ca342c1de8030805f00b46c5801929a22fbc01785810b72366401e95471a5100f610b83c11d4d00bea68814f16c634a435b803b1b3100b601e8d990d6e00b45b181a7005e360a01ec02d034e360c01e94d1005e2d8a01ecb63007a00ec694403d9caa00b60168d9109f603ec029402d95a200143978d29005a3664500803c805b2b445b18007000a00b40cf9599044e2d8c003800d1416364418989bb0c3e032c06285ec807b2d8c6c88e3b0a9202a46c1403b80322fbc016821d0ee21c641ff8d3b081620940038ad10396357a016c21d0ee2006438c83ff1a76102c41287cb17de282c25b802d13ca00f46bc803b1b22154c2d08b8f1b2e15240de81eb1b06061c0c29135041a041c0bc8ad1001a2144090403d8b4e3cca01dc019005a0ffc38c89e5096e069c2d68d832b4a00be2a58d96805b02dc25b8bef1abe02ec568800d0245006e00680052519003e00d800d944200bc0108273001a031c9bf82070222045c06780070032003c0278e81228e452c428826f027a438c0169153229e143c23c8d570d76398a017c005000e00bc189938f0e9a4e4c1178a2125ea008409293db011603a401d8857142900ee002802104e60064a7f8a2100761172017c02127ea003c002900b01de26545108e81000e0844786802f00960dbc7118241031a0d4c143842904c23e2c2c1402fa7ea006400294ff2016123c510800701f6475c855803b007a10bc5128a0323c2123428d8e6e803b1b7c00e802f01fe455403e914c80a70064040405187a20f6a025c0431602012c1be8ae280970844021c05106fa2d8c021805100960df453f84c91cc5012e1be8b67122a195c50a836b00a6012c59e405386fa2d8c50a865705e62644339877706d600641de851913d62bbc2058115103a0c5c02992c704ad0146021801916ca366c10e805115a6398c02a8d0d077a1bf49f385a90a322fc202aca150cae283c1b5804b809607ea028cb651cc613240f84043896e010ca148aaa8087398c26493968083205c026403b80322bfa01bce7b054d00d65108104805f00dc1b5801923f247bc30d803b0dbe1e4c8a583690c7e226444e878f0f4600bc83a82af00b6321401a8c5d0986020a017c0190dbe00dc8fc91ef0c3600bc87c836b083601aca2b803706d60084740801923f21b7c3c991ef0c360da431f889f0fc200bc87c914b00822dd4857404184de045c08880c50d76180a01bc0191442475a017c147003a3e848a5400d801a1cb200cc019005e09cc01b80b9007e05741b44037803200140178273004240440be80cd018e001c9898313289a4e14957947102d20a0416092e9138e1b6c27c853a805f00640058019005e1cb401b402f85a200640178037979e02e2017c019001b521c3a7803f082e08b4002800700ae0f7c00680c706264fbc1a980ef024e01543e24019806e014400c8245005e4f74028837500ce00640178a21048a02e402f804107ca07f403c404180a202e41ba80670032288402f8061142a00bc122803719a60fcc55c8043008209a202fc2d3293a555c01587b705910106696816b043609cc4ec80b9184e33dc482881300be010418c80d701fa03640a4823280c301441ba80670032285451080b9009a023c03094ff08a5017e1df86fd032605ac3b9811d00be0ac433893851a3d00660288375072a014401b80190d7234b200cc051003209a401b802f00de33dc021876d176a1aec1ad401980a20dd405c806d04b600dc47b80191a4e08ac1f280751a8e2abc0cc8189055d0066028803700de33dc02e8d2d0dfa2ae4017821b0086132c00c407587ca268c06940198032073a037c05106ea02e4036825d11ee03cc02880b906ea2884a4e8c2680db01441ba809d0d55019e02880b906ea02740b8405196ee01440339547266d019e028804316ee0c34569806700da29fc5c98553264e2b3a036c38500cf010c18681c5079a2adc20b8ac31fee2b3c56a8a8b04060ac44e14043806e2b44694805118ba07141e68d0b00864e140338d991442105c7fb8d9125024d145f740679442) (ReplayFast.packedGroup 6 0x540078c2500320084510802d1635009600c809300c500560178d27002a31141968038802b00ec00c800b00363474019803900061db400a94d117aa30e42d48024802b002c68e801b000600e43b68019006634842d1801517aa30e4012c7b10f6a22844558024802b347400d800b000634842d1876d003200cc01a8015115622fc012c68d0e7e1c6a00ac039002a006c00187b510360424086848103d6036c9d58c97004a349201dc64f004209e403c9078806b00d400c80931a3900d6010801920e900ce26480388063232c44388a10b421bf41df932c804f071c11585bb00ea5394a3d844f000d008e0ce94690eae232419482bd14ae304c06889a2800300c4000401b8e661ae435e80270cd600cc01a801b08ea008c87581b31d5500d601d8027000e00d402f844d0d7a1ae4755403b804e001c01a80570f020e8c25a40358cd6180403e40338f021ae438481e3144200cc9ce8829054e022c0d6800b1756007c62293cb00823092019c027043e001a013c6b92b3a16e4a9640258b6208ac2f4819f0b6208ac1f281df03321a740688a1b0c5a2162001cb67005e3654001836b082e00940018a6f0cca2c440ab8c60804b000c00580191a1e00ec5f980251a5a29bc3328b1119ea318440e86bb260235f401a85451b0d00960178d950846000e0198059072a00cc13980270016018469686871042201410d8d9b0a960174675816b1dea52a41258003196620fca2681531ae1000e013800b0d0e20743bd83ef0ce6036c1748003004a0ac403286f903225284687405d80660e1c02c403380160064630807f00ba01641c48019004e002c0308d2d0d0e20943da821b00fe08c46b88c61103a4c0441088050f8233ac0b58807011e32cc34080f900ce00cc17c4067828e00bc6ca8785004e002c3438825103612dc20e8d63016e02ec5f9822b25ba52f4a67947d1afa363c2c0824f1a1d01860178d95208a01641c8807f18c2002c00c805d9b36193c07b4059805e365420b802f1b2a00a40058d2d004e2fcc02c8d131ae101665f98027001634b434388250f6a1f2c3bd821b0032358c05d8061187228640858185196607ac0db9435120900ee01780291b2900d6013800b00320e3c74b85cb049655bc659402f8bba0212014c05d005e366c80e805d1a5a00d400c805d06fa00ec6b185510a9635f46c385bb25ba019c3a680c901a20164014844f00ed019e0498a21166d00ee02e801900ce001c000403580ba2d9a017c785203a0064115805d013600d46b18061000201bc0488011068600bc01d8b108123004482a406f803201746b1806100022d9c04d814700220e54472403580f600d404d403b94421b44378809100de07fc01d409b8042407400c805d1a5a31840138b67144200b2049ca2129fe4df40e484e1055e10dc54e813511ca482c35d8092813308aca254097812e00648eb4097a9fe00ba04acc6117563b9462240938cce2c22048c57d010900f62c9803c80970ffc025401584420052047c2ff0361023626281288117551c0424087a13245548a58b7d229901fe5b38c6100fe009a042c0190009006e24e8006800b001400d4083800a040a040c005043101f647c827680f300141ba407791f2351a03ac8f903c101ce002809a80e3001433a406f91f20d7a036c0050a5d019e0028cd480c30014665405f91f2234a02dc8f90ca5016647c93e080af23e41054055800a36da029c8f907e1013647c8610809300145534047800a2a1a022c005154100fe0028aa88073001455c4027800a2b5200fc0051529003e0028a9e801b00145524009800a2ab2003c4d5000b2884a528005000e003c7868009003e0134002803f000e131406789b3001a001400394a3165a01cc1f38313003247541dd8d09004e02946568e470da60902006c00d00b1007e0038f0d0d72012a004c007000a003c9f78f0d0422031c066801f0012012c1b7834f0481002600f800f26fe09cc00c80090a0a261200fc007000a00fc00780cf003e3c349f789b30422031c06680b70032528c1bc815b104a1f2c0048505008a4dfc01c40459ac6280c512873b0f9e08346ad4039800a00fc00380cf016e131420f8de7079e0ec200fd203098a1bb2004c00f019e006400280090c4500160078039003e08ec117800d000a4e3c3a693db018e22dc0514039803e08bc006800506a2170c1178057000d007e00f822f000e015c00682a4803f003405e4011813a1aec00880af1c45004602a8011001a025c3c2852f1b6e016c01c955f003e014c2e082ad1d6a296a00fc4a10ae2053449e84bd003e4ab4038403980b601540248045008e0044006852f1b6e025c47b81f90bca00e40538d571d3a313419f81b8807317940fb81f50f0a00e43668a210ded00e67e988f7010e0f0c01c823f05fa0c9a02dc00d09a9015604e800d012201ac04b8053815e0a9a01bc575006d01460069456809f0f94115819f0b6200ec0ee815f28b100ee1f281df03ba06642c58366805f0064838402d86f24dca00ac21b1689002e5b1803f1442105c694804f00aa3664510803f082e34a45b18053001635e450580191abe168c01d822b0d5e00b40ea8d0b033a1dd430886cb00b631740178ce700a2005458a82671a8e0a0c9b8402f96c600fc017805280b706743ba8053007e1e145108a0b0ca61bda016cb631442)) (q (ReplayFast.packedGroup 5 0x2c0c385150ab600240034001836a0002004c0031442243c5bb86bb18aa004c1984005800628840104003813a000c1ca86bb08760aba001c2730dbe0e5435c82af000a01c400c801f0022000c2409517001100161ca82af003200143c280c080430da400040038006021a00fc0032295007600190e28037000c8a240158006451a008c00321310036001912e8017000c8a640098006453a003d1530007001c042801b092e288400184e10002001e04e8119000753fc001809d00a201ac0d54003944253fc042801b013a171c000806d00aa106c038806b0022003c1f280850036027420d8009000e000c0358b8925fd000e04285c700020274004800d1e3e000c1dc84b7082e01cc00d841b0496002c11181e90fe600e2008c23d184e4bfa007cbc102e2390a004c085082e027403885c7001a002400c8aff0032002c13580430065002604e81cf1a3a0024135400d80e2006c008800d0032545c4b8400d9d6a000401b8019003900262e3807b01fe012c04b40018012551c00c94a3000100265848015043a006400f800f001a005400783bd0772002400f8c5d0ef62c2461f802318a2000c26489d30fe630d41258a2107b5003e04280290013002400f400d98a2317409a84c90255002662e8009012a3142004c01b0d721af47524003804230940048003005a0f2c25340038006325a004c02f1959000e58d8003010a006c6594003805e32b4005800900063b946524003800632c4007800d0016002420c881f11422efc2dd815f07ca02640138c8f077a235401a400f801a00c40078cab034e06942a58bc28063002c0048ee5196e00340d3800900163b9401880358a9632d2018c003197900360068ca6801f002c004830f043a000c1ff8021184a2f24661822b07ca067c2d8869d124606640648a1b068632f402982ab009e132431b81330b1d003600185511961002600180090452000c004837d0016003c0b0881f114200340188047007a0112018c22b0b7606940af8049008a03842c8834d191d003e001800906fa0ffc10e81cf001e4fdc11585bb034a057c02480e10b221bec5488c8e801f073c001800906fa16a427186fb001b152c006400380063292006c00d034e0122001c00f00160c3c002800b00063b94264830f044200846128bbf29a2329c58d812f077a323c1ca819d1be21dd402d8eb50a8a32a2001c6b9000500b6016802f00762c7a016c02d005e00d401d8cc8805b00b401d8081006200bc5e24031991e00ec0208031007e070c65c4031877e1bf4046803109960112020c02f198900ee0108e91184900d60108fa3184900b601087b31849008604282732a8e) (q (ReplayFast.packedGroup 2 0x5c00280011442022c323802b002a28543158212800b000c1a18069055e01ac0284003813a006451082af002a0074000808300e201b402a801f0f26022c50a820f001e0cec044801a8003000c0038343000a246c5bd80010099001e002800312362dec02686291442243c01280190dbe007400f8015001a) (ReplayFast.packedGroup 0 0x288400180010c9e0082001c0190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33190 : (runProg 6 (evenMask 217) (s33190,get4 s33190 0) p33190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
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
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,Z6560,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4570 u36 36) u100 100),(R Z7542 u88 88),(R u79 Z748 79)⟩,⟨Z1617,(R Z5163 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2531 113),Z5955,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3746,Z6829,(R Z163 u36 36)⟩,⟨Z977,(R (R Z4742 u76 76) u102 102),Z977,Z977⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z6078,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z365,(R Z4051 u76 76),Z7095,Z365⟩,⟨Z1189,(R Z4922 u76 76),Z1189,Z1189⟩,⟨Z2134,Z5662,Z2134,Z2134⟩,⟨(R u63 Z3137 63),(R Z6204 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4248,(R Z7265 u82 82),(R u44 Z578 44)⟩,⟨(R Z1416 u26 26),(R Z5037 u76 76),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2348,(R (R Z5775 u36 36) u100 100),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R Z6379 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,Z6603,(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4604 u102 102),Z7597,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z5986,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z6909 u82 82),(R u1 Z213 1)⟩,⟨Z1006,(R Z4804 u102 102),Z1006,Z1006⟩,⟨Z2007,Z5462,Z2007,Z2007⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6114 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z401,(R Z4096 u76 76),Z7124,Z401⟩,⟨(R Z1260 u26 26),(R (R Z4963 u76 76) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2171,(R (R Z5710 u36 36) u100 100),Z2171,Z2171⟩,⟨(R Z3201 u54 54),Z6246,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4424,Z7343,(R u79 Z656 79)⟩,⟨Z1455,(R Z5056 u76 76),Z1455,Z1455⟩,⟨Z2364,(R Z5791 u102 102),Z2364,Z2364⟩,⟨Z3355,Z6426,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z6663,(R u1 Z44 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4646,Z7663,(R (R Z885 u22 22) u26 26)⟩,⟨Z1783,Z5254,Z1783,Z1783⟩,⟨(R Z2672 u36 36),Z6016,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z270 u22 22),Z3879,Z6971,(R Z270 u22 22)⟩,⟨(R u86 Z1053 86),(R Z4856 u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2039,Z5492,Z2039,Z2039⟩,⟨Z3018,Z6138,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7191 u82 82),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5000 u76 76),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R u44 Z2243 44),Z5734,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3239 63),Z6283,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4478 u102 102),Z7434,Z702⟩,⟨Z1516,Z5095,Z1516,Z1516⟩,⟨(R Z2395 u102 102),(R (R Z5814 u102 102) u120 120),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3434,Z6471,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3701,(R Z6752 u82 82),(R u1 Z102 1)⟩,⟨Z952,Z4708,Z7715,Z952⟩,⟨Z1893,(R (R Z5276 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R Z6048 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4010 u36 36) u100 100),(R Z7037 u82 82),(R u15 Z315 15)⟩,⟨Z1136,Z4899,Z1136,Z1136⟩,⟨Z2095,Z5607,Z2095,Z2095⟩,⟨(R u44 Z3088 44),(R Z6174 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4194,(R Z7221 u82 82),(R u90 Z505 90)⟩,⟨Z1388,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1388,Z1388⟩,⟨Z2300,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z6338,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4527,(R Z7508 u88 88),Z722⟩,⟨(R u86 Z1541 86),Z5147,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,Z5853,Z2478,Z2478⟩,⟨Z3496,Z6534,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z6575,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4577 u36 36) u100 100) u120 120),(R Z7549 u88 88),(R u79 Z752 79)⟩,⟨Z1629,(R Z5169 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R Z5962 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3760,Z6841,(R Z167 u36 36)⟩,⟨Z981,Z4757,Z981,Z981⟩,⟨Z1939,Z5441,Z1939,Z1939⟩,⟨(R Z2881 u54 54),Z6087,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z376,(R Z4070 u76 76),Z7108,Z376⟩,⟨Z1199,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1199,Z1199⟩,⟨(R u44 Z2138 44),(R (R Z5668 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3153 127),(R Z6211 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z582,(R (R Z4332 u36 36) u100 100),(R Z7275 u82 82),Z582⟩,⟨(R u90 Z1424 90),(R Z5041 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2352,(R (R Z5779 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3300 127),(R Z6390 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z6615,(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R Z4616 u102 102),Z7636,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5214,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z5992,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z6929,(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4809,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R (R Z5467 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6119,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4106 u76 76),Z7133,(R Z405 u88 88)⟩,⟨(R u90 Z1267 90),(R Z4980 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u122 Z2181 122),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u118 Z3212 118),Z6254,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4434 u102 102),Z7359,(R u79 Z660 79)⟩,⟨Z1469,Z5062,Z1469,Z1469⟩,⟨Z2368,(R Z5798 u102 102),Z2368,Z2368⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,Z6692,(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4662 u120 120),Z7688,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1789 u36 36),Z5264,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2695 u114 114) u120 120),Z6030,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R u86 Z281 86),Z3885,Z6975,(R u86 Z281 86)⟩,⟨Z1063,(R (R Z4861 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2046,Z5505,Z2046,Z2046⟩,⟨(R u63 Z3037 63),Z6143,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,(R Z4156 u102 102),(R (R Z7204 u82 82) u88 88),Z470⟩,⟨Z1341,(R Z5005 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2249 44),Z5739,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3247 63),Z6310,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4496,Z7470,Z708⟩,⟨(R (R Z1526 u22 22) u26 26),Z5100,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),Z5819,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3455,Z6483,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R Z6765 u88 88),(R u65 Z116 65)⟩,⟨Z964,Z4716,Z7748,Z964⟩,⟨Z1911,(R Z5283 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6055,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4024,(R Z7042 u82 82),(R u79 Z328 79)⟩,⟨Z1153,(R Z4908 u76 76),Z1153,Z1153⟩,⟨Z2107,(R (R Z5615 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u122 Z3099 122),(R Z6186 u82 82),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4206,(R Z7234 u82 82),(R u15 Z517 15)⟩,⟨Z1393,(R (R Z5022 u76 76) u102 102),Z1393,Z1393⟩,⟨Z2319,(R (R Z5763 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3264,(R Z6358 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4546,(R Z7514 u88 88),(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2502 u108 108),Z5859,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3506,Z6539,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6580,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R (R Z4584 u36 36) u100 100),Z7569,(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),Z5178,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R u113 Z2540 113) u114 114),Z5970,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3764,Z6889,(R (R Z189 u76 76) u100 100)⟩,⟨Z985,Z4769,Z985,Z985⟩,⟨Z1978,Z5447,Z1978,Z1978⟩,⟨(R Z2885 u54 54),Z6092,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z380,(R Z4078 u76 76),Z7112,Z380⟩,⟨(R Z1203 u22 22),(R Z4935 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2147 44),Z5692,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3164 127),(R Z6220 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4352,(R Z7309 u88 88),Z618⟩,⟨(R u90 Z1431 90),(R Z5047 u76 76),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2356,(R (R (R Z5783 u36 36) u100 100) u120 120),Z2356,Z2356⟩,⟨Z3320,Z6414,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z6631,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z4626,Z7643,(R u79 Z794 79)⟩,⟨(R Z1735 u36 36),Z5235,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),Z5998,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z6950 u88 88),(R u65 Z238 65)⟩,⟨Z1023,(R (R Z4828 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2027,(R (R Z5471 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u122 Z2997 122),Z6126,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4114 u76 76),(R Z7176 u82 82),(R u1 Z426 1)⟩,⟨Z1287,(R Z4986 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2191 44),(R Z5720 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u118 Z3218 118),Z6262,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z689,Z4456,(R Z7399 u88 88),Z689⟩,⟨Z1495,Z5068,Z1495,Z1495⟩,⟨Z2378,(R Z5802 u102 102),Z2378,Z2378⟩,⟨Z3393,Z6458,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,Z6727,(R Z87 u82 82)⟩,⟨Z935,Z4678,Z7693,Z935⟩,⟨(R Z1812 u100 100),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z6035 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z290 86),Z3978,Z6986,(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5596,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3051 127),Z6148,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4172,(R (R Z7208 u82 82) u88 88),(R Z483 u26 26)⟩,⟨Z1355,(R (R Z5009 u76 76) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2258 44),(R Z5751 u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3251 127),Z6315,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4504 u120 120),(R Z7495 u88 88),Z714⟩,⟨(R u90 Z1532 90),(R (R Z5128 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5827,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z6496,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,(R Z6794 u88 88),(R u65 Z127 65)⟩,⟨Z969,(R Z4726 u120 120),Z7799,Z969⟩,⟨(R Z1919 u102 102),Z5302,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6063,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4034,Z7071,(R u79 Z340 79)⟩,⟨Z1174,(R (R Z4912 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2112,Z5636,Z2112,Z2112⟩,⟨(R u122 Z3110 122),(R Z6194 u82 82),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4216 u36 36) u100 100),(R Z7240 u82 82),(R u15 Z531 15)⟩,⟨Z1401,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1401,Z1401⟩,⟨Z2329,(R (R Z5767 u36 36) u100 100),Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R Z6364 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7523 u88 88),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5155 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z5874,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3524,Z6546,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z6590,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4593 u102 102),Z7582,(R u15 Z762 15)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨Z2594,Z5979,Z2594,Z2594⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3793,(R (R Z6903 u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z989,(R Z4781 u120 120),Z989,Z989⟩,⟨Z2001,(R Z5455 u102 102),Z2001,Z2001⟩,⟨(R u49 Z2929 49),Z6106,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z392,(R (R Z4086 u76 76) u102 102),Z7119,Z392⟩,⟨Z1247,(R Z4955 u76 76),Z1247,Z1247⟩,⟨Z2167,(R Z5705 u120 120),Z2167,Z2167⟩,⟨Z3177,Z6234,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4362,Z7321,(R u79 Z645 79)⟩,⟨(R Z1445 u76 76),(R Z5052 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2360,(R (R (R Z5787 u36 36) u100 100) u120 120),Z2360,Z2360⟩,⟨Z3326,Z6419,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z6644,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4636,Z7648,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5245,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2665,Z6007,Z2665,Z2665⟩⟩,⟨⟨Z256,Z3873,(R Z6956 u88 88),Z256⟩,⟨(R Z1046 u22 22),(R (R Z4849 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2032,(R Z5477 u102 102),Z2032,Z2032⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6132,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R Z7181 u82 82),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),(R Z4990 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2237 u108 108),(R Z5724 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u118 Z3223 118),Z6271,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z694,Z4464,(R Z7408 u88 88),Z694⟩,⟨Z1500,Z5072,Z1500,Z1500⟩,⟨Z2386,(R Z5807 u102 102),Z2386,Z2386⟩,⟨Z3412,Z6463,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,Z6737,(R u1 Z91 1)⟩,⟨Z948,Z4688,Z7705,Z948⟩,⟨Z1817,(R (R Z5272 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6040,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,Z6997,(R u15 Z305 15)⟩,⟨Z1129,(R (R Z4873 u102 102) u120 120),Z1129,Z1129⟩,⟨(R (R Z2081 u100 100) u120 120),Z5602,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3062 127),Z6159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4180 u120 120),(R Z7217 u82 82),(R u90 Z495 90)⟩,⟨Z1366,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2265 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3255 127),Z6320,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,(R (R Z4515 u36 36) u100 100),(R Z7503 u88 88),Z718⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5141,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5843,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z6503,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z6803 u88 88),Z139⟩,⟨Z973,(R Z4736 u76 76),Z973,Z973⟩,⟨Z1925,Z5308,Z1925,Z1925⟩,⟨(R u127 Z2846 127),Z6068,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4042,(R Z7085 u88 88),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z4917 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R Z5654 u102 102),Z2122,Z2122⟩,⟨Z3124,(R Z6199 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4238,(R Z7245 u82 82),(R u79 Z556 79)⟩,⟨Z1411,(R Z5032 u76 76),Z1411,Z1411⟩,⟨Z2343,(R (R (R Z5771 u36 36) u100 100) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z6371 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4562 u36 36) u100 100),(R Z7528 u88 88),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5159 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z5891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3555,Z6555,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z6570,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R Z4572 u36 36) u100 100),(R Z7543 u88 88),(R u79 Z749 79)⟩,⟨Z1621,(R Z5164 u102 102),Z1621,Z1621⟩,⟨(R u113 Z2532 113),Z5958,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3756,Z6832,(R Z164 u36 36)⟩,⟨Z978,(R Z4747 u76 76),Z978,Z978⟩,⟨Z1933,(R (R Z5433 u36 36) u100 100),Z1933,Z1933⟩,⟨(R Z2855 u120 120),Z6079,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z369,(R Z4052 u76 76),Z7097,Z369⟩,⟨Z1190,(R Z4924 u76 76),Z1190,Z1190⟩,⟨Z2135,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z6206 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4326,(R Z7269 u82 82),Z579⟩,⟨(R Z1420 u26 26),(R Z5038 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2349,(R (R (R Z5776 u36 36) u100 100) u120 120),Z2349,Z2349⟩,⟨(R u127 Z3294 127),(R Z6380 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z6607,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4606 u102 102),Z7633,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5211,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z5988,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R Z6910 u82 82),(R u65 Z221 65)⟩,⟨Z1016,Z4806,Z1016,Z1016⟩,⟨Z2009,Z5463,Z2009,Z2009⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6115 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4098 u76 76),Z7125,(R Z402 u88 88)⟩,⟨(R u90 Z1262 90),(R Z4964 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u122 Z2172 122),(R (R Z5711 u36 36) u100 100),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R (R Z3203 u54 54) u58 58),Z6248,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4426,Z7346,(R u79 Z657 79)⟩,⟨Z1456,Z5058,Z1456,Z1456⟩,⟨Z2365,(R Z5792 u102 102),Z2365,Z2365⟩,⟨Z3357,Z6428,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z6664,(R u1 Z45 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4648,Z7664,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1786 u36 36),Z5257,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),Z6018,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3880,Z6972,(R Z272 u22 22)⟩,⟨(R u86 Z1057 86),Z4857,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z5501,Z2040,Z2040⟩,⟨(R u63 Z3019 63),Z6139,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4150 u36 36) u100 100),(R Z7195 u82 82),(R u65 Z452 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5001 u76 76),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u44 Z2245 44),(R Z5735 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3241 63),(R Z6294 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4480 u102 102),Z7437,Z704⟩,⟨(R (R Z1521 u22 22) u26 26),Z5096,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2396 u102 102),(R (R Z5815 u102 102) u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3451,Z6472,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3703,(R Z6753 u82 82),(R u1 Z103 1)⟩,⟨Z960,(R Z4710 u120 120),Z7734,Z960⟩,⟨Z1894,(R Z5279 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z6050,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4014 u102 102),(R (R Z7039 u82 82) u88 88),(R u15 Z317 15)⟩,⟨Z1141,(R Z4901 u120 120),Z1141,Z1141⟩,⟨Z2096,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2096,Z2096⟩,⟨Z3089,(R (R Z6178 u82 82) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R Z507 u76 76),Z4196,(R Z7227 u82 82),(R Z507 u76 76)⟩,⟨Z1389,(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),Z1389,Z1389⟩,⟨Z2313,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2313,Z2313⟩,⟨(R u127 Z3260 127),(R Z6350 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,Z4538,(R Z7509 u88 88),Z723⟩,⟨Z1542,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1542,Z1542⟩,⟨Z2494,Z5855,Z2494,Z2494⟩,⟨Z3498,Z6535,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3582,Z6576,(R u1 Z10 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4578 u36 36) u100 100) u120 120),(R Z7561 u88 88),(R u79 Z753 79)⟩,⟨Z1630,Z5173,Z1630,Z1630⟩,⟨(R u113 Z2536 113),(R Z5963 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z173,Z3761,Z6865,Z173⟩,⟨Z982,(R (R Z4758 u36 36) u100 100),Z982,Z982⟩,⟨Z1942,Z5442,Z1942,Z1942⟩,⟨(R Z2882 u54 54),Z6088,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z377,(R Z4072 u76 76),Z7109,Z377⟩,⟨Z1200,(R (R Z4928 u76 76) u102 102),Z1200,Z1200⟩,⟨(R u44 Z2140 44),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3154 127),(R Z6212 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4336 u102 102),(R Z7293 u88 88),(R u44 Z583 44)⟩,⟨Z1425,(R Z5042 u76 76),Z1425,Z1425⟩,⟨Z2353,(R (R (R Z5780 u36 36) u100 100) u120 120),Z2353,Z2353⟩,⟨(R Z3316 u120 120),Z6410,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z6616,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R Z4618 u102 102),Z7637,(R u79 Z788 79)⟩,⟨Z1712,Z5218,Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z5994,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R Z6947 u88 88),(R u65 Z232 65)⟩,⟨(R Z1020 u82 82),(R Z4810 u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2022,(R (R Z5468 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u122 Z2992 122),Z6120,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z406,(R Z4108 u76 76),Z7154,Z406⟩,⟨(R u90 Z1268 90),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u122 Z2182 122),(R (R Z5715 u36 36) u100 100),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R u118 Z3214 118) 122),Z6255,(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨Z669,Z4438,Z7363,Z669⟩,⟨Z1470,(R (R Z5063 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2370,(R (R Z5799 u102 102) u120 120),Z2370,Z2370⟩,⟨Z3378,Z6454,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,Z6713,(R u65 Z66 65)⟩,⟨Z917,Z4668,Z7689,Z917⟩,⟨Z1791,(R Z5265 u120 120),Z1791,Z1791⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),Z6031,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩⟩,⟨⟨Z284,Z3886,Z6978,Z284⟩,⟨Z1065,(R (R Z4862 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2050,Z5587,Z2050,Z2050⟩,⟨(R u127 Z3045 127),Z6144,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z4158,(R (R Z7205 u82 82) u88 88),Z472⟩,⟨Z1343,(R Z5006 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2252 44),Z5745,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3248 127),Z6311,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z4498,(R Z7490 u88 88),Z710⟩,⟨(R u90 Z1527 90),Z5101,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨Z3456,Z6484,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z6767,(R u65 Z117 65)⟩,⟨Z965,Z4720,Z7750,Z965⟩,⟨Z1912,(R Z5284 u102 102),Z1912,Z1912⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6056,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7050 u82 82),(R u79 Z331 79)⟩,⟨Z1154,(R Z4909 u76 76),Z1154,Z1154⟩,⟨Z2108,(R (R Z5616 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u122 Z3101 122),(R Z6187 u82 82),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4208,(R Z7235 u82 82),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5023 u76 76) u102 102),Z1394,Z1394⟩,⟨Z2326,(R (R Z5764 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z6359 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R Z7515 u88 88),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),(R (R Z5152 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2503 u108 108),(R Z5869 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3517,Z6540,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6586,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z4586 u36 36) u100 100),Z7572,(R u15 Z759 15)⟩,⟨Z1655,Z5179,Z1655,Z1655⟩,⟨(R u49 Z2544 49),(R Z5974 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3765,Z6890,(R Z190 u100 100)⟩,⟨Z986,Z4773,Z986,Z986⟩,⟨Z1980,Z5452,Z1980,Z1980⟩,⟨Z2912,(R Z6102 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z383,(R Z4080 u76 76),Z7114,Z383⟩,⟨(R Z1205 u22 22),(R Z4936 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2149 44),Z5694,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),(R Z6222 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R Z7310 u88 88),(R u15 Z621 15)⟩,⟨(R u90 Z1433 90),(R Z5049 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2357,(R (R Z5784 u36 36) u100 100),Z2357,Z2357⟩,⟨Z3323,Z6415,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z6638,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,Z7644,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),Z5236,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z6000,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R Z6951 u88 88),(R u65 Z239 65)⟩,⟨Z1037,(R Z4835 u120 120),Z1037,Z1037⟩,⟨Z2028,(R (R Z5472 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6128,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4116 u76 76),(R Z7177 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1315 90),(R Z4987 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,(R Z5721 u102 102),Z2229,Z2229⟩,⟨(R u122 (R u118 Z3220 118) 122),Z6264,(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨Z690,(R Z4458 u120 120),(R Z7400 u88 88),Z690⟩,⟨Z1496,Z5069,Z1496,Z1496⟩,⟨Z2380,(R Z5803 u102 102),Z2380,Z2380⟩,⟨Z3395,Z6459,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z6731 u82 82),Z88⟩,⟨Z939,Z4680,Z7694,Z939⟩,⟨(R Z1813 u100 100),(R (R Z5269 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2713 49),(R Z6036 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3980,Z6988,(R Z295 u102 102)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4866 u36 36) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5598 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3056 127),Z6155,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4174,(R (R Z7209 u82 82) u88 88),(R Z484 u26 26)⟩,⟨Z1356,(R Z5010 u76 76),Z1356,Z1356⟩,⟨(R u44 Z2261 44),Z5752,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3252 127),Z6316,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4508,(R Z7498 u88 88),Z715⟩,⟨(R u90 Z1533 90),Z5136,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5835 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,Z6498,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z6795 u88 88),(R u65 Z128 65)⟩,⟨Z970,(R Z4728 u120 120),Z970,Z970⟩,⟨(R Z1920 u102 102),Z5303,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6064,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R Z7082 u88 88),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z4914 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,Z5637,Z2113,Z2113⟩,⟨(R u122 Z3112 122),(R Z6195 u82 82),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u102 102),(R Z7241 u82 82),(R u79 Z550 79)⟩,⟨Z1402,(R (R Z5027 u76 76) u102 102),Z1402,Z1402⟩,⟨Z2330,(R (R Z5768 u36 36) u100 100),Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R Z6367 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7524 u88 88),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5156 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z5879,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3536,Z6547,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z6591,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4596 u102 102),Z7588,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z5982,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z194,Z3794,(R Z6904 u82 82),Z194⟩,⟨Z990,Z4800,Z990,Z990⟩,⟨Z2002,Z5457,Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z394,(R (R Z4088 u76 76) u102 102),Z7120,Z394⟩,⟨Z1248,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1248,Z1248⟩,⟨(R u122 Z2168 122),Z5707,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R (R Z3198 u54 54) u58 58),(R Z6238 u88 88),(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,Z7333,(R u79 Z646 79)⟩,⟨Z1447,(R Z5053 u76 76),Z1447,Z1447⟩,⟨Z2361,(R (R Z5788 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3327,Z6420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z6659,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4638 u120 120),Z7649,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5246,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2668 u36 36),Z6008,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z262,Z3874,Z6959,Z262⟩,⟨(R Z1048 u22 22),(R Z4850 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2033,(R (R Z5478 u102 102) u120 120),Z2033,Z2033⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6134,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R Z7185 u82 82),(R u65 Z446 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4991 u76 76),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R Z2238 u108 108),Z5726,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3234 63),Z6272,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z4468,Z7412,Z695⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨Z2387,(R Z5810 u102 102),Z2387,Z2387⟩,⟨Z3417,Z6466,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z6744,(R u1 Z92 1)⟩,⟨Z949,Z4692,Z7706,Z949⟩,⟨Z1871,(R (R Z5273 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6042,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,Z7009,(R u15 Z308 15)⟩,⟨Z1130,(R Z4874 u102 102),Z1130,Z1130⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5604,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3063 127),Z6160,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4184,(R Z7218 u82 82),(R u90 Z502 90)⟩,⟨Z1367,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1367,Z1367⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3256 127),Z6327,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,(R (R Z4516 u36 36) u100 100),(R Z7504 u88 88),Z719⟩,⟨(R u90 Z1538 90),Z5144,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5847 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3491,Z6519,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z6818,Z141⟩,⟨Z974,(R Z4738 u76 76),Z974,Z974⟩,⟨Z1926,Z5309,Z1926,Z1926⟩,⟨(R u127 Z2847 127),Z6070,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z4044,(R Z7087 u88 88),Z353⟩,⟨Z1181,(R (R Z4918 u76 76) u120 120),Z1181,Z1181⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨(R u63 Z3127 63),(R Z6200 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4240,(R Z7249 u82 82),(R u79 Z557 79)⟩,⟨Z1412,(R Z5034 u76 76),Z1412,Z1412⟩,⟨Z2344,(R (R Z5772 u36 36) u100 100),Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z6373 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4564 u36 36) u100 100),(R Z7531 u88 88),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5160 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z5942,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3557,Z6556,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z6571,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R (R Z4574 u36 36) u100 100),(R Z7546 u88 88),(R u79 Z750 79)⟩,⟨Z1624,Z5166,Z1624,Z1624⟩,⟨(R u113 Z2533 113),Z5959,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3758,Z6835,(R Z165 u36 36)⟩,⟨Z979,(R (R Z4748 u76 76) u120 120),Z979,Z979⟩,⟨Z1935,Z5436,Z1935,Z1935⟩,⟨Z2878,Z6080,Z2878,Z2878⟩⟩,⟨⟨Z372,(R Z4056 u76 76),Z7098,Z372⟩,⟨Z1191,(R Z4925 u76 76),Z1191,Z1191⟩,⟨Z2136,(R (R Z5665 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u127 Z3151 127),(R Z6207 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4328,(R Z7272 u82 82),(R u44 Z580 44)⟩,⟨(R u90 Z1421 90),(R (R Z5039 u76 76) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2350,(R (R Z5777 u36 36) u100 100),Z2350,Z2350⟩,⟨(R u127 Z3296 127),(R Z6386 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z6608,(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4608 u102 102),Z7634,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5212 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z5990,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R Z6914 u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4807,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2010,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R Z6116 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4100 u76 76),Z7130,(R Z403 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4965 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u122 Z2179 122),(R (R Z5712 u36 36) u100 100),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R u118 Z3208 118) 122),Z6250,(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4428,Z7349,(R u79 Z658 79)⟩,⟨Z1464,Z5060,Z1464,Z1464⟩,⟨Z2366,(R Z5796 u102 102),Z2366,Z2366⟩,⟨Z3359,Z6436,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,Z6690,(R u65 Z62 65)⟩,⟨(R Z887 u22 22),Z4652,Z7669,(R Z887 u22 22)⟩,⟨(R Z1787 u36 36),(R (R Z5258 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,Z6019,Z2682,Z2682⟩⟩,⟨⟨Z275,Z3881,Z6973,Z275⟩,⟨(R u86 Z1058 86),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2044,(R Z5503 u120 120),Z2044,Z2044⟩,⟨(R u63 Z3024 63),Z6140,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R (R Z4152 u36 36) u100 100),(R (R Z7202 u82 82) u88 88),Z455⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u44 Z2246 44),Z5736,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3242 63),Z6300,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z706,Z4482,Z7440,Z706⟩,⟨(R (R Z1522 u22 22) u26 26),Z5098,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2398 u102 102),(R Z5816 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3452,Z6478,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z6757 u82 82),(R u1 Z104 1)⟩,⟨Z961,(R Z4712 u120 120),Z7741,Z961⟩,⟨Z1896,(R Z5281 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z6051,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R Z7040 u82 82),(R u15 Z318 15)⟩,⟨Z1142,(R Z4904 u76 76),Z1142,Z1142⟩,⟨Z2104,(R (R Z5613 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u44 Z3091 44),(R Z6182 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z512,Z4202,(R Z7228 u82 82),Z512⟩,⟨Z1390,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨Z2317,(R (R Z5761 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u127 Z3261 127),(R Z6354 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u120 120),(R Z7512 u88 88),(R u15 Z726 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5149 u36 36) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2495,Z5856,Z2495,Z2495⟩,⟨Z3500,Z6536,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z6578,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4579 u36 36) u100 100) u120 120),Z7567,(R u79 Z754 79)⟩,⟨Z1631,Z5174,Z1631,Z1631⟩,⟨(R u113 Z2537 113),Z5966,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z179,Z3762,Z6866,Z179⟩,⟨Z983,Z4760,Z983,Z983⟩,⟨(R Z1948 u54 54),Z5443,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2883 u54 54),Z6090,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z378,(R Z4074 u76 76),Z7110,Z378⟩,⟨Z1201,(R Z4933 u76 76),Z1201,Z1201⟩,⟨Z2141,(R (R Z5670 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z6218 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4340,(R Z7307 u88 88),(R u44 Z585 44)⟩,⟨Z1427,(R Z5043 u76 76),Z1427,Z1427⟩,⟨Z2354,(R (R Z5781 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3317,Z6411,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z6618,(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R Z4620 u102 102),Z7639,(R u79 Z792 79)⟩,⟨(R Z1733 u36 36),(R Z5219 u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),Z5995,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R Z6948 u88 88),(R u65 Z233 65)⟩,⟨(R Z1021 u88 88),Z4811,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2024,(R (R Z5469 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u122 Z2994 122),Z6122,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4110 u76 76) u120 120),Z7159,(R u1 Z414 1)⟩,⟨Z1273,(R (R Z4982 u76 76) u102 102),Z1273,Z1273⟩,⟨(R Z2184 u108 108),(R (R Z5716 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z3215 122),Z6256,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z671,Z4440,Z7374,Z671⟩,⟨Z1471,(R Z5064 u102 102),Z1471,Z1471⟩,⟨Z2375,(R Z5800 u102 102),Z2375,Z2375⟩,⟨Z3380,Z6455,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z6717 u88 88),(R u65 Z68 65)⟩,⟨Z922,Z4672,Z7690,Z922⟩,⟨Z1808,Z5266,Z1808,Z1808⟩,⟨(R (R Z2697 u100 100) u114 114),Z6032,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3974 u76 76),Z6983,(R u86 Z285 86)⟩,⟨Z1075,(R (R Z4863 u36 36) u100 100),Z1075,Z1075⟩,⟨(R Z2052 u36 36),Z5591,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z3049 127),Z6146,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4160,(R (R Z7206 u82 82) u88 88),(R Z480 u26 26)⟩,⟨Z1344,(R Z5007 u76 76),Z1344,Z1344⟩,⟨(R u44 Z2254 44),(R Z5747 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3249 127),Z6312,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4500,(R Z7491 u88 88),Z712⟩,⟨(R u86 Z1528 86),Z5116,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5825 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,Z6494,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z6772,(R u65 Z118 65)⟩,⟨Z966,(R Z4722 u120 120),Z7751,Z966⟩,⟨Z1913,Z5288,Z1913,Z1913⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),Z6058,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4030,Z7056,(R u79 Z334 79)⟩,⟨Z1167,(R Z4910 u76 76),Z1167,Z1167⟩,⟨Z2109,(R Z5619 u102 102),Z2109,Z2109⟩,⟨Z3106,(R Z6190 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),Z4210,(R Z7238 u82 82),(R u15 Z519 15)⟩,⟨Z1399,(R (R Z5024 u76 76) u102 102),Z1399,Z1399⟩,⟨Z2327,(R (R (R Z5765 u36 36) u100 100) u120 120),Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R Z6362 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4550,(R Z7518 u88 88),(R u15 Z734 15)⟩,⟨Z1553,(R (R Z5153 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2504,Z5871,Z2504,Z2504⟩,⟨Z3519,Z6542,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z6587,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z4588 u36 36) u100 100),Z7578,(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5183,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),(R Z5975 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3773,Z6894,(R (R Z191 u76 76) u100 100)⟩,⟨Z987,(R (R Z4774 u36 36) u100 100),Z987,Z987⟩,⟨Z1983,Z5453,Z1983,Z1983⟩,⟨(R u49 Z2926 49),(R Z6103 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z386,(R (R (R Z4082 u36 36) u76 76) u100 100),Z7115,Z386⟩,⟨(R Z1208 u22 22),(R Z4953 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2151 44),(R Z5699 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3166 127),(R Z6223 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R Z7313 u88 88),(R u15 Z622 15)⟩,⟨(R u90 Z1435 90),(R Z5050 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2358,(R (R Z5785 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3324,Z6416,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z6639,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4630,Z7645,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R (R Z5237 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z6003,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3866,(R Z6952 u88 88),Z244⟩,⟨(R Z1044 u22 22),Z4838,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R Z5475 u102 102),Z2029,Z2029⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6130,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4120 u76 76),(R Z7178 u82 82),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R (R Z4988 u76 76) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,(R (R Z5722 u102 102) u120 120),Z2230,Z2230⟩,⟨(R u122 (R u118 Z3221 118) 122),Z6268,(R u122 (R u118 Z3221 118) 122),(R u122 (R u118 Z3221 118) 122)⟩⟩,⟨⟨Z691,(R Z4460 u120 120),(R Z7401 u88 88),Z691⟩,⟨Z1497,(R Z5070 u120 120),Z1497,Z1497⟩,⟨Z2381,(R Z5805 u102 102),Z2381,Z2381⟩,⟨Z3397,Z6460,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z6734 u88 88),(R u1 Z89 1)⟩,⟨Z940,(R Z4684 u120 120),Z7697,Z940⟩,⟨(R Z1814 u100 100),(R (R Z5270 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2717 49),Z6038,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3982,Z6993,Z300⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z4867 u36 36) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5599 u102 102),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3057 127),Z6156,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4176,(R (R Z7212 u82 82) u88 88),(R u90 Z491 90)⟩,⟨Z1362,(R Z5011 u76 76),Z1362,Z1362⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3253 127),Z6318,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,Z4512,(R Z7501 u88 88),Z716⟩,⟨(R u86 Z1534 86),(R (R Z5138 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5838,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3467,Z6499,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z6796 u88 88),(R u65 Z129 65)⟩,⟨Z971,Z4732,Z971,Z971⟩,⟨(R Z1922 u102 102),Z5306,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2821 63),Z6066,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4038 u120 120),(R Z7083 u88 88),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R Z4915 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,Z5639,Z2116,Z2116⟩,⟨Z3115,(R Z6196 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z551 79),Z4224,(R Z7242 u82 82),(R u79 Z551 79)⟩,⟨Z1403,(R (R Z5028 u76 76) u102 102),Z1403,Z1403⟩,⟨Z2338,(R (R Z5769 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z6368 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4558 u36 36) u100 100),(R Z7525 u88 88),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z5882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3547,Z6548,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z6592,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4597 u102 102),Z7590,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5983,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z6905 u82 82),(R u1 Z200 1)⟩,⟨Z1004,Z4802,Z1004,Z1004⟩,⟨Z2004,Z5460,Z2004,Z2004⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6110,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z397,(R Z4090 u76 76),Z7121,Z397⟩,⟨(R Z1256 u26 26),(R (R Z4957 u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2169,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2169,Z2169⟩,⟨(R (R Z3199 u54 54) u58 58),Z6242,(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4368,Z7336,(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5054 u76 76) u120 120),Z1452,Z1452⟩,⟨Z2362,(R Z5789 u102 102),Z2362,Z2362⟩,⟨Z3328,Z6422,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z6660,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4640 u120 120),Z7653,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5247,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2670 u36 36),Z6014,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3875,Z6961,(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),Z4852,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2034,(R Z5479 u102 102),Z2034,Z2034⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6135,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R (R Z7188 u82 82) u88 88),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R Z2240 u108 108),Z5730,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3235 63),Z6278,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,Z4470,Z7424,Z696⟩,⟨Z1504,Z5091,Z1504,Z1504⟩,⟨Z2390,(R (R Z5811 u102 102) u120 120),Z2390,Z2390⟩,⟨Z3418,Z6467,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R Z6748 u82 82),(R u1 Z100 1)⟩,⟨Z950,Z4696,Z7708,Z950⟩,⟨Z1873,(R (R (R Z5274 u36 36) u100 100) u120 120),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6043,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4004,Z7012,(R u15 Z309 15)⟩,⟨Z1133,(R Z4886 u120 120),Z1133,Z1133⟩,⟨Z2083,(R Z5605 u120 120),Z2083,Z2083⟩,⟨Z3068,(R Z6170 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z503,Z4186,(R Z7219 u82 82),Z503⟩,⟨Z1369,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1369,Z1369⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3257 127),Z6328,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R Z4518 u102 102),(R Z7505 u88 88),Z720⟩,⟨(R u90 Z1539 90),(R Z5145 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,⟨Z3493,Z6522,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3742,Z6822,Z146⟩,⟨Z975,(R Z4740 u76 76),Z975,Z975⟩,⟨Z1928,Z5312,Z1928,Z1928⟩,⟨(R u127 Z2849 127),Z6071,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z4046,(R Z7088 u88 88),Z356⟩,⟨Z1187,(R Z4919 u76 76),Z1187,Z1187⟩,⟨Z2131,(R Z5660 u120 120),Z2131,Z2131⟩,⟨(R u63 Z3128 63),(R Z6202 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4242 u120 120),(R Z7250 u82 82),(R Z562 u76 76)⟩,⟨Z1413,(R Z5035 u76 76),Z1413,Z1413⟩,⟨Z2345,(R (R Z5773 u36 36) u100 100),Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R Z6374 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4565 u36 36) u100 100),(R Z7532 u88 88),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5161 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z5943,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3559,Z6558,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z6572,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4576 u36 36) u100 100),(R Z7548 u88 88),(R u79 Z751 79)⟩,⟨Z1628,Z5168,Z1628,Z1628⟩,⟨(R u113 Z2534 113),Z5960,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3759,Z6836,(R Z166 u36 36)⟩,⟨Z980,Z4753,Z980,Z980⟩,⟨Z1937,(R Z5440 u120 120),Z1937,Z1937⟩,⟨(R Z2880 u54 54),Z6086,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z374,(R Z4064 u76 76),Z7101,Z374⟩,⟨Z1192,(R Z4926 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2137 44),(R (R Z5666 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3152 127),(R Z6210 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4330 u36 36) u100 100),(R Z7274 u82 82),(R u44 Z581 44)⟩,⟨(R u90 Z1422 90),(R Z5040 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2351,(R (R Z5778 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3297 127),(R Z6387 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z6614,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4610 u102 102) u120 120),Z7635,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z5991,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z6920,(R u65 Z226 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4808,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5466 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6118,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4104 u76 76),Z7131,(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4979 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2180,(R (R Z5713 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u118 Z3211 118),Z6252,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4432 u36 36) u100 100),Z7355,(R u79 Z659 79)⟩,⟨Z1465,Z5061,Z1465,Z1465⟩,⟨Z2367,(R Z5797 u102 102),Z2367,Z2367⟩,⟨Z3372,Z6438,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z6691,(R u65 Z63 65)⟩,⟨(R Z888 u26 26),Z4660,Z7670,(R Z888 u26 26)⟩,⟨(R Z1788 u36 36),(R Z5259 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),Z6020,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u86 Z276 86),Z3882,Z6974,(R u86 Z276 86)⟩,⟨(R u86 Z1059 86),(R (R Z4860 u36 36) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2045,Z5504,Z2045,Z2045⟩,⟨(R u63 Z3025 63),Z6142,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4154 u102 102),(R (R Z7203 u82 82) u88 88),Z459⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5003 u76 76) u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2248 44),Z5737,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3244 63),Z6302,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z707,Z4484,Z7446,Z707⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5099 u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),Z5817,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3454,Z6482,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z6761 u82 82),(R u65 Z115 65)⟩,⟨Z963,Z4714,Z7744,Z963⟩,⟨Z1897,(R (R Z5282 u102 102) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6054,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R Z7041 u82 82),(R u15 Z320 15)⟩,⟨Z1151,(R Z4906 u76 76),Z1151,Z1151⟩,⟨Z2105,(R (R (R Z5614 u36 36) u100 100) u120 120),Z2105,Z2105⟩,⟨(R Z3093 u58 58),(R Z6184 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z513 15),Z4204,(R Z7231 u82 82),(R u15 Z513 15)⟩,⟨Z1392,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1392,Z1392⟩,⟨Z2318,(R (R Z5762 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z6356 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4544 u120 120),(R Z7513 u88 88),(R u15 Z728 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5150 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2501 u108 108),Z5858,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3505,Z6538,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6579,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R (R Z4582 u36 36) u100 100),Z7568,(R u79 Z755 79)⟩,⟨(R Z1653 u88 88),Z5177,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z5968,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3763,(R Z6887 u88 88),(R Z188 u76 76)⟩,⟨Z984,Z4764,Z984,Z984⟩,⟨Z1977,(R (R Z5444 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2884,Z6091,Z2884,Z2884⟩⟩,⟨⟨Z379,(R Z4076 u76 76),Z7111,Z379⟩,⟨Z1202,(R (R Z4934 u76 76) u120 120),Z1202,Z1202⟩,⟨Z2145,(R (R Z5671 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u127 Z3163 127),(R Z6219 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,Z4348,(R Z7308 u88 88),Z586⟩,⟨Z1429,(R Z5045 u76 76),Z1429,Z1429⟩,⟨Z2355,(R (R Z5782 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3318,Z6412,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z6620,Z35⟩,⟨(R u79 Z793 79),Z4622,Z7640,(R u79 Z793 79)⟩,⟨(R Z1734 u36 36),Z5221,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2633 113),Z5996,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z6949 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4827,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2025,(R (R (R Z5470 u36 36) u100 100) u120 120),Z2025,Z2025⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6123,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4112 u76 76) u120 120),(R (R Z7174 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1274,(R Z4984 u76 76),Z1274,Z1274⟩,⟨Z2189,(R Z5719 u102 102),Z2189,Z2189⟩,⟨(R u118 Z3217 118),Z6260,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z688,Z4454,Z7380,Z688⟩,⟨Z1494,Z5067,Z1494,Z1494⟩,⟨Z2377,(R Z5801 u102 102),Z2377,Z2377⟩,⟨Z3392,Z6456,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z6720,(R u65 Z70 65)⟩,⟨Z934,Z4676,Z7691,Z934⟩,⟨Z1809,Z5267,Z1809,Z1809⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),(R Z6034 u82 82),(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3976 u76 76),Z6985,(R u86 Z287 86)⟩,⟨(R u86 Z1110 86),(R (R Z4864 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2065,(R Z5595 u120 120),Z2065,Z2065⟩,⟨(R u127 Z3050 127),Z6147,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,Z4168,(R (R Z7207 u82 82) u88 88),Z481⟩,⟨Z1350,(R Z5008 u76 76),Z1350,Z1350⟩,⟨(R u44 Z2255 44),Z5748,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3250 127),Z6314,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R Z4502 u120 120),(R Z7494 u88 88),Z713⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5120,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5826,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,Z6495,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,Z6776,(R u65 Z126 65)⟩,⟨Z967,(R Z4724 u120 120),Z7755,Z967⟩,⟨(R Z1918 u102 102),Z5299,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6062,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z4032,Z7065,(R u79 Z335 79)⟩,⟨Z1168,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2110,(R Z5623 u102 102),Z2110,Z2110⟩,⟨(R u122 Z3108 122),(R Z6191 u82 82),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4212,(R Z7239 u82 82),(R u15 Z524 15)⟩,⟨Z1400,(R (R Z5025 u76 76) u102 102),Z1400,Z1400⟩,⟨Z2328,(R (R Z5766 u36 36) u100 100),Z2328,Z2328⟩,⟨(R u63 Z3267 63),(R Z6363 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4551,(R Z7522 u88 88),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u108 108),(R Z5872 u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3521,Z6543,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6588,(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4592 u102 102),Z7581,(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5185,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2551 49),Z5978,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3774,(R Z6901 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z988,(R Z4775 u102 102),Z988,Z988⟩,⟨Z1998,(R (R Z5454 u36 36) u100 100),Z1998,Z1998⟩,⟨(R u49 Z2927 49),(R Z6104 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7118,Z390⟩,⟨Z1235,(R Z4954 u76 76),Z1235,Z1235⟩,⟨Z2154,Z5703,Z2154,Z2154⟩,⟨Z3175,(R Z6224 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4360 u120 120),(R Z7317 u88 88),(R u15 Z634 15)⟩,⟨Z1438,(R (R Z5051 u76 76) u120 120),Z1438,Z1438⟩,⟨Z2359,(R (R (R Z5786 u36 36) u100 100) u120 120),Z2359,Z2359⟩,⟨Z3325,Z6418,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z6643,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4634,Z7646,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5243,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2647,Z6006,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3868,(R Z6955 u88 88),Z247⟩,⟨(R Z1045 u22 22),(R (R Z4839 u36 36) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2030,(R Z5476 u102 102),Z2030,Z2030⟩,⟨(R u122 Z3003 122),Z6131,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R Z7180 u82 82),(R u65 Z440 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z4989 u76 76),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R Z2236 u108 108),(R Z5723 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3222 122),Z6270,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z692,Z4462,(R Z7404 u88 88),Z692⟩,⟨Z1499,Z5071,Z1499,Z1499⟩,⟨Z2384,(R Z5806 u102 102),Z2384,Z2384⟩,⟨Z3399,Z6462,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,Z6736,(R u1 Z90 1)⟩,⟨Z941,Z4686,Z7698,Z941⟩,⟨(R Z1815 u100 100),(R (R Z5271 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6039,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3998,Z6994,(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4872 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5601,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3061 127),Z6158,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R Z4178 u120 120),(R Z7215 u82 82),Z492⟩,⟨Z1364,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1364,Z1364⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3254 127),Z6319,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,(R (R Z4514 u36 36) u100 100),(R Z7502 u88 88),Z717⟩,⟨(R u86 Z1535 86),(R Z5139 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5839,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,Z6500,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z6799 u88 88),(R u65 Z130 65)⟩,⟨Z972,(R Z4733 u76 76),Z972,Z972⟩,⟨Z1923,(R Z5307 u120 120),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6067,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4040 u120 120),(R Z7084 u88 88),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z4916 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R (R Z5653 u36 36) u100 100),Z2121,Z2121⟩,⟨(R Z3122 u108 108),(R Z6198 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4232,(R Z7244 u82 82),(R u79 Z555 79)⟩,⟨Z1404,(R Z5030 u76 76),Z1404,Z1404⟩,⟨Z2342,(R (R Z5770 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R Z6370 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4560 u36 36) u100 100),(R Z7527 u88 88),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5158 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z5890,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,Z6554,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z6602,(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4600 u102 102),Z7591,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z5984,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z6907 u82 82),(R u1 Z201 1)⟩,⟨Z1005,(R (R Z4803 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2006,(R Z5461 u120 120),Z2006,Z2006⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6112,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4092 u76 76),Z7122,(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R Z4962 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u122 Z2170 122),(R (R Z5709 u36 36) u100 100),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3200 u58 58),Z6244,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4422,Z7340,(R u79 Z648 79)⟩,⟨Z1454,(R (R Z5055 u76 76) u120 120),Z1454,Z1454⟩,⟨Z2363,(R Z5790 u102 102),Z2363,Z2363⟩,⟨Z3352,Z6423,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z6662,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4644,Z7660,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R (R Z5248 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6015,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z269,Z3878,Z6962,Z269⟩,⟨(R u86 Z1052 86),Z4855,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2038,(R Z5491 u120 120),Z2038,Z2038⟩,⟨(R u122 (R Z3012 u114 114) 122),Z6136,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R Z7190 u82 82),(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),(R (R Z4999 u76 76) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2241,Z5732,Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z6280,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R (R Z4476 u36 36) u100 100),Z7427,Z697⟩,⟨Z1510,(R (R Z5092 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2393,(R Z5812 u102 102),Z2393,Z2393⟩,⟨Z3420,Z6470,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R (R Z6750 u82 82) u88 88),(R u1 Z101 1)⟩,⟨Z951,Z4704,Z7714,Z951⟩,⟨Z1885,(R (R Z5275 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6046 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z4006,Z7018,(R u15 Z314 15)⟩,⟨Z1135,(R Z4898 u120 120),Z1135,Z1135⟩,⟨Z2087,Z5606,Z2087,Z2087⟩,⟨Z3071,(R Z6172 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z504 90),Z4188,(R Z7220 u82 82),(R u90 Z504 90)⟩,⟨Z1376,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1376,Z1376⟩,⟨Z2295,(R (R (R (R Z5758 u36 36) u100 100) u102 102) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z6336,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,Z4522,(R Z7506 u88 88),Z721⟩,⟨(R u86 Z1540 86),Z5146,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u44 Z2465 44),(R Z5850 u120 120),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3495,Z6524,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3745,Z6826,Z158⟩,⟨Z976,(R (R (R Z4741 u36 36) u76 76) u100 100),Z976,Z976⟩,⟨Z1929,Z5431,Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z6075,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z359,Z4048,(R Z7091 u88 88),Z359⟩,⟨Z1188,(R Z4920 u76 76),Z1188,Z1188⟩,⟨Z2133,Z5661,Z2133,Z2133⟩,⟨(R u63 Z3136 63),(R Z6203 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4244 u120 120),(R Z7254 u82 82),(R u44 Z569 44)⟩,⟨Z1414,(R Z5036 u76 76),Z1414,Z1414⟩,⟨Z2347,(R (R Z5774 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3291 127),(R Z6375 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4568 u36 36) u100 100),(R Z7539 u88 88),(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5162 u102 102) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z5954,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z6559,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33190 ok33190)
