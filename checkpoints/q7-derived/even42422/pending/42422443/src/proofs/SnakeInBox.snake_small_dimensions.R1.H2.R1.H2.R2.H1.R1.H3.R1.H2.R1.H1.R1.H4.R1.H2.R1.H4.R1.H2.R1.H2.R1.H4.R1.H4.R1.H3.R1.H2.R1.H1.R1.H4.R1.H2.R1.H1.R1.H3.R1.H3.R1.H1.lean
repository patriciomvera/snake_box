import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s34350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 909818391442309158) (lf 57349)) (node (lf 127005338443943) (lf 8264825971336519286800) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 7600878308063751618604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 738671712144752652) (lf 7584211047) (lf 7584211047))) (node (node (lf 92918464454789) (lf 3408255) (lf 945866977925742640) (lf 92918464454789)) (node (lf 95119232770189) (lf 9150593946049359642640) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416725) (lf 9298167919530025418806) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982748884) (lf 8117450174931155845132) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 936836693155233928) (lf 113262784528412) (lf 990899676335603772) (lf 936836693155233928)) (node (lf 1107986675685277862) (lf 8855392002071987912728) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 108861584040006) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 891810592686915634) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 134154378182764) (lf 12550627467)) (node (lf 1026937276495052932) (lf 1117012562409111580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 801722106659618824) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 90167201628196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3408215) (lf 828755793951522858) (lf 1335435)) (node (lf 101716168319113) (lf 774711504548495376) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948497) (lf 8265096202707324796972) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695729) (lf 7453223273088327909388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 878296495001272336) (lf 134148204101680) (lf 11476885643)) (node (lf 96218677297294) (lf 1116976278524887064) (lf 96218677297294) (lf 96218677297294)) (node (lf 1761493) (lf 8855446074954330406990) (lf 1761493) (lf 1761493)) (node (lf 66528440295481) (lf 990906276626792460) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 116558434312338) (lf 107214598897718) (lf 1098999263142838332) (lf 116558434312338)) (node (lf 16711622809) (lf 95668786282524) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 114361155444786) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1098979474081218616) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1008913531397734458) (lf 221199) (lf 221199)) (node (lf 13356277897) (lf 1080958479844114476) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 747672308961034248) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1044925280483246116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 828760191729549360) (lf 10000375941)) (node (lf 96218878664843) (lf 7822194185559232315408) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092925651) (lf 7822239238048180518958) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 801717702841729036) (lf 8255332403) (lf 8255332403))) (node (node (lf 94567463469188) (lf 83565232750616) (lf 936859785113452594) (lf 94567463469188)) (node (lf 133603213631667) (lf 8043555118842196099096) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072629275) (lf 9150593986731289870426) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283577) (lf 891802896105521188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 1044949475913433156) (lf 12282159239)) (node (lf 4094124077) (lf 963864884028997660) (lf 4094124077) (lf 4094124077)) (node (lf 123709890896033) (lf 990902975072010314) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658067553) (lf 1098986071150985284) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 1080980471888609364) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 1008908582387449914) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 9002812823478508863496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 1098992669294493732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 127550328635440) (lf 13355835527)) (node (lf 33538124898341) (lf 7896026197850478526480) (lf 33538124898341) (lf 33538124898341)) (node (lf 1531287651155091538) (lf 9150593962542034059310) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389599349) (lf 7231952416195958210572) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 981891931351760920) (lf 8117450199120411656248) (lf 1187857)) (node (lf 7852236837) (lf 8264961083723387158552) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956382669815962) (lf 738667311078342668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 1098971777499824170) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 1135001672419213347) (lf 945870284513755210) (lf 88520954912905)) (node (lf 17181376672) (lf 1080963973643681820) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 127550597431391) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1098999265290518620) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1117024659922944112) (lf 1351717) (lf 1351717)) (node (lf 7315480589) (lf 1080983768611553370) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 8117450172732132589576) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 801732000385220646) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3408207) (lf 990883184735125542) (lf 548869)) (node (lf 127005875364007) (lf 92368640638992) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 8264961094718503436332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 882786900220870668) (lf 16175194347) (lf 16175194347))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 1098989367538040880) (lf 6198790635083801870468)) (node (lf 11611226252) (lf 9298275985030361579536) (lf 11611226252) (lf 11611226252)) (node (lf 134704470204565) (lf 8265096210403906191418) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 7453376395475658784780) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 123158389325852) (lf 990900775847247932) (lf 10134659219)) (node (lf 1515577) (lf 8855401009271242670104) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 120956211945564) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 1044932980017791026) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 963877534855512118) (lf 9003056064037875679324) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 1135030259721961500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 114359142514696) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 7231925407792333471780) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 990885382684377130) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 927833891879370768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033618231379) (lf 8265105209906579554348) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577312605488510992432) (lf 9002749775282748817420) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140957195) (lf 837759150552727568) (lf 114361155158066) (lf 1140957195)) (node (lf 26941189365777) (lf 837761899868667928) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101255833) (lf 8265123246295321624660) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 8117513225325939146764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 117660831776854) (lf 7453376426261984362564) (lf 1237015)) (node (lf 33539064487979) (lf 116559507521564) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 891820484734795844) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 13959856188) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 927837192024866862) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 801715503818473480) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 936856485638996004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 990889780730806320) (lf 13221666949)) (node (lf 129205167055019) (lf 8855211853688846254096) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 8855256906177794457646) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 891789696731316236) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 107213659242520) (lf 990906279176929330) (lf 1140973575)) (node (lf 1089971177395601554) (lf 9297933715856727310360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 9298276029010826690656) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 990882087907852324) (lf 17249018089) (lf 17249018089))) (node (node (lf 1253401) (lf 963877534184423468) (lf 8560280149878373056580) (lf 1253401)) (node (lf 68723570860061) (lf 1135001672419213340) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 120960238477404) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 114362766491722) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319065) (lf 1008923977362178134) (lf 1319065) (lf 1319065)) (node (lf 99740291233317385788735498) (lf 1008919577503727694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081641) (lf 8560117987306438590472) (lf 16712081641) (lf 16712081641)) (node (lf 3244337) (lf 1044925280752042020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 909834881834975280) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 9297978747454954586128) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416787) (lf 9298276001523035996206) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028083) (lf 828739304498331660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 1116999920173121560) (lf 891813888537444408) (lf 10035172900632860393480)) (node (lf 1387172460931514404) (lf 7822257240352062128152) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 68725987057755) (lf 76972189777932) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 107762072191024) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393365) (lf 819750800632234030) (lf 1098992671844630602) (lf 12416393365)) (node (lf 614467) (lf 1008908577555300380) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 6051162634893771505672) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 747687702123823140) (lf 3326211) (lf 3326211))) (node (node (lf 125905424130181) (lf 1135039060579942512) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315628045) (lf 1135030262674980960) (lf 7315628045) (lf 7315628045)) (node (lf 1126030764498567338) (lf 8117477194329896861704) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 909818389160493094) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 93462515286058) (lf 1138821)) (node (lf 8486322021408760414342) (lf 837748699420655632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206735) (lf 7822257251347178405932) (lf 15101206735) (lf 15101206735)) (node (lf 16040943823) (lf 990873291277959180) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 89619861569552) (lf 13959528496) (lf 5033385995)) (node (lf 26941189349391) (lf 819738698689249304) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104422856248573974) (lf 9150593969139103825978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 891789699281633292) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 138549404860444) (lf 111057922768956) (lf 12013723795)) (node (lf 8120639513) (lf 9298140881439586730008) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 114360215920676) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105000128732) (lf 882806691967041592) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101703) (lf 783720904437121068) (lf 14430101703) (lf 14430101703)) (node (lf 7047274567) (lf 738665108900970504) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 9002812838871671652388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 8560172049193664806954) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1008898685172187152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63227623530515) (lf 8855419034664868462636) (lf 63227623530515) (lf 63227623530515)) (node (lf 140753663541480) (lf 8560036924712169029644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3020038157) (lf 963877532305375248) (lf 936856486578520114) (lf 3020038157)) (node (lf 1369121227842879504) (lf 1116985076766146584) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1843413) (lf 9150666041026793046100) (lf 1843413) (lf 1843413)) (node (lf 136905775554793) (lf 1044912086612508684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 131952670957680) (lf 891820485607211076) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 131952670539804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457348640) (lf 1044942872669577284) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 134150351650876) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 1008919572671741987) (lf 1269911) (lf 1269911)) (node (lf 14027366537) (lf 1080959579355742254) (lf 14027366537) (lf 14027366537)) (node (lf 1621357445551800420) (lf 114358336487432) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227943) (lf 9002893903664964468772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 101159096746032) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 6862972500923845558288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206032956583854226) (lf 9150422825756193669166) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 990868890009862156) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 819738698689306648) (lf 8560280139982768406578) (lf 9731956875)) (node (lf 3825623077) (lf 7822203197156533583896) (lf 3825623077) (lf 3825623077)) (node (lf 121510733373595) (lf 882780300131205128) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 91269397610534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261038683667218440) (lf 1008900880973979692) (lf 9003056050843736145988) (lf 1261038683667218440)) (node (lf 68723570745373) (lf 1080959575597105180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 134154378182751) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 1098989369685868618) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 1008926176385433690) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 1008922876038611028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 909801896486076424) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 801731996492890150) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188959098322862084) (lf 3375485) (lf 1044942872669356080) (lf 1188959098322862084)) (node (lf 59926672416805) (lf 9297996761853464100880) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 8265096208204882935862) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 114358605021196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035244966473436856328) (lf 13087604764) (lf 1098992670636671032) (lf 10035244966473436856328)) (node (lf 93696104730989123407757334) (lf 9297996766251510611992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 114358605307916) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 115458653700144) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 954870335063883822) (lf 9003002010946742485066) (lf 1269787)) (node (lf 1663171) (lf 981901273039798300) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 7231754255613330292744) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 765702103854563364) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 6346364587667236257808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 6715398563727063498796) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 114358336978952) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 7453367402570055188518) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 93465736511530) (lf 1138823)) (node (lf 128104447402149) (lf 1008885487810871312) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573265) (lf 9297996777246626889772) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 6272631652368769122316) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 107213659176976) (lf 120953527566384) (lf 11476770955)) (node (lf 96218744414351) (lf 963853888912588824) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 8265096221399022469198) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 8560199054298754662412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 94569274826796) (lf 13959528508) (lf 14161436819)) (node (lf 101717107875993) (lf 9150666008041444212760) (lf 101717107875993) (lf 101717107875993)) (node (lf 138553297944788) (lf 107758515421232) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056879) (lf 945857086750343224) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 927848738104918074) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 954857690277511212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 882795691481989156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 114360618680362) (lf 9463472261)) (node (lf 32438747488267) (lf 6420241635954756255760) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 9298167914032467279916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663492304) (lf 765688906493804556) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 774698310208405636) (lf 1116982327450206224) (lf 9002893911361545863218) (lf 774698310208405636)) (node (lf 1466419) (lf 6862963498122637312024) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 9150593984532266614870) (lf 1843353) (lf 1843353)) (node (lf 136905775456441) (lf 801730903557947428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893319) (lf 138551552704636) (lf 8560199085085080240196) (lf 10268893319)) (node (lf 102816283967642) (lf 819749693805658140) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305041) (lf 990900776048754758) (lf 15101305041) (lf 15101305041)) (node (lf 1153058960071049438) (lf 945863683820109892) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 1712265) (lf 963870387090407478) (lf 1712265) (lf 1712265)) (node (lf 136905372803303) (lf 7231925392399170682888) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195179) (lf 9002920925262728740900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 1098979471933243440) (lf 9597689991)) (node (lf 26941055131685) (lf 9297942718657935556624) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045651) (lf 9150539919346505515054) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 936846588423585804) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 954852741401444376) (lf 114361557811256) (lf 11745222795)) (node (lf 7852154917) (lf 9150368770466037219352) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029675210) (lf 1044909887320743944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 1098969578476568614) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893333) (lf 1080958476085649452) (lf 1044949476047650886) (lf 10268893333)) (node (lf 1507488) (lf 927841584031383580) (lf 1507488) (lf 1507488)) (node (lf 1925351) (lf 1044956066809110620) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 134154378444916) (lf 2105569) (lf 2105569))) (node (node (lf 1351843) (lf 1080987066810892384) (lf 1351843) (lf 1351843)) (node (lf 7315480645) (lf 1008923975550238806) (lf 7315480645) (lf 7315480645)) (node (lf 8255266891) (lf 74774038937608) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 114360349753382) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 945864778902454320) (lf 9731907719)) (node (lf 33538124849165) (lf 8265105194513416765456) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 9298122883533751631926) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863588) (lf 1098955282677465100) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114908697043081) (lf 95668450738204) (lf 9003056044246666379320) (lf 114908697043081)) (node (lf 100617327796375) (lf 9298086838244058185752) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 76973062479884) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 134150351650864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 1008913530592428078) (lf 120960238583900) (lf 3959644179)) (node (lf 5704818693) (lf 1008923970718318620) (lf 5704818693) (lf 5704818693)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 882795691481890852) (lf 3375377) (lf 3375377))) (node (node (lf 10847144907794593103878) (lf 7600743184681767469072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300615) (lf 8855220876281263800364) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 9003001974662858768392) (lf 8389500973) (lf 8389500973)) (node (lf 3260743) (lf 8117459196424061763622) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 990906278371622950) (lf 90117)) (node (lf 100616656707719) (lf 8855121781696298680336) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 7822239236948668891180) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 81373256089612) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268844169) (lf 3441023) (lf 990902974870536240) (lf 10268844169)) (node (lf 95119165653132) (lf 9298167898639304491024) (lf 95119165653132) (lf 95119165653132)) (node (lf 134705007206597) (lf 9150666024534118629430) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155217544) (lf 116561319460892) (lf 1044942872669356092) (lf 936836693155217544)) (node (lf 1107986675685277846) (lf 9150539907251877609496) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369941) (lf 111060607295562) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 114361155878962) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 990907373990936658) (lf 14698111115)) (node (lf 1630279) (lf 1135026961187029020) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 828743704423890952) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 1098968476816900132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3424599) (lf 882798990016872490) (lf 1597579)) (node (lf 128105521160357) (lf 783718703803252752) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353681) (lf 8855392013067104190508) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186161) (lf 936838891842076684) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624369291) (lf 878297594512916496) (lf 828760191998033970) (lf 13624369291)) (node (lf 130853629149350) (lf 1134990677302804504) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711868629) (lf 9150593980134220103758) (lf 16711868629) (lf 16711868629)) (node (lf 66528306077753) (lf 1044949472155336716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954846693886673028) (lf 107214867333178) (lf 127550597431356) (lf 954846693886673028)) (node (lf 136901614182553) (lf 100066832859164) (lf 136901614182553) (lf 136901614182553)) (node (lf 778319) (lf 990889780932476978) (lf 778319) (lf 778319)) (node (lf 974959) (lf 107762072191036) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080971125435793466) (lf 188431) (lf 188431)) (node (lf 1712327) (lf 1116987276863143980) (lf 1712327) (lf 1712327)) (node (lf 16577781927) (lf 765686707470549000) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 90167201726500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3228003) (lf 97860561813552) (lf 11074117765)) (node (lf 129204361732267) (lf 7895981161854204739600) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211795902611) (lf 7896026214343152943150) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 828739301008605196) (lf 7718199347) (lf 7718199347))) (node (node (lf 94567664820356) (lf 83567380234264) (lf 909824988512075826) (lf 94567664820356)) (node (lf 133603213598867) (lf 8264916047727113371672) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 9298167939321234718810) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114409) (lf 909817294615035940) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 878304193461829676) (lf 114362363510852) (lf 14429642887)) (node (lf 4094124061) (lf 1008900880973791260) (lf 4094124061) (lf 4094124061)) (node (lf 15101206689) (lf 111057922941002) (lf 15101206689) (lf 15101206689)) (node (lf 8658034801) (lf 114362498056262) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830169) (lf 1117009268907638868) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 1080966176425508922) (lf 6107553867) (lf 6107553867)) (node (lf 16175145189) (lf 7231952413996934955016) (lf 16175145189) (lf 16175145189)) (node (lf 3506479) (lf 8560280132286187012132) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 7248248880) (lf 11208417415)) (node (lf 24741897609229) (lf 8264961079325340647440) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287651155091524) (lf 9298167915131978907694) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8121131109) (lf 936849886958518284) (lf 8121131109) (lf 8121131109))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 8560172056890246201400) (lf 26939175854093)) (node (lf 1387141674337452068) (lf 8855256894083166552088) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1810525) (lf 765688908842614796) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 97866467393584) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 1135001675037114412) (lf 990906280787542090) (lf 101715631349909)) (node (lf 1597507) (lf 1116992771199516700) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1099005860212703327) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 127553281818728) (lf 3285391) (lf 3285391))) (node (node (lf 10773348923200854310916) (lf 1117024662070427760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315628101) (lf 1117012565630582874) (lf 7315628101) (lf 7315628101)) (node (lf 16846250187) (lf 8560172030501967134728) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 9002812839971183280166) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3440975) (lf 9003001991155533185062) (lf 90119)) (node (lf 6715398561535624495238) (lf 774698303697944592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 8855256905078282829868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 891794099475628044) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 116561319460899) (lf 115462680231984) (lf 1138699)) (node (lf 11611177100) (lf 92369177509912) (lf 11611177100) (lf 11611177100)) (node (lf 9003002017000365523092) (lf 8265105217603160948794) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 936857583540027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 131952334995484) (lf 108858899480636) (lf 10403094675)) (node (lf 3825655833) (lf 8265123213309972791320) (lf 3825655833) (lf 3825655833)) (node (lf 123709890978005) (lf 127553281785951) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754468946164) (lf 97866467868722) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10478020867438799962124) (lf 981891933365026870) (lf 1098999263142969436) (lf 10478020867438799962124)) (node (lf 12027664488512300269574) (lf 1117024657037197340) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 990873291009523720) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 936846590034198564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1044928579018129450) (lf 1089541)) (node (lf 1044936279962468516) (lf 954855489643642896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834460741651) (lf 8855401020266358947884) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242032) (lf 747674507984289804) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1946263563) (lf 878304191582781456) (lf 990889780730888242) (lf 1946263563)) (node (lf 62125695688749) (lf 954855490180513816) (lf 62125695688749) (lf 62125695688749)) (node (lf 2040023) (lf 9298140914424935563348) (lf 2040023) (lf 2040023)) (node (lf 13872496543863466164280) (lf 8560280119092047478796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910035) (lf 119859855032410) (lf 936857587298123844) (lf 1677910035)) (node (lf 67623924949019) (lf 117659019165724) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827023) (lf 909834883244310596) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 120956211920956) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 954876383787122766) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 954858789789138990) (lf 1630345) (lf 1630345)) (node (lf 66528037642343) (lf 828737101985349640) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 8117450188125295378468) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 1044932977064558640) (lf 13221798021)) (node (lf 129204361715851) (lf 9150359758868735950864) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 9150404811357684154414) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 909804095509233676) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 774708756306296856) (lf 1044949474705473586) (lf 3154255887)) (node (lf 1089973376418857106) (lf 6715398552731947221016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 9298276037806919712880) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 1044925283436396580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598984) (lf 981891932693938220) (lf 990899677409542212) (lf 10330428900450345598984)) (node (lf 4094009373) (lf 819750793317302300) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 127557308317791) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 990902978628780106) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 1080981571400237142) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 1135020367070330958) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 828737105475076104) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309873) (lf 9003056033251550101540) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3187075) (lf 114362363183152) (lf 1122313)) (node (lf 59926403964941) (lf 7822257235954015617040) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 8264979114614571089974) (lf 14295916693) (lf 14295916693)) (node (lf 136905641320661) (lf 9002839847275296391180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035244958226898321416) (lf 1134990677302861848) (lf 9002902921859335503928) (lf 10035244958226898321416)) (node (lf 1499191) (lf 8264979098121896673304) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 882782499154460684) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 108861583835184) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780617) (lf 878301994572759086) (lf 8117513259410799607882) (lf 10805780617)) (node (lf 680003) (lf 1080966172666970140) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 630578717843881992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 747687705345048612) (lf 3350935) (lf 3350935))) (node (node (lf 774711505958748292) (lf 1135043458626453624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495245658788495372) (lf 1117024660258488432) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584194667) (lf 909801898767892488) (lf 7584194667) (lf 7584194667)) (node (lf 3178821) (lf 114360349851686) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 882798990016774186) (lf 1204357)) (node (lf 8486322024707295297670) (lf 927820693310242832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948559) (lf 8264979109117012951084) (lf 16174948559) (lf 16174948559)) (node (lf 16040943791) (lf 1044916486806503436) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 107212047613968) (lf 134154378182704) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 837753097467166744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038389123694614) (lf 9298167921729048674362) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 936859782563315724) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 138551552344092) (lf 1098989367538040892) (lf 14161207443)) (node (lf 12416639145) (lf 8855446045267516456984) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 990882084351082532) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140754468896988) (lf 891813891221798968) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10478164998020038606860) (lf 1080971125167358006) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503843527) (lf 819749701456150572) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 738665109706276872) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 828752495416639524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 882798992701292586) (lf 2483134469)) (node (lf 1044936279962452104) (lf 1080956279210246160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63228026183699) (lf 9150566939844758159404) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507124957392) (lf 747674511205515276) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3020136461) (lf 981891930814890000) (lf 8117450195821876772914) (lf 3020136461)) (node (lf 1369155862660497452) (lf 1134999475275661336) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 2040021) (lf 9298239993616737894484) (lf 2040021) (lf 2040021)) (node (lf 16712130805) (lf 9003056020057410568204) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659603) (lf 131954482937968) (lf 936859786321412164) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 136350717116444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 107759388057668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 891820488291565636) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 1908933) (lf 1116988376374771758) (lf 1908933) (lf 1908933)) (node (lf 1621361843598311524) (lf 990866690986606600) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309863) (lf 8117459195324550135844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 882806686598234160) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 8264925050528321617936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 8265069182209072152622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1044912086343614476) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 878301993096364056) (lf 9003001997752602951730) (lf 9731956871)) (node (lf 7852204083) (lf 8043564126041450856472) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139035) (lf 114358336872456) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 91269397708838) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 1008913530458210348) (lf 1098986069003436100) (lf 10330428900450345598984)) (node (lf 516155) (lf 1116988373152940060) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 990907373118521426) (lf 1990885) (lf 1990885)) (node (lf 2105593) (lf 120960238911580) (lf 2105593) (lf 2105593))) (node (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 1080980470076670036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 114358336585736) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 91263492030502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188963496369373188) (lf 3391869) (lf 107759387836464) (lf 1188963496369373188)) (node (lf 33538393350157) (lf 8265069165716397735952) (lf 33538393350157) (lf 33538393350157)) (node (lf 117112149942421) (lf 8855392018564662329398) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 990868890009960460) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 94560953065500) (lf 8560280143281303289912) (lf 79724190736521)) (node (lf 101717107957927) (lf 8265069170114444247064) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 945832893937762316) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 120956211920944) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 963877534318641198) (lf 1044946171472969802) (lf 1946378259)) (node (lf 1728707) (lf 1008922871206674460) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 7453115184498247565320) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 801730896981262372) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 6420151563962208682000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 43435743043599) (lf 6862972516317008347180) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 1098992667415445512) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 936856485773213734) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 801734196187250730) (lf 1204359)) (node (lf 101716168335497) (lf 1080943082922541072) (lf 101716168335497) (lf 101716168335497)) (node (lf 132505178595473) (lf 8265069181109560524844) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 738667307924226060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 774698303698001936) (lf 1098999263142838320) (lf 13624254603)) (node (lf 131403384971431) (lf 981868287690506264) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 8043744299713359953998) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 909804097791148044) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 107213927809068) (lf 134154378182716) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 9298239960631389061144) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295956) (lf 115455096930352) (lf 138553499295956) (lf 138553499295956)) (node (lf 1056863) (lf 990893083024130104) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 954870335869190202) (lf 270351) (lf 270351)) (node (lf 14027382981) (lf 963864889532268588) (lf 14027382981) (lf 14027382981)) (node (lf 15638257831) (lf 738665112927502344) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 909817289648865316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 9003001993354556440618) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 9150666019036560490540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 7453250294686092181516) (lf 1990771) (lf 1990771))) (node (node (lf 79174300680324) (lf 1116999919636250640) (lf 936857586090164274) (lf 79174300680324)) (node (lf 3959873587) (lf 7600833261072361553944) (lf 3959873587) (lf 3959873587)) (node (lf 2039961) (lf 9298167937122211463254) (lf 2039961) (lf 2039961)) (node (lf 16712130745) (lf 828752501322219556) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282175639) (lf 783720904101576748) (lf 909834884116725828) (lf 12282175639)) (node (lf 137451504287914) (lf 837764092583575580) (lf 137451504287914) (lf 137451504287914)) (node (lf 17248821469) (lf 108858899685446) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 990899680093896772) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 963886881576763476) (lf 2214830105) (lf 2214830105)) (node (lf 15638077577) (lf 1080963977402253366) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 936846588155150344) (lf 16175145191) (lf 16175145191)) (node (lf 3244331) (lf 990906278237405220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 107756703416368) (lf 10134560903)) (node (lf 33538393350187) (lf 6863008529720864587792) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158341) (lf 9298113871936450363438) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131123) (lf 801717706734059532) (lf 8121131123) (lf 8121131123))) (node (node (lf 11745222791) (lf 954870333587488792) (lf 101162318004280) (lf 11745222791)) (node (lf 4094107685) (lf 9297942723055982067736) (lf 4094107685) (lf 4094107685)) (node (lf 8191345281055680184474) (lf 74774039224328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 93468420964394) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 1080971124496269356) (lf 114362497728582) (lf 101715094462601)) (node (lf 2097336) (lf 963870381587218460) (lf 2097336) (lf 2097336)) (node (lf 1990887) (lf 120953527566399) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 990907376675291218) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 5033730061) (lf 1080981569588297814) (lf 5033730061) (lf 5033730061)) (node (lf 8255266859) (lf 1098953083654209544) (lf 8255266859) (lf 8255266859)) (node (lf 3522871) (lf 990883183661023270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 1044943972181000240) (lf 92919001325703)) (node (lf 59927477723173) (lf 8265123208911926280208) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832803989) (lf 8265123229802647207990) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863572) (lf 7305793435686459179020) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114909770817677) (lf 107214597963804) (lf 1098979471933669432) (lf 114909770817677)) (node (lf 135801968418983) (lf 7896161310237346398232) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 1098955282677751820) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 828760197903614002) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1080971124630487086) (lf 1098999269317050460) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 1080981565829988380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 630578721870413832) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 891802890870849572) (lf 3440913) (lf 3440913))) (node (node (lf 10847144912192639614982) (lf 7822104113566684741648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 9150368781461153497132) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 1044909887589253128) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293511) (lf 891803992932794406) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 1044949473900167206) (lf 155653)) (node (lf 127005875314855) (lf 9150269686876188377104) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 7896026213243641315372) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 828743704692326412) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342585993) (lf 3473791) (lf 1044946171204288560) (lf 11342585993)) (node (lf 11611226276) (lf 9150666003643397701648) (lf 11611226276) (lf 11611226276)) (node (lf 121510330671253) (lf 9298239977124063477814) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 882782500026875916) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 117660831105052) (lf 107759387836476) (lf 5570256915)) (node (lf 1107986675685179542) (lf 9298113859841822457880) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 13959856223) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 945853788215459890) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 927848737836482614) (lf 9003002015344788996178) (lf 14698373275)) (node (lf 56630687948871) (lf 1080987063388209180) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 81372987752456) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 6789203550022498926628) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3359067) (lf 909820588183748650) (lf 1335443)) (node (lf 128104447385737) (lf 819747500822282256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670224) (lf 9150539918246993887276) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 70926084153393) (lf 8560027917512914272268) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 936849889508655154) (lf 13624500363)) (node (lf 130853629149326) (lf 774711505085366296) (lf 130853629149326) (lf 130853629149326)) (node (lf 1843415) (lf 9298167932724164952142) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515496) (lf 114358605414412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 116558232961156) (lf 113262785265742) (lf 1099005860212703292) (lf 116558232961156)) (node (lf 1116994424628641944) (lf 102265856147484) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843423) (lf 97863783407666) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 108861583835196) (lf 974943) (lf 974943))) (node (node (lf 778263) (lf 1116999922454822970) (lf 778263) (lf 778263)) (node (lf 15638077639) (lf 1135001675372658732) (lf 15638077639) (lf 15638077639)) (node (lf 15503777959) (lf 8560054936911655288840) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 1098968476816998436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 882803388063301680) (lf 13221601413)) (node (lf 102815948431499) (lf 8043555114444149587984) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361361107) (lf 8043600166933097791534) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 76969840869388) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 107212584484888) (lf 9002920932959310135346) (lf 1171471)) (node (lf 837769598262853778) (lf 8855211858086892765208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 9150666047623862812768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 114360216354852) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 927848737165393964) (lf 1098992671441977412) (lf 14429905047)) (node (lf 8389107771) (lf 1080958476085461020) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005126304) (lf 1098989367538212938) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034785) (lf 108861584146502) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1135023667417153620) (lf 6509830161) (lf 6509830161)) (node (lf 7181295691) (lf 1116994973444538426) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 7453313342881852227592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 990882085223497764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 134148203708464) (lf 13355901063)) (node (lf 59926403964965) (lf 8855256889685120040976) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804051) (lf 9150666020136072118318) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 8117396131735627300876) (lf 8121131093) (lf 8121131093))) (node (node (lf 26939175854089) (lf 1080953530968047640) (lf 882806689282687032) (lf 26939175854089)) (node (lf 1387172460931514418) (lf 9297978751853001097240) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 53332555817045) (lf 801717705861644300) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 101165002326064) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 1135001672419401772) (lf 1044949476316086346) (lf 10805780629)) (node (lf 565315) (lf 1135007169977434140) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 134148204101727) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 1099005862360285288) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552453) (lf 1135039055815114787) (lf 95119098552453) (lf 95119098552453)) (node (lf 6241689613) (lf 1080987067146436704) (lf 6241689613) (lf 6241689613)) (node (lf 16846250155) (lf 882780301003620360) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 882796790993616934) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1044926380263669798) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 783705503086903312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 9150404810258172526636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 909808497985142796) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 734170311808974864) (lf 120960238452784) (lf 2885787659)) (node (lf 1433647) (lf 774702701744455704) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8265123232001670463546) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8117459182130410602508) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 131954482479132) (lf 945866977925742652) (lf 12013707411)) (node (lf 8120639543) (lf 8855419023669752184856) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 9932996703) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 1098976175546335282) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164982626875817996) (lf 1008906383028650038) (lf 1099005860212736104) (lf 10478164982626875817996)) (node (lf 12027736546106338197510) (lf 1135039055815114780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 81372988145672) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 8117369123332002562084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490139) (lf 93465736609834) (lf 872488965)) (node (lf 1044928033423917192) (lf 963862688898400272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026200147) (lf 9150548925446248644652) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323209264) (lf 7231871351402665394188) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 24740957921293) (lf 927848735286345744) (lf 1098976173398392882) (lf 24740957921293)) (node (lf 62125695688721) (lf 1008898685709058072) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761433) (lf 8855446078252865290324) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259417144) (lf 990868891083964428) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 123156577935456) (lf 8117459212916736180292) (lf 3691192343)) (node (lf 67623924883483) (lf 119858042454044) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843297) (lf 114362363404356) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 127553281785916) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 1712325) (lf 981880387553411118) (lf 1712325) (lf 1712325)) (node (lf 66528037642341) (lf 74770817613832) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 97863783039024) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 9297933711458680799248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 9297978763947629002798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 114358604922892) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 878296495538143256) (lf 114361155551282) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 6862972505321892069400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 630578720997998600) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018041) (lf 90169886474276) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527685128) (lf 1008900880973791267) (lf 9003002007648207601732) (lf 1261025489527685128)) (node (lf 8389107757) (lf 954858784151683100) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 13959528511) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 1044946174157324362) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813457) (lf 1117010368419266646) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 963886879764824148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145129) (lf 882780298319200264) (lf 16175145129) (lf 16175145129)) (node (lf 3326257) (lf 1098968476817391652) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 945863679390810160) (lf 13745036271623)) (node (lf 33538393350181) (lf 8264979093723850162192) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785989) (lf 9150422830154240180278) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 882782497342455820) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035244966473436872716) (lf 1134990677303123992) (lf 1044949475108126776) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 8855274908481676066840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869909) (lf 891789698409218060) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 111060607123504) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393353) (lf 837765199141748782) (lf 8560280153176907939914) (lf 12416393353)) (node (lf 1614019) (lf 1116994970222805020) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 765702099828031524) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284316102818) (lf 684626310076760080) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1495254456089526284) (lf 1135039058768003184) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8389501035) (lf 990906276358357000) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 990883183661121574) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 909820588183650346) (lf 1335429)) (node (lf 101716168335525) (lf 954842291477118992) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 8855274919476792344620) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 81373256581132) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 92368640696336) (lf 115455969345584) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 927825091356753944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 9150666026733141884986) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 7748542315054057996300) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 94569274638371) (lf 120960238452796) (lf 12013756563)) (node (lf 12416639129) (lf 9150593950447406153752) (lf 12416639129) (lf 12416639129)) (node (lf 123160135155924) (lf 1098968476817285156) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056891) (lf 909828289731313720) (lf 1056891) (lf 1056891))) (node (node (lf 10478164998020239958028) (lf 1116999922186387510) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13893165191) (lf 837764099965665324) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 936838891573641224) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 936849888569131044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 990906278640058410) (lf 4630618117)) (node (lf 1400875) (lf 1116985076229275664) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 8855446056262632734764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541456) (lf 765688905688498188) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 8560172053591711318066) (lf 95117487743115)) (node (lf 11216124826914795126800) (lf 6420241640352802766872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745049) (lf 9298276022413756923988) (lf 1745049) (lf 1745049)) (node (lf 136905775554745) (lf 1098955282677858316) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 136350717468792) (lf 7748542345840383574084) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 138549740404764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 1098986069003329604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 909834886801080388) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 1080977173353726030) (lf 1237135) (lf 1237135)) (node (lf 1613961) (lf 1135002774884286510) (lf 1613961) (lf 1613961)) (node (lf 1621361844068098150) (lf 74774038839304) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326247) (lf 8117477209723059650596) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 114361557778480) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8855220860888101011472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 9150512897748741242926) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 76973062094860) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 878304192119652376) (lf 9003056040948131495986) (lf 11745239183)) (node (lf 4094058533) (lf 8264925054926368129048) (lf 4094058533) (lf 4094058533)) (node (lf 138003407855819) (lf 945830694914506760) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 882796796362391590) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261038684137005064) (lf 1080958476085461027) (lf 8117477228414757322822) (lf 1261038684137005064)) (node (lf 516151) (lf 1135002771930857500) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1044950569250971730) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 127557308678248) (lf 17248952545) (lf 17248952545))) (node (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 1117009267095699540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 990866690986704904) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 882796790993518630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 1098986069003108400) (lf 84122371432583)) (node (lf 59927477755949) (lf 9150539902853831098384) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704470319253) (lf 8265105215404137693238) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1044912086343712780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059469) (lf 94568939094044) (lf 990893080339775544) (lf 114908697059469)) (node (lf 135802102669491) (lf 8855364980474223640600) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 990868890211549196) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 127553281785904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 981891932828155950) (lf 1098989367538319434) (lf 3959660571)) (node (lf 1613893) (lf 1117009263874179100) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 936825697433911304) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 828752495148138532) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 7822203208151649861676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930605) (lf 8560280116893024223240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 801734199408476202) (lf 1597575)) (node (lf 128105521160359) (lf 1116971880478375952) (lf 128105521160359) (lf 128105521160359)) (node (lf 16175079633) (lf 8855364991469339918380) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 738667308729532428) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 127550597431344) (lf 11476787339)) (node (lf 131403384971407) (lf 1008889885857382424) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 9002920912068589207564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83572884127876) (lf 95668787241006) (lf 1044956066809086012) (lf 83572884127876)) (node (lf 12416524441) (lf 9298275989428408090648) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 134148203995184) (lf 794719) (lf 794719)) (node (lf 1056831) (lf 1044936278552674360) (lf 1056831) (lf 1056831))) (node (node (lf 778273) (lf 963877535123947578) (lf 778273) (lf 778273)) (node (lf 1630405) (lf 981879288041783340) (lf 1630405) (lf 1630405)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 114360215633956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 1044928579286925354) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 6862963493724590800912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 9298239971626505338924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 8560054939110678544396) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 1134996725959720976) (lf 8117459203021131530290) (lf 774698310208405636)) (node (lf 7717969971) (lf 7822194189957278826520) (lf 7717969971) (lf 7717969971)) (node (lf 1117015867253227672) (lf 9150666042126304673878) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303956283625) (lf 90169886081060) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 9002920942854914785348) (lf 12282159251)) (node (lf 137451504287898) (lf 927836086473162780) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101304993) (lf 1098987168514957382) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 1044942875622441028) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 981901280086278228) (lf 2214830097) (lf 2214830097)) (node (lf 1908873) (lf 954865386858905658) (lf 1908873) (lf 1908873)) (node (lf 132506789404841) (lf 8117369107938839773192) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309867) (lf 1044949473765949476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 13959135280) (lf 11208302727)) (node (lf 26941055131661) (lf 7600878292670588829712) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045637) (lf 8265105211006091182126) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566579) (lf 9002812825677532119052) (lf 8389566579) (lf 8389566579))) (node (node (lf 13892968591) (lf 963859940656201752) (lf 1098979471933276216) (lf 13892968591)) (node (lf 7852236857) (lf 6863008534118911098904) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 1098953083654496264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248065300118170422165562) (lf 882798995385647146) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10268893321) (lf 1116987276527599660) (lf 9003002008747719229510) (lf 10268893321)) (node (lf 17181376672) (lf 981884780365135900) (lf 17181376672) (lf 17181376672)) (node (lf 1892547) (lf 120953527591004) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1098993767732379730) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 7315628107) (lf 1135024765116842070) (lf 7315628107) (lf 7315628107)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1098969576328527910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342520455) (lf 3359103) (lf 108858899480624) (lf 11342520455)) (node (lf 59926403915789) (lf 9298140877041540218896) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416773) (lf 8855446061760190873654) (lf 16443416773) (lf 16443416773)) (node (lf 1117027414004498644) (lf 7453367388276404027404) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 720655664502898824) (lf 102265520603164) (lf 909834881834975292) (lf 720655664502898824)) (node (lf 135801968320663) (lf 8043735262827291246616) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 9932890160) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419772) (lf 97866467475506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 1116988376039227438) (lf 127557308350568) (lf 12550627475)) (node (lf 15369674949) (lf 1117010363385823260) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 738671711876317192) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 114360215535652) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 7895891089861657165840) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 9297942734051098345516) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 936859784308146214) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 114360350244902) (lf 286725)) (node (lf 100617059360903) (lf 9297843639466133225488) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 8043600165833586163756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 81373256187916) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342651529) (lf 3506559) (lf 111057922768944) (lf 11342651529)) (node (lf 95119165653132) (lf 9298239956233342550032) (lf 95119165653132) (lf 95119165653132)) (node (lf 134705007206549) (lf 9298276005921082507318) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 9002893890470824935436) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 119859854393372) (lf 1098986069003108412) (lf 5570453523)) (node (lf 1107986125593821334) (lf 8265105198911463276568) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556701) (lf 115458653806674) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 990889784489246770) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025421) (lf 954870335600754742) (lf 1044956067077619804) (lf 33537051025421)) (node (lf 47834057990151) (lf 1117015860944044060) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241445) (lf 882786899952435208) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 801730897652367396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3391835) (lf 114360618287146) (lf 1597587)) (node (lf 128105521160329) (lf 837761899331797008) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 9298113870836938735660) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 738667311950757900) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 878301992559493136) (lf 9002839868166017318962) (lf 1155085)) (node (lf 130853629116558) (lf 783718704340123672) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711950551) (lf 8265105231896812109908) (lf 16711950551) (lf 16711950551)) (node (lf 113643749955258445950943288) (lf 1098992667683880972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558434312324) (lf 116561320149076) (lf 134148204101692) (lf 116558434312324)) (node (lf 1531963) (lf 113260972589084) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 13959422012) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 111060607123516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027382921) (lf 837765199477293102) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266164902) (lf 765686710691774472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 7453367401470543560740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 114361155076144) (lf 11074183301)) (node (lf 129205167038635) (lf 8264916043329066860560) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410819158163) (lf 8264961095818015064110) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 882782497342357516) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 92369177567256) (lf 945870282903142450) (lf 1140973579)) (node (lf 1089973376620322978) (lf 9150359763266782461976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 9298240000213807661152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 945846091634065444) (lf 16712114361) (lf 16712114361))) (node (node (lf 7896026202252887867526) (lf 954870334929666092) (lf 8117513256112264724548) (lf 7896026202252887867526)) (node (lf 33539064438813) (lf 1116987273641295900) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 115462680338514) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1098987170662613062) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805780625) (lf 981902379597906006) (lf 10805780625) (lf 10805780625)) (node (lf 5302214667) (lf 1135009371954053178) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 936849886690082824) (lf 15638241449) (lf 15638241449)) (node (lf 3211569) (lf 9003001990056021557284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 891820483057057840) (lf 13356032135)) (node (lf 33538124898317) (lf 9150404794865009737744) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916741) (lf 9298239972726016966702) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 8560117989505461846028) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175837705) (lf 1080971123154092056) (lf 8117459206319666413624) (lf 26939175837705)) (node (lf 1387172460663029796) (lf 7600896311467144855576) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 6510321755) (lf 828739303625916428) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 9932603440) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876937) (lf 1135014320024813612) (lf 114362766164042) (lf 10268876937)) (node (lf 581699) (lf 954865381221548060) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 666609719791681544) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 134150351650924) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 1135039058432458864) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315431437) (lf 1117015864165466208) (lf 7315431437) (lf 7315431437)) (node (lf 15772246187) (lf 936859782294880264) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 891803990382575654) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1098969576329019430) (lf 1106053)) (node (lf 8486285992611741450374) (lf 819734300642738192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 9297978762848117375020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 114359142547468) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 878285499884830736) (lf 127557308317744) (lf 2885902347)) (node (lf 26941189349415) (lf 783709901133414424) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 8855446063959214129210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 8560181039900245147660) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 136352529055772) (lf 990902974870536252) (lf 14161191059)) (node (lf 66524279136281) (lf 9150566928849641881624) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 134150351650911) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754468946140) (lf 101165002358840) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10478164998020239958042) (lf 1008913531129298998) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027736550504384708614) (lf 1135043453861691420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099005867796758692) (lf 1098959682066612232) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391773) (lf 801730900873592868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 936856486041649194) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 981877087407915024) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033483997203) (lf 9298122878036193493036) (lf 50033483997203) (lf 50033483997203)) (node (lf 13577380161132188991536) (lf 936839991353720844) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1946296333) (lf 954870333050617872) (lf 7305793456577180106802) (lf 1946296333)) (node (lf 62125695672337) (lf 1080956279747117080) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711868569) (lf 9298167936022699835476) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710125199416) (lf 9003001976861882023948) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838675991) (lf 123158389915744) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 123156577386524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1585337444088922204) (lf 990899676537126980) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 9932996668) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 981897981551394894) (lf 1826977) (lf 1826977)) (node (lf 15638077637) (lf 1008901985317683246) (lf 15638077637) (lf 15638077637)) (node (lf 13282196226605860044900) (lf 882780298319101960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 882795694166409252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1098976173398310960) (lf 1105927)) (node (lf 8633913991695816810658) (lf 6715398548333900709904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929188018558074372242) (lf 8264979110216524578862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 945832893065068556) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 878297595049787416) (lf 1098992670234017842) (lf 5301985295)) (node (lf 4094107699) (lf 7600842268271616311320) (lf 4094107699) (lf 4094107699)) (node (lf 138003542139083) (lf 81372988039176) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016057) (lf 1098968478964940836) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261038684137005078) (lf 1008900885470511148) (lf 1044942872938086468) (lf 1261038684137005078)) (node (lf 8389107741) (lf 1008901980485435420) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 13959528543) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 111060607402058) (lf 2105597) (lf 2105597))) (node (node (lf 1843361) (lf 1135024766928781398) (lf 1843361) (lf 1843361)) (node (lf 981897982089117834) (lf 981901278274338900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016041) (lf 891787497708158984) (lf 16712016041) (lf 16712016041)) (node (lf 3375413) (lf 765703203366191142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13745036271621) (lf 3244411) (lf 990899676335603760) (lf 13745036271621)) (node (lf 26941055082509) (lf 9150422809263519252496) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206611) (lf 8265069186607118663734) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 909804095509331980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035244966473436872712) (lf 1135014318682636312) (lf 114361558204472) (lf 10035244966473436872712)) (node (lf 93696104730989123407855638) (lf 9150422813661565763608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 909804096918732812) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 13959856176) (lf 16846119099) (lf 16846119099))) (node (node (lf 6789122479188201341064) (lf 927848737299611694) (lf 990902975944425546) (lf 6789122479188201341064)) (node (lf 1630403) (lf 1117005965339246620) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 630578718649188360) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 765702100633337892) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 756688309945827344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1495254456089477132) (lf 1135043456814514296) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7315742765) (lf 1044949471886901256) (lf 7315742765) (lf 7315742765)) (node (lf 3260741) (lf 91266713354278) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1044928579018031146) (lf 1597573)) (node (lf 92919941079177) (lf 981863889643995152) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353743) (lf 9150422824656682041388) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 1098959682335047692) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 92369916657680) (lf 1044956066809086000) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 954846689523630104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 9298276008120105762874) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 8117477196528920117260) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 94569275613228) (lf 127557308317756) (lf 14161240211)) (node (lf 16711622839) (lf 9298167903037351002136) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 93465736896554) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056887) (lf 114361558532152) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 927836092513239084) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 8117306057544056471560) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 9002839860469435924516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 1044949474168602666) (lf 4630814725)) (node (lf 32438747504683) (lf 1134999474738790416) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 9150593961442522431532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 6789167508031340363788) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 95117487743109) (lf 1080971122617221136) (lf 882803390747803698) (lf 95117487743109)) (node (lf 1369155862660481040) (lf 6715389545532692463640) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 2040033) (lf 8265123247394833252438) (lf 2040033) (lf 2040033)) (node (lf 16712130793) (lf 90169885982756) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 136352529449080) (lf 8117477227315245695044) (lf 10268893331)) (node (lf 102816351084699) (lf 783720896249823260) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 114362497622086) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 114362363838532) (lf 1958111) (lf 1958111))) (node (node (lf 999887088542466190) (lf 1117005970372755534) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1908945) (lf 954863187835650102) (lf 1908945) (lf 1908945)) (node (lf 1621361844068098148) (lf 1098953083654111240) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162411) (lf 909817291930681380) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 101162317971504) (lf 4765048839)) (node (lf 1417261) (lf 9150368766067990708240) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 8265096203806836424750) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1098955282677366796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 927848735823216664) (lf 1098976173398786098) (lf 13892722831)) (node (lf 7852236851) (lf 8855220865286147522584) (lf 7852236851) (lf 7852236851)) (node (lf 120410684874907) (lf 990866691188293640) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 91269398102054) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462613) (lf 1080958479508570156) (lf 990906280519106630) (lf 101715094462613)) (node (lf 516143) (lf 837769590141796380) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 115455969452114) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 13959856236) (lf 2105585) (lf 2105585))) (node (node (lf 417827) (lf 1135026965952036954) (lf 417827) (lf 417827)) (node (lf 6241738821) (lf 1135023665605214292) (lf 6241738821) (lf 6241738821)) (node (lf 7315742763) (lf 1044909887320457224) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 891803990382477350) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 114362497417264) (lf 92918464454791)) (node (lf 59926672416781) (lf 9298113855443775946768) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804037) (lf 8855401025763917086774) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618513108) (lf 76973062193164) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520417976457) (lf 94562496643100) (lf 1044936275868319800) (lf 88520417976457)) (node (lf 135802102669479) (lf 9150512885654113337368) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 1044912086343999500) (lf 6510321749) (lf 6510321749)) (node (lf 68727329235005) (lf 9932996656) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 1008901984982138926) (lf 1044956073788506204) (lf 6107144219)) (node (lf 6778691653) (lf 1135023662652096540) (lf 6778691653) (lf 6778691653)) (node (lf 7852630117) (lf 8117197971152999383048) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 90163980402724) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 6862873421732043227152) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 8264925065921484406828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584194605) (lf 990866692060708872) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 882796793678037030) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 9002812842170206535722) (lf 1204363)) (node (lf 128104447402121) (lf 1134986279256293392) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206673) (lf 9150512896649229615148) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 7231862344203410636812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 774698305241579536) (lf 1099005860212703280) (lf 13624270987)) (node (lf 131403384938639) (lf 1080947480969052184) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255893) (lf 8265123242996786741326) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 945870280353005580) (lf 2039929) (lf 2039929))) (node (node (lf 954846693886673028) (lf 107214062026798) (lf 120953527566396) (lf 954846693886673028)) (node (lf 16711622825) (lf 94569274638364) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 882803389875388466) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 101165002752056) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 15637995717) (lf 1008900885806055468) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 990882084149493796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 1098971775352274986) (lf 13221568645)) (node (lf 102816082665643) (lf 7600833256674315042832) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 9298276000423524368428) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 765688909715030028) (lf 7852679219) (lf 7852679219))) (node (node (lf 94567664820362) (lf 1135014318145765392) (lf 9002902918560800620594) (lf 94567664820362)) (node (lf 102816619585683) (lf 7895981166252251250712) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 882795696850763812) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 990906280384888900) (lf 14429642899)) (node (lf 137451504222362) (lf 954857684640038940) (lf 137451504222362) (lf 137451504222362)) (node (lf 141302345474257) (lf 114362766057546) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658067569) (lf 107762072518724) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1008922877850550356) (lf 6509830173) (lf 6509830173)) (node (lf 1044949476048404616) (lf 963872586113663034) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257833) (lf 801715507710803976) (lf 15638257833) (lf 15638257833)) (node (lf 3326251) (lf 114360216027172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 120952453562416) (lf 11208351879)) (node (lf 59926672416811) (lf 7822239221555506102288) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531274456545771588) (lf 8855446057362144362542) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 68727597867093) (lf 828739301277106188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 963877532842246168) (lf 936856486981173304) (lf 7600842263877932630150)) (node (lf 7852204069) (lf 7822239225953552613400) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029609626) (lf 81373256474636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 93468421357610) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393367) (lf 1116999921515298860) (lf 1044943972449714246) (lf 12416393367)) (node (lf 2097312) (lf 1008906378532012060) (lf 2097312) (lf 2097312)) (node (lf 1892515) (lf 1098999263142862940) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 120956212052060) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 6241738765) (lf 1008926174573494362) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 936856483759947784) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 801731997163995174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 114362765885488) (lf 84122371432581)) (node (lf 59927477723149) (lf 8855446040869469945872) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295802005) (lf 9150593966940080570422) (lf 14295802005) (lf 14295802005)) (node (lf 1135041812513980628) (lf 936856484028383244) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936836693155233932) (lf 107214866432028) (lf 114362363183164) (lf 936836693155233932)) (node (lf 828762948696850582) (lf 8265096191712208519192) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 107762072412228) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658288700) (lf 882803393432158258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 1099005866386817128) (lf 14698111123)) (node (lf 14295801989) (lf 1008926169741606940) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 81372987654152) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 1044925280483147812) (lf 3490065) (lf 3490065))) (node (node (lf 96218610196615) (lf 8043465042451602014224) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 6863008545114027376684) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211051) (lf 1098953083654602760) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 8117477210822571278374) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p34350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c91cc6170c2615aa756c1d5011a08f274bcaa1140a02b45634e7d9cfa3a5c74083d91d593a5e73e8e9707ae3a1291bc57306f548d60ec82150606084a74bc3dd1cfb3a6c74b83e31cf948ce023811c87bf0f7c1ed914aa463191c325833a8fe320bc3f841f18b1a012c0f8522f8b1619e2916c04303d507ce02181f2a45711e433d52298096030a8d0c3e307ca35ea3e0c5a523411eee3ac91da8efb1d3c3874689838a1d1c28e860506ae032c1938831106e21fc42b87990f8221f43be885524460a5407680ef0c5618b411a859300a6023401685d70ade08f43de87bb105e21743b288430f6200342a681fb02621a240d3872702e21b4c19f52278eb248960e7835ea44718141ab82ad01960a4a910c0d501fd487e3a7835ea43b14743a38534a3fb072c1af46cb839a47f235cc6b90d961ce290dc093047548662fb85f31871485e0ec804703e115fe90b857f0af6454a90bcfaf0aee3ec290ad215228615f48c052158aee15e48a252138232114a177c35505dd48463b987eca41f161c061520d86de018406e8398a417010c061520981360f3a903c87f0f81481628e8535031a480e419920190ea1e3a36fc6e10dbe15aa8ffc1cb23fb035408041ef8bbe186a061c1d903dd02fe05f80110185083e0ed820ea3f7026c1e851a183b646828fcd09107b241fa8fbc753062e0d82749ce93228647bc8994e939d260f6c1ec8ea49d27459c1f38e929bcf37c41ec8de6a3eb068407651f386de072c080806101ae0e62081c1cb020547c60bb84c6a3df0f841ec8e7e881714ac06e840aa3db026c1e951eb8dce111426e51e9a3d2450c1f28ea4a3d30f8c1f48e7ea3cf3a848bc83e7227d20e641d8838a3cb072c08051e380821c4401451e18c121ce28efc5270dde1ce28eec6710e19476e0e78360a3b3195408c82c8a3af03548eac1cb01f91a36322856b0d1a19f28e9c59500ae0e3a8e8c1e3239f01c48e6c7a50ee721b43b951cb8c1e18d28e4c0f9017546e60a48072a36f1fac424837b0cca16ca8d7c6e50e7142b640f887f0f0542163ae87ea90a32174428507b8d3605141814d698ca61bbc16546bd837e069c299879910fe20c2358c6b10d7a1ce25e5c7891076219a40ac4810241200630686348fff06b40d582a70e6a0c123fbc60f054d1ed637184dc824f161c0f64121824e004c09047af8f5e09c41378d7a8f5f35a413b8d9a8d93026405c46b78d6e1b2439c47ad86e21eb231cc63902c6047231cc711036e055c08e46338c661cb431c47ad8bce02941e8476ba1b608547f747618a9616c2388c10b021206da000c0e500021c441d690908e272f2c3d64711806241ca000c0e50196033407080c50ffe00043fb91b88817186420543ff8a561864207439f8e221ca4389400383be42b2000c001000620541d68eee800700c440082570502404c00187b90ec21ebc8e283fe801314ac2054001800246ba003c76b0f6900062c6803100560e7c0009085211e3f6410c91c68003002400380010b2a07e41c687b30ff720bc3fd439f873e41ea8d7c8010062001c0008257050241c480991af00061ee43b087af03f216548db51bba38641a23ffd1bb005e00b4711802f005a00c41d68e1e8feb21ac3ff475d8eba1fd28e3c1d903e1471600380010b2607e28e0c7f5179721ac424448986da12223fbc02f075a3df23dbc86b0f6d000e00380030bae08ea1ffc0310056001c001906b1dd23f544008257050241cc80985d704761ee43b087f72382419c1ff8bcb20ea02ec015801f01360494834848723870f748374bcba0b607640f8821505ba414a1ffc5a500ce416c83981d903ce162c1079075054a1bd4396873307fe1c2c5e551bb81ca00b48dd8e03102b16341b6802b08fe0e023b1c763102947060048001237f16441c6484b8ec2212a842c36d075e02ec1c08ef5213a026c242908507ba425a8d7c031235e076401590711faa08640f851bd8ec21fda8ddc031005a391a8dcc031005e3de21cfc3af073e41da8dbd06b074a419a83dd07b20e146d643687ae891316242448380a0f741ec1cd908e900300ac06147678ece20028d9c7af10da1ee28d8c7430d5146be2c3858d20e146b643587aca35721743dd51a983b207ca8d3c0f1234b20dc0a1c8570ef904fe09f8143005104f60a0813d0051468e29380d701a600a422384dd09b6178c1e84137827204dc01451a180ce08423b7c7dd10fe21c23b6c6050e8e147c06581c50a6a20c441b876f0eda20943be8855098e03b41f0862a81030434164407780ee0204014468184820a9233dc6810aa619ea8cfd19d1c6a09f480c519d84e209bc12c8e3e9edb386c7c0826b1ed9437613b825d205942b6086864b0591428e1f390fc9ce739cc73b83e5223d39ce1f383e31ce5078e0e881e29f27076c2ad82c104253e167c290a31f25429685290ad059e0b6c7c550ada1520b447ce50a3a1ba3e9416890ac9f0b3e1416e82cf05b63e427c1d0a305ba0b6c7c150dd85a60b7c7c34f979eee0b648214f939f263e167cb82d705c23e127cbcf9705aa429a851cf7505c241627c9cf9321460b6486e50a5a14a3e5416a90d8a337017c03181b6a333085414551978e5e1ca40c284dca32b01141c05193808204926b3cd67005a00bc7004d679afa00cc6b3519184fe09d41348e34a31f09a413a827b1ed9) (ReplayFast.packedGroup 6 0x154c16452f3808202ea978c0d302014bbe1e88e92a5db08fc15252eb810a1b2a974c79125cf1e1c0a7487b8e021e5e3cb887aa5cb173431952e382f61b6c19a52e182f6131a96fc13b06094b7602e820e8b37166c10752db825e054a96cc6d5098d4b3e1d58100a58306fc9674719a58218aa317c1850dde137a314c62f0e3218a296bc1bf25514b5641c8536a5a7035415252d1807a471a967d28d24060642966c8390f854b2e0ba8190a593026c06052c783224b1690192a8a58700f492a52c1a57a14da95fc1770daa10a426252bd9072216295dc8070ef14ae630782a4a56f186415252b58c0e0a52959c1430f254ac63b187eea55f4aa438092ad90ba20ca3dfc7bf0f3d49f602392558b0e471a923c8411061469e0e280b1234e4aa291bc05900b606da42dc7650f391e06076862b0f02216a91ac60d0819486e05c9205803202228f8c6d5107547a63068636a3cf00f40f551e18e82140495451dd88b63ba280bce53213a09ac80b51db81b20a828dfc8550c5546de3f2883ca347046432a82ca9c7f15f48db488981a2468a443d235041d1af628e86bc8edb139c3b648218d0a2082442c1bf2409220e01791d0910309cc71f45338e8a14ca43fd1e923cd21f628f927c87bf0f841ef4875806248da439c6e123c121b613d925490d70d5c92348658bba486a42bc7570c6920ee28f91f0905f1d548ed482d86ce46fa3f4c74923b90a4e1ab8292847b075411e423b83aa08ea1e4c36907910e261b38388871f0d9c1c742f186aa0bc20fdc1d303f507e60e981f8852b0d5c14a42ed86aa0bb2198c35306610a5e1ab829688730dac21c438b86ce0e2a1c6c367071910d61b58434887b0dac21e443786d610da261c51f0985131e28f84c687eb148c1fa47998fd21e623f2c7e90fc91f6e3f487da8f171fa43c547818fd21e020d3c83b034d1e5641d8794901f20ec40747e7907620b23bfc83b0efd1e2641d8788801b1f9c00647cd8fce1f323d5c7e70f551dde3f387768ecb20bc3b2485590ae2152406c8571019206e432881a8fa721943e9482390ca208a42ec87510e5209e43a8826903321d440c480590ea20123efc8750fbd1f4643a87d0908321fc420476990fe1da2412c87f1049207e43f881e900f21fc40347dd90fe1f723eac87f0fa91b7642e86dc8f9321743e447c790da1f1a3d0c86b0f411d6e435875a902321ac4084727910a1c9a437c8890e4d211e4408726908b221c393484391061c9a420c87d0e4d1b7643786dc8a9b210c2a6483f908215323d0c83f0a991e7e423854c8f3b21142a641a78f3e069a3cdc79d034d1e663d081a68f1f1e6c0d347698f32069a006c76900191d963b2800c8ebf1d7c006475b8eb6003229ac1bf0a3a14d441988750f1e4a12955c049090a0e02197c353065d0cce1a98332866b0d4c19a44c58a3e1312247c521091d124e29084928923148424843f78a460fda21dc36b08754aa628e85328a5f147429745318a3a14c2943c217250d1ed629387b4a4c7085c931525983b649628cac36d232949861b69260a4cf0774933525f86e6497a0f9c1d903e548b60ec922ca51b071490e522183964882904c3712411484e32a9212a3db0dc48f64d6983be35a2093c1d9024d47ee1b891faa3a70d9c8e951eb8a4e47aa0f5c1d903d507b60ec81ec881f14ac207424d83ba0932128c1dd04a1093e0ee824e8a8b0dc48ca44d98a4e13621c0c36d07010f561b883d4879f0dc41e743cd86e20f32040c1df010110262958408880f14ac203440d8a561032226c373089908460ed8210841b076c106421383b6084a129c1dd04a50b160ef82c48593077c164445386e6114a105c1db04151276294849c859b077c16642c783be0b1a165c1df059509560ee825487330dbc1cc43d186e20f421e9c37107a511461b9845089c3149c27044dd8a4e137226dc52709b5137e29384de8a4b14942a2526586de4a32921c1dd248515a62b49264a54f162c90b41f183b207c28ecc1df23b112260248488a54b160c33c52a3875a040a950c10100be083a94fc14f253b20d43c3c8650f0d4a6e2c185d12533156c33c47d790ca1f5a94bc60f0c614a560e38100a52711ec090529183920d7a947c739053e06da946c0670b4a0e62945c0db01b200a21bdc36506f54a2600b85550185113e1b9844ea50f076401e92590a9e030a942c175031d20863a2852124fa10a4412882710fe21d441888210a66066424752838e8a13ec9399281837e49fe41e818f0f2f1fa43cb527d82f61b6c21484c4a4f7071c0b752798dca0cea8fad1f5031914de28e8536a4ef182c304856aa4eb20d4431c86510c549ce28e81bf09f614ca938c59b0ba149be1ec83e71d3948a62c69228889f1954227526d8e961c2a227c119089d49ae28284f7170d49a60578a04a4cf0dc42f3856aa4cb157400e8210a4c700f402e80888f7f1f9c3df526180960e0292fc10f08a1497600b801d0111496e00d8088a4b3017410852578b46167c39c525584ea09fc70d525386e6043c22752518dca0cf28f0c74b23c10d763a7835ca49f0dcc227524d80e6492e4268775905e1dd2924c1c906b9491e0658294a48b1b9419f52438bce029412952418e7a198437f523fa47e38fc71c825f1ced38fe8c8825b1c7d48fe71a8e4504d2395286ec27321b948f62b985b2a477)) (q (ReplayFast.packedGroup 6 0x46a2a3bc7d70f1d51d609793f517972f2c0a7547389921132a38c05500e551be0738070a8db158433c546b801e006c0915469858e0b142ad94678036084aa32c09904a94aee2ac8212905b00c41f383d90b2201543d187a90f4a1d743ba884b105a01cc03885b103820334310861f2575518e2f380a504a9518631085b0a8bf175c3d0545da49e004c1c0545ba5aa1f62292c17b0db614928e6d1cd03c551668de875ea8af16940338212a8ab006405d54538b0a4aaaa28c3f90f590e262c88388a89f13248f648518b122142a26c6490ced214624191948bf721442fd544b84b60ca460c54498c960b1aa23c5830cf90e3e2c88055071d511624a92528873190c0838438a887043c09154418c92497aa1fc03d277f162c8e352358c0a4efa20dc41b246950f61a986d710814d160ee81db05451db63ab92fe8eab1d442e586308ca7194c9a247018dae1c02340c02925161a02292c2ad0ed907363aa81cd08461492a1dc66d0cea48e2a1cc2a5054e090c100856aa68f033c9a354378e561cd431853ab8d0a04bc24851e189d21b543a081bf23c20d3c9d553b5838a03349da8536a86b07241ac5433825e1d14a18c1c3285f053c3c388350a6d50b60c286ef09b94eb63a093aca8570344069802880ff01fc03a8028a85305d436b8332a707073c9c154278e8213a4954542589ce0f0c8b1536b838a4daaa11c68b026a0bc2a10c1cb28230c7ca08541f86a20d2460a541d8a020642a0dc12f0d0a123a3f0c7d70fc150669138be490f7142443d541783960d62a0ac58106f5504e9568702a8231d4c1b0487b869221eaa07c5370fb750143ed883ca81b003c06051e3813207748f1540b813203029ffc687061e1a9a90cd3ff243230d2a04c3b7046545be187916ea80f302ca02c30f025a1a1c1785403a80609f413b8f7ea807394c1388e24a8033f2484e826f1d614ffe90c85f9198d4ff623784e0a7f717d438153f9828a12729fbc4e915454fd634286a8a7e704b40978c04a2df04b49f241179cfa0f7c89b83e722dd044e08b8113036d4fc62fb85f3187d2e0e27e84ff09ce2e0a9f7cac90be62b129f6c5f90bee2c6a9f5c4fd09fe2a8a9f4c4fd09fe13dc5bb53e7a3ae0ee491053e58e8a054e0e18152a7c7003c00c80c0905f0c4c41742f99f260be29bec2510c224df29f0c61901ba10329efcf771c8a098c80853a1826a4e829eed3b11f094f6e36d92e0a7b3192c33e51bf8a1217cc39f81bf23c246fc9575331837a1cfc0579330a7ab02bc9ea53d7819a4f560de93d3a3c24f468d280eca79f04d434581a70fb20bba9e6c0db040e0a9a8cbc729232d1e6e3cd80eca617071498580eea79700e405c40e582ea0d4c0de80e50316038c073878f0f0e052a072c7910f1a1e1c3b480e502954f2602981faa74718649d153c78746103a9e2c18f033e052a9e1c1bb031d4f060df91e0a77f0ab431553bd8f121f629ddd2e903294e569ca818ea77313f42848b869ad30b2c6b4865509b94ede3988d6906054ed61fa93b3901a20da6edd0651cf2039c6ed486f826a21ba9d8c10d05894ebe1578ba2a75b4aa49d5d2ad0dfd21be29083530d160aec17787db10dd315606680cb18a94abe3a092aea7530a9c0ff820706494e9e94582a6a74b0dcc1b884daa747037415353a18d160bba9cfc01b02394e763338f60a6274c4c0a5539b82fe06da9ccc31306c21cac396938aa72f1e5c0c853958f2a1f8a43dc1750dae21ec0c853938f0e1e3a9c8c169024146fe41b8721237d4e3e02080b88a6b140429a538d909620fa98dc1fd05460a8439a931aa71707f4153931b836a0c128cbc1852636465a95bc0dd256d4e2603581f5270f16a41185385810a04029c1c7590a491bb63768247067d48de91b8088a7034ab4954537f836604029bec5e700114d460df935124e54dee06880fea6f3061419e5377a3f241aa9bac5510ac219f29b9c58b03d94dc60f581ed002215441285361848a4d829b7c82310694aee95d83f4a6db209c419536b819a03b29b4c58b0cf94c36986837a8f0303343c053678e96472a990c66d24ed4c7e990823f06be06a40d6931ea6cb06b41af5363903e20c429b5361857e00a29afc83925514d763ab91fca6b708fc922433582ea0cd29acc1f504610cd61a48334a6af072c90f42f985f20b223cdc1430f354d564138808a6a714dc9a8d29d02a94d3e2c4867ca67f18140658831106e481c0a1885524464cfc076534d8e561cc4387534b87b641ca349c6930e714d261e193478c0e0fd29a2c64f0e714d0e3ab835ea683181c149533f84d618aa99ec04723514cee2d9933990961e9299bc72d054d4cd62f28254a6671bb419f53318be64cb2997c6e30a1a1c3a996c0cb0c0a1e0295dd2bb01d94cae0a188370a614ca63a593278b9a4a5a992d1d909c14c8e3a79290a64308fc394872d067e06cc9764689855a1a2298fd2ed0e660cfa19ac6d706694c76270931ba3b20cf298cc75925fd054e29b929d02a54c5e03581f504594c5615082a70c26094a989c7870ef54c460ba8191261f48044198530a61b1eac3f9530ba34a14da984c1b502dd4c1e36d83c3098d4c1609e8304a607033c1fb53018dde138297fc1c9063a0d8297ec1bf055e02b494692c1106e06840a180eca5f702dc05a8028a5f3138426f843f0a354bde00982c8a5eb) (q (ReplayFast.packedGroup 6 0x1cb4ad68ba10e16567413a825f0b123e647b783d92a923e6cadc8f9c9ed7569c7df8fa30aa215b4399872d2b46567412d8f712b1602647b582510b260a34ad8870b0b123ebc9e58d9b2a1656d6ad991ad055e522aad9c03100a6542ca928070ab63569cacc8fa2ab47569c7df8fa30aa21ccc39695b10e1619d42c48b991f5e0de4ad18f6b2b662e54ada95b91f6e0f6c71380992b6e366c9e5c0f9279556e639983fb29620f42adbc05301320944146950b0f661dd403880e1017d56d67b58f71067e0a3c0d982a1172156ce1a18b1eab473e8c2a985510e66562c7b895a32b0a2e541948f8eab63569cad48fa2ab5f039c51055adab5a2e82ad3d5a70c421ccc396858b0e1655f4ad6c5f917d956ae1fd91faab4f1ccc396858b0e1656acad39599ab421cb4acc55ab8e661cb42c5870b2b4e56a65d2834f163d569eacb8f2eab4b12cc61155a3ab120cfc1798115059156861a6834b1719567e399872d0b161c2ca53d4a718795676ace827504e6389aacece1d04ee3e8a885d50b2ac2376402b83a72215562e2a8854f2b15566e5f6835116615666157835f039628dc1a88a08ab2f011c0f55595a44e2e7aac9c1a906bd564614d9520a94f0d3c5a247f380a61fac3f987ed235a1ddc42594a6ab1f0ab42d8558dab1a09d41398ea4ab1b39c413b9118ab170a6c107801904a15626399833b067a0a6c0508250ab0f0a6c127541f968a507c61e55858aa6153c17994bd00360b32ac1d58304ea096c81c5583a232097c8134e3f86ca38fa444c1b311111a069a28680a87348e4a1c53cf8a424f3a9a9c1c326a54ea606d93a8a65b0ab4996533f855e4cfaa6bc73d29ad51862b79460905b15e441642f980c60be2a00d40328014fee39f93faa83b06fca0e539d8a0e4e7229ac3450a695516abf889691bf06fc46f53d1838a4f42a47c4eb2a894d26019948ea60f033c9a452bf82f64c1a277c4ef257d14ce28e8532aaf709acabd55638282558aac0c02f299950a61a49428a88b11aca22487586ca21d2432c1d510c94b0e11292c2a88311d4a20441b81ae106aabfc2a9122d55f63108ba0aaf702342eb823aaaf313241e95577a62a0932abac711024955ce01d8167024555c62cb85990e7155be34382eeaadb026404a82a4aad74aa49d983f6aad31d1c2f994132781559e00f801301f602eaab2c7350e66195c93b406180c206daab1c203060955862c981f8aabf3d6416c8f029e033c0416c8f46aabb3c2416c8f64aab7194c165452b8a56035c0db510f83b60dbc2d286de91bf13ac95448dd91ba237c2b550fda1fa0f8c1ec910ea1fb44041ee90fcaab307040e18a80aaaf31840658a80aaab10a42778f5aaaa70aec17255518c2215aa9e8c2ad01964f44946554f819a180c1fb554d8146552e26883d2aa930264129539b8e5a1ccc38445278a4e4e6aa6dc75329b5551e273928caa8b05dca9f5543a6da14c2aa0c1bf031d509e0e29426aa7f06fc0c8553d8e8a4fd29b1c74503864d8ca0d553b8c9652caa9cc64b0cf154de23c8514aa6b12ec33e55338b1608548e354a58b165292a98c7fb0f5154be0868124aa5b16248ca552b807202648e45529842a07c2a93c2330421496610d9258aa4b46b43b8552383aa096c1478864aa430264128551f8eee1ff2a8ec2f3058d517e0ea856f28bd4bd608692f5267916be9c685aeaa37038421255198cca32caa57c28f295d545e00f8124aa2b007c08e551385e6082aa88c0531105543e086811caa1b00cc2ba826f03c549862c69260aa17164c02981f888671d6c21987a0a617033498552bda57a18aaa84c64b2a0f043416555058b1600f48d455038c965292a80c0570b2a0e32a7fd2750d5953f694f92a8a9f70c541b054f983122d22a7bc0a50bce0f52a7ac64b059553ce23c870aa9e3218c35654ef8b1607caa76c04908fe048a9fbcb170cc22c52588d3f729da2c2c2808b10a9db13ac27a8b16a683033c9a05479808e51e2a75c747251a53a695e862c8f031fcc3bb878128e1539e14781f88e5f1cbc0d7835ea9cb0434919521386e6484aa53c5b1294e01c23c0c7ed10961fcc3bb87eb0eba1644a5f80550b6201c430182af03821e02a71c7410e0553863778185067d537e27e86a929bb49d495454db83920c841b054d983b6076411554d78a3a13e432f853329ab49d435453f795364fdc54e51af8e9646ba7c9c2f31f260b22a69c05703f11f7e42387df066553466c082d91af9533e37184d8a99b15d40f154cb875a18caa64c251298f156410754c58bce0f4aa61d33903c553062f585b0a97f164402a838ca97b0bcc10854bb8dca1c2aa5cc5932791001e003879ea96f16442d954b5a36a078aa59c2f3059152c605180a5067d4fe634d93f8a95f07e415a94ad8f921ec2a55c041024a52a600f80c0a36b46d43d2525f8992497a21dc1070c8610eaa53c2ad03f152463ba9490a94b1b1c33e54a38d8e19eaa50c47b2721527e2a885610ced48469088072a93b14642588516a93746b40fc54998026525e00f80baa92b014ca415493851e0acaa48c05300e5523e13e81e2a91b01c492585b0a91721242d854898b2216c2a43c649249d52162b08254a61b00dc98681e2a90700c41bd921100e152063fd879ca8ff119426f547d80621fcc3f68777109601cc187923ca8f700b4a3754798b16) (ReplayFast.packedGroup 6 0x16142c1858b1f4209d43968ba50cea0d7c0e485ed82423b2a2c2c5830b163e8437886f91f86161418f922a8b0b162c2c18fa11f7a09d4396835f039602fc71295af077236620f4c7330e5a1c2c0f4858504ea17b431188531879188e399872d0e1607a42c285ed04ea0c24311831f244e0d7c18981b910a630fc61c8c0f17e72fcc29b48538dea214a6fec6870d5936766ce8fab07ba3e9a6cec3d907c63ed25f9c8350d0e53c2429c5c71f9517b613a872d174a1bd47e58fc106be072c05f83bb1c5256bc6ce458583d23e842c285510bd907a6399872d0e16154c2a8858717e607a413b827504be39d4815809910a655220f4c7330e5a1c2c5f9830903d2567c3118dfd0dea0b5c18f831d244e0d7c1898c3f159230e40dc8c0f025a516cab74dfd8c462fcc3968dfd063e0c74913835f062630fc5648c390372303c9ff8e1fa4ea14da6fecbf30442161c6fe81e90e5a0d7c0e580bf1d66039c70f41e997e607a411082150b0e1cb48928dd7063e0d7c0d681cb1c4230f43308c3a9c4317cc52682ad01ce2ff473a82a10aa2403caa44bf38b0e1dac13b8275245a39d23b5cba10be62e92202c0070ed6101414f476b8b06162c7e44405800e10143b58bf30b8e3f22429c7330e5a0d7c18981a9039602e497b833c8c4f189c356886310a537ee06a82a097e71ccc396870b0b0e07a45f9827304b63ac481e835f03961b225f9c587044237ec0f482150e5a0d7c0e58bf30d923ac40738a4d1c3f0d3c5054bf3835a06a48068733054240f419f828f17e60d145fe476b8e661cb43858007080a5664003876b080925661e18b9c92ab20dc42a86268ed71ccc396870b2b51101689185871f450a7e396835a800f1cb4003835a817b0a6c30d40078b5215447b5829f000e09d412f80bd2b3a3dbc04c8251053608b49e58f9c817b0a7c7b5800704ea09dc2a887330b1a08540f480bd080a56e480785af9cde0f647364405ab82563205ec25f04ea09dc2a880bd1cb640741ec8e6f2a92409205ed0232a9239b2003c6210b52154400385af080a16242f694a71f1e08b405e865d2b721dac7d383e11c3d1dae1f383d91c4119767d483e71c4502f639980392b7e02649ab80bc880b16bc2d485510e661cb4385858f187a101437a8fc12b723ee41f08e29008a56fc7f08099279608b22d7c5510b5e162486185ed9f320f9c1ec8e1d1f3656ac7ce45af8b521ccc396870b0b1e30f4a0f84059f4a1bcc3338f9f08ee308a003c62112aa25642a8856d0e661cb42c6858b042a0884acf870b187a17b42d790270cba52c4adc83d1000e1864202937c8cbb15b4310895912aa1ccc396870b187a17b42d79027203a1daa2d7d1071fca197433085930b5d409e2f683d91fd2444c2c9865d271a51823b5c5510ada001caa492431d25001e2f6862112aa25646e98feb2236409c02985930cba0a3c0039560853f3dac2d48551053e1dac2c58fa32b3a096c7b8809904a20a6c1168039010a02f23b5c29f1ed616a4399872d0e161dac7d1959d0b1e096c022910ba8163dc23b5c5510b1a085411081e90ed6442cadc900f289609ccad08e331d0a35ec15782ab2b65512ead39104a217163488c95a1055e0aac8a18df12b66401a3b5c221042a163418485511cb61dac139825b2b420abc155910b2a9238cc74295b31af5442e7e790332b66369a3b5c58d0aa215b4882876b1bb256dc2c9902d051e56d48855001851e56ca72dd5832a92563214fcf6b0b52396c800829f1f1e08b41dc8fbe9f1f154c2a8854f0e66562417982c9003605f4109829b067d0a7e72d85a91f7e0a7c1dc822c853f16247d78fa30aa615442a787330e6e1cb4ac38f712a3a3e3ca25870f0cea3b34a558e2707b63edc1fd954d0c360f4414f8011003e18e2a25c329289656461a78b3aa18756c460a50019ed6396c2d4858f200208b41d88fbea003396c7e685530aa24004ac482f301023b32800cfa305ae3e3ca838ecc9fc31ccc02295912b7d3b7e1d6858e9cb71544399872d0b1a162c10a822103d21c2cad18fe11dbe4004adc900f1cb637946f583db1af5396e0f4858d0b16085411095a31fc23b7c399872d0e16400480785512b72154c72d915305ae42dc79f8081021a0c649194e5b80a6154c81f82d721860f6c72d8e150102043417583192972048c3d984550fe221d2861c5530ada3a6c8618f4f01ce0204a41831b2a47199c3328c3ea3b706a40d980fca19b489c212503fa2a645d41ed8eb4a01f1cccae050018aa215b48c08df12286014c8008ea50206039cade8a4ca00356ecadf4edf8aa6400480e900f207e3b7c86683db22a60b5c85b95071e7d433675a82d71cb6541c70a503f9bfe0b5c6df95071b1940762a8854f07f6490c30d91db07a13b7e2a985512a9256ac80790cd207e0b5c80e95071dbd433614795232366542a807d17505ae430ca838f4ea003460416b90cd2a0e3d5a7f0c7330aa61544803900f1fee3f84adc900107b638ccae0d40b2b7f0cfc0c080c09fc30b5c7f095071dad568e0f482210b1a0c24882876b1bb2568c88c55bd8cce520aad1c5512b4640b4adb95b922220f6c73b95bb8132094405e828d01c256caadbd5492486569e73b83db2221568e147910b2b661ec407080e7235639dc43280bd013644427b5d5a71ed61884ad155b186862d12ad1c5510e66)))) (q (q (ReplayFast.packedGroup 6 0x1a718c4fd184d35e606b8415252935361c8861a8d434e4c0a745db851e2192172c18502fa11420a5c02f2b0201548e740e38eea01c2003c007017e57141728007017e038c0a58087158a1cb42ed835a8c4b21241cad1ad29a5052e00382e5017e038c2e381e10a9e1cb411682330612052c30c92ff06260c7c5628c0b042630ec00c805f072a018c312941f186918962a887370822073c9c184092a9606da0a5c72d0ada001c17280bf01c607842e38233045a07d42a8854f0c360a340fe830925fe0c7c0a5462383c60ace3d387c90565152e046854b0475176e1848313063e302c61d941f02a90e86147900686fb051418240e3ab8a1cb4071835b0e5a4bfc30c837d00d60fc42e3856d04360c4c18f90251b32176c1d08621200a3a8c9a487a30eba54041f09159080245922edc4112ba60ab44f8916f148d0e862b68ea50066078c3d1875d07e2401ca8083ab22b50df61f885c703c2154c2b6854f046608b41848313063e07d410990251b32003c00d83950e860b242ed837d0742048c3fe8d670f56078a2edc6870b1e0efc32c84110d52219c42f88390faa0bc4a0281990a6e2b0a1d0c58906fa048ca68955d297e3c02071c5c70aa215b42a7861b051a188c07186210742086c14d87bb0bb64d243d187b72af6109481b45db884a3a8a1d0c56d0bb64d243d187b7235a55ec1d083a707620f9c7fa94d3225d0e86802903729a61eb48ac9165074247ba2edc56d1d4638c41d383b11d1e57648da94d281c7188c2a8854f0c360a342e3872d03c215b42fe8d7904561eec1b0829b0372576c01981e30f461e9c3d287b70f92212c15880e3084a45f48768d4f1a9a40e4312808d10ca08ec2a585db0b661a844228839101e14dc1fa8c1a9af30a342e3856d043635e40198e3d074e577271ec56d03c61e8c8d6828d22fa401cad1915b07424bbc06c82a11b4b1eb47494d798ada3ac47198ea5074e0ec47488e85296a568a311c5510a9e186c14685c703c215b4116829b0c4618846bc87a30f4e1edc3e48da51c7a175c80646238aa2153c30d828d0ada575c0f187a70f920ac48668622a5df15449774da5851a0a6c158957b01ce3692aeec1e30f4646b4aee95df077245f2aefd5a30772401aaeec3b922b5576e1dc8ea4abb3078c9a480371d05526ea4d87a29af3078c9a4802f1af14036abd88650476403474c55d7805e00cc6bd414b958a29246058c3b05660704a02812d0f8e1f643d2878903c600bc0a555d5857628f2ae9cab522de2fdaae8c687025a53e2ae7c7330e5a1c3a2fdc5fb0f4d52d601b94b4ab8f469407454d38b2a534aadfc2b90679562e8b98eb107b6453a172c72d23fa0b92a68c1e1280353446c747af8e5a47f20cbc7910327064c0cb81948f23198439f87910f2a218c43c92410e061c7cadf42e5800e02fc1724155a44e30d20a8c15503320542172c2e52b8a2e82172d5c70b12160c861828d03c20b94138919d04de0abca008e852b1638cc75295b307721eba172d5c7218618643968b9706b62884add830905c9573625c8b9ea78b06f428093c12b8620d441980e70f0e48049e255cb833e063a172c0cd037a1964399872d0bfa1cd4913835f173e06a40d581c90e8e2a941728ba50e1e19bc33a84e317462e64946956b28ea20d41c18b9b10361274ae4c42708c10b961a7853527822e5441a833d0fa60ae417255c78e5a0d6c18487330e5a489c1af870b03720724ae28a2117422e7c5528b1f174a1d1c1a7900f2b855716136827104de39da9fdc50127824ab49fd55c38a024f04ae0d203032956fe31086a6ab7b198479855bb94120abc58f50c39762430c5d055b98e8214d2906d265241a0a82adbd5af055e569aadac17d00ed56c663282a9150956bead78311061a27d2ad7ca6706162812ad4ca35055e2faaad3d5a706220c3457155a799060c2c58c5599855e28aa876d0ef0c4243b2713d5991c4d568e02b956097632ec415782ab144556867df82771c453ede11091e69b3b36747db8faf07ae3f12acfc067041d389e7b8825d1c4d3f8606c8fe08e27164ca8587130b61566613b825f1c315636097812d18ed561e3309586ab131a1c3329587a9aa14daa8cc6612a31535e34394d6ab0709dc70b54f98cc21cf40e094f197961aa25d8ca3305522ec2a56c1c329574a7c29854a7a83e2d829cecb85195a4e74663545b94ca507e0e1812d0e8a50ba437c6d710dd45fe8bf86212301501e3109142a7ff0aecab753cb9eae18847aa53bb8cca3d949d7c6211ecd4df639e86610d51492e3a29247838614da8d9c80f10cd07e68d981f8a24b1ecc3fd91d2a20f07e4a5682b0a18728841568b90a0573efc3108fbca04f27c41568ab4a04b2fc41568a3aa03b1e2440783f70336053a807c0e726a5403604583d09fc302641504fcba75e292a7e1c6870d513ee60fa81fd280d3ed60a7819f03153e9e2c985b09ed71c4408e4eb3836a03f2737d24b00e1396e0e583609c53039c7344e258c321092710c6db248d366652586dd855a2fea2a6c5d90dba1532311cea501ce37c22f6c415020110166138661184907a60dd93ba800f1cb4003840503d20d6a2c2c14503fa0c120f4c1e90b16160c7d082750e5a1614311831f063a0d7c0e580bf1c4a366491586750bd936667d087330e5a1c3ca7c8fc290a70fec3d6462383d2) (ReplayFast.packedGroup 6 0x14dc0cd819907ee534c1785607906a1994b03563589fa14bab19cbb3055228d2b18c6650cc22f5a003c72d2522001ab17c09d04a158b69de82eea6ab4afc9aa9306ac53507c59c5625971e507c5b2562189c206c424e561998c631a4a0f8c4cac27070cb06c12d2955582637f8797031d0cc636b8330abbb47cc1df5381a7021c0244fc661113d51fea3f84e0ab830f04270538d88ca13820a9c12f0e82054a950c33d18254676a6a852e97e706fc5f94f8f8e7a13f40e18e27a75a1c7ca6f489f8e7a227a048d2dd2541001e003935d0121227e27e81c32c11226e25091f2905f16342c59152857b467471341f7a71a5222048c1f7000e5834b0c8091057a20bc05f8a1d01665882417ca81140a556405f8a1d01660d2cb05962515110af691382bc8f9b02cc95942bd83ee024415e8a010f3f27b43a281bf0166570215ec1f70122583439695f7017e0af450c80b30696584cb128a82857b0c440e1941f1f1e283a0fbc0072c1a5864b1480910c3a0adc3e68a4b0c1a28fc44d889f13e215b4b16882f147604b40fb878313e20c44aee8a0a83ef04b418887d5100e5014ab7934703ee0af41e2879eac5b0c443968a47283e57dc51d562b86120c4c354868713e958a604880070c1e27cc51c960d244e183c52996292c32295ab14c1c30c1e28347c7c0b32b85024604882a9000e58343078f8f2c52586456c562981220aa4003860f1f1e586cb13d22715a9586e3078745151e071405895c1869613fcae092a89f1f0244154960d000e3e3cb0d80bf01625884307961918c1310e621849f1881586e7c780910552583405f80b1000e1714307961b0c66589c20e8b4eac4f0d2cb12c7330e5a381c387870b090e0482b0dd61b244e2d3ab0dd6132c42318ab09c34b0e7a1984959c5f90a12064c3cb87029f1f0244154960d000e3e3cb1381c105521714306860f0696584c056960b2c4a586c62a84ff01d24acc0c956138382039cb0956278c1e58645a956258c1e58646344f8f8122583415480070c1e1cb4188941f0a9a57dc5a5454d86221d142a64bfb8e8a14da176c7d505d902465fd80072c1a02447c7961da44e2b0a989c01f0036037a7c7ca8d2c322b1c3a281c50b8a032c399872d015e13fc9548833106e48040a180e900d6582c564819506860d6c3858ab90b163e3c11642ed8fba0bb41478330812358345fd80bf000e17140489619168e4c4cb0f8b42ac331714aed831f0b1618cc1dc8232a6271cb4188941f2bee2ce2048c0072c3a171404880af2c4230dcaed8673102a4c4c3378c38a6271bc4284961881230704065860d062202bcb108c1b2c4630240968091262603a2048c1c1019601bc0368090ac471cb4afb4091929a2544188856d0bfa04b404881738f06053a048c687025a148c18883570faa201c3b4940505de4d1c1fb809102e6165415e83c510b5588620e93832526383ab0fc41d0c65587605784ff03821cb498794f92c394c3e0cf930f031958760e094aaac33146c70855c389fe53420a6c1c1069e570c073814ca6a313ec0e083110e8a5344073935097f75834003860f156a183c2e281c10c6610745fb961917fa2cdc05784ff29a22fecb0dc66f2bb55346188874529a250bab0cc60f0c6610745fb8b372c2f0704057960aac2b0514183414d869e4f04280883510661e1c900814d033e5502b06c0070b8618cc20e96152c19584e27f9612ac2b183cb0a89ef141228c4af584ff069602ccb09561585522a9c5908baf2bd602c427f834b2c274c3c0ca561189be583e27084650a35583600385c30c6610745cf8aa52bd618345cb8a210e661cb42fe80bf163e02bcb058ba50e1616243378675174604843a293b51c2a0f64704560b869e570ab04d38129c54c563a28661262935e60418d78ac0f218c7e156058e5a4a42b01c41f2705580655282ab154d57fe55282af13dd504e1708e70a62b14049e0834f28253f867f09314abfb30dc1878c08a9f30c241ad531783861d1cafe8b9292ab1d14a0f8b610a9b0d2c2a64641a62e45ba313c1c30bfa25522a6c1c30a6e20cc900942f26a6067c073818a865703342918687025a0d541888743029e189ca7c87830b561f544038769108255bc1fa832b02ee19042a655e58e8e17f44aa9281abfa299a52ed281255125563a3941f141e297429b8955069620c4419942f26a6201c90081a3033e04bc1fb818b005a5792afec12d285d57eeaf595ed0e8e14dc41a8787029e2ee6096812f177157e686195f786260d6aafad5b11875577eaef8c34abe71cb439a95f1862e1b42af7ca29055e2e5aaf6ca31055e2e7aaf5c1c3038228c2ad4d5a91f9557a63a28beaabcf300ca0f8c20aabf557c76255e580aa0e3caf1d51f00e1578675186a31d4d577e53f82a918bd57760dd814eabb71cb439a831f0da136666cc95d985560abc52b5025a04a0aac1578a4eabaf575c15782ad17ed575e52982ab148d574e89294d2ab471d0427c92a8aabb050c074554b857249424aac1c312a953460cf8884a96b04b4ab7477380e21d7e3b9875ea59706fc1a392caa727137c26c817f249d4bbe271870ca39f1d148dac1c3281d44be3a38536a1db04b40a750cdaaba3b2a780cf011d81189e3a18626a06f199435446258c4a5222806c0551d1f39bca444e3d8d0e0c3c35649558e8e255429b40078f5e)) (q (ReplayFast.packedGroup 6 0xd0c0c755f3838613e4a7e529da53a4aa29dec14f277a55baaf7c5012aa1574e020811ca85f30845a1942f1811572e0ed81df060157262f09520ab7f49d4355554f869e553aaa8c1bb255220d441987872402572c0a7554f8a02198471353998386063c0cf94aaa72b50f436b834910e21bfa813c827108d40962cb85d097eb50a41a48175272916163d7858492b70c4c72d45858b0a12cc4ad84b10b09256e1958d990e5a187486192ff204e575c4a6c6af2bee4092357c30f283d184e30a95508b0b0cac396861d21860e1c913832b0e5a187486192ff204e0cac6cc85852bae1d0c0e186132b7e4092309c32b0e5a1874afc458597ea0ab4520432b800e1abc19585850c2612cc30795c90c1e1cb49cc860f18761d144ab895b2472070caa746138d5e1614a10860f06561abc2c2872d0c264e643078c3b184630acae4812f0d0a183c0e187450e2e302c18793f28c27183c19586130c2f12b456246138c1e0cac61186af0b0a001c4ab895b2472184c30b8735129a57269758c34ab1304b4ac4494d98761d140e1894d181656fe096830f2b131a1c9f945858c1e0cac00386af0e5a16149cc860f2b1212c461a55898966183c52481c112ae256c91c8c3b0e8a553e5fd8835094230ac38b8c0b061e25622c2d2270b09501639e865f0d513ee6433885f101e1f541fb95d305e1307618487ba8b0b001c357832b0b0a18643078c1d186a292406685fd187607143a285371062201c1fb88350fae255c4ad92390e5a1cd47dc9399a5fe2b127dcc38318760a340a48fb9097a1234ae99405181605149cc93f8a9ab005c01180c0a85f04b434381bb27e54bae20f92ea8657489c195495990c6256432c93f4a7e71994a7853998caa0c1a9c4c1ff00d1441e39985fd034205c40bb83f515820f0422484e0a03b04b40e1830b285d37ee020811e929b02140fe81451bf60c1c4a682c127f255241d18102985b1ccc396870a92a356fcab7494d83be0dcc32a856a8fff292ca0f8a3a86571cb435783870655161635784c18e5a0e1e18f835a8657161430c86af0e2e1cb497f83871586306c6048c29186e57f49f9832b23fa291a195c72d25fe2b0c2fe81c10e8625344a88b4328ea053c33187890656219c3108dfc870f161430c86af0e2e1cb497f828d0bfa14743a387ff185a2b1c60f8c0d025e070c1aa868b0a6e20d441888230fae21042478491084e0e1c1c284c11496441c72d83092845130628e87330bfa03349da8769078213040b884e118651ffe3a385850c321abc38b872d25fe184c30b828d000e17f480e80e11cb60ac418487c5235a1ffc55d8ab7281e2afcb1b865912b220d489781bf151940763a385850c321abc38b872d25fe4074950c51d0e6617f455d8ab713e22afc1aa81350d0e07140668537276a20d441883c1104621043b4848f098205c421384e1158140762c2872d06b61abc38b83090e8e1ffe0e193f3285d1c5e189939903fa1ffa2c2c4ab0e2e1cd435785850e5a4bfc5638c37181a1d1c250812d29f2309494f8b468e2f1a7c3a186af0e6a161439692ff0c3217f4ac487171586306c60495fd025a1a1c80e84a11841407633286a9203a219a8b7c2b9254130068da916f271237f238bd5890e861abc39a85850e5a4bfc30c828d0bfa12846008abb156e2af438b8831100e553c15889f10f8a396c8d683092b91300639684a123fa30029c3c3b7045930063578743038614dc4188807106a218cac487350b0a1864a6a81f5180245bc03595ef061e4e1c6fe55ef98020c24a0f4c019476553c60055898e861abc39a8585091a1cb497f828d2ba656245618c092bfa1284343940518421f5442f9036ab13123414695d309421d0c39a86af0b0a123439692ff0c320a342fe94d501c2396c15883090f8a1d748d6958915762adc55e95c98cca58daac4d1b503862fec60188350cca218c355838f26a5535639a86af0b0a1cb41ad874325fe0c24ac48ab7157a1a1c38b866529a956263a191b51476300c9a88b38a81f232c466856a92bf25744af856a92a7253c4a9856a8b0b0c4c2c249598d1604d4399873510461f5c4ac529f83864a7c93952cf87464b3a7e5c2c106793b0e75f8ec307b23b324acc48f2742109c15c86568e2f44bc93981c315191abe39691fd0d5e573439681c906c20c54184860f29b61c5c25a8b988e2f3f2c3a28a2117260714ac446afa44e2562355c6af0e2e1aaa4acd40f0966503c4ac8b9ea81f183c30b8007281e174439693638d9e0d6a98bc8a1113a15aa4acc60f0c3217f47e58745122e2e84af78a2112364c5c9da943b2736143c4ac53178c1e58ec0e18fcb17f620c43a2851d0c26185c003872d0bfa245c5d0891b174a15ac2508b9b0d0a50f45ca94f926c6109c0e18bfb106a218c39987352a7a4c5c32c82c10cad503ea0795f30956184c30b8007122e246cae486690ad557ce3078b992be63f2aafdc6590e1557ceb1c8b9ea81f503c255872d2b921b1c1ad55c98c1e1cb439a95f30da20c24afd540f8c1e58ec5cf8b990c320a3425e8fcb03862fec4188807106a206c3a2848d174257bc5108ba52a9e13e432f83832ba6503c5c995c927f158eeaff8ac4ac732a945109351163d57ee5d095fb15493f2e7e58c3aac6b1d04b1a519d8e8a199427b919cac6f1d1434386a910ce217c41c880f0faa) (q (ReplayFast.packedGroup 6 0x4acc0a052c58a024b14a0e52b3ab06294c9598c62ab0757f4b0c4c5d98ba535e39695ec98bb06eca6b8c630e7a1984a3a84a118b9535e0dd872d2bee1d14aa78bb4a53f05cc0a0929f2b062d345068b5516962d3c0e294d6ab0757ec4aa8c632b06311aafdcc572bfa316a94fc1730e5a4a7caf6d5f716414a7e0b9929f024219ecaf683130cca3c82af6c141000e07b433295eca53f06ec62b8c5b0e8a553a4aac74512a936662f0824e929b05cc39691fd1b32253491395d6929b1874861872d129925560e184fb12aa49cc94f82732bdf20cc0cf920103194fce097868519430c449f94bcb8d0a04bc5e586ac82e71cb48fe8ca102e6183caf79227162557be650817302820abcaf2d227140132860b9860f194257949138cc4abcb1cb48fe8141055e32840b99589a44e2a02650c72d23fa3282ac1c73d2bc93286ac481732bde1c5cac192270622183c30c8141000e1ccc39689db170a27646508a7f18fa48e41a58523025a0394647835f03524944325870aab0756240b9860f2bf612c400381410242546433d95ed1ece07ccac155fb8c1e05045c28cc714fe4ace1a5873d0cc202b495955efab1205cc3079418abdb048433d8ecf04e23d9aaf2c1bb2b77197c88355898e5a47f430781412b121c5cadb8173244e1d0c0a082af14c628640dd91070cb219846168a82ab53489c45a558982e6489caf6545b837e05d489791b7065d4f1602186c8a733097c7b750dda1ba48fa973c44509c1325627f888492ab4a7c0cf9282911b0bccaaf41738e5a47f40b947ff94ca0c3c97391068a9b0c3c3ff4173853e223428e860f02821cb4184854d02e625545428c83163204b45c5834b01ca4f1464a8ccb06be06a4928864b185925560b9854d0612183c4aa945b14054b9e32c8661185a2a1a4acc12d25cd25560b9854d06122234307895515c61a1c3a29553106a218c4ac86a9161219942508b0092ab0504184860f12a905ce2a68141055e05cc5028fb994ce189e3a3901c82e71d1c0a082af0a9a05cc184888d0c4e27d4184872d1f7227f44ac88350a6e06e41af4fb993ea1a1c30c89f906120a342fe848d1f7258ac33284a113f53ee643388390a6e066c0cc8fb88c4f4e640e18747055e18645fd941f106a298443186850d5a188431353998942070c157861917f6507c41a8a5f10c6199435586212bc9153638b81738c1e0c240b98aaf0282183c18481731f9628cc2a68b3082e705043078fcb055e57fc9cc8173094250cc51653999f96070c5fd8833240256ec1a584fb27312236ac487af111953fe5fd868529fd22363078141000e1cb438b888d247257bc14f83092b5157be4f182af117556a6ad48993283e239aad4c2af114e507c447488d83ba076c15081ad2b520d84184888cab53278415788b8911b22344c8941f11c9223615788a5283e2232ac4c7af2b115666271848aab13001c30781412b121cb40ee81db26ca0a82ac4d23911320abc49954e3ab762cc27e5d5a917d52aee0ef83068b0b2fb41578a368983070c3a084f9255220cc42e88350fa60d3433394e304e20ba20b9d59917a505060b984c102e612ec0a0935d0b090cae3a095f2828305cc0a084b7173d050655281410e5a0d6c5c9812d03860c240a787830faa207c18485851576159c2b28173000e1b1c2558b9b0d164e847e5848e82830cac2c28abb0c1605cc3968735062e050432585c90da11616ac4858502e6579ea108ba0ab1305cc195872d070e430aabfc5cd0465554e0e2853682e758140b942ed825a554c15d82ed0f9d4c5e2ad85610c354a862e6961ea04f148c95f86db204d45be399872d2bf6441a55dc91b15751e5e0c78797248105ce9138172a20f04b434394f09577182c304832b000e4c5c55d92769f97109c15c95648187482c061803d0205050618183010282083a0b9c7af02e530ce3a095ee983706d40804c17825e1a823ffc1c317f649d43ff44418cc254f20b9c72d02e62e8c525835b06120c4c5638c0d025a30dc2c28c3b0a3a0714304832b168e300460b872d06be06a42204c0186860392220cb47158e30dc606812d0e660cf419f91d904a202942708c3309d652aa0b9c72d0882291c5cf835b062630243438ac30612161461a860d1836148c1958bf701960d5c0e08b43158604b4399872d06be06a40b987d50ed245bc17744418e5a11041ad47ff8e8a3002220c7ff1f96110255dd57f127511063a2851d0b0a0cac0038ac513e22ad446588cd151a2a9430681c5019649dc1898abb25421104883883109fe4aa2883c3570bfa1cd44039303220e0e0c3b4812909393f2e1848fcb163e0c4cb144fcb86121d147e5831309fe070c954883510661e1c9008151029e067c096818d01ce28ea7e5c3090656430c192860b0c12070c0038733268606a427f955125520d0c41a88330f0e48040a8814f033e06340738a3d1f964c5a3ffc72d0ffe0d6aa17c5072c114d461d1849c8fff58dc18983090ffe292c5638c25186e2d1c60681c509f658323ffd63706260c2419587330ffe291c5fb8ac3168630240e080cb06ae50bc096871b029e1e0c3ea87692ade05c48b7c17522dd1ffe18487450ffe2a3459f8b39038656223ffc74506121ffc55e8ab72c0e49ca3ffc3092bce4d443ff5637954a2e8c5cf8b1f17324d4451055fd8e7a06fcaa755f982ea) (ReplayFast.packedGroup 6 0x43da63cd65f169d1aae3a29657255220d43eb8863296a1aac3308c78aca71ebc2cb8223076e171c1d483b306260c74ac68309244e0ecc1d483b702e6594cb30c72d0e6a0a141af8099035206acaff91d90939594e0b99653097928463a2851d03863ed45088a1eaca7165c2d4872d050a0d7c04c85e128ca06e40d481ad0c3657fc20491d924ce192c16188972ba6122c271965b0e8a594c954558d8612489c396835f03561cd40b98285013206a4aff91d9093a12f4b30965502e61cb4142835f01321784a3281a9035a186caff840923b2499c32582c32ba6122c2718627198a5634a564627855a31843138c4aacc359545428a67244e189c5405653a4ea594a7dac1bb1f6929465068a51149e2964a14c2bb2851597e62384c118c5597663082ad1989596e5418a0114c6130450c42ed8cc20bb2b2cc7950325595e3a281c329fd2fce3a28bf3038a14dc41a88631bfa2b8c1568aca97e71d144f68bf313e9595658c8ad9055a28128e6d1cd00e5594e3568dfd14c31a14530565195aa2c4c1568a00ac9f0a141af8099035257fab26c015004202eab25c36103560c12a2ac00f28a959260c48a1eac8f2a0454485011439588639987352c4159160678296a72b2a745708af327ee2c5c57586870a461cf49ca50e398fe3324b1e8c9117eb0aec5fa4c7b96be32048718c7aac870cfc16553818a024e02176c6d705d943de5c28cc7098231f2871c1bb0f2d399e87b8e6707ce438aadac1812b6959061108217060958fe05095deac7b4ee4664563ba19e0b547e050a99f3a42a416c911aac7317cc8c553958a124e528f5d1eb23d958de2ce8398ac6744643109116ac530154a4190e4ac4f0f6c79f52ef8e661cb438592ef0cf9111e22384e0ac3717cc95756198e661cb4385870f08f252926f8cdef0c4237c2b06c64b0591582606b8408ac0f0b64785444789be111c28d560581a601a2affc733067a577aafac59128c157b602a8882abcb0c44afe4c778d0a1a1c63b55df8bc20952759c1ab1d6525f62a7897cab071cdc11654d78cca1984582539b9e923d5c1ec8f36912f1ccc3968896983706ac60d537f83ce163a990c1dd03b20a1a977c7330e5a143c387529f85120cf412a497d8aa2186a39bc7330e6e1cb44be4e278bbe0f42710c64b245d366604b8095036d05ce396929102e5317604b80c094fb17841284a7385764e8250bc3bf095a0e62509c0a1036d25f692b821292ef1a149ca4955826a1af24a6c1a926fd22f62ef91fa82e71ebc0b947cd821e04723cfc01f023d062e3a0955082e705040c58173055228143cf95e482e705cc0c58ad90f9a589a452c7330e5a1c2c9a1864b035249423e6c9f302820abcb0d8ad6831705cc0a0894d031658ccafa92a10f9a062c0a088a505522a2450e8a812ab202ccb0548a582e625343e6818b2bea0504b198a57254205cc630817318d2585c5a947cd929a05cc396818b2bea489caac87cd18c20d6c39681412c662d4c003897d12fe49dc39983090626312c096886118b2225e336870a8f9b062c0a082a902e6489cb19872d06b62874540955906120c4c533812d0f99218627d94aa8f9b13fca5544c183761cf433091068317489c2609357031508de1c1849c83171f343068609098205044bb82a902e6062c5398523019e05041548a3114320d2c1ab87330e5a0d6c1af83130352298c4308d9914da08dc15d8edb2762406a430ca63025a0c440dd833f24a2094405282b923b21384a5a8a7b0fb205dc0d3418b92ee13043e688610622050415480070316507c507418b86221d1415487330e5a25541a595510316138c45288a714be4c8438648618c1618240a082a9000e1ccc39683110e8a0d6c1898a09112e22644aa834b0ad628acaa8866d25dd1f36260814112ee0aa44a6817326ae1f323ffc51d1c42237a2f6c0d7010a17b20c5c1c30e8a256441a92a909c61a1c0c5865927351f36aef8745143606ec861872d2bee1ffa260c977098222f49ae87cc8f2f1b5427a81770f2d062e0dd86a929e2219c430819f0f2a1f440c5826f05d11f360a082a915060504330834d0e7a1f3450c48bd898225340b9872d23fa577a260c94d12ee22f462e86090c1a182c9ae84c0908719843a28e268983050415480070e5a17f4260835b0612210c1898a1f0e8a070c28e82a906ae28465088a0f0dae1a1cac1484385522822260c7450386147415483570bfa224450f8a091126284c2b583110982033c53e8a15141e1a1c0968959106a210c3c792a90daa05c427191eb142d317639691fd02820aa450d48bd92ee1cb48fe88bc8d7b13ac0bb86bc950f029c8ed48bd82820aa44a6872d150e53e40a082a9000e255445e4a7d8e5a1cd418982c106c206ac18148bd8e8a070c396834b2a9e554453b88bd117e138c275927714fa564c8f54a878e8a070c54383112a9d25de62e894d02e6001c94f8c5f12ee25e4304860d0c1615ac1888c530a46535c623812d2bda2d3c0a0834b0e661cb40568c01189e0d7c0d49251067e0b0c12880990022047470354d782e64a7c39694d6abdb4d5c52954d7abee2eba94fc173253e0c44af68173253e535aafdc65918594ace27f92c6a53f1cb4a7c81410e8a0d2c27f955098bb1cb48fe8c5d053f0c2414f4c5d82e64a7c62e92b3169e57b6a0f8b4aab07256442152b398ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c18485968c4f1ebc39695af0c4e296cb288a1906be06ec0d4864096bf0e4424e4a5b8f5e171cad7862714b627b4396835f03720d6c3d795ee94b70784396835f03722fec4199201106a1f4c3c381a90e66507c50795c7029e30b43be819f0cb2138caa082e706860ae49288a5a8c4f1ebc31347378e8a403cb15464194c604b4b2d814f0f061f54a5a82b90576494453645978f5e5954313965d0b2e4a02313d655150a3ee454045c782e603a414545978c4e02bc5c540e981d21cb497f4197819a032c62940e9a44e1cb4afb80e90c822c543968173032e18342cb87af0e6617f4a2a85c70e6e4e541af81a9067e0a0404c822d032b00e405d40e9a44e065c3d781730c82165c2e380e9032a28645c4872d09eb0c441ad83132ba22d7a0cac1730f5e06543968bf5007213d25fac22106b513d605d81e981320a120cac72d0f5e5264ae9835b0626065c2cb81730f5e1904306860923f6171c0748733014e1cb40ca94550e6e08b4140835f03520cfc5fa81e90e66138c26f84f5094232aa27accb709ea32ea5fac3110a4204bc6008c6b0982324a0f4c1bb0e6607a45fa92f90942145c9308f5f1e960f6479d4bf598ea322c5fa8cba83d30c44290812f180207a43c9c34f192506560dd8a8306221cf4330834f0a121e5ca3a819514f629e43ca92f910f2061437f86d714d903a60b987af0b2e065c2e3955901d1171ea2a964d0e5a18cc1ad85c706260a1439b952b045903a639695f70f5e1904aab80a7032e1834540963d170e05cc664834f032a1e4c0a180e900d63184651878d100e4c1c66094550b2e438c39b94e1050208b2655c50909e614146554b0f89da409a0cbc72d25fe065a45cd1810a72462a0cbc641014e1ebc39688b9032e0d6c913835f06120c4cb2881b903522b3c5875267855a315a567d267170a31f40968acf029e1c6c3c18c010faa323caa594b4a4cf1d0c1568b4f159e311a587c72d06be06e4913965106b60c240538a7f1432298c3a18acf825a1ccc3969107029e19643c1870d0faa138ca5a82d703d1065e0cb87af0c82489cb284a1190be4df20cbc6410f5e22e418887af0c8222e450894992ba6065c9138b85198e1984260850918fa0c4c790922b1e35065e0539227055a2d3c0cb8c6294231ebc32088b9244e029cb288a7f14322a0c18881978a120d3c0cb48b9ab12489cb2e46418e5a0d6c0b98a1105021ccc396835f03520cfc3d7852d263a07642cb86330b8e0c4c184864125fe22e40e287450a6e20d443180a7159e1984aa7937d0d0e2a445878b56959f294457893eb24ce2a8a528d5c32c49284618983090c82071439692ff263a183445c87450b2e029c3d78537106e050c567806b2cbd1906396835b0e5a05cc98e88b90a5a165c3d787330c820764140863306be171c0dc81a9067e029c39692ff06260c243a285fd2c3214dc41a883110661e1c3ee920114a20d5ca0f8a11141e0d3c534464186261cb497f88b90b2e029c3d796190e5a1ccc0e18641141e582ca688a6909c61c3aaaec68726f94f960e28bfa9f1f13dc2304acf838a03a49f280cd01962b3a587c3451f1d171e0f285c7161d4c7639692ff0e5a4c741ad53e58e8a14dc9f288370346557298ed31d06120c4cb2988b917e71ebc0e2874517e614dc41a88632cae2a7c571954f0d0e57ec58d565fa8aa560ab2bc1c50e8a14dc41a8863055a18845478acb262a1a1c56d95fbabf61aa2b29c8b9038a029ca0f962b055a570c5b0562ba83e0714ae18b4aa63b1ebc45c931d2c3327b40df83092bdf1d14aa78537140e20d443195fb2c55571e0e187452a9e507c534531d86260c2405381c3283e570c50751b590ba1bea320c7450c8246d245cc72d25fe22e2587c6092b561ccc39681e503ce49b438780bb24ee025cae348b98b2e029c3d787330e5a22e4502965515b20714304860d15ee4b9c58e86330efa30b41ad835f2b56138c18981a928aa1cdc29880cb0e6620c441b880702864c1c0748b0f00d6138411686492c314b9e3968aa10e661d041a7853527822bbc4188833100e48041ad835f268e523c18981a907824c7458748b991721cb4af7965329f24b9ab29c1730b2e183462a8609038614b405387af0e661cb4319877d185a0d6c1af95ab09c60c4c0d494552c9a1cdc2988837028603a4035822d03ca079c05d802324ee571e44b864909c21452973c8b92bde1cb4afb860d18aa18240e1852d0a3a165c05387af02e61ccca2a964d23f61cdc5338b6f121e2d4c5c78b6306ae1d049dc812d2b8e4aa4af9806b10622dd411688070ed2079c983817124ee4b9c5c055ef9172029c39694f925031cb41ad83130a5a189c5c58a6789fe070c29895ef295522e605387af0e5a4a041ad8a1d117222ec0e187330e5a0c241898a67025a582c4308a8914ea225c385867524ed4a06396835b0f5e2a143a381c306120c4c94055c7ab8e4aa22cbc72d0b2e0d6aac6c10d2ba553fe3a294fea6235264ae9526786864c4287bc3bd04511aae08c84508b2f17342cb461b8cc2199453b45c7804602ea2cbc31d06260ecc1d485c7076e088c18485970f5e5634b29922707660ea41db85970b5205cc396828506be598404c85e128ca06e40d481ad097a186caff840905724764933864b0586225cae9848b09c61aac5f996508d571aac63ccc79055a) (ReplayFast.packedGroup 6 0x84270fd09921060f84728464d8ca2193439c4dfda3825222159c26f056654323b7c73d0dae0cd43b786fe8c8b191c32287389a9b06f41a880ad032133062c5867e9977033c95a448f829e42b42474cb98c0618aa65ac7531cb532ae3a395528b43168439c4c93ac62324a652d34500524a2c02e82a699272f543338bee80f701ec9c44c91827605ba2cfc59f1de5322e39987290c6132062dd85c30dbd31eea32828498f3029c1444c758e661ca431a45c18b8216e436f45c5a6824d1c40787c28b7b16f42e286de98df0154310856f1d1d31ae0d083f498ab062477342f982220be2410c2ad26610af6272882084c70af413140bd8bc202f252dc58114b5314e18794b497eb181c9814bf38af64d221bec69b06f92e1e2d2959e9703177cad5443386d610ca5bec73d29bd2dd682b905307ce390a5b7d0ef1cc60f9c86f4265877a18ca131cf6d04ca467c1318e5496bb03e41454b5b9396274c21489c096b313cc27f8ca896173b3c22d8ec68e031c0477c459f9df21174774420d8b3e0832432c0cf0d411efe2ee87bf10c919063a38640960f4fe425e4af788ce0e0205ec59f017909967b68265233d2b3e0968861837e218253dc1cb06b9299e7888f2108b63c6252dc5790ae63f22528c5750af616048a7498d8b3e083a049c05703a6024c42d48ed802652a2475c61123da58220f7c40103dd229602a80531fad1aae32a86aa90df15e42bf480bab4209c4752826f2b411f7e40587de90870af40a0480ba31e40641308f8084d7404413590629013099c8c890188fbf404483182651eed1f469d993468f9f06ec3cbc30f220d1e3e2bd95108f0b005401080c08e6f3d6c22d8f3a8e3305dc27595408e03477477846638e8e1c62320d2bd0a6117660dd818c8b8f08fc1424535821e195a27ad3c1236e0cd2224d3b924d632d2223c17f088d0cce2ce8d4c865711dc93042e98d0e0c34171c7452b0d0a7e3a28e1f2a7908de2ef83fb079903a639692ff01d107deab7819f0665065e0e2829e831739f408b83df07d20f9489d4187a60e4ecc29840e9830e062c0b980e90512065c91387330efa4c84306860b0c121eb40fb95df046e008c28a88970ad507de396835f03520d6c1899227114a07dc928802705910a7e05792b283ef4c8430586090e66065c93681f70ad508de0b980e90e66065c936828925de58fc32484e083ef1cb4399870f112e192c9bc851481c700b4071418ba44e062a0cbc1e70515062e0c3860d0f5e1cb40c581f7162a280454e8af3162e4fdc56a8197037a0d6c18483570a460d3c39e87330e5a17f41ad835f062606a40d58ae10d0e08dc583829f23b20cf457581750dae0aec3ef429f8bfa1cd424e83830d5246cc981423795c21ccc2fe8237067a21bc575423795c21ccc2fe82b923b24e849e787d902ee203c58595c107e907de0748187031607dc306819705d208dc39684f50e5a53e439695f7030e062c0fb82e901d218340cb82370e7a05cc0e0829f0cc251d41a7860b0c12130463d8c7505c6190440588090f0e48047da80e702a10b8e4c6898f087e1124090867b0ad63d640f385c51dbd0a7e39684c12bee31ba11bcb87053e1cb41a795f70c1a328c29181730e661cb463f812d180232441af81a903560cf415c91d9046e1f3c17181e1051508de2fe87350faa201c9d083f7046e32e2174c60d19922e2465285232c460c440e087330e5a32040968c0119260d7c0d4833d05724ef20fbc18b030e18343d7873315022a0c50c873d062219841a781bb0f2e51d453d8a792c46298c174818529c21eb497c418b83160cac0fb85350e5a171ca7c872d0e82554c41a886326fa1a1cafb8a908b8f1cb4a7c95fc8a6b061c30687af15422b6457b926925cd07de195872d030e183430e8b1d15b62be41ab80cb29f223ac476872d0bfa07dcafb8ae483ef1d14aa98831100e0fdc41a8863276a14743438dfd10821aa42c885d90cb6198c0fb432b830e18343d789ed13e6281450389f90cc21d14067872d0e6617f49e0853523c220c44fb89ff100e06141fa835b067a0f0418993248317062c19585c70e8a1cb40c3860d0bfa5794188941f0e0203349da83c12bee17f40e18bfb1062201c1fb83830e8a20d443183110cc24fd45ad87330e5a1cd41af81a9035612748ec833d16ae0d1442184e309d2137c5ae47018e5a57dc5ac45c786561d140c581c30e5a0c449a980e706b60c4c528432b83161cb40c3860d18aa1c040a68b5329f20d5c306872d029a2dbc3a087330bfa4ed41e083c317020cac096812f16c62df418992f903520d82195c1c30e8214dc418851d06561da42e38b748e031cb4a7c8b8f015e299a0c5c7af03161c0439b872d0622507cafb8a0e8e6f1cb4a7c87450386553a380c72d0622507cafb8a6883171cb43d78a1d1512591c1a794f9031519062fe83f707ea0e0c1e096208c4f015c0fd45c782e251fa0c3c72d2bee061a2cbc31118650bb62f9870085d32a0c53682ed14a5061e913872d29f2165c31385c703c21ebc32096510e6e2e1462f8c7d06ae032c343812d0e5a0d7c0d481c118f22b3c0a78c2d0f0a1e1c32c87d129e20ba438d81870f1d1cde1568c470e8607048b78c788c83165c3138bf30c4e165c0e28bfb106a1e1c399941f0e6e0ab4a5395fd02a2053c64280e70efa138c98745978e5a)) (q (ReplayFast.packedGroup 6 0x5852857c4c90d5532460e48c909b73090c91d442b80aa16441b5802d0ade075404685d7107e1e748de876508560e3a31ec63d07ce42c41db863d07ce411485a83e70c7a42c41d183b9215e43046dc47b988de465a15ac7b90f8e0ad2863c3d32176531a860c02d2741133e2f184cf07a542ee78c92b7079d3f2604f83fd079d18f685d836707c20fa41d690c91e06430495584850912514c2b685530b1a433c865925f1f16164486381d104fa18f41da8dbb2b023f243d287a11096530285dc3ad073a42ea934c75d297d470e1f894bea32f192426484509d2f0b641708efc9cb73cc416a8f0c98f304b4a3b8c5297f70c74a1a4b03837a02bc9964703869e19843814aef82ea0d240c8469389925102263c69326ae131a349cb03163228141578ac7263e2a84577922724d205d41a18b1509fe4b02294c5290d252c0e5818ab0960b06b49a14b03a652131e9138b0515422c742638b03140a0354152823510621f7419a8aef263e2b1c1a79227162a140441992010166064a581cb1d244e2c54581931f15de2fec41888330fba48045508501069205d419a953f046a31e25fdd227160b2c5455093c116392c0e9138b1515422c749e09203163a2b1c55083510a02038474b819290571154090859e901b1414afc44c7898e489c58a44c796062a820cdc3c30db605ec95f84c71056066c40683f4960713fc5828ac7037e2c0c3078b190bfa17dc3204b058c1e2c640df874709fe4aa44199201263e57e45774b038a5a2c1458e8b0309fe2a82582c17315424c7cadc8aee96072c5455081730c1e2c649ab8a05263e2bbc0ba834324d24b02197c175065d2bfe24183818b120e02078c0550b2a01c4a9293c881d703ac0cd80f095fb0d54096879890334aa4231881910652bee27383c3098f4aa49b684c695570f648e141999556066458183878ea60e1a4aad3c7081506660cc89fb12aa2c043c88abd152e489c57f8ae989fe2b7e1a592fc92ab489c54b8aff033227ec3c88abd015a06f45fd8837028625445688757106a218c555871715be1a1ca7c87450d5a16a494b49518552032c07648db8e8a255246cc75706b51e46555869f152e489c57f874511b22ba498f8791069e2c143a786e506be06a4928874f033227ec56880cb244e2bfc54b81bd015e13fc9e892a9160220dc93681430c9603b4a2388da8f232364574922715fe1d143c8831315be0c2454b819913f606f40cb84ff033e05c40bb92a915fa20d437787d712a12a1e372877c91b703a431848d9a44e2bfc3a2819913f62a5c0ba88778686065a3c8d027160a1eec34f819913f62a5c33d94d7069e1e44574931f15a20d6c8328757055a2c023c8ca972b722bfa176c7571cb506660cc81cb06b20c4c555419983324d5c582419983962a5c9ae8b0103322af4176834906be2ba43a9879085db0bb4178c75323f90bb69ae8b0103322af4178954b0e7e1e441768ae88f23489c57f8b03152e1e4441893c08f23489c57f851d263e2b4430281cb06be2b7c343873f0de20d5442086d515fa146c8cb42f1952e21e441c922727822bfa0ccd54b26ba2c0439f8adf03962a5c46c88db04ae0d442fa952b05562aac568942101aa2c0c0b98687061a52a433082a715d207d43c8870310ee1f5c1788199033e2bec0c895b5150d552e2848a96aa5754ac55555418ea60d7aa95ca9706a21bc4a108b030cf6198483254e980a6537e2b9948295f704a409a8afb036d52d62a7855b0cfd52a61a281f695f714a457d535f8e8e4d7a509c24d013a284aa53c2ad0c0a1d1ca748caaa67f1d1c99f8caaa8ff51fc753549b86da4eb2a3fd14507ce4602a3ed14107ce45f29fbceb10d463ad29f8c73109393b7e76f8f40a31b15e42b9857d23194f3e1f38fbe8bf34fc461d85f919954ef62ac85510ba14ee63488302a76749dc31853ad9d2614e40c54c5598aa380a9d0c0e718dd3c16786845b1e094e5e02280ba83f307e411d53958aea560499c94b69423526c0f141f7861a0aec34386d703ee28429c4c7570c6107de3ea87dd03ed4e1628081bf27594de60d583608ce7070c0a7466b8ce619ac2b552c783964e120c1c1bf258d05fe0c1817ea15b00e4856536f813e0f429a4d3970dfd4d06383851aa6630c442605325a6ae146a98ec69f0cf54c060c292b1089e4c02987c51b28594c0e0c293018dde0cf2977c049070105fe0bf8028a5cf1cb49b252bd880e102439a81b509394ad60d984e0a5671b8c27052b1830a4c02373c6e70dd615aa940c0d7081949ae01890ef8afa43ba8f0c735080212728eed35701751e7e008879ea3a3518468c51b7808a46ce04d80baa33f12941cc519b821a048a8c8c2e119d1463e12b80bea2df54c41c4510788e2497a877c45b06f64ac4871c51f0a4218f421a50ad813600a282bc095013600221c4c5230a420e22829c75d071d08f602a838a82f31eacac0408f8f6e023c11e81790eb5409e3a7835aa03316040f1500f805a01c27ebc02f018202ec12b80e123a13f263d188492b0217dca444fb98b26014c3f5947d235a4f22025c04b0b1a46a2248d12f26de12427b6d2d10a9e4b723dfc1d50f7d17b60e585ec9eb71a4439c4f19814a5312778d19b04253b7e75f82d91dfd3b1e32982c69d1f3a3c4e2866513d53a3e3338661138539f67af8f3f07ae3d3a721c2a501b6) (q (ReplayFast.packedGroup 6 0x138c1a7830b25d207de0578192826b064498f87db2bf604d406689b91332235ca6d81f7295226da09ac191263e1f6c271813503ee234c38b925d11aa05d447783490dae06f42b280270aaa005c165811d238e47dc47486790e7a1984a00934901ce3be20fbc1bd09c6159401394db059607dc09d8995132e260c39e86610dae0d2405793488277072418a813b2ab20c0a0fbc02706e20dcc0b8817702ea267c4c184e1062a04ec9db4135abf607dc98f837106e604d40b8817702ea267c46a84e10e524a420fbc51d0a42148c4d988d7095226b209ad31f037a0cd441e88690fca536c3f1813512362334a6d9227069207dc9e089dc8fc721a41aa81a70fb21f8c45f891b93522694186955c917f50a44f5830d27fd1f9647792272782238a19ac35505d64c7c0de8565003a15542b1855d06de0dcc3f28799025204d445f8211119a246c46a88dd066a127411a87350545246ea6d84ad133a52a44e648cd91de12b44e748bf919a22fc48d892ba44e238a48dc36f06e64c6497f892b139123361b7837311de273c49592fe917f22fcadc88d4917f0dbc1b992ff0e561274adc899c83231f6c0de95fb0aca15542b1855d06de0dcc0c8894512ce148c06688bf0e2e24fc1aa922712a64f04418883d12362bf43b488cd025204d497f894912571cac24e491b86e20dcc0bb817512964ac44a148bf923606463ed9227032224bc27180ad037a0dc41b9893906a24f04419920115de523c49192b11255064699381908ad3238495888d483231f6c0568023002e02e427195fb0ad21c5c0c882af0bee39520c8c0ad06e20dcc4da89e913260d440c889d32562489c4d189db0dae4f5c957825f09e906461aa80cd0a4606f40bb81910f1a48043b48833025a509c473931913b515a6011801701724a242b1802306e20dcc1318253256252720d7d6470046005c91388bf017224cc4af892f0fb6008c00b80b9126606bc4af84e3069615a24afc565004e15540118563002e1c5c16491a92c46094c1314933a44e409c184874f0aca15542b1855d12a6246c38b831f25fe24fc4af941f281d15a697e8932835f23643a78565004e008c2b181af0e2e0b24b1192b8835f1d3c1af860f035a06bcb1587f70e720bdc2b448bf8e9e15540118017204e0d7c0d688bf0fee4a5c10e91c714b522fe0118017017622fa965c98f27f2272245fd2272bf60db41b884251d2522b61b6837127591f6ead4801d0aba0dbc1b98893037e22b445b87570fb64a5c2d492cb117e409c1849343035a1fdc10e821127f20c5c45894ff11754b2e98f88ab09ea08d4b1247db915a22dc3ab80230ac61f6c95cc25326ca4ae23edc8ad116e224c296801d0aba0dc41b992b111664d0c46c81ad0fee1f6ca5e88a7ac46145a3edc8d90e2e0c7c45387db117522b644981bf2bf622b427186030e8e4aa441988392402598445d95b511424b2c455834b06e60dc495888b302ee138ca9f52cb89c64b2aadac7532bf622b4291836f06e64c7c45583532cc6211434195b506be229c0d5868b093a22c2b30c74709c6224c0df95fb115a4aa441c86030a460dbc1b9966111560d4cb3188450d0e1a14b32c8a727f222c2b31c37106e61b4c36b86db117e22cc3a7959309c14b2e05992caacc3224c98f88a106e60dc495888b302ee1d1c27181bf255220cc90084e32cbf0d2ca9fc0b32a7d59763a2852e8fb7489c45a87450eae4d0c94881ad111e1fdc0fa87db11bd596e3a995b4acaf595c4ee874713c5595e3a1874513b55956a5488d2a8670c44a195653a2f244fcb28c3d922c5591e01180170176571ab1fc98311aa269426089a8ac7b23ec9fc8904ac631ca41af562b8046158c39986e504a60a92a67c37106e6533ab12cb0525714c9e3ab932698030aec4898027002e23bc08e812d061630047714c79857631e2b11c74f2b264942b10ceaf1bf2039c84d5367a6ce0edc94b542f8cce50bab0cc1c501de58560a18837195557ee30c836f06e2037420755ef8c1a101a9c1c41d2705574628184ed13ad571e1b683710315570e91389be87ff03741ff55c1930e4fe44dd55b5862e0d6a8fbc3170d220c0c0d591f68b73153c2ad85b9276549fe0ba81bf0e8a49fc46f54fb8be61902878c1c90eae53ea7e0d0f11f820b6c88d55abab560b8472d55ab9d9e0b5c75c44d58e721354acf55a1839647daacfc64d08a1561eac38be496472c9459a94a9164556269948e9296e3139c27f84f716e14abe28081bf255d561e51882ad175d55be06786072ad5558655382ad13dd4e869d0835ea61b160498655598e560d82aa9d3a31c4e554aa36c55128d9555e0d6872d0549554e3d682a2aa9f090c1424a5b81760a2a528c64908a119be5288a5b1f5e15bc7d646698cd219bc2b5554b835a0a92a03d4072281323e1888bea98fb331463e8cc72952323aa95c30b189554969d187aca9f32ecc1568a34a9af0d7c394833ea98f1a3c34d8324a9771d3ca5d54c184a2093411dc5e50679002e12f828f0bae5584005823a8bb7176c817547d844250faa3bd47d1d45514e22385169b7315846dc53a1835a0a9a994c0d701a20f42960d56d01814aae30780e883d307a4145525f850254828cbc28d170d432e1d38632910303541534809a47e2204404486d90da09b4ace486d90da3e0413c8e54a193050431850b58d36) (ReplayFast.packedGroup 6 0x1d644e383710fc60ee428389ad284a0f0c23d8f488fc712c446685630aba142c2aa856511ba070c24f8759138e1d143f184e32552241441a883102ee218c40388d30842104c45889ad019a0f0c57d872107e9234e3a2836d06de0efc2d485cd1c7a24a23f1c759138e11541b887e30a0e50944d647e386da0dbc1b88413076e26b427383c322aa44dc6f487e322d923362858a5a918b07249a1489381d2101a285c4b50a15223e1a184eb24fd21a61b78371129121963a288de8f5f4d5c24f47598a1e533a285c50b093e1d64013836d002e0dcc08e88c50916196449594cf11c205dc3a288df09d620d4431953d0e9e0c3446488d312b6223c3c8c0af11091d662858521091a127c27185110a1e231447188e1037e14cc0bb88310252201c467835726ae223c06580af0ed24c1c9e88925082e239a38cc3b70c69142e24f93570a16005c013811d025e0c44290836d06e6053c3c38789106a219c91387190a6654f4271865909151c669ab850b0e3224e445a87590d4205c40bb87ae8e331d3c91289088a1706ec0e08892893f15942aa8679093e27ac25a88ef0f220c44094898106ae12844e78521119a262c38c89df0a72142c48989d710d205dc43289b8931715942aa8679093e27ac25a88cd09c623bc188879111af1d140e194fc919b009c1b6801706e6047424548ad86de0dcc342898a8e3306ec4894569838a4cfa24fc4b5093d130618a9434893f22b41ab85650aaa158c2ae8719098223a4600873d26fa217c46688e3093e237429088d7108250f42b448d78c0a181c473838511ad2336afe88c489831c642b285550cf2130448788cd038629723f1c7e310e9297639e802706da005c1b9811d130e122c9be84e329b9233652e84c18aca155433c8017004e047438c834f186613044c786611e4206ec19282eb1199263e25889dc919b1cf43309475125113061a78c33037623341898c170e7a19842609475131e127c4c44c17a44e2772466cf210f7619844ee471986e20dcc1848c1711d21eec4ee890f0e82070c1a78501255220cc900871913d2233260bc3090cc20c443dd88e3118a0d3c9c286d70ad31b542b448ad896a22b409488cf062225fa456c997096a198409488cf096212844bc897303861a145be486986de0dc4b048869115930062b285550ac615741b783730d0a1a1c46e93f911a52976258890894b712844e4480f86de0dcc342868725951f9e40787e7078631ac96c492591ae04bc4d64759819a032c492456986e20dcc2b443358eb2008c00b837123fa0cd24f4c349250926161b78373130a4fe44d649cd86de0dccb3249bb880e104c4f14997825225fa4cad4bf27551e461b78373025e04b43c8498b8d0e1e424b5c36f06e625ac9fc897292530dbc1b9892927f224824c3c36f06e61a14343963c92cf271c9fc898a92bf46d44194953a6be21624a4c0d7081d24e61ab812912f124ce3018605124b26ccafd8978924704a44b9491ba562145247dc0af27a123561e191f0919b269495889d4917f1a44180443d8a42147c21e4803801a200c1e446bd8e821af2434c023002e02ea3f2c02f0b2a28423f1d0530fd51f6e3028603136e57ec4bf47bf89c613f427389eb299e27523d7c59713a1189e2ca86268f2b1cc43854791932e4fe44e7476f89ce4d521f9c36f06e20fca2cbc37106e64aca20bc60d06e20dbc20b450786de0dc4af744ef838a190220cc501037e1d04277936d2551105e209840687e71054b04438586de0dc43068417080d06be20c9608825304a40d78027002e0dbc1b981cb0f2a4c7c3d7811d244e0d7c1ac875306120e1448788c5122624243ed866103864fe414f8904870b072c1af872d25a608d42b285550ea619e439d9227263e0fcc1c289df2b7a27721f9c34f068626a21c2d31f070a26a44d2859711a90e160df85650aaa19e41b6837302ea13d44f583852b3229721c2ce8f0aca155433c931f06de0dcc1c289a911aa1cf418881bb28ea58fc9fc899c870b1594013931f05960e141f9965511dd0fce0ba81bb1e1a0aec4c389970dae1cf4a17438582ea0d4c2b28027263e0b2cafd828d0aaa005c1b7837106e64fe438b91c71e020e1418881bb1ea2343c28389b9139e0fcc60b450783760c440ba86d70e7a50bca3a89ba870b0db476f836f1e02095c2b285550ac60d8c2ae837106e623bc46b879111ba141c7828ecf070a1dbc7ae8f510c8616043df47db91fe244ca5488fa8f5f15940138795263e0b2c06a801d0aba04ec5fd82110f5e0a9a3cad4d527cd06be9ab8128826b1434a674129825206bc09a478d9d2e396a0d7c8f10046005c1b881af063e0c7448788c50d5e242419ac0bb293506be0d7890d0f7624243a38335204e244a19ac3590f7624240e488c5025a0c2c35795f3121e12cc48141afa44e2424478876d118a1abc487831f11b106463a9835a826b04a409a418f85ee084209ac8f10e2e23ea094d6470fb6138cafd836f06e606f40d78191263e04d419a87e30fca26144c18523019a0d141a981750dae063c3c687950ed221e4094812f248226244ca868f09391f962b28027059606f4afd836f06e64fe438b91f7126e249449189290622148c066835302ea305a3f1c9970e2e24e219ac13503224c7c3ed95fb004e159417582cd02920cd44dc89a90a46300219ac12d037a)))) (q (q (ReplayFast.packedGroup 6 0x4ac4ae8851303160cd44ef852f106a218c1b186210d5a0c241bcd41701750d8e1b68373093d0cd632f9638852715942aa81870cee106c3a1817b003a0db41b889a1135213f432f85f322ea454c8c580930a261b4c466417b830e570c0c3801d133605ec4e0841b12060dcc1b892b1137a222c4328831100e04a44b893070f7e26ac1f988ae8337008c1b6801706e214548ee93ac82f7061c0bd89c5003a266c372841b025225c49ae88af03360a4c4a3842b2b850a4e2b2926d11b25294145417ba44e061c00e899b08361cf41b98371256226f427886d50a3e0a4c1b789bf02f62194418882511aa26acafd897106ae21042fe8605081e2c144e0417b830e240a00ec1870c560074481409389fa0f644af9634803b1b642b28555030e05ec33b83270836009c00e80230ac60d8c1b6855d06de0dc41b9865f0a06141c166812904aa084c04983350ffd0dde81f926f227a0f847434093a2e246148a6915d21a640ec8058643020e0ddc1bc85950bba024a283c6d90a06106c32f85650aaa061c0bd8677004e005c28381251ec1141e3ed836f06e64fe436c841b0e7a1b5c31583530ffe2414290876d108217f429c853b0a0e243431b85cd11e11ffe0c3817b0a351f6e20d862b130d1dbe1ec88b88edb197c39e885f183a4fd23afc1c10f2d1b66315817b122518ae3af83490dae05ec0c386d90a321d642b285550cee106c3b683350ebe0d2420d873d02ea061c4df81bf258a029c315476d8e7a0db41b8865f22e2453437f83db2cb221e23afc17b030e1b6428c875906a6106c0118017115a275c3af89df0e8a21943ff88310bfa209495f89b910d202ec315475f830e27144eb8027002e0dcc25c811f2aaa12944e747598a1214144e246d9a44e1b62393c52112ed1b660bd818706de0dcc28d88cd274a1cc439481b1093a1b6238cd0fd222244141eb911e8db3061c94884bc8c57061c0bd851b2b8d01ce3af807282f705ec2cb85258352487a149c41b030e0dbc1b982928a0f0dbc1b885fd0c06101c480417ba44e05ea15ece7f0eb23a7a0cdc023002e47720bdc3270836066c0bd89d1057a252c210c0230ac604a412a8420857b4d74459842b025225d20bdc19b26ba0af420d819b0252008c193856304aa10840bd86db0c56141c292462b8e96061c2b2855506de0dcc3b6851506be19f40d5870d27e212f2292c7451142071457d84171289141e48f8899085707149f280b1106e050c4a844218046005c9ab80bb05110af60cd8187137e13b40948979057a141c9aa89b2857b04a44bc84ed26aa104c4d942938d0a1a1cae0419ba6ae106c0c3836f06e6066c21095fb052627044ed89d312f622dc15e851d02f6032c0e289cb27ca4fe441e899315fa12b4473429383361084afd965706a6106c0c382930a3e1b6c215880f137e25e449988b50e4e211c27680cb055a050c42a88270c564b8443e83e1139203b425681c111c510ae0bd86db0a3e57ecb2b83530836061c1b7837109ce14bc41e8839085621142fe8605081e25c445180c5057a07144b5897315fa12b4467442b8d0a1a1c4b5852513990a4e1a9841b030e0db41b7837106e626f44e889750a1622cc27b851d0a5e032c15694a70c0a07149e88831106e1904903884102860f841f382930db203bc894842b2269066eb2b818706da0fc421281290e32180c0cd89bd13a225d445984f7055a07149da93d10c82029c8f7471993b6274c3b7897a8a170dbc1b986850d0e259a0cdc50b09ce066a285c3530836061c4078b0f137d1086b2b83530836061c4d589b3136a26bc28e82bd09ca1b6c4c2852f0d0e20e44228605025225ba20dc41b26ae1c6220dd22713ba243c0df8719030e270c27b836f06e20dcc4f5851b2b46142c41888330836209490089b711aa275495893a5134a06a40d98aef014e108407f4719a44e27740c389c309ee15942aa802306da005c1b988bb0e3219dc48780bb0a3602bc7408ea908b63aba38cc8bb11a61c640c380270046005c99180bb023e385238cc8bb0fb623a438c897e91d3489c4ee8187138613dc0e28531106e050c1b68371019603b41f383e120d11f6e45d87db13c624dc470d2ab27120edc42b471991761f6c4f1871911c21d2c9b348e1a44e27740c389c309ee008c1b6801706e2233428981178176045a466c37106e6146c26c47198c1e1ca438c92968fb71f6c15689968fb7489c4ee87470fb6061c4e184f7038a14c441b8143119a25fcafd89b711bb4ed41f0936a919b53ac2f88747038a14c441b814306da0dbc1b893d101960f9c1f080ef276a44a4a5f88b1a38252da3dfc3630ad21a223d7c2af0c551d6622d8ea68a17061c2b285550cee278c0c389c306da0dcc4f585030be6127e8c1914b08b6462a0c3c50b131e142c3d788bb116226dc094897f096a23a40e0849f0eb227543df8186916314b445884172cad22c628584b511d21ebc45d81c10a6e142c3d788bb106e050c45889b70f7e2334469c0af121d233628587af117604a44bf80cb096a23a40e0836f06e203b49e8893701d226ea458c831100e142c094897f093e1d6498389d48a1712d428547e38e9e4bfa285c4a109622334285849f0aca15542b1855d11ba1f8c4e58759138e492c418880709ce241446995fb07e625cc47d88b091a726b498389228fc712c4466850b093e) (q (ReplayFast.packedGroup 6 0xc842aa88e513c22764138889e8b2f2574a5489408643106c0ec81dd0641155e20d81d903ba264449e832185561f7a012c0250ace077c0ec85571f0a064433c40258cee1b4c18e831f0aae159c33c81df004a076400a8293023a56ac19085970cc22572369c2931222258c1a585968d67077c0ed831306011ab60ba942e8cef0a4c20d81d903ba55143ef89168c6f0c5c45f462b91fa02b445445dd8e8214da2cbc2570042005405c85068acb15944a0834b11f915961a0834311e9158e2b18345069a25022b1c9630682269a2aec1d903b60ee49c3441b8836076c0ee934525ce0a822aac1d903ba14669cc8fa28a0f07640ee85070a16387412e8f6e8a1709641378e388a0f07640ee93de898744847cf82d92155108e25a95348837106c210893a8837130c4b48423083625b40ef81d903ba0aec7c3901b04b2410a261c4c306262472261c1df03b60c0618082ff0e564de2211c41b12da0d0c47c442183b20774142441b83be077420bc339035258c419d432183be076472d8fa480ff0c8433d4075802e071c20b807500fe4bec9bd4417802e040c94a80d325f50fce30c8e26870b1acc35f873886e7026c979437180aa1654a57436f84be52ba1b6c5930aea16ca1b1d07f211a0f5c83543359f2e4192176cc551de50a4eb269320839b138426d86e30a35066e725906907ce421a0c3c57d06f505ee02a94de826b07149964129837e2032049c31f0b9608aa013c31f204d005e00b8387002e12ec00b84b70966009c04988c91242249c497812d038613dca554027802e0c5c013411786122362049c309004f064400b402383920c541ae401d83861e5a00bc17b030e008c08b8023002e05ec0c385650aaa007433b851b004d007600b817b0836061c2b2855506da0dc433e801d0cca44f200ec5550aca061c33e8129003a06bc210401d82f6005c2aa8565030e19f40138093004600741b883731236250a049c25706e20dcc04994d51d2a4204139910c8127095c1b8845b29aa3a7484482732225009e1b6837106e644dc8b5845b22e1008e00b818706e20bb40118135004e066c8b14027883a04a2011c2ed002e04a40bd81870aca15541b6837106e619dc011841d2266116c8b0402386e245a429c9170802f04a40bd801d0836061c2b280270aaa008c00b837106e6024c17681cd256204d433b89a90cbe0a4c05d84230ac63d620e6c09305da04a41c2817b0836061c2b28555066a19dc1b1865f0526008c00b8519039a02ea149c36d052614e42ee855c86c7275c1e189b8866b024c19a818703350cd69c1812885db04a42719382812705ec0c38093022f138c1b194cf0a0d024e00e841b06e20dcc08b92b113421d14049859711fe05c417683db11090bb6371841b0e8a14bc41a881b025205ec936865908c5024e20d801d06e60dc408b92b113421d14094817b030e15942aa836d0cee23344d486d30e521ccc32f8093228a0edc31841178252105c08b4293a29a0f6c75741af8dca49b208bc187035e045c4d7851508361d140bd81870aca15541b682930cee26e432f86d501264532149c01d133204a40c385650aaa0bb208bc129003a061c2b285550786267c149811705db1b943a5867d0e19045e20d850b0e8a14bc41a8863025205ec4eb940506120bb408b4293830e145208bc02306da005c1b88116835f27441e189b2825305ec149837306e200744d192b113a613b420d8187121a05dc09489db035e26d41e184a516b6272c2618829104612e4a0d88e6835f0a4c09489db06e60dc400e89a3256205ec0c3833506e20dbc0d74335921a008c00b8373017622dc057833507e62d6c29c8e9e87e70dbc1b883730a724af219ac9d309da0cd42528b5a82530a4c1b98371003a268c95889d3121a05dc0bd84ed08361d149398831100e04a44bd9307136a0fcc3c888b68bbb0f6c8a2455d86da0dcc15e45078eb2140c489433586da0dc41b9916b228e0f6c754429382f60074149862b066a1574a67899f09da141a19ac62b052605ec00e841b030e15942aa8677066a26a22aec4e30c560a4c0bd836d06e6157438085dd08361d0c00e8187004e005c09a8597134223fc08f8171035206cc44280a7015e22ac0b380fc8abb1c1c2ae95930b2d15760c3855c8c570a4c315837306e24ac40c392270a2918ae0bd850706e60dc495884ed0a0a241a2eec187004e005c28a85638972047a2aec36d06e214542ae90690a7247e22aec55d0a7242422aec36d07b214e4835450786da0dc424fd0991556420a215c74f0e150cd632f85f321410a4e0bd801d0836061c2b2855506da0dc41b982930d0a1a1c21592b1093e574433b88ad0cbe17cc19a917522a61dbc289449f88360a4c1b9801d0d0a1a1c215868306de489c24f8507127e262424e81b1248a08fc4b582ad26ae2732283c18706de0dcc9fc9323097910ae1b78373133a4fe44c1429386e20dcc91382930856141c958859702e2007447f817b0836061c2b280270aaa005c3329283233a0b3c33e812505963c32283c41b0e86489c149842b02f60d8c297883510c6106c0c3836f06e61d3c28a902726460d7c18484bd03561aa424e86590e621c3224fc2ab055e04a49ab88a2885704a44bc9357055a22d21b1c4f709da2742149d22708361d0c0bd81870aca1554011836d002e0dc41b986770526) (ReplayFast.packedGroup 6 0xedc4b541d184e20964136851904ae25ac0e883132b8a0ee4116902d2a4202642ac940d042507464b5827104b209b40e8825712d257148168dd92246179cae49521005e15d488893890ba615642a8856106d2430c07081cb26ae0d7c3a9896d1fde164c02980710ee21ddc33c87a1109e449c32d85b292db4f8c10742a98e2616c41548e6e92d3571407c896892d709c4136911892d300e412b8bb12686072490d40ff839603fa4b3c2f328ad256e0298593291905ae01c86c882bb05740b581b68a33505c28c895b04ae259cace8099271e3af24b3c95b04ae09c413780bf1ced258e3518e788a33258c4ad851892c7256c12c82712059256ea0b895a92bb22a4109495b84e6096c136895b231e38624add41704ae21b404c827504da4e3c766495991b22ec24abc10d00511be637986f920c90e861d0909090171b7c3844279901609e24aac17f09b909e67be8e4d04f241724a8c6e709b1253e39587350c69252e088814692931be437b918086d70d9c1b590788ca7194c16449478dce137a4a2c2e11df106060c0817d00511f463e893c0928706b498449418f1a3af2375c3cb0dd64ad4207465587f24992031c06300be06da08cc1190caa52ca49fc28129dd24f619b81b692771b1c19247f38b261fca49cc487232524de01d89288e6f1cdc49b8f5d08ba3ce249bc45708b23d0239bc7371ec11c36372870c926702840db49318d2257c2406c3d1079e178c26e472f81f62032030c72f00c124be39792368b431cbc2d043858e5e0e12495c72f1d8d24a63978f6a89ab1cbc26a49278e5e567a35bc72f0d6d24963978a1292471cbcaad49218e5e3662326c72f0c9919163978644923f1cbc778491d8e5e3d6a48bc72f2ae9244e397957092231cbc8d746538e5e194a406c72f1019044e3978112921f1cbc94748738e5e21ca35cc72f0d711ac639786b08c731cbc31c47118e5e1c4239cc72f0e7106de39781b6921b11fc930490b80ba087c2cd49098b2a1e82483c7a510965222482c5530ba1240e14095210aa207ca480c281245923fe2ad867c91fb18841b748fb958a1abc60548f985d6052434f83248cff11e433f48f1801e4e7a477c6c327b10926124833e91d711ecab948e98b0e086490b48e7906e050c45f48e5825e50c2471cbe90cc22f9a46ad6071d9922862c388a091a7163499e48b191620e3a377c1850dde538419e85e723b24ac2467c0ad27a5233630285b691970fa483948c98e7e17cc91a48bf838a03b245dc4ff11f522e641c8caa916f3be477182d91d6d22d6096812f0b6922ce9008d4c80cb160c33f406180ca0182457c74725ad22b60c286ef285a113c19e45e7814a179c12848ab81ba18644aa48a98e5e495a356c6d70d59228e32482e524a122861119216856b097415a957a871b52041c6489f8dc61c2a44ec6072c89226639a872d0da119a623892528b6f13f4a7d44738092043c23981228b6b449431345478b6e151c2da45a18b3a168200bc0170cd116e600b85b89123005c9d3488b802e36e2335c0170cd5222600b90ac8dcf005c373487d802e4eca0bfc01702fd21a600b8ca48b7b005c2de45c1802e1702432c0172609217e00b8c80908f005c9b04613802e184a421c0172ac920a600b943a8d03005c3404827802e50aa407c0172871203600b91e28fff005c91c47e7802e4bea3edc01724ed1efe00b923a8d1b005c34646df802e1b7a09ec017027904de00b81368f23005c444413f802e04fa03bc01700ed00a600b80288ad7005c2b5460389e2180c2f9873f0daa1f9c43c86fa8f0b5764ad8476f85360a1c421476d87c20f9c7f8462b837e18aa03dc0db00f51d6604c95fe8db300dc80c46d38eae472a359c315192119de10b8f6c8c6f005c146841b251518ae3a093808b2f0c344ac4565838653422b1c1c316f9142e01b8e3e8a0f23ac9404421869e30ca1a3c1bb2c150a4e1a893fa852313f4ab442678a0a2d62130d2b7241904d63a38134812705b404440258e9a4cba010c1ab060d0056913842103be07740129279002a25040108563057624f435989168043077c0ee802524f2159200ac093052600940ec8021002a0a44130826726ae02e470d42918f0a141a049c2930126096c12c85968127106c149829103be07740129279128223d44a78175037e147404993571139024e0ef81dd004a49e44a0841b06ae07640ed80e1055a55144ab86b317f6024c49e862b11950a4e0ef81dd004a49e420d8357004200541a3874f26ae0d7c948835b0526227405c81b91196250447a894f019605d428e850b2a8a1acc18f893d0c5731e44ae450b91ea07740578e34868f0d1c12b81df03ba009493c841b0042005433b80b9115218ac1548e34868f07740ec8637068e3dbc12b86d30f0a142a369c1dd0c6e0d1c8084677a6ae009231bc63704ae077c0ee802524f2159420d935d12160aac0ee90108c6f095c0ef81dd004a49e40108015017218dc448856503ba02c471c4637868e141a2cbc41b03b2076c0ee8f771ede0a3c7b445638836077c0ed81dd2036410c1478fde8aaf1734116455587ba3782012c5550842009448b432183be076c31b402586421554012935d12611556012935d0842072c0ef81dd0d6650849138bfb06be1ca419d85630aae1554012935d0842279c19089628aab07640ee85970fbe))) (q (ReplayFast.packedGroup 6 0x271e2b8895a938b05fc26d49c389ce13fc596469789fa1a5a4e0c13d005206dc08a8306937f141459749bd89fe13dc59449bb97be13cc59746978a122cba1cbc697072d26e600a80170e1526deacb927a936b15641cc49b388fa19ea4d7cff307b23ff213dcf7d20ba09ec84849ad80aa014c7f345af8b5e0f8485149ab83da07ac2a8801107a12026559831117dd09ae404800704d648fa436c00710da3ddc722827d20c526a6a548ae0934f15cc2b79072934b390431e904c9347070450c49a1861e28924cfc695060526761858c7e931f263c188952a931f263c56c499b8142094a4ccc07925e1265e3a2873d198d264e5718b1b163252a4576457d8afa16044378fcc9323026c20744538226114a4c7c30d1595262e3a5863081832484060424d849a093c0088551235124c63a989309313191433e854f0d39261e406818a930b519c164498388ce49824bfc1ad12fd260607d80f5036d25feb178559123d25ee28d851708ca4ac24bcc74912391e060f581ed001e1e024bbc8ed2ba525d6454821092e70bdc39c45a7823600a2294c5290d2e15aa1cbc3970b4d25c613083be8d474604351917c92c711a4a5249598226493a44cd6271e9d1e167048e1507b23832360d3e129ed1a6622e8f1a8d2b1a6434a856a8d6b05fc26f46778bc61ce22e9c6b50d821ce2155c69d0e710aa6089865685270b6472c42778226122a13aca891502108450e42738d761b3439c426da4be1544905425da31a520a12dc0310ae640320f9c15902ca06da0b5d5e11cc5001e0b58257000e48a491691e7024e09b20b9c35906b606b499b414787465812003c00702d6095c5fd81470b0e088c2e685cf282e0d641ad8173035206ac0d6872b0e520a9c18281f323520044009825b2b6e097212dd57704a20cf412cc5610591051e5fd8007028e096c13988d906b20d6c0d5872b0ea60c14adb825884e7095c0b5804b044209b6003827305560a4c1548277224609b4882425b82d6095c04291d7282e072c8ed831306be03f439480d121ba0934128833d0aa2158497b91a8828f095c05f816b00862fec913800704ae0214a0b81cb26ae17b4a108c5d06260d7c0b9804b03e61ca444085512a4203049f188ed23f624840a392f90a2e1c6412d82751f9e40f46d3826d206516161db81028557376413b8d6e855339d41368e6c84e709d41398d7b1d6238cc742826d84da0aac15442939c5609dc7f7400782d6095c0038219024d097e00a874b10be1c2a061c8990ea9001e12f800702d6095c06182931762256486e93890ba6006453e42938186097c0038293055f183c9c44293a44e05ac12b94e30cee409c1ad85850ea60d447e5825905264dcc157429386a209dc05691230d4628cc1498a308cef05ac12b90dd0cee16140f581ed001e00442a78551297a588c12947818a9e084233bc34b02d6095c0f581ed001e153c2c582112cb63f2c3308e7904ee449a2d1c78110e9063e2d1818e8187097c003816b04ae085410b804b21ba09644b885e711b2409ca1a835906b606ac39587530f0a030c33b82771bb2448c07386a32b5e25cc893467784be258a061c0c30cee569c4b9ce21060525c612f816b042a096400381fd11b250d41ad87532b6d258e4b88e768cef09cc13a82dd1d69096612c827504e639a2157c9631ce9097612e825b04e638da12fc007231d030e15782ab141a0d4452c400782d6095c061800684b3397c13b90da800f095c003825f04b2072c33b80fd01a2034ca6490dc92e309dc2d7425d9cbe0974810496f8a2e146c373938c90d3128424a872f839a145233bc16b04ae085c8f340c38b0e08641db80c28ba7085410794c90a9e00448d4425f82d6095c916825984b205aa003c25f0772095c0b5800723ad09c63a4870a800f0964021920b000e4b02137d62921d1097e0b5825f0cee05ac12b826f04b248a2137c16b04be0efc12c8b8684bf035407f80d502d6005412b804304be085c94380f701861544003956d10d24b4c09e954902fa06da12fc16b04ae012c12b83bf0b4a097c9698261095605ca12fc25702d6010ca054259842a505a0b5c26f04b2095c0b5804504e23e8c12f940b1edd09c6137804504b2095c12d8275221505ae13882590ba63e8c7cc825f1ede05ac20a87ad12dd074607d872e82d705ac0e891ff04e1174e12c827504de096c7b8809904ae030402085d292df0f647cd45d384b23b3413a8ebc84e3095c05f826e82d705ac13a825b04de00e412c825704e203e42e9427182d609d412c8fbe82d70964138826f01f205aa138c2591f3909be12c959c84db0aa415795b284b309c41368259205a09bc73b825712dd1cbe020872e92df02644b7472f8e5e3174031496f8182010479742c3858615aa4b5c74f27411466207842483a314640e8896b04ea0edc7df496b8a32095c0e88fa304be3dbc2f38f9b1f3a0ebc1ec8f9892d319142b5416b84ae3e8c12f816b1edd14660e8959d0a32095c4b4897104b609d47b895c92a4215649c4896b26ae25bcacd82ab176a0d44590497192d20744ace851904ae3e847d1862104be3dbcae495210ab24e244b593572b5a25be116831312db4f8c109496b84ae54842ac8bb1045a0c4c109800f0d9125a61dc81d112d209d47df496983a23e722e9c6c91ee10aa60298593006215cc15441d183a2) (q (ReplayFast.packedGroup 6 0x3e0e332829e9ca32e8c1868b929c7f3e0c71f8e5120c93e1e489856a9eef02cc0588a088d3b1ce42d0869c9ee3001c839905b04fe391a7b7cdb51b2209f46b54f6d87e2546a7b5c0311b053da63888dfa9ebb0b8486c4f4f8cb21e5a4a9c9530c513bc6031859a9d5318143314e79954a0c2c5c94115822a0cfa728c2df1eed38fe7c190509bd717dcad64c97a85a47649814c5586860d3c64b4b0b88f2146a229c51708a6122a4a0c2e11eb124de5858ebe923b24747d5426784ce2dca497d14505b242c248ed14d05b242ca465c8cb05c20b5485c48cb9f620b5c7c44899ab562502270c6192c6d0d8e205926480b30ef402c407982fe138202cc8cb00f2016407b954084e71b9c26e4079876a01e41928c5482a7153c94c407980b200e4035889906c60eac465935d01f201e407b80f3016a24dc00a87e7027a044c29381b7123a141c4ec9357282e489c1848273097a115413b943f02a636742ef940686c7226402c8039119603e403c80f701e602d49ab8015244e47f43f3813d04e61cac29389c1218e0d8a44cc92f1132016407980f701f224dc9ae800727962e8262ad4171195305e0888028925f232c03c805911da005402c80f911124dda48ec3ab27f10e5e1cb86de9197016401c94550111226660b8058911b1c440914785955a2a2c55495b915651dbe3c286b991320f841f38f348bc715d499d81e28bbf001c98643a18cee0f32139c13d0a4e145a088c115022206da02cc3b900b1073e33b83d28337066c72388cb20dd066e0cd83e307ca39520cdd099031f0f9c72840ff8f5a016e73c819a80b30ed47788de915d6016491080ff1d5236942ac855125ba4b44145818f00b63d3a0c7c00728ee2e845c88621074101765d183111549016657583ab1de237a462a80592586063c9f0887f07a2554c26793bd0ea61dba02dc5df0bc61ae49de40599bd631545758ef11bd221fc475805916de1eec02d9263204e554c28d891d096638d202dc66f1eb638fc0c7828d2796188a02cc87f15d60eac62a8ef11bd20c2402e803d25a2498ca3e80890aa2554ca3f805b00b20f44aa69579081a24bc61691e1039e146c2598e35132e19845f48ab311ca2f7202ecaeb1bd621fc4758c551bd201740c7c28b21850176778887f099e0eac9f0955307e60f4402e818f04e619dc3a7888c9eb73ea49e78e229e9f32d49de8ea8923b0c44485d561155d1dbe02e890b0ede24724e7c74f139d3ce698b86448cef177c33b40ff81ae03fa57fcf390b3d00fe01f8afe9e7313243804f099dd200d47014ef1876a3a4a76fc45526193b1e363922a911b0c94915888c9d6b1a7c2d94eaf85ae0b847c5497582a2070c94e436d86da15d4a61491d923a25d26ccc7530d2236622e9c5e50bc2174a725ce4b0bcd3936726907f07c2424271fc0371c7d38b63b68e2c9d53562407f4e9faaa638f21d0c3a120713a76aa5835e9d2f4c0c78c4e799cf24d2c72a48a7a606229a74ac7ad051139e61ec8e789d1f0ee45754e879c4e133c39c4e7987c2391a737c72b06b50b3619b94850599387601b8e1c9cbf12f483d90af27f1396e71c82889c974f843d64e3f8066382271cce3928c538f678c930328c538e698194f6920b156c4824951888a254271bd45b178d38d6a7c8bea82a72f6c5f68be502a62aba718c6130819387601a8e1a9c33146c2cf4e0d8d2a21926f5c01324b537a61dc82649b733cb416a8f089b4f15d43114d99862e592a061c5cb01851ab61a286ac91b71cf446d448f8376123a6bdc007292535ce00390169a9b001c8d34d0f862205424bfc29912fd228e23788a291234d144484ca5800e4322445c55111151f7e00387de901f005440747bf802a1efa158c00705610ade00382b6932f1d0c4cb4c9185024f12136c28104d91bae30886ea8e1b1d3c3864c818e8a49ca63fc037282904e600386d880f704e403d4c79802a15aa401c3691005236e18795ba83ab0d3ca17408f83aa023a247c12f091d188e00386228f5f1d1c3d7435586aa236a381c73d0e05211e0ef88468283001c0a04afda7d22bf45b94c6b85c23c82010c02126853156008920498673de4839827d1c8d305e01c921a858705f41614c018eae49224eec64b13b92ec60ba93c296fb0b8416b8f8c96b70f8c846499f8606572c09e42ff933e076c17f446d89c2137c236851a95d7393483583e7212122769038807113a4d1c11a83c10bd1251e12382848cd31384334894690cb572c43249a9962a2bac4d48b1696b32bf45c4850316e50b0e00a82c3067d26be4d79006961f2e0c4dd436f80a6164c1b74b059b860f9c6e542838f5a0a0a57ec5050a1232ba57dc9e712f64cd215ac28f05692b861cf889f0a292aae6318c4718c252a46274a5d8cea1f6a161c24705860cf252dd457045909de0bf80290a2e09da362c0150b821b149364a13942635cc1ec8d7a94270f9c1ed8dea93d7028412a4371a0be44246ea8fed06e240a24f3d60f0a2d01a609f849500d1257e3a0895f255116f62de87388b73172ca6c874b286e16e40618873002d14a6294873893c7170435c49e18ea216e2315c3490c55277e3a5870e93bb192408d49db802a1b7a4ecc0a3079d275e2e1856a93ab272461049d38e8a1994adf927293a31914a2349cf8dc61ce24e6c5532c860c1a4e5d0b5170e4fe24e4c4f71c61) (ReplayFast.packedGroup 6 0xf8c1ec8f4a9ae337946ee83e11ae1462e91384bca30b0b54771518383fa4e8a36ec6dd149540ce39b9032914b2294a4146dd800e1b7461d46fb8e3e1bea4e4c9c90a07140c61c51818eae0d7c0d482c9059a309e40684da984b28c427c8a36982323141924c039806309461394a9182145ce06580cf147d44a604a80de86830d2c1a08b249c5700544b7d343035225ba6cbc36506ce44a2636cc6d2b72321a64ecd971bf20b646de4907920e078a5c4c51d0a42148c64e42c3803e0b0c12a4b83896a12ec33d4b7f875e0ec411946fb8e7a1bea3f9cd6f1cea38ac34bc5730fe513c634b917316690b361668b83171213c45bf517588fa0efa141d1fb050545ce27f8be8a0f32da43c984ff152538c63cf92f2813f027c7184c33a7d62a724f0c00718651fce01887f2919f001c4674889a7ba3aea30ad45511110b3627f861481430284166497f8a5a41e2445c1b312fd157e2af89e08bc30054445429d8bc20a728b8c4e30315255e0ef895684ef06a413b46698dce19a2034c00f00d12626395898890d31294434438d86ce0e321b7c62106dd26e63a489b897c72f8c2758be6a28f001c5c7c199184a30843578c0294c7451c564434d86960d345318b8e9f0b3aeca878f84a2d716fc1df85a5045945a61ad955706b145867d185328a6f3e8c29b4bfd800e2ff452682ad187912562358494a2ab0d0c5ca5147987e303c3578c3885930044a8a411585920454163513d800e2cdc1568b44831306247a951378212127286ec98f2b4e0ab4ad74fa383863e8a819c1991842300c8e78c249f831d3cafb4f73aa4a179a14ec29d2c5d219616b8f728c6f18dc3ff82a4840f4f34103873510c93c3e93487ea9d773aec86e8ebd05ba3b3a75dcf0f18d731ac75d4f9d8e5640ca7aecf5d1f820b7416f8f9c8417082c5e38343166944d63558afca24f0e942074f959ffa10927aecfc11eba3e52892c3b3076a08ca890d1211dc9437616d82df1e61416612090dc9dfb3bf47874917808e245a820d05120b20b5c82051219df20b74773511d87725022889c111058929beaf58fa28c2b14245374393872618542034fbba2f63eec170911480bf1f041ff805e83130624794468183fe1a0228cc39b0a3144463408212a21b52cc2ad94bca217489c28d5109a0e24c347bf492f925e3ea2531ca63171144061208c5491130054a4c8888a1fb05b402c4085810a2d5e04180589527298c1a28a930d5e2d5a874cbb517da0ab451b50e5944a289ca548a36a193039c6c44cc3882e0cfc37482c895030a8497382a294df13cc6614a0f941e29bc54041898312383a781d05d21260b847be4b279e520b54781460396622ccc59a8b27165a19843014b2396462cca5b2c313123e08b2537ca1d151256e45374a6395461abc5b24a0fa192298c3578a0f2bca29a2870c7210c81420e5318a8098ab18dc150427584ea28125b6d0831e512da662a8b8f068a2db23c9cb6906861e4a86ec1ff0051436e0df85369c23384477950d997de2f9c2808b32a1a7476c48f4a5b8626296a783c0af1641239e473852e94db3c1c16b8f6094c72a0c53194a914d943264fa8a0513ee52a45034ea1a11a3a840738deca18f0c4cac150ad8e8a1aa2855c8bb176542a659980af146938466c580e71c211fce3f9887486c70d8c1df4c17806235f214cc1dd053207fc1208c16a07b0bcca344b71aba64c44084810b1301099e5b8903d04cd400676d8f231e5a36148008ed2892b125422750a382d2011c8cd508782d2466a841cf0305ae3d62840c45d1e4540a60fe822c9fdb4f1c2124dd5a9ca48cc08483068f7f417c7f68dd5220240a4800911c8a6b0a8c3df82a10e6a1ccc31b810d0a69083631b82a484170d3c840405f970e082c106805f081d42061a28b24a0ff1814422440188020efa83cc9970e821d1c6655069a4f249140be960c9f8f44fc9868fba9d5f2504a838eae9377270c4dd4c839f8e282263bcc7719061a2c65e4ffdaa9a3ff2757ceaf215141361708f4096ef04f418343978e660e5a5b3cb67068a2dda81fc01b29791aae28285031669099e5b8826685cb5384355833b06721944172503d89da14145bf503b8dca24aa5bec6ab29c2468a261cb7d09853f1e51b8349144d2da65c4834516d13abe757963a96fb2df47e382d521a540ce39887350a51250679489411d893fc61ed83e722e530367f8830b06223032816d1a11bca0fa46b850218032389a7d0c0530b263e8280dca47015e2d0a80cc41323d1233e0e288ce9dfb3cc41698efca02f00c46c249338dbe1c2a34ac69525bd027604e8932a023126c34e500b876e2baa7fec3fd036d2be683290630de6417a33bc67723d92b9e1f38de0952b2a5457395b915f1264604a89909fe32adc1868ac69fbf28c45048a370c56289a74fc0a51d3d3f3e14787129f373e6ca4446999e221a647904d6d93e2292c523854d14752c165828d6c856b039c15a4fb189fa257a7d5c09f07a539867308fab07ca0f9c87a4fab9cd20f8c7324e6d9ce639b488283e92201252e23d851a927b252c49e4efb85ae3bea7d2c1bd14013e8e0e281bf13d93e8692685b09f3f19b433a856a975314c48d288bf26d6032c5d44f9b82f2213a7ccc9210175398687290e107d23982226c64d08993e3602192548bf717ec0f14f8b87ae421a7c4c1110591)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253403a8729038e111c1338fba866f2f8c59941c781a24ca440685510ac251720afcbfb097612e4041816f096a071c9ae815f002a0cdc46a93bd020647948fe80b713324ca439486b50cd1235625c84ad02be0cdc04184b5077e47948f991fd0ab2156c3949329272619a61339652866f12e425a932482bf05bc334828502be0a2c4c080f502d2071c18a8211066e2262334c211082a05bc0b48bfb095a12ec25c84b5038e19a407a896f050215442a991fb12b20c549ab91fd1f12146c394833b0e6e13644ea4669882a05bc25c84b505121eb4281d35709a7146c0c544cd921a4492150c21505020a82225d06f229218848a542ab9bc244b474091492182452a14fc4d30a29084625a935700fd07ae22581cc8307427c16b904a82df020c25d941717f60c540b78309096a4d745d18b99163e2e845c987430cca1a1c354886710723204ae6416f82de05a40038eee82df2fec0b7922d0972060c18a8bfb096a12b44e441838972001c0b7815f1302071c18a935d17f603d40b484b527c623b40608045095a35e40c18211221a23fc45b4183800e05c4053818303d6145428d84cd030a1d3c3808fe1055507ae0f58ef283072f445ea8b29137a1d141a5818283d713dc4df416f897612e408184ad075a07ac46a83b71d66071c07e89b702de035c06a91db096a0a7c0ee962f0bce15642a885610cd22aea14fd35d04c62e7c5cb8b9917462c7c5d08b91173626f40df8c810e8e199414f88311032201c53d93470cf6252c1ef83d927ed07ae0e380fd01aa07ac46a9371095a21b428141eb91aa071c07e91db096a247c02581eb03da004c2a88553095a493c99481cd157714540c5491f91aa12b41318503896a0c544e444f98a0613ec27c8b4891ab071c07e80d501a603440818eb323b60edc18e816f223a08c4023933d12ae153c09d891e8aff23547b3457d8afa15fa4eacbbd17aa2f44594888f179d00a60ed806700510d061a09155163d2706b0289c09313262439c49c9973e2e6458f8ba3173639440df8f828147028c1e8497d9392275247fc54f11fd0aae9158f390cfa1c142a7897d0555270655d89c098f71cac39894f3269915de8c6857122a215dc8a745718ade15c247ecc7b10de23f4a4194df0af2448a47ecda11bae368c6ec859311f921be43791048ae315c48a94d699b5a3f4c0298c7a923b247479f4c9d9dd24634a418d7e98f7416c6d694df20c10cde19b9112974f41a49188678923b3cf476e8d8706de3b52437d1031b9a3f941b7902285b337cc6ca82d91b751e3e3c78ff28223044464e8055123a3274986948310de3f124eccdb91d95134626889d88ddf52ec377851696773fc41f09138964f1cac398934d090e1c2a537cf0f10e916be2d7944a94c329847418eb107c63aaa530ca61229e0f948c34a6187d20f9c8a449eb8aea15c42b78fcc822342f47d982d922b902860db8111014127367c4962f022925ee5938ec4929f1a1c5304853974a14045cf4843a0ea0b5c82248019fa20b5c7ee470994de57ac556465783763e9231ad05f21360b5c82445c397862e9c1568a26888b0bd44884021888a005423d80210e961c241d0c85f191500861d085cd0c660084222841307421734235847b096212d43ab9181194a4c440c7402187421734010418fa132063c83743a1888a11ac23d84b1096612d422a8657002a1d5c31986350b86210c19280150eae18d431985c30fb60b040868801129e4d0c0d48d690741195e25a84b3088a11ec1db93890cae050405f819a8caf0edc9c48757252e50dc192931111e20a2c4c68dd4888b214c2228c2d10ad111622288530c6617343ab8801129e12c422a83a187420b3428b8e931f1a02fc12b8fc6888b005442986330b8612cc25a875718ea253c39c87db096211142458fff0c661734192894f002a170c3ab8c750e721f6c32b82c10c121b4c4bd8f8d18f525ee31985cd0eae200463a894f0e7225ec3d68e27050e004492a497b8c66170c2dd8e2a90a71d5c42983b719161c2a429c853017e1d5c1db9297286e214c65284b3082610744bd8313139a1bbc16685170742387a4e6c41d0826214c25a84b3076e25ec1898757252e4e24304824f194a09ac5318a0f1c063b9c0578345167525ee3ab8ca512f611940cd497b891627344bd85170f5a53824e6c757252e4e24304824f0bfa322c9a1826b035236dc4f3496f8086471a429c3b700430ee4259841d002a1d5c6459389252e30b430580212556214c5c09455218e079c0f2896f0d6a0b3424f4853a7124aac6168c8b03364d0c14481a910a6279a010c3b7271218243ab9297286e12cc25a8015064a27342c7887d051651544c68c7b058200824e6c4b509660c941db8757252e4e24a1b8c8b13d60a04a4c945500864d0c4c691c7035206ac4e649eb876e4e24616841d13d608dc28b818a93d70edc9c48c2d191610744f594e1030a214cb0849eb876e4e2461686090eae4a5c645841d0512214c4f596109fff02fc31a814115d503fe00380ff04c52ea60e28ba89bff2d0c61c8349182536de1e08ba314422e5c5cf8745276936a66d68db705ae36a26eec757100136f66de914d05ae42ca6decdbd1bba37fc8c44dbd9b7a37fc16b90d09b7b0b5c6de4dff8d2e40241ec8ffe9bbb37fc1f18df89b7b36fc1f18dbc8aab37942aa8ddc9e97) (ReplayFast.packedGroup 6 0x157c64589b882e34d7450487510c62183451492971446322c51b961f14624f043e8883307824804259851b078628bc26f862f02e23f7c64183e12839033e9ae860f14460d5c2fe8a370a4218cc6458a350e7a1a1422388450dae1b545138a2f030a23144f7812f244e033a223d35d10721074b1a8a3088874d7422188c513dd110e645938908860c24097961f26ba2824304860b002a28c44308a2b1f3e49b2221c75726ba30043dd836113de06a40979027019f4d745048a310c1e288c1ab860d1452033c51b86bd0fa228bc1e09610882f00cc0f14371805e47321a6ca8d16862ce48e78b46867737ac3b542f9a6a212f214cd3a30c3225ca138c0452581084623f812082fb508403440a189660482041c74504e101a603480a10b0901a60508103042202840348075083e072c9ab835f01fa476c39480d101ae020c02388d3235248cc2a8810f2652514c4c34083839602848ed841f01fa475c9ab8313042201a403a817d10da08b42ac855b05324ca4040833901060eb42d742a98a220e7a14cc88b23a9084605080690516466403a923329ca107c9ab8289075a3a7c0e5835f0e52514c0c541159cae0f9c83a41118e720bdc4ae40a180d201d44bb80a10532253403488a1008201d412b95d30242543c0878455244e4d5c2f68110814301a403a8977053201a40208075016a574c090950f0422028410a8281244e0c4c2f6935700ea0484087894d01c252844868c27059a18d408a87be814308b42d280a0853301a413bc07516e1084623f83be822301d416480e129420ecc1d48c27059a0442034c0690422088c4a042718e8e30ea12ecb43158630dc9988c0884230edc03441ff8e9230b481d8270814325340e591ff16c901a60508069128107be2a785531309060e2ce81ee82fb434c116414780ea4d749f640a187460c4c0e58069045a0384050817d23b6359c8eb80fd1116098c0a394d72079051e0a388b682fb028418981cb00d208b40be80f511323e242ad896c82fb072c1af872d26ae489c0508313282201a411681ff25a60eb407a81f500ea226408c9113127a1284224851b02fa0d3479540a180d20a2c18981cb00d208b407a80b7050a0d7c3958729075a163c0c1889922260be4050418383b60a6482c82a9101d05f62459032828f50048668f01029631bc766411b8a72167a034c211008608540ec817d03965044189922726ae0d7c394872d110201a402591a90a9e15442a9925f139a105c0a3894d1836040441384430235051e22a80e10676051c0038182828f01d4041c8d514c501a60e59357244e504402181d904ae0a040348101104e051c12e808308ee1e44166908c8107038423b8791059a37b4041903484bb072c08084a1077e045412e9376822b4d5c0e5835f0e522534080922708aa12841df91f304ba156c4f38447022a0b346de414788aa03840a3905d2c66038423b839d0f220b341b84147a00235a2034c1cb06be1cb444087290e764d5c913845501c203d40a38277075a115407080692226060e4218183100253a46d44277875a35a20a3c453075a03d405a80690a0606c40a382768a07029c03a907908aa4d740708415074619443b9891d0d4e3d7c2818b1b0dea37e23b9c44b0a0637dc37cc6211be9194603a935d09c6279c1e086f91352194454a8b1b153e1f4456b46f980ea1a9e5b487930aca2a4a328c9a9152a14bc4188833100e20149a383ed0be62b6a229c3ad0677115407083a311fa26b46d080571b9d097606980d7136a4ca2034d4e1016a145c24581130fce01a422992130ca20cea0bec211042a072ca08831303960d7c39688810e524d5c913804324c205f48d485510aa6497c4e6851b082e4d5c913807501c209742cf8d69069a300a12ec075000e451c27c86a71e5505f69309357244e076407082810a3611240be859f212e41bc6d98fdb134e52520bec0e1244e4d5c28d84490f7e072c1af8729014e01d435381990df20cfc0be87e7009e247412e8d8a8df32d9c5b485650f251a9e39b8b7d14d9112628d807526ba4fa42248afd273a4eec41544438886577224cc49912b10aae37b86f92141093684c86f521350846951824d03360844126848b073e076422a81031d66476c10a807501c2001c0e594110626489c1af80fd0a56476439480d107460cf4353879109be07943d68a630ee60aac27e87928ee739cc43746ef87ce3762126c21108aa040c10a80e1049a3ba48c683a3193a3bac45280571b3d093608185390422115410a807501c2001c3b981411102072ca08831326ae1bbc53183a3049a1fcc46acdff16d20d3c54947f390de23f43f983e7135a37623b9c1030a72076475991db03ca0a240e5935706be47542958729104e1eb4a2946b186ce01543b941f9851e015c0fc46a7879e062a281d18d0a050aae155918d0a0635dc1f38df68a07520c02a80531ff10846081841f0746140ca108075097a3acc8ed81cb0626475c9ab835f01fa146c3958729093a476419e821104d6300c53184f91e560d14ac845038206105493082890f5a107c28142678d862414a23423b8e3e1a9a108d62f047624920e3d63320b9019603287050d6105be00a858f126501d603a943482bf284c6b84083a2f245dc1b7900280eb2fec25684b9010605bc25a815f075a00549ab821123ca47f40f8851b1af2)) (q (ReplayFast.packedGroup 6 0x121c2c5919b09764f62080c0d502010a76203829d08111dcea7a8eba8ed7060492246538e560bd4329415980ea05940ac8f988e7701d409046738436016231ec007110504e62c981390f4a212c3d191ad0b02001ca85958f2a2109de827873b21aa19cc867876b04ee3e4439d90d5209e001c3b990bf0e1e18f23b9c76b0736433a3b5c2771f22413c39d90d50aea001c85c86d90f4a212ca4490bf0746433a3adc055201d1cee1db90ce8e1f15d47cd46a78aea0c0e02a837084ef1a9c13b90a7209e001c1ac819106b650d40d5872b06063032353c277214e1a9c72e8281209e407c38790d51f1a08647f1828f032250d48b48301131d1c3e13b90a7209e435c31088d906b206441ad943503561cac18195a68d7b50d402c46738c42435a31ec3b11b8109de3398dc121ae3c3445090d50ade09dc85c95290096413c7f186210b26014c3899461051e213480f8775050251ec72e4277a1ae3c3431e83d91cba433c862827706e51ac611192548d4f18f486b46a189923c62339c22121f9198e10d90fc8ca308840be4635800e55f2317cee7128a3ada301d35d017d17ee84e8db514de41f22f6c739070a4dd434645e58c8a4da22e5cefb1e41170696692228b6730b44c545aba24e00222cec5bf0dbe1df22c7d5bf2495161625093748a231cac3ca45038e0e1c143228f8689f34134791449980a60dc2245c57b0bf511261cf870f11fe162c36f44439cfa3d2c79d83dd1e690fd624c81b6869b04244c04033806600bc6b540cd8aa6153c81f94b280434d74010408f819a2d0c04784b915190336047834d1519023e0668b1f08862d1c1fa831b0d224e2c04743f596722c7c2218b47244e2d0c2458b45038603342558b41225e20d43eb808f282206b415381f50616508a047d2271686070c2458b4507ea282c897883710aa050c4189207107a110c0478b490e8223dc4798b37227a181422494a687eb2c7c9138b4307ea508458f448b963e110c5a380cd0ea9117e0e1868505c5110e91384431685114e4bc85c11261023e9138b43163e023c22983f587ea2d1a047cb1f26ae282c9138b4311ee23cc5a28747195620c441b883d240e050c42a845f16721c5c59b913d0c0a48d4a5383f5011d117e9138b4326ae282c65588350f0e04b4185867288a70c7c2dc411d8e7e17cc65c40cd819a047425d8b46823b033425c811c819b2a3491380cc8893023c91a40cd968604740668b46823b11245a140cd819a0472224c34d151a110e1fa8b1e826320dc9f240cd838614b40a085fd02622d149ae860d0886282c59e8b4909f203343a088e7276a2c7c224865907b62062098c7470d3e04c450584ab168232d418488e48263070c3a381410bfa23dc4798cab0cc620c441b883d240e050c42a862d011e2cdc30c88dd1679023e2b781c30a3a0d5c065886b244622fc07780530b26175c016808d0b6621248d6875b011e4f24098879888872d0c0a088f50c1a1824307860b167a2cdc2218b47002e2c7c224c5cb2bb5110e9ae8a0b0e8a4f94985883100d6481c58f8cbb0b9a11249ac434d888601d41a6932316910fd61fa84490a9a2ce438b8453227a505c5054453889223621fac44907ea23645a243f587ea2a3403a834d0fc62d221fac4490a9a070c2248b390e2e2cdc1fa8ea9141617cc53d8b4888930c741898a8d0d5e2ce21fad24b106e050c0e180cb01de01b445f8b3910aa20c44039207106a208c3a292350c0a529c1f083f5052a16ac0fa81fb06fa1ecc5a087fb1329110e4628b44869b282c27e8741038a4aa441b885511922cdc2f9861d0a5a0d342db872112be1bc484c851b0cc212cc5a3434d8a5a0504a71871717f62ce4546834d0ea61abc5a3434d97f61c5c1ad93a1063e07d41a6411d89662cfa078c0750142072c4948015023a14b407880a103960c2403a935d0366034406980d501ae209c4ab810f06be4d5c613873b0e521d4c19e83250f0a272c30188e508422f7208ec0f12c06072c08e954117cd047603a80f101420c2434f832526ba2f943a1869f00ea2ab40e5811d1252543c597810b021e031406a80d7139606ec5d78b8917b20d5c09794750d42238c0bb87b517bd040603a8059020103c691380f087ef0fdc3a395e887ef2f943a18be681e34d5c4a540a181420104023828b008e01040788263088600ec8ed81cb1d6614ac08191d717462e445cb8075154a2c7c0dd935d17421d0c184841f173e13fcab788e52c260e0c5cd8b9327f211ac9c840f1888601040e5803b01fa03148ed8eb30a56475c02383092c5e21b42f2935d007601048eb801114fa179c024802b00ea03845d18aa517422e445cb87430c0a4eb45cf924b26a650c4418812d100e227407883f6888700ec034c0752842205403440a180ea02820fcd4210cf601a20b8c59503f104ae8a1913307ba44fa08bc3e32ca1033e9ae80cf02e228d2067d35d022e28ac06784a11459045e08b812b06123002095c11726ba587c5188c8b0cca43c45128687215a219c41c965d09c61df46124117a6ba27bc31983a3082628a408b935d2c3e033c09582af144504ae9ae8a3109ee1d149238831100e20d440d8a2d112a2fd49a38443078e4fe421389752862117c09580310d61110e51289a12c25033e9ae80cf088628da067c1710de2033c9c4417182e21d44223c6310c12) (q (ReplayFast.packedGroup 6 0x3af40218378874b25bc2a78551123a083a12dc25b000e3b9a12dc8ed1e5a3cbcac0882d12e500a6014886904b636145ae8f2884b721a4014886f1e463af4797857904ae0384794825b1e5a57b41d2425b90de3c8c434825700523af47978f29050a03840a58f2507b25144793402990de3c8c0708f2f11da3cb477386210052096c6c24029805201d402c8651282d00a601488ed1e590e961d28f2486df0864938402990de3c8c43480e11e5e00544ba8d85202e256c70380b7016a0a047738edb18de0dbc1ec8f251da63c9c79480290caa0fe490480f501f604fc2934975a8fa505a12dc25b12e73c941d18f2892b73cbc43783e71e4521a677380e11e5e00540428d851e5221a475e886f1e460f641f38f271c0e026c0218c5d130204fc4ad8f2d024e505a4adc0311e5e15e43108c6f12b63c9432a8ed290d303847948f2f0af60e8c79280550c7920ae1d68f22824f088c0934827a32e0ac2334c2db059e3ae2123c247048a3832204cecd1d6e188476541eb86ae41fa069c1e9032a0a2a048c1ad01a6010c04881d9104e06d40d989dd0d8e487c91740d380861ac40ec882701a603cc06b80f5036605f48e381f10a9e154499483bf233e0e6425081eb10d219a2048c1ad06b2247c0ec8043104e043407980f501a206b40be9597238e153c048807505e247f4192872b08111e663cc882a92db423c2c890768aeb15ec2ba909c912b0efc8ba934e8c1f183c712408d811a22524aec58d2329254634390ac92031924a22482f8e0a1c1c45446f7a5564e221efc169042107ee36389b2812700f4049408181023cfa071c96f0511020637b9217105e565c040910505ae42dc14487d700ea5392040c6f7220a166c8a789011d0a0f7c89d80a512a2379479f8047242e154c417907301ce0b5c85b80cd0102255c7fb82eb009e164c0fd80e30f65254637b90fc87bf1bdc4808e851e7e52841ef46f79e7e1bdc48fc16910291bde79f82211bca41cc88291530ca21f5c74280e729421bdc8a5475b876e1b4a2cdc951258622846c682231f1a38540f886b1001e3bdc07386b90f5a3d5c1f894511e8a1d6c76b891f0b351d6ea80951f0eb525661db909092a3088c7c68289024d25161db8e92927b4d7403a8aae92673a5c9214925819e28ca48fc3b727c1247695b91fa922f0fe48fd48f3808623ca484c0210849119623285b09087210c82d4089810a022237bc39f0dee592247bc53909921452360d2430bce4c0c36048f38502502a476c3b71e5121be1d68f2886cf0d9c48445d9833e20cc90085d8852b181414a423b8e2a08ea1f0c8ed07b20f841a68e83075a21ba1a6c8ed07b223cc1a680411e790d3647683d911e63cf447683d911e645041a688f691e723dc479857b008a0eb423b83b5073a37bc8ac80551eaa241e0ac879f1fad23f605d81e9017d23de47683d907ba23da479c8ed07b20f7447988f7a2ee0eb48a448f391da0f841ec88f31f5a3a0c8a08043069a3cf2479c3ad06563ef2476c8f31d3223b459d48f58a7e4d02479d16511da44e41f1916d1e9a1e56020834d91e61e54085834d293123ce020815891db0eb48b24147828e01d49ae93ee91ab1214090486f90de3a8a048c10101211dae00a876a8ab7156c46a46538e6a194a2b8c5730ae1195e0df865691c70da46cb48dd94b608ca0e8c0f503a118de00a863691ab154c4a848a7a44e229a469caa500ea288245bc1a1032d22967bb808f015e288204fc3d3013e0f3244ec1dd285a518c4e248838592255a05cc02b0172359a387c70f1f7a15cc7d4470f8aea16048a045b1a89e13242b08fc908a2559c089415b9eb216c47a08f6707c63d8429c83b91b1e0e8c7a3870f1ece16c47a0815b1df21d7e018862118de3db431a45b1875a3d620adc15b1b1e3d9c77c85b11c2e220c7b2863321823d1c1f3875e91073d9c2d88e1707660f9c7a045b1913a16c41d78f588b633d9c2d888831ea122762d88f511ece532c441c3d91e8116c62d88ecf00864d748d945b19eb216c4387c3b71ec916c677c800702b616c46c7415b877a1c3c7a3889d02b51c3e1de90ca82b7056c7678f41077a3d9430e8ef90d9300dc2ba8007120d18d62b98dfd297d16c630e870f07463d1a1b8c055005e0dc40f18883272a1c3c0e087a30e8651d4829415b9df20ef47b2815b028216c47b393890c6916c610b815b007a16c47b988a5010a1b22452cf511c2e0f6c45245b1842e3b641108ef902b605041de8f651dc20a8c1478ef9000e23649d78bf882b73be40ad82171db23d9c1de8f650b2615bc31085b110921edc8d6800b1dc20a0470b83e7114b3d641d88f4082b73d9c02c8075286a4b440e488c5244e056c0f885511e820f641f18f591ea23e547b0489d876218ca3afc39b1e8101c62c98053005e53343d191ad03f61e9442587a90eea15d491e80711f4e12643a1875e912b0154a2c838e90df0f848b2484d82b21e7a155cba5049b2be4155824c908b0f8c7c5483d86222672415d04320ca0b4c828480197f60b24a7287fb862639bc4cf47f3a4ce32b23f3c47b0f3d1f5e98887bf82d250d23ccd041059e0b7413b4205867e081437480808bdb1cac39887350bd91e5623d811e8f234aec12a469581ee03cc7b4440996ee0c1c05b8eb2867306a40d98916840b0ce437682c10ad6081434a4407808e) (ReplayFast.packedGroup 6 0x3462194c27d1a620e243ae88490b224744699427d891201820b1c389047a33620abc06119be055c2448cea82af33c41d18ced02c63334018823d0ffa1ddc0ab814928e1055e678832900c233c467c83e319ea0e8c6768163199a08f43fc87630a7215e466f848102ae33cc13e84bd27f2000c67283b18c86041c21e427d8a421a7c4584163877233c20abccf10a7201843248cf907b233bc3dc84c928e6007c28980d7892e1c1c0e7406181ae0eb403040f78176055c0b1892080c303dc13e845900c21f5c07b827d0762342213ec06101ee09f46758d331a5e0f74695837319fd0ec61f18d0c81f30ee466d406181ee03e403a80f704fa01846758cff16e2035a09fc0750f99018603a827d00c20ec4232845d08b604fc67a8d5300821f32232c03101ae01841f183a31a7208f484281868763343413e8cf9008201d41d887cd1aad0ec6935806081f3035c1d8845901f210fa22cc27d19f20f8c67a443f99ae0f8c66d43b181ae09f467580f919a10e2e1db8d3081ef0e2c06b80f70f2a33fa1c5c0f701ae1e5407b80d707720e2a1c7c3a31a010e2e030838b21de035c1c784651a0d0e3e68683d91a050e2e0188cce81ef09f467580f719bd0ca61db8cf681ef09f407b8ce104fa464403040f784fa03dc679827d19d2018422d90e30ec61fbc13e82dd05ae339c67288a1021a33dc43a88eb199903de13e832901ee33ba194c27d19d211c406b851f0a3a132435090af220e08dc67182e519ca1934194853f191903de13e83d919f1035e1c5806101ae34b407b84851a0903de93080f681af018406b80f79a220b8469340d7871609f46788d4f00c203dc669803101ae43bc6a340d780860f6469f809b099202ec90480d723c903de1c78d0480ef0f6469f809b0c2a03cc07b8b57022601da1c7c27d19e202143eb438b9a9e35241c583e31a590e2e6828d49076201841d9847f1a960e3c1c58d46871f14848718813076a46f4669839d071e34da1d8c06108aa116422e8d471a5a34141c5d2ef0aa6494c256847284fb0e2c6a783e71a5a0fa46a483b3076a0cac6a58cd31a220e7413e916f1a6d0ebe291851d171210fc64c438b87160eb41db83a3077234cc6948d3119a2430468c427d84fa56021c5c3b107460ebc03083db006a0f9c6a18d3b0716115422e88f71ab90ec61db83e71ac10ebe030803521de0f9c6ab43a78f76146a1cdc3b919a10e2e0c39085071104fe22e8d0880c3359409f8d5100c20e9c66e40619aa204fc1cd8d3500c20f9c67d40619aa204fc1c58d45073634d41d88d1503b201821c5c13f1aa20f641cd8d34827f34f409f8cdd0772354209fc3b11a2a07642ac8cfb07160f6409f8d448717148c290805507161d744248d511a6a0ebc6b1859128c234722accd5107ce34d41d78d63218234721d8c3b11a3908f6291852104790ec66a886c91a6a0ec42bd8559074634f23c5c00703c51b261d8802f0af61e2c3d186c903c51e2e6a883af1ac6148c3ae94bf073634f21d8ccdd076233ec1da83e71a690ec66a8878b076234d23c5cd5101f20f646a2809b25e6056a364c0071a39156600380370a46148402a81e32a620e2a1ccc6210d9104fe04d8d51008601848e48cdc80c335441f18d5f0086026c05d80e101f61e2c69e83f9122e13442ac898100c204fc1cc478b8062148c29080552bc60e2a2e8c5830d86174237cc3e122f91bb65d5838717561bb45fd8ad08ddb2eac62c922718ae1bb48138c5b2bca2d32376c3130d5e3102362cdf70df236ca320c73f10f517f6a8c8cb08b5f0d0c5d84447800e17d432043a1a97e0154af141af87422314556935d146206bc3a79027088e30421d0c603173e24b41d0886d26e649b20d7cb2f125a409c2fe8289051607c436281af1782518c1a185ae835f588c0d782c105ea162c3ed89108bfb2cbc8138309268606a40e080e1029224b4a4c95d304b60d0c5e0931f2c462a1c0d786ed248a2ebc32984e30cb208d404c80cb122217f4306860b1c4e2f247cf872f17a2109c2308817103a481c403878b052e2fd445a814e8d8b2314157935d263e2cbc3628bc092c719641cf495b8a0206fc9e0920315dd15d698b864c86e33adc7758ef51afe15d41b849398696096a48ec539213123b600895169123418c446ce4510df0f9c82d40dfa8d6037c446463985ae056a129c7e725e5093e0dd90ec81b3094c127899b0022007c06c863890570044415486986863ed2423c37f009920ae00f91008d031a0444846c58686096c988927d0515111e3628446900319943e745bda86e16f237ec5cd286d16f63a585bd0c610afe00982bf133d1ba695686fc85db21b4176808e8cab0eb4838409d813a3152293d4a91715101e3248962859f05a43e64247842a03348e34181923e437c0c090ff059e4a9ca3c80470b16076432595070406000a0c0d0ff21be06041674205808e20020c0d2a70c96000c20381812ac61a449a6922e8303192ca8392a728f2011c2c581d903020814a724203908e080c12342cf859e42c21d2c10d1271045e08b916707ae45e214ed3e10bce0a7212dcf2910563ca412d83b91b09002e3db91ad00150b0e00a856b04aa1ba4161425b84b63af4797857900523b9c4768f2d07ce188470383d919223c9c76d85271f9e3b4ca2a82150749149e79783e71c0e0f64793809b04b6)))) (q (q (ReplayFast.packedGroup 6 0x13045c944d58e9e4c8cb1187392742409c17d832489a3039425380071442489c5cf861d1f961d0c268808f02ea065a268c3270681129e0e5835900ea01640709227000e4d5c25391d7014e023c5d18b9f11a6214c2b244a7861201d491380e5000e58045d18b9f03864d5c0038ba501ca1874330833b1f621c7c2b140e5a44e001c07284a7174a2e7c5d088c5154a4d7451084c3829a023a253c007174223640038ba1002a05044f1938881cb001c5d088c501ca0c9446c40e5800e023c0038ba1118a2a949ae8a210eae00540a084a7174a130c1848445172a0d049c480e5025e2e6c34d885f0e71130e00388d91741129eb2d8007174223145528ba32bca5652222c4452c4511ce44c94a1098511c6317944904f91196170886488bb1d4c9b144598bba1d04374444fa2f21bd48bd443f8e0a1c1c39c443d88f2008221bc1bb0622053a21ac4131bb9106e43581f51b310fd68dd907286fb113c1be91d887cb20bca5a43dd808e04921edc4dd0f6a52d437343d7896a0162114c17d04510eee46c86c70b924d7407b87510c62183445e841d075a12cc61683ba87ab08545c343bb8a36110a1d8c5e11c190ebe06b8a3a874b292c51d80d7148d03de02080f7262104ae0178d86822f045c095439b800e3dba1c7c80f0f210e2e0ac8aea871322a4107434d802a1f6a0f5c28d08361ffa001c00303d50ce6001879a81cb000c07241a78006069a194c0030ed10c6e0018840861f3adc01b8ee884fb3b9c8c28eb6847b42445ad906a84073ba477683d91ded06961db8940833b016c1d68e4c82c710946d2415784be16ca079c0f3045a024411840fba1023cc206bc74513e2070c096830f0d0e035c41a853309c603ec526814f29e21e0c32c87d50e1a575462940fba782023a06bc1c30b2d01de34f852d1ad901860308077000e0c4c510407780ee05240308455000e56849ab81210cf6548c0ad407780c2001c03b807506262a9203bc31513e10186184800700ee0c2400380d700c221840968a3b08424d5c6074061800e291c604800726ba30d4030831f186d035e00380d7148e01d456140d7800e0c7455b84fb0612001c4f8935d158a1d1c457883510c60c7c5638687206d01de4698b9f159e2e4a030c743100100d675186211d4900162c18968800700140018d04800b00d403084810e761f5a001c003071e00d402087d700ea03ec07a89288007000c0028d1b00ee355c1dc8cd5047a1d7442495f5076e3552002c00501ae01dc0ce8cd1047a34cc3ae88491a3257d41c540d780ee0ee40ab80d700c211a432480350cfa1b0c0b18cd90ffa00c43bb94710292342c020944282af035c03084690c9215cc2c883890eba21240ab419d877201da0abceb50cf9035e030846900ee035c0308583006a35841a683e30b62356206bc0610aa211a43248077006a035c0ab8d43013647b48fd84d707fa0fd468680fb25e5055e01a83d71aba1e5468640d780ee00d41ec83e301ae35043ca8d0281af0e243ae88490fd61ff43bb859100c2162c2348077006a1c940ce81a50e3616c4689803718fe0ee421f923d194251c203bc005000600d46968d4700ee15446a783d91a7e0f8ca278d4880ef000c6a380051a5a035c00a803500ee353a06bc0610006351c2348649000a34b41c18035077e1b0ca268d4f07b234fc1f1809b1a92132406b947281f311f41c040038006001603083ad08fa055a001c00500c233fc24080051a5a109c1c180350f2a000c1d88813237a08f41cd400380c2147c290851d1a3e000c086950927f203e4a1684b9196d055e030803510a235242c485451a9e0f7469f40f9806a37ec01a80612a5a33fa002c00508ae115407c8203076103e60ab80f904fa08f43ae859110923434a308cfc84fb00d4020827d0f2a54bc691427d806a018469083a51a9103e601a80f9008209f43ca952f1a4109f60308d591a46160c47740f981f234120abc27d02ae00d401c81670772466c690427d806a334c667879519ad055e1dc8d04800b00143f5875d02ad001628f8521040610dc21a80050a920dea101c813237a055e1c48157047a058c1db8cd282af0ee41de8d4a81f30edc685403582ae09f41f38d0d04fa055c01a83db07ce350a046d49f07a100d619c8061065200d41fc8693040609f40ab83e71a76355c69283b1102646f411e80f8806b018434983290406055c13e803506ca148c290851d0f5a0c6c1d789b107ce0ee41db8d3b1aae349468b8d6119b6041c04643af8a720ca218dc3a30651080e194815700c2148428e80032a12080c18d86932a5e00441d783f9082210549fc8a79015e2de21d7c4d107a21eb4999431b80c20ca40019509040654bc008831b0c96494ca2083bb0e4a148c0ce81a50e36147425584ad094a328c5798ca1075d0eee03080030c960ca4a8482032a5e004418d92530d3604341fd84ab09aa1d3c33d433984fa055c1f383e51ab90c6e28f85210a3a50b41dd83f908220f52101c48100c1077ea84864b0006077c2c592a728f2011c660833927b20c6c101924487ab4fe465b43bb80c2148c28f85210a3a0f5464f8c9b094e4dd2194c15704fa0f9c6a7427d84fa33fc1d68d0504fb018419481570746018413e84891a5109f6030827d06531224696427d865209f421e83bb19a110f613e802d00aa08f43fe877728de) (ReplayFast.packedGroup 6 0x2ad40e8c6af17e1070e2dd89d6822715d422840d9a626044a06bd35d284230ea052c05d063a0c4c18f830900c2001c0528a6301b2035c5258c3709862b1a06bc00702de298c06b8ab71812070c2c782e30c421c7c22c895f068a138c2748bff192e301a06bc00714c6018406b800704b9035e343800701ae4f9493a90ac82df30d447d8c3a81b3001c5318661158e001c61b80611496585c04740b9a7220ee470840a580ba1d3c05280b90402087410a816f00ba0c7c189831d0172050410e938900c207443a780a529763a7402e82150ce60874100814112560184146888b24860924aa480d91ace4334a00857f13d6039c31086231c01092600a85511016235428c955e81731d3c0a093a0814b050402e831d063e4ea43a7831300c24e8410e8673042a07440a0874f06be06b4152805d274208040308015017e147c05c8011049602941648f9f07021dba05cc05d02821d3c9d0820106be06ac0d48061002a0a341248f9f0242384c70a8e01017218846d342498e9e1544370937504921ce43be8b2708de211c2d342719b364c346f241d1800e0e9200bc5d3002d01860a0805d11024bac04291d725a6035496381d1051a038415887c70f4a1f2c3f88007011e23cc13892c10056018410e832a80c3017400382330cde01840f1837b1d7d0cae02e88f322390bb6396964e859f2da43c98a930aca0d0c1a78af084f748b4a778650849f04b434382bb2c5a093a130d5230809094e02e803a847b001c01d41df84ae392c13141db8b22178a087c10f07b9059e2c5896e807700ec0b3847f1ddd059e01d82cf1ddd00ee01d81671e0500ee01d8eef03b6077c8478aeb1142505c3eb41db921a3bba0b3ceef0912247c0b386c3123e0bb20b3d06b0076423c0ef81da80773bbc0b3803b102a424a01dc167076a41ac11e8f7d007609ec76f423d80b2088482a82d30a42411a01dc03b075641dc1de896d211e0ed483583651efa076c2858663210e1d748d68fd9208e4244a8094d30c7e0f6419541db84c2076c1ba8eef047a059c23d869504a509861ba8aea83b70dd4575826106ea3bbc8478f7d06c6076c1df43639b62160482a8fd91f7221d422a8041120d09866d8805300aa3f6483b81db84661f045c3806703b63bbc1ba91f9047a2bac23d809b00820dcc4ab813d07161b2c83d93b90979077e77781df04c205a409082cf88f608f20efc5a9077e41ac777804703be424c22d908b059e1254823909305a641520efc04708aa076495389010b16077c29f85ed2116247c00f801b021604244cf84570462515c8468363221e1c1c9498165121d0d8e33f867b0c8e12ac270838484c33bbc2d483bf20aa36c483588751f723f642d280670fd620440ec80470a46424ca3c89010b16120484581df0bda411c21c843b091a12fc29f801f0212221c130836304860f4a29fc4810249148e16e905c8a433bbc08681672465147e05780b1011d1476090808c8a271abc64244dd8cf60ba226dc6891955136616e815a899b505c0c8817321b90caea2f85c4849354e4a2486df04910bb6813867a842300dc60b41598242096a07cc28b00ba0bb2060c08b076a040a045c3b501161eec060832b018246dc0608015008a136c26680f908ce2bdc2a9815928aa1ad20acc045292e114207cc3ad0182011407c821102b2213405d4211875a030402280f908fe08447a944cd89b6022c1d9823313061364045804501f213341d68f53073e0b3226dc72901160d6a108c015008a51544e2839f161d05661cf82108183022c02283ad1836030405a8378818301140e580c08117489c0ac84770a364d5c045415981164d5c1d68159008a03e4045817d00ea0e744a6817108ce1f34108d1351ea505c626e84db0e66026c940880c82b3489c1d6808b26ae022c02280f902fa2c3c28b81591ea5022e02280f9073a00541089227065613442c683ad042a260c64891a904ae0e7c8db80bb28aa271404582cd22ae458c81a908d22f205c4801432b808a0cac47e421183e213420acc04502b2084226bc2e102b5135617d8f8889a3011447e42ab873e017415544cfa2321bcc88a41718baa05c201ec039007a0a2a260ce0f1e6e0f9c7ab44a78c420f82236c517191611b21a0d0c121f5023678b808d075a3c42046cf1f09820d047b58f1d011a1fb44258f171dca57d425344c1876e3c5a253c3a31e250d061dc8f1685df20acaa9428f800e539c147854a811b15e41bd82ef08aa056c1a08f1107ce0f641f18e051e2a3c6c78b809b099e2e041d183850a720ee47898d83076e3c7477286210ebe18d44c583f101190bbe32c82ef06830eb478b42ef88aa3c44533869907ce0f647028f150b623c5a072c12102b50176003959500ba001c072965b17250396003805d29b62a943a9814105d639e41778b9b0d1e1ce407286e509a1039602e94db000e0bac5528e79094e2e740728747011e0d04275955085df001c072805d29b62a940e1812d0d1613043ec82eb1cf229cc1778b950572588c268c08f08422e92260c74725a9129e02e84a70d760642253c00700ba1d4c0a091df139e2e545d280072b72023a174c66702b50176072861d094e430c0a0800709a22e5402e8ba50dca135202ec00701ca129c9138b9f0c3a3f2c174805d2bfa023a174c007094e28849138b9f038a039430e8fcb05d2)) (q (ReplayFast.packedGroup 6 0x48040944023a44e536c01484f317a619940fb8bdb09e228cc0de8be507ee13ec299846f106a0c3440d8bbb08c2008c2138429261e2f820fbc4a909e228cc0de84f317a62f9427d81f717da12bc01483f70a66199441a88630e9e0724011836117760c247e141f797ca07dc257802883ef13cc5e9834f09f613c451981bd0a6620cc90081f689e712cc27984b5155d13ce27984a117b513ce64784b117ca0fdc47244f1a8324d5c5f6893d16620bc4af280288273188409c900689db37c407380348997369414340d98a7614f439c84cb01b11296050908688571b7c215434d88f20d32251d3e111250d3633d85250cf60b0633e86490c8e489c397877c80cb11e403241c3918a0edc160848f050a07a4145875b002a1734192875706be215c0d495df03861d62160c75b0b9a1ac42c38f8d00220edc24785c90b9a231463a8289064a1d5c1af885703521824aef834d05824a7a247c3b30b9a01749ae80bf20150ade25382b6886f420c55582ad18f90ec6310835d800e00720cfd31b04820ec20aac10d0f7e53b2041c083096e0092041c0252bce020a06bd20313d1020e61a808f033e14140aa8ac503760074524851f0a6220cc41b9201028647d2012c08f033e055456281bb01ae30ac61d8025186a020c9f9402598760554562819f01ae30ac342808f037604bc60e848f029e10a43c48c3110ce50140128c3c833f0554562819f2b4a0c4461d419f984612c461a808f09fe035c6158155158a04bca564155811e12d461180751492035c615851f097230d40aa8c3d09da10644ad8c31115a30520aac075149206f425a8c2301ae30d427d8531106a218c0e4802306ba536c63b83091876199485640d78c2e035c18884ab1875035e25081490a3a035c18f8ba081af12840a4851d011e129461a8c23037630ec04186650f2e302c1898ba0803b0554047805d037e00745248075158a067c06b83130e8a02146058f4f02f9067e279801d833e2b1425a801c833f13fc02e8387033e052407081bf00ba30ec8b08835086e0c4c2cb8c0a886f409c1a78c3c833f007421b812f1856128c21b819f0292038461d9161106648049e14437829203842788c3b22c220d43c3843689e312cc00ec05d070e308c02e8c3b010613c418e8313158a302c332801c89e350d427844f3a82e2922278cc3b158a0c4428e44ed88aa14b428d445788ae3bf2089d3e916b1036606c8112870b06f4057838489d3173495585bc87870c44014433987860ce43558b290a122f5a1e1c339096213c219cc4e3067203144dd4339867213cc28284e3018a12c45e7433987862ca42768b2d0672009459743c3867212c4597433989c6270c062c6e30ef9017e02f808f173e06fc02e84e3018a288419c86e3114a0f0c076936b0342032c5cb8c95172218643a2874700522e8435b9388878706fc9954339818a28840478b9f00ba2e94190c34f0e8222dc9ea40c5a6ae2e945cf935d1742023c02e834f237d017e28b805f26ae288202fc51501c2145c0478b9d173e06fc27188a509d21c5438e87450e8e00a45d0867100be550c41d405f82ee01741e083c3172e18341908b9300be031419c812d29b62a92062c0c501961fdc5c844e9973e2e7427184d582ee22120e1c2c1128e070a267c08b077d130e0be80f088eb40b423a44bf899e446a24ac3bb0c6511d66bb8ae71bed11be9fa92750a65119631c8ee688b318e412d445188ca3e5a0eec01508a1005e0ee801686cf193c26a4207801e081a049c2210125074e0e9836688af13642e5445389b231aa224c02f0f1504ae01b812a857f007c15f436f8b0e0dba080c1cb0201111e2b3855a821f11d40874445800e02b40de91f483b30764224443ba18e08ca1a8c5830a050c86190845280cb0194a234337a1fa1af2059c51f149602cc50e40298052489c5f3402980522e8c296833721b22fbc599835117d64d7451a88cf27820684459883286a30cdc5f78b3300522e8c1a8805d237d00a6599833717de00a45e2843b17d61b5c1a481bf087110ee5998029178a05d419b8bef06921d049ae8197146900a6222843b01e200a221dd31f08762ac419b8bef1666585c51a4029866e2fbc599834f0051111698f8445282e28d2222cbb3166622ec46c8bea88772ecc5998075146a22ec4628bea866f4d5c51a843b088a2e8c19b8beb16664c7c8554445966613fc19b8beb16664d5c56f8a3488772f14296833726ae28d4599817507ee21da19bc8c50a5a111c19b88d906122ccc0df89350a6210ec419920108a22ac419285af088a2f12228cc2d0cda297221dcab116662f549ae81bf0875111e46c830915624d7459981bf0dc61df42878bd5087742a4202443989fa586a0c6c83510661e1c900814f033e0632202c4fb10c2176429843dd91e2092444143af86a206fc28085f5088e1c84957438b875a00ea060c3ad01810e162f986408703021430a415d812e05721b1cff30c4e44aa1a2ca19170a23245a74115822a4282195d4bf20e1097612e82868493011c124425d8f5a062a050c04701420926020828a8143010402480a100ba0c7498c804725fe1d3c12440a18142409c023805d0f7601240208249a23a252c43f40a180ba0c7c47080a1244e0292050d22700ba0c4c18f80a102df092c003816f0492575a125c0070db9092600383af055a) (q (ReplayFast.packedGroup 6 0x45042b7914281b7008c146803b01b63ea408090df0e2e06445fd95a681b70a34159409d81320a348a080db0076001c8a19407013a008c0b082811f52060410d8ff30b265184424884f235a1eac8e294cc8303036c0b082811f5202648a0803b280e450c2b7828d1bbe00bc3114161a28200ec06d8099280e008c04e91430ade0a341428101844208546ef87131fe5027606d809902c23ea413290de813301ec04e809911ba0eac03d409d8076501c8a180992282040406d809d063a088410a831f0626377c7f9800b205e0a0473f80e714062a1453286af244e29fa005cd7b00161f1204ed0df21fe0b748a281811e6d0266168803a80f700ec04c81b50132087c1128905020201ec01d8e35000a451433090e9204e52ec04e8eae844b536c25981211e6d087e46c821d8d9e070a09bc0210819026697281372256036c01d821d21be0884113821b063a450ca038fa922821c3c7f994891092213c79b800b0f560924817950d1cfe026447890ff12ae2054465421d843a0c2409b807b020200ec87f838706b60d6486e872b0356590416d8fa8843b021c09bd12b1bbe015410e87b30eea04da10ec3bf0b9a087411190df043200ec1b182eb17f6133210ecfa9077e43fc00282e1228906d631982d0813b228479b407b80f602740da83bf24fa3cda0dac09d066d05861409168813b01ec9f0828d2256036c01d8007013a08641128ff30bc2377ca6987b123561f240b0828123f613720b0c03b1cfe039c1584137820200ec79b87d728f639fa04ed12b051a01ec8a0859100760efc10b8ff329a646b44249461228501ee895803b000e3ea40da833f029201ec8a086a7010e377a03dc1b51f520a34895803b000e08a403d90df043a089c7f98ddf00a61f9203dcfa9036a08a419f807b02920b7c895803b000e0c2404e83031bbd027600a80db0072087c4158137013a058479b433f836a3ea4146912b0076450c2bd833f21be0dbc33982271fe64504a03862486df44ac6ef83bf089208743d183951fe50cfe7d4826585b643fa0dac36f21be099402c81b5077d099619f8265067e00ec01183bd280d0dbe06d828d225600ec7d490fd1bbe450c2bd84490f4646b4a6987a5109657d48a0931f0da61b3c8a080051fe649c4ac2892e867f377c8a1912b00763ea42bd84490f521dd402a802f23710b7e9f084cb01b5040616f8fa900ea4d74070803b000e072c19f80590202377c4a680232286501c778878e867f0b7ca0b8305a6ae02140be81f922d6001444d917485bf0214081941701224792168d4070045036e06d8304845315ec8a140db81b600ec02e821d21be08640dacfa9000a0b7c8a240db807601740a080071fe60c1419f8fa904520a3415381ad036a036c04e8005044e48546ef8053005e28442ca83a9225502767d4803b21be3cdc050809d05a242c2114c03b00ba0c1419f90f70076017418285cd067e08a418f8313063a489c0b74229810a00141144305860a450a19fc5cd1e6e51e403b43058076450431983b084b30c7c189831d14c50276086809d12ad094602e831f03ed01de22e858706de049c8d4933d06b60d640b9801100261cac39481a903560c1403b94c104b2094203bc33f058a115a012c0252bae092c03b82ad156a15345f8441b9e4618e477f40e381c60a1214ec3a90539103609084b886a30fcc0c1434d81ba16aa133cf3323a63b520b8c1710a0d0196383922a800b1b0c1db83a9002a489c206847900ca4f841a68b0b0a2a1c1438384c90dd6244c002860d0a16099a032c065069b10342c186c306990196206835123f622f42b0806486a30edc206841b0f5a005414484a306a213f60a0803a8947103423c86c326e9106e9138b0b081b0ecc1db851910fe1b0c1d484fd00761034a36841a881b4f8425180e9081a06cc952867b28da47aa27ec5190a3a1b0c94d434589fa14241a2451d87660edc43f8857086a22f408b4519802a146442f89de8a330ecc1db86c30b061d3c28c85d1204a21fc2cc8117139e19da28cc0150b061672285c0e90075141e2839208883747ec08b42bf8f5a069e212811682cb4adc1094159a5260594388412fa9b612dc0cc849502b212ac097812109e61d1c0cc81a706120c7c4728bcc834f0e1c04681990616596c5db412f82420664279850b011a0c2c5e88c710e2e1bb43f98605083604845b981990a1602345e8830b18e21c5c37680cb06ae1a44653812f0f86069c0ba8177191232a415f85cf1262521ca1690270a35142e18f8bd08a0b138c5434159a9b6142c53b850502b1142e0138a2a8a0b0d3c50a44f389e6008a281c4ff11cd13ce1c38cb109e632cc9139027264632b41898b010d5e31ca279c3870de22fec2fe84f18cf6039226ed1330bb63fca149cea70526388a25ccc9302b512be8648e0e89531bc426e449f869e096a24ac6571f46268a247c28b091d11be2c88e488853033c8fd819a87eb1d5c80c41f780ba0294189816e8253098407240cf893e21141fa40b9a44e1b1c36785b309661b3c24a91350c66033c28d80b880472cc42798bd3244e2f9427d8023155e04a4b2d8bbb0616584a094c02309e604845578029191e02341848b3109e62f4c9138be509f6008c55784f11466070429980af0319008e59884f317a613c451981bd29b600a40118bc309722f9427d85331066) (ReplayFast.packedGroup 6 0x201c96d82b0809f013ca0b80f3010a007407a82d101b6505c0348085003a09ec081404f809e15ec07e81e101e601a4042801d26ba038407a803b00c237c41d8863d00aa23748ac404f803a03c47ab8069009d03f600e8069282e0214168825281eb01a400e825281bf448c07a9103222e0f9c06f8e7481eb0eb488b40df803a448c1f0809b25e6096a060c77300f902de02186b08133058425f4053843e18ca01ac03500a63a9a01ac035022d014e7528053077a3a8c07f80b7006a388c1cc803a80a708f40028ea31aea00d471180c10d4e3a2c01a83a9013100d606080b706ea014c7518573007603d407e8d7500620efc31980351f4238bc10a80671cc604e40fe813d01be569c25684e0827b03d407e8d7500a63a8c06080b7006215cc01d80351f4238bc10a8190827303f46ba80531d46030405b8375006215cc01d8633006a3e84717887f1d260efc0c1945701be12cc25b869105bd037e07a80fd1aea014c75180c1016e0dd40188573007600d47d08e2f042a398c43f812901be3a9a094c47900ca179207ec3ab007602dc0298375006e03d404382211cc6085c01d805301824b9401a95a71632409c1808e2102d503d6094805381ea383c73180b706ea0014753805308aa0af447482d306fa3962029c8e9016e0ef46ba8031018238bc0299211077a02dc0028ea71aea00c40c340c1816e0dd470780c108f621fa060c0fd0182383c48f8ea72146396416b8e70825300ec31980350045045ea098e2281ff0eac74540fd9c46026400294131d4d026604c8ea281eb228470740c181823a9c73180df85ba39c2060c149102a383a05bce7f018202dc711890d1c1d030670784891cfd02de73f80b702aa383a05bc1e1052502660c08ea481271e7c06f407d84b619a4046403789760efc01b808500b201f40498190806f12ec259800701321a7c05b915b22fa00dc7df40b7877e021400380c10c42151c42787ab0db202dc32e40c1a8ee02de7188f551d8a3d0c01bc03703b502d6813921f051206b414282a5008654cc616409183ca079c0fe819e80eb3c1420d4069803a021407880b500d202446ca4069810a02d40788069003a078403a8d892b1a0b62034c01d007602d4042935d000a37c401180691b1102d6060807501ea02d405b9293003a02144a680f1022e0ea400e8170816f03c405b813e816b03d405a801d0182038412b80fd242a0ea476295ed1e8503f600280f5816a0304042801d01ea0c1411940f5803a030403d80f3007602d4815866f04ae0384a8880f5010a1b643d387c9104e0efa07ac139200902d60788085012302d405b801d23ca02441bc40f3a6ba03cc0114069a82e021403440f3818203c4042801d282e0b441df91ff23ca0c141ea80f281e3021400e810281a343844af404f80ea25da00ec3ad083e02149ae81cb076e0bc402780d101e24d5c07a8007003a505c0be81f928da1154138827b01fa4ca40af401d809e03d4003935d003a4d5c042841f076e034407882f10bf218840a385f3062209646e440f5a6ae4d74042841f076e013c06880f105e20eb46d78db507c617e40a38db3062248ac0be8daa81e3008c02e83390d8a36d42fb805e81a3013c1db81cb075a01d49ae80e101a203d45b89417259e03c402e935702520cec839909d02f641f2078d357010a0344027941704f60edc116831302fa0eb4337841505e2107c9ae80e102a651b491591fb0852367405282130c7903460688085027a130ca0b40d1874603c40e5808501fa034475991db0a56013c1d6841f027a05f402e805b03360f4402f855103da03fa09ec1cb010a03f417883ad083e4d5ca368b0b2652062a094c455009e02149ae81f900ba0cec77b40f1810a0eb41db81cb01fa034475991db0a56013c178807501c229ec3b783d1079e51b42bb80f108aa2bfc0038128809f013ca0b40f181e23ba479f8f3d1e66430470440f1a90601547a283e71c150356018837a8147399c5ba8b050c4209ba027d357010a013c0fc845505e205f4a36841504ae0edc1d680e1074611e448f8429014619bc0f4825d01aa0f4405b812b03c64c343d385550f923f5c15b80550296457a051c3ad05e24d5c042804f02fa10540fc847908d21574189841f00ea162c051818b04e6029c49f8719174e0b3a027c41526ae095c17883b7075a02149ae80230672013c33d946d08aa11a423c844b261a03549df8011016e476c4c340d5875a07a41e88d9c809f01d41788339064a10540e58085002a0d7c39580d501fa02dc05a813d009e0e8c4e082f308e5013e00a82f10396021420a80d501fa02dc03a835f0e5602d4192813d0e5a4d5c2068455075a0edc2bb80f126ba008c070828112de4b4c2a7855123f60e8c4e08247041e013c19f83031b52520c421433f87c23d8a181c62101021164a6f8dbe81ab4d5c1d6841f0366035406880f505121eb457d818a85bf14544e7851a85a300140be42b3800e17dc4a9404d84920132139c679088e0b32051d46d02a60f3405182728427013c10942b197ea16d465d414b81023ebc0a5913084cb0f84ac5411f823e510c89b84bc845307c4113c08b051508962b78761091506d65c18814830300ec319828b076105864a4844e82031b9c4aa40dba05600ea04ed3350e7101ee03d83a9013318cc01d94070132450404e8e7f01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b34a6d8931096604bc9c8815b0cce12dc25581b3185a227c0ff8459089a01d20d9cab3166a2fa45dc886083630ecc0c880b900460f7c1d693ca817317243a881b1286e02e436841b18d8e23620b3c4c9220e1584aa695791f5607cc3f3412b876e0a72088d5812672089204ec0d3017d00f6108812b1d7d00ae015803d008624fc169876a807b00ac3728005007211cc22782d3056202fc01e85c7050a02741168413067a38f40d9816702221c1c3a6840f057d059e372833d036208b414287352b9e02f44518b5e813b00e401580bf0b8e0b4c04e898d0046573c271894704ae11cc01e80f7056219640538309114e487c99192272c1a06e46cc802907ee059c1b983630b1e1594310826b265a2c820b3c0050cb20c241998370813b0ac40158a87114e10fc17a960c805700ac05f82b129ea0b4c00280390e9e487c99181ab013a0c7c18981670086240c10a81e70176026c0fe87350b0a0ccc203849c83fb07f439885e9067d07f61af873882cf034c0f482850f2208b204ec167298e07a414282ed013900ae25681fd017e0ac4002921f035a24ec15080d3050a553c116829b04020c0c0158497139e2942015c0bf244e07f490f81ab127606b4150800501a608b42278285053600e4015843f16be0afa015d227243e06b4150800501a608b43a7828505361914239802b089e0c7c15894f501ee00e43989011112a09f433780d313b2096c14682091d7e090e16a8efe8413082431182d50c423c2a104cec11d9a1d7c6be41fd817e0ac4a7a80390d3642d40a281fd0412059c25692270e9e47dc90f80b503d2113c0d6824305360c0c21f89cf057e42ec49382f90011103e1c8840e88273e4c81e43e387c63b2216ccb61171a149c5b540858a7203ca037c4cf08261074037843d0a3501c66bf8ed100e23bd2037c469012e0b6423680f2802b0054042406d802a01ba027c04f00d90e9602783a4812300540484093809e024a080c015020111ce02788fc804b013c0124251809e0942234c04f272d0d16027834483ef013c0fb4457809e125215fc04f057d04be027812e886f013c21b40d9809e0362215c0150855058e02781628497013c125416f809e05ba059c04f0165113e02784d081ef013c07b43db802a0f6a225c04f2035034e02780d28893013c4524447809e183a04fc015013d10960278908883f00542f6441b809e1f5a20ac04f1fd90f560278656879f013c2e143c7809e253a1ccc04f0a6d01e600a8078872f013c86e4395809e1c2213ac04f04e90df602790e486f3013c5074373809e242a1b7c04f21d10d8e027958686bf00541cb433f802a3e72182c04f1f450c0e00a8f9e8603013c71a42f1802a14a2175c04f06e50b7600a866a85b3013c8db417f802a05fa169c04f28a90b46027861a857b005430942b7809e57aa158c04f29310a9600a88288527005434640bb809e02ea05fc04f017d09ee02789fa84e7013c5014271809e2882137c04f145909b60278a2284d7013c5044267809e290212fc04f149909760278a4684a7013c4f84247809e292a11ec04f1479087e0278a708427013c513420f809e27da0fcc04f141907b60278a3883bb013c52741db809e29620e6c04f14a5072e0278a3e835f013c4fc41a7809e281a0cfc04f142906560278a2a830f013c53b4183809e297a0c0c04f14e905f60278a6a82f7013c5184171809e27ba0b5c04f1489058602789f282bb013c52b4157809e290a0aac04f1401052e02789fc828f013c4fa413f809e281209ec04f146d04e60278a68822f013c5444105809e286a081c04f13d903fe0278a1881fb013c52a40f5809e287a079c04f084903c60278a8281df013c4ff40e18962036e02781a681134ff426f40858ea221f2037c5b909d101b6125866117f9007600e8dcd075a374a034c0472a5d007600e86ef1add007603480df1ba600746c98dd91b5a022c6e6839900d900766ec801d1ba2374c1ec83ad1b9900760218dd3003a46ca036c3a31b9d01a61db8dd280c307844364017a04e055c01c8015000a0abc0309343244e06a4645898b05160a243be860d0c1618240ee858b002e15ac9ec86491c721cba030c06102ae00141578039131621b42c591a9002229f4135406182ae1b1c0ab80050e963294462803926ba0054030922706260e944c5860b0c123e7c090851f1c0501864628aa518220bac0ab874b000a406465282af06124d740148b91172e45cc029860726ba28840e08919122a10740308b9f00de01b43a2924b06724ed4ab58069106100e604280050071021612f80398b66180c01c92e513162e0430586fd10e64d74a2a949919164a843a59297010a00547cf85150112079c0f2887d0c9201e2044d35d01a607a414285572afe0954a9d93028073022c3a59019252e4d7406d803928aa0654894815d0111036e06d874b0c064a5c136898b185a162c07140db81de4d74053808509c61d2c3019297203218cc20e83bb005251543ca83a304ae19bc070812b03c61e8c3ae88d9268623142d981af087a06a464584bd22c2196406d8515039a0e24246883504ce109c40d8f8f0bbd03be3198b811315038604286330f2a3b0a06dd35d0c3a2ea44924085873e573c002898a80d30f1c1ab9207103e32ec2da8627116a506c3d98329020a1d92030c1c101de1dec3bc8787240e) (ReplayFast.packedGroup 6 0x52fc1d087fd016205e2032c8f92971014e00a805300da41cc22a806f00b6066c29c80f307f63bdc0b3909508b64284032803880df106c77b4053a0e601ac029801520e60e8c1db85fb07e203cc48e8539108a066c04d8043017501b6839805395d6010c17391f8807319142f2826f1981008614f872e802b00e4010801500a6251200ac633075a00e40108015032a016a01cc435118a1eb401c8021050e01b471382c9002a017401084491c0501b6010848f271100e600a87ad007226aa029c3b3299500e6144802180420ee431983bd0043236410e8015055e02e446c8633074610d40458039271201bc3048428802f199431c8276802b236400b92e5002a0eec01c85cd19160084021926105a60b9c20e80890dee033a010cde9002a106c01c92e50b9a10d41d180bf089e01bc14287ad0885005e00a808b11b208a400b88d925ca00541dd8039086a0084a368428802f4b9400a83bb11c100562e682af25ca0eb421a801500da1eb42e693891c4e0a24008801711b246a42c5802100a501b66f485cd2712408421d4015802a016a029c0152542498428d8113031d005647087550c1a1d4414180151d2a2384061806d0abe1d5430482dd05864a84269401591c21d44141869f058637a497280530b9a1874191817f0d8e15c49bf80150c7612cc15f83a30a8e238c424815f06ee1d740e581ed297e048c7198e9b078a074a091c2c31bd2057c470869f0c3a014c2a388490eba52fc2c887510506173400a863b0eaa18242af945f04ca38ec0fe81230edd09961e283d903a638b20f6ce891cf60f6474841cb80a61874073802d138e40343b68ffa82ff23843aa860d0ea23a5414140898a36145c010817f0111014e2e6861d11b210d402992e50dfa07b41918751077612cc16182bf05d208840e58a6104ca3a1c3d6879f1c263d8c1f38ff51bc60ad481842e980a607b416192e5077610d42e682870f5a099215fd2e5077646620f6c5cd0dee4b9421a85cd213a072c9c488bd07c1072e729909d07ce1952029c6030396014c2e683ad04c9072e2e682af086a1eb415f808f0782014c20e88d905d202bc22581ed0396005c3e8825885d31734729814127110b9e04d80ba85870eb497242bf8b9a35ca08fc19106b61cac08f42b99b8e0a741d68dc285434adc05c429d9b960a7404682eb07b2371214ec37516090a6e30885e8836f55347fe936f036d013634081e506fe013214bc6850922068c0e1428380ba1734652426f849e1d2425984b715c1093e3638190849303cc9cd42418d124aa211dcf0704d908a623b843c844b115425442118c320d32032c6bf00c908260a4845681d303a405c41bb8ad2136a0c6c1bb0319081e0df840483ff404439c41fd803e0b0a0f9c30d049d071e5fd805c837b06fc0de825c8387585445f40fb81f63caa0d9c3fb080104de44281a111cd048e124812281c74f2c01d405981720174071823f00b2071c02e80e300b20a0405c823f026e070c0d980a12a1e0c549d841b380ba02e4071823f041606cc011805905023cbc31081a501bd06ce05c81b3055d071e15894f483873aec44480a1040e255a0d9c75b0171016605c80590da6016402e80b901c608fc03a81fd03662414a8383bd095d06ce01180e300b2017405c823f0416071a02cc3b700ba02e4071823f046a082c15c8195004607f40d981f30046017405c80e3047e082c03a802900b22f040e18b2480b301d401480e3046a017405c823f0cc201641fb820b05721b5c19887dd10e21bfc25a913483fb017405c823f046a05ec135813d09ea084a0d9c0e3032a017405c823f0046082c0d941f3966a38dc5f441b381be007431080e71ced065615780b882a302ec021828481c702e402e80e30aa6053698f8a812a3a45a209bc0b900ba004400f8137238e154c98f82ca826f02e402e8241050902e602e80b9118a05341ee81b3032a4e2430483f5002e07cc03a81371c420a0c7638442826f005c09b414d832a02e40d993890c1201749a181ab03521d5c03a8c11286e322c1838151071102e6913836300ea07f41b9814d00460ab430283f703660c24003826b03fe04f490f81a907324d4ca1888e5106a20c40d1826f0fa6481c05c825b06860f3c92294bb24a22a1c11a865908f20ae49ec829705ce15b4a8840b980ea06cc19280a10172543c4e541ff83fa0dcc913836300ea579418041fda44e01d41808195029a4c8c1b7802306c60ab4135834f0387037c3109314832b01d40e18301032a4c8c1b7922703660c240a6802306c60ab4afe826a832b070c9138075060206cc2d48309029a008c1b183f706e60e54156826b13a62f2c0ca84a104dd070e0d98075038507ce114805c836705340d982ad11b2008a0d9c0750052489c46c943503660d8c13595e506e506ce813813c82a30064169929e829b01d40149227175e07cc011814d286a4c8c1848b2106de4f041a793150a0220e431081b2829b01d40149227175e07cc13683730622492c41a88330f0e480459081fd029a05441b780e72c4621a41e741fda44e2ebc136805d00ea00a40f98373249620d43c38311038a2c841ee814d02a20dbc12d80e70686063428283ce83e7231400b8aa7176a579459041b38cc2219c43c823b248106c637881210cf60ba40c040b981421f3203ac1b103220c2405c86cf0d8e)) (q (ReplayFast.packedGroup 6 0x27442f28705115210fc32c87df050a409c184891f05ee4964058837081b30bec4c24063849e4dd4061843f0e0e553438288a90a1a150478c83cd036e018c17e8164818700541fd80c3046d033e00a891f000a0c2432c80f307f20dc2061c50d01e5019633781e30f4646b4986822d221236bc7ea849900ca0db2022c38b008a00ba05bc28b016e18bc71f816900ee048205bc1c7016e02ee91380b0816f3e14050845280ef12c400a809500ee02c401780b7010617cc00a802f04b20cea05bc0bf016e3dc403b80b100760e8c00a836500ee02c405b8095005e030c01d80bb024e15dc2fc8455019e010478486610cb60dec3f585f70bde0f9c4f287a108de394a067c47b033502ee00a80f307e201dc05880b7005e11542be80bb13c2098c70e812b07720e8c1bd940307361fac3ae94bf00df3bac0378f7a8187005418f833a817703dc31740b780ee028e058838a80ef02dc02e807700962dfc7ae40778966005405b805d017601dc05140bba23a3d72051c0b7017e00542bb805d06ba071c003845501760ec406184c107720e8c7978f3f09b20a7473480e70145030e23d8e61040a303205dc0df1cce298406184d8816f38fc3cc91212b2e081497a40b1802a071c128409584de0aa48138095002a071c0fb4095a04e0e7c05f8095297602c404780b70686147c11e40b788ee2242058c02f10da09fc025886e812f00540478083115e112a04ace571c8a0b5c1708e031c82386ca7292f50632565a040d1210b3602dc022cee907ce380a020c62f071641d401780b10229005e00582848023005c020801300161d3c0088c2d113252ec4914011802e0044020807918f61d3c0e7804508f2110a03cc6e30a1e1df200bc4730017002c0218017277e0a04169876b01020ac420d896f0aa60b2c03c4017a44e005c005808103ce00ec00a804305ce02ec04a80f3082a225c15e4081a44e0054040800b04de0ac406780e9008602ec04a82e70829020600582b1019e02e4021828105ce005c04b8080819f002c00b8281008608341528c2c810309bc0f380810c6e225c340408181d20204336842a812f010c173801708360e4c045801509620922040c9db0bd231e2005c00b0966005a005c0d900160c4c04b400b81b6033c04580d9002e11541408043014e04ec04b86b1042a088406f801d010217cc005801529c2489c0918bfb086e0b641a389928017005409d80cf002e115404580db01b2025c10a8221003a010c35880df010217cc140922701c2002c7f58fe507b21d7c7f483f91fcd002e34b800b204504ee04b80db019e022c06c801708aa010c35882150442037c00e80810c422fec00a92270276331a040c0810d2e3fba09cc2ad027104ee00a8b1b0a26332a08fc0150829038600a80f3241201ec6f386f90d2e26ba06dc0cf0116036400b8281070e038404bc0430176033c14080d902460e1c074835b0e52489c173808b002a025c04a811f0012279c06d411f802a025420a40e1824603a402180bb012e0ac41898cc3244e2fec05380e109c60b3a070c015008602ec17380e120ae0e8c4c840cf8116033a08dc5390075033e021841b019d044e00a8b170be62c4a06cc08b01b2005c140896f1f1a153c05c92b7022612c407d411389420f5c4b840fb802a03ca06cc043083607c4067c2e7040502c602183d905ce422203cc4651dc5005e03c80170b160a0402180bb05ce025c058826f058102c600a9261244e146c05882a101b501e602182e701b2257491380170b160a0402180cf002a146c28a88f50e0a03cc15882d300f20a6ca438649057a0bc206cc95d26ed02d61cf8c2d0225005e00a8281002e02d406c84f3014e03ec1268187244e32bc0e180cb17ae048c37640fb802e442c06cc043073e30b4288895d05ce4ddc29c82de816b005c1408043083602d41cf8c2d0a22257415880bb041a0b7c00a87010236415c06c40b5a4c2106c00b910b0b3d005e05a8387029a106c140811f016a04ec913841b24c2146c39b80fb05ca2df400b8b68829b0e7c6168511244e0b7a09dc13b04de04ec0918015033213cc376902729760ab4189817d033e06040f981828277005427981230dda0ab40cf849f030d048e540821522d102d608f8281017201d454080b50819047e5fd80b9050225bc2a7855315020534948813b0e5a390a089c51105bd02c61c3867b0e9e0762023c04700750226a1a811e808f02242c380470d62106c1d483b3000a21fc749847b00d2048c9078113043202c2091c0150766022420d8e930b0e048c05c807524e20bba091c3b30112106c023887f1d2611ec091821905de11ec034841b1cb5048e2c386b1075200149f080b90b7e10ac1d341138172173c1d48025802a071c00387bb1cbe0092061c1c7252502c63608534811300ec20d83b310fe11ec14581c7024101be03783b508363a3a037c41b006501b60f08451066a018616a8276806700cc17080611c8900ce0198061871600ec0178bf30f461d7401783e70336016c6d7403380c200cc017857b1ad6395c0028e5303c600ec1d68e47105a0e8c724405b802a14e41d180f320ce0fc41db832a80a700bc1f3805b02ce393a017c02f1b6a0ed477b841b15d600bc1dc8db4805f3bdc017890d00a500be1c580151f0200bc4ac909d00de39540cd8aeb0a720e8c079907d07e2) (q (ReplayFast.packedGroup 6 0x489c0aa83d5243a20cc90080032cbe094a001c00300ae069c081922707aa03940c78155243a20c440380c501de09bc90f81ad0076005c78c80c102c203a49838009035d03060629227002e3c64001810307aa03940c78155243a20c441280ef263e102c10792bf035d000e02b81a7244e055413780c1027e05c4001820f030e2a1a001d22701f6040c1ea80e5031e055490e8831104a20e43a380c501de0d4c36d93db0782052c18d80030c3e058410883e082e3015c0d3826f027e489c0aa8103018a03bc0b88187111e083a0c3c057034e489c0aa80c1030b11e4a5d417180ae069c0728103150e447c1a1820e80af063c91381550206039406286f10be60ebc28b862b04a6356c10780c1263e015c0b840c1818a03bc13d80c1034e1b540c7873f020605dc18281d48183489c13780c102a9039606280ef020613ac0724171818a03bc36a818f0e8e040c46f88310636052c259813e82971a14250814a818b0314072d22702a903160b88103018a069c1a7818f070e04fc3308290818b489c0aa807904f609bc060c021027d015e30281608043199422a869f09e2051c01084e309ca031454d40218cca1154072869f08aa19940a387450a5e20d440d846308c2109c0c3837510c607d429680fb020604840a88a9103fa110c010876f0e5e1ae4383851500ae0ac40c293d101820a6454741fd87f22c1a0c3c0e502423d4c7ab803907b23d220a3c7450cca115434f81bf09f604840ad8819028e0dd422a867b02423d4c01c939a828f14b407d874509f6115434f86650242056c33d81bf10320d946408833240220dc0a1883510c607d4afc814710361184213852d030e07f40ff871712722a920ffd183263e2aa20c3c187150e00e448d41fd83fa3f040b841fd9f82231c55481bb154d051e0df814715ba057c4688445156e090498f8aca83eb0c344a841bd8dae0d2421c41b389c6258a0cfc2ad0c0a1f0c42c886b0c5a07d42d48141804a08c2067c0af0a0502761c3807481270da404383c910061fd43b387eb0f3a10c41bd408788661fac1bd842f085a216a02fc45500bd01ee208809280af002c05f4017802e0a22025c1ed098e012c1858c6d16c5012e41e8b14806f010c0414025866e012c1da83b9013a0eac1de803500f600ec749887f028200dc72583e700ae3d6c10b8fb705462dbc01281fd08f21a8a02bc03b28ee01ec01a83e722b615cc7498e4b207200dc43f8043082e4c343d1845500ae401c10d91690049015e8d687b700ae0a3a025c087013a0ee41da83bd051600ec43f807b25264f2c025409d817e002c04e409f862246c2025c04b0016080c01d404b86ea1302021c0cf04ae010ca3c804b000e00bc20d81bd033e11ec0d94043800e00bc12d8269013e010c12b808b259223cc003901307b24052023c3b7008d077e10a8780837b001c0354077890201da0cfc1bd000e067c7b8845b00a601aa0cfc007033d06f60038e57000e09fc832404b84ae012a0d9c5f70419067e701827f1dcd066e1c58aea819f095c05f886c81670b6c12d409f800e011204dc815012a048204bc00b245901ae1c5819a80bf056c112819f00c500fe2f9802e807300fc002803910a20e041df8707013e00e4287824f0702026c17592270e0a087421f864503fe126c35984bc8073001404f850f049e4dd43839227007e1c1432c80cf07a2088401c84fd087e1914149858900d61a0c2718279006a020c05980970e8620d41c888630d3a1aa402f8309214a0bec1d5822e80d7138c72581df29c2023c01a81bd0166025c41a8833077e1e1c900806b1a1e57e402f8087157100e693080392a0a06ca110c24f0e0e1c1401f809f0a1e033c14582210071033e00f94b111da53d401a8f57019e25ea110c3f301d200ea067d26107ce01ea04fcf19013e033c144409f849e027c9ba8483090e00fc05f84c0813f489c04f86750a29027e913803f0e0a1c1c28a866d0606168404f40cf8136033a00ac01505b1013e00a804e843b00541a84219802a0d12097c015025d083600a84f2804700540114205802a0ec2101c01506b9020e00a808282c700540b141fd802a092a0b7c01502dd029600a80a483ef00541fb41ed802a0e5a0e9c01512fd072e00a8904836f00544cb40bd802a02f20cfc0152a31065600a9218831f00541394187802a2bb20c1c01515ad060600a8af482ff005458c417d802a2e120bcc0151625041600a810482cb0054584415f802a2b8a0a8c015153d053600a8c6481fb005407e413b802a32f2095c01518bd049e00a8b50824700545864115802a3122079c0151989039e00a8b7a81c300545c640db802a2e2a06cc0151635034e00a8cbe818700546634085802a319a031c015199500fe29c808500c6030c05f800510da017c115822d016200fc74740c3802a14e4079806327460214061843f05160a141588e3d0ca6409a042c015010a034c127847911fd034e2c587070186191463c83cb0a7254da031c0c3087e31ec03140cf82a20a22031c0c3087e018c17b902680c7005406187070e0a22a4127806301e60fe406d89d10bca2624067893301a60a2c169802b2a4d033e00a806301e60fe40618705049e1c1c4c484ad087e1914454937507fa036c06c85e52a9a0d9ca24960d2ace4d6c43683b9204e07dc06740d981b238f206dc24f0e0e) (ReplayFast.packedGroup 6 0x7340958385169d018e034804715b6027c0318ad915aa1eec1898084813f12dc56a95b9151d01a6913806915aa09bc0314085808e0c74a548aca80af026c02b8085004e027c6348c63008e2d543dd831303e6313204fc057010a009c04d8047244e31840218bf71f82311c00b82bb169e08d462983430fc20cba013c047096e009c631408580ae0524031809f008e009c042409f8292027c031c05b00c6024a04fc26f00ae026c04f8833240212cc3768b5509f616ba04fccab03b5015e04f8047041202945a7838700ad029604d809f014a06f41c281cc814b04acadc8126813f026c05284b7029a1cf404f40a5813612dc052815d070a2d4a052c73f0136027e02387bb06120c4c33094a903ba2d2c0e086ad28ea310a04dc09b18a2489c02d8c4e81370e1c023409380ae31a2048c06300d31f8c023406380b605343a38ad9008e3f0480e8c4a80b7015c031806900b62b6a034c06900ae018c0e28047249620d403583130b2e3132035c3110065018e035804700c60c4401983130086074203bc043011d018e3a7804725fe018c035c745008e005c3f1823500d62a3c0a386ed00f22b4c46f88310fba01dc5668089830a2a1a03bc34325c501ae02387e31f82263c034808900d61bb464084fb00ed02263578b4a80d701e40238fc1038a01ac08a8c45195613ac03bc0af031901ae3a2812d0f2e06cc46b406980ae011c0ae81db03f206fc03488351f821f8c0ee8597000501a607e874321b5015e02b815d01fa17cc98a81f880c7010c55a405780ae2d4c0318127008e01a441a883310c62174035862100ee2fec547807b8cc21bec04f407780d220dc42a852d043101ae0e28069106e21542968661043220d443181270e821a9438f85f312bd01a6655812680c700fc093405b97f6011a02bc1c5008e1774419885d00ae016c5fd961715b1016e2f985010e05015e023814d2bca2fec0c1405580862fda027cc63069e2d3a025c89923b20022023c047244e2eba023c26d01722c8402383211769011e0239323154d011e59080470dda01e45d684eb096600a411d8564808f09b40118747164213ec05c823b026d00ce006808c803f0a34a31400d808e007c00681c7013601740218083014200cc48f8313063e012c027917f02de150c258807a8097003400f805d0066489c052401f803e00340508473051500ce02b801f80b612c4019800d003e011c0a081730171007e006805b08f611fc20d887f07460154019846b003e12cc25a804b00c63982033c1b703a63322031c063061a0c44001902710122b9406c8091055a2b6a031d02700c6045c58e82ad06160f0c6348091190d012e47888e90836009405086f100ce01a403584c70786024498f804a80d71bc401283110cc2000cb108b11285a1e140f38201020101a6a7282c9014202e43fd81ec80cf1bc415c806900ce19843798e2904e9015603b805a8067016c03b800d00b611ec23f841b031602840b4846b059223c40198017113a5312019c06b00b611ec23f841b10fe007c0198425031621fc1fd80dd27464bb410a820b1cd9014e02a866100a501ae258805ba7221eec012800d00b64e440b980b9008e08c202dd39100b60034050808880d343ac87c83411cd5019e87390f31cca430487a405b91d2106c012800d01420e8c1ce80670b4a21fc749839d07464a4c0928a170806056200fc4810b16107c087841b001a028429f801f0216016c1ed92ef0316073c1e986bf26e9016e2408069001a028448f858b083e14fc084801b000a0094953823128f20f9444381b5007210fc00b88ab01790156079813b11ca05fa029c20d01b2030c25088e501a50036006841b00d500ce48f839e801b046c20d819b08f600cc9308069083600940178047033a269407d81670746075c1f8836b0126269c0298daf1c8e016c8369067005a1ff48de8643020e164402a800d107e02a405585eb0209014e023802f0066106c04989a708f601a44d281d7004a014c1f386431ad639242c88055297e0e343ae85eb2915024e83883e71ca500ce017802500760eb43ca80331ef20f9c70d408787162dd2008c011017d01ce2e08caa80af00941194051a9c2179c980403180e6014402a8490801324dc003c4d704b5000601b80432c3a14b4001851f017e00d401880010be617c42fb8ac9011e2b0445d84ff115e2ad4419880504de2b1c00483c107d6001c25080211579001e1ba80fb07f20fc425e84550a1e3a3401283b708ea3aac78780d4800300c42968003017e147c01a80fb026a00040478ab509fe22bc22380dd106620141f683c1023d00060018ae90a5a00d407d8a9b00ae138c61984f70dc62a5c3f48aa100020eb474240018a5a000c01a80fb00ae13dc1ba917107f23a440988007038a1d1c0a1885501da03ac31480010b5a168a02bc003026a2a3c460800707e207143a3928d0566353427788e7106a20cc39186010bfe068c06380c90002208c40283ef07da15cc1e0809307fe0e0c1c88493153100c6001851f038a1d1c2739547106220cc41b8825100a050c42a8057011e230446180070bee0acc6a687af01da0fbc2b980310e4218042ff81a1018e032404384c480af000c28f84e70e8e1352004c5f70a5a000c05f851f006a03ec0e283ff04220e0c1c884a7052e2afa001c18f02060314077817701ca)))) (q (q (ReplayFast.packedGroup 6 0x8a007c89900c248ac007406d896a0002034ce9f0edd00fe0a08000806f00fc01b806f28e21dc43ae91c301f500261468008805b0a340164047851a011a032c28d017101361468412804f0134013406383d6009a003c007081101860038ebe80bb4e8c013405b851a03a2028c28d28c9012e38b802680930a9c013403f800e3dfa01ec0071d6d00de0038d908067001c7ba4023847e009a00ec28d04a9003e00383e31d99001e00681e1001e001c03e400f800e078400e800f000a003444c400f800e07844ec80df123e003a00ec01d244e001c0f08023123e01b411380b080470784113803e803b012407b8043000e00940f0827d0f1a00cc00e803d006e1b6401187a5261a188442584550222151c378931c80930784145800d007f001c0f0827d006e0814011403785aa096a011c0071e1500760038025003a0b546c0400f800e0b840304007801e006c003808b001e001c0f080230b121224a81848301f1008e011800f801e001c1d981e1004a08cc1169199244e028a011c043000e0ecc0f0802305160124a9784850555003e0458007806e001c002891f0c9600fc000800f00ba012c0668422801f00fc0008037000e247c325800f004a4c7c35982c6807f003c01b800703c20014012902928924c7c48f8659061202ec0f08025008600ec1d18370800f0034003402383c2135c31780df1e5e1884011401ba86a0002007c1e1001e02e400d8005007d006e00780b9006e078400d8009001a012e021802503c218bc32c80711dd1006e00780b9003600140f0803f801a18ba00dc00d0086003c05c8037004a078401e862f00ca544c00d953a801f00dc01281e1007e1154004822d000a003c08684a5232600bc05b888c801f0784012822d000a0c4c025400988aa046417981ef2a060024086952f001e104a01fc00d007e010c002930d09f100fe0f08025007a010c01b822d0cde259c0f187a5261a212c7748f331e7e57d479e4037801a02cc04640338486096a008c00507662284040400180c60004008922700a200cc01b802900461cfc1cc88351066218c42e8023067217cc03d4037856e008c03a8753062e1a4422e86d10966196489a85f301a100ce0198075004600fc0284033806600dc0088b228067018c02d80510002489c15b80330045018e01b9227165d016e01b807680a3004401b8b34809f4c7c0134037802200dc0278bc70686004401b804f178e05d4913813d00462fa43a38196809f004401b9227027a010c5d2802317d24c7c45d8026806f489c00082b7006e010c027805d06422e7a027c0230e7e17cc9138001056e00dc5818027070a4c7cb0b8bc0806f008c2f9817b075e18ac138821300674c7c01380b91199004600880bf089201740068e0280230044000826f078600a491381f7001a096c01994bb094200041e18029244e07dc01b8343165e23945954037977e50cc5e0403384b6489c15b865908f251d454384a116560d0c5df40118022000413783c3244e1d3c0908ae100660c948c594c7028a0a2c20382f9000a038c0114011800209bc1e18029244e07dc3a782b7014e004457080330cb200aca3a8bd91656081c5e6403192d6009a000c023244e2ab43a380011516010c552931f155205d443b80028003009c91380470002010c5cf804304e2008c45d808e800300b43f18047000100b6023800129b6011c01b8047244e00b40278043011e09744108026805b011c018802700b6010c1938027008e071c02880cb038a32ac0e180732c323aa441885d71d5a00b490387bd29220a52028c4ad096a099c0ab8051011e10640b5405b808625844b281bb04bd00c60138605095a011c0e3922706ae016c3a3806300d2010c6178961187e259412f86850196071465581c300e658644188239005a0c6c018832d02660ca2034cc190ad2087a031c027244e011c02d8605038e01a40218063047901a625a8043011e25f49e081bf01ad016e30284ad096a010c047897d184230e461b8c131852197c39f8726809f010c61c4047808e2fec02740579172067a027d227004e02e40118605009e015c02d826b166a018e0e285b680b7489c0278057004e02e40df80230c0a016c45d802280b716dc09e4057804e05ec0118be910422cba027d323008f489c0138047155a008c00188bb1515011e01380030196489c0238fc1243e005c0dc81ad046a013c1569223005e1f0c41c877f01da0fa4057928d1539013e13780270006032c0bc817f02be05443a28021019e13fc0cc80e9255201e44188f190246201c98383550302103c0b24047809e05e406c8003060a17744199201008e0542027c003055a00bc08985f311762a8a013d227004d011e0578509069e064a013c047070e009c02d8068804f011c0958057009e009c03180690fc652ec3a18ad50cb22d3c3e78c4700ab0c4c035404f80aa021437681cd008e2fec027838715aa0c4c03481c111b6311a042c089010a02fc5fb81cd169e02b41a58e76811302145fb85f70255021602b8089169e011c1c3806917f62b540278313188e4cc4631404f808e015c5fd8ad5070e01a41888017048a409c1ac835b169e013c63181a90e52414424f833d014223c44ab406998c2024404940638126318a02bc09b00ae018ca6d805700d20214049c05b01250216023809b00ae018c98c806918c6) (q (ReplayFast.packedGroup 5 0x57f4210801280b7010c003800b06160232012c0450e7e015c37882ad004a00ba022c04300890166035800880a707044668044806f0c3c01b4005800a02c2028c00503bd013e0028094809b00140e34049800a0e92023c00504b101160028082807f00145c74039800a098201ac00526e500c6002808e805700145314029800a3942013c00518190096002819480470014138401f800a2e9200ec00504bd006e0028ab68033001461c4017800a2af200ac0051809004e0028ac680230014123400f800a307a005c005181100260028c36800f2b0c002c007000a003400a808d000e1b3c00380050012228411192550022072c0328013009e0b2c1db8b6c8013003400380050349001e0068025000e002401f81490392250c02383610e5a0122004c007204e0024119800b03ce0794007801703220d641ad867b02a651b4710922f035206ac394872d05fe0cf44ee80272222006400e400f801e005626c825a801f001c04640098036001e0078015003e019418f805b000e08540f380090cf61d3c2f24009a44e019418f831d00121d3c385835f09790026032831f063a008c156802a800f003c00a801f244e005c032831f0516001c106802926ea19ec012808b00a208b40049622805302d4011401f808a00f200ac00f002a007c913809d005208540f380350e9e487c0ec8031035230b403180390c921cba01ac01f001e0054014821500ba0c4c18e809d244e002c012804f0cf6008c1bc80fb09d900a60278001013a002c0128315264601fc0148c930416376c1be402b82b60b440d88116803f007c01a800f063a0c7c145867b244e00ac25e4035803e0a2c189804f11320ac4162402380be083200fc015001e0004913932300fe016444c4015802a013c189804508e10056007803d03e2005425b826f025e1b1c70c4015806a003c33d8c930081003e007800b002a008c1378017009a014c032805b042a0c4c030801f02521df200fc6e50e0a007c0c540618e9e52ec4958068806b4c8c0004023802a003c0058455061212d425984b10942013400082150626079c0168053002e008c91595391d3e062a011c20900460ab413a83c7006a1abc1718138806b03fc24f80f08047008c01a849f00cd014e007804580160112026c4b1002a003c005806d042a01740b18016806b014c0ad4015802a11f423b839e802b003c0f8831f06260c740058025071607ec23383ad08ee12c400a942d031202641668ea101e9005601a837909da02bc00a402381c2039c06d845f02f9003e012806d045a0c7c189828b044e0b4c158801703d2008c44c800f243e588c33a866d035a0e3a011c2c5009a) (ReplayFast.packedGroup 3 0x11400a8007195620d43c38005007607141898309001a00f40a783a300a23bac45a8ed0800f0114021801506260e1c00780070032002400581c10e8604b43438ca1007e1e5c012c659009d00560228043070e003c00a874700ae012c813802a802b010c02c8006801f010c378800d004a0c24002831f0626009c016805100ba00c40e285dd106a218c007866103ea110402080150942528a007c045008607142ee883710aa04740074031808a010c39f8007001600240e086610f2d00b60128005001a00f2013c043004a0c4c18f80050de200b4029800b00124cc4018402580860034012804b00b6064401380310086))) (q (ReplayFast.packedGroup 2 0x1c991801e800f010c0008005001a536c02686f1000e00d402084b50071001e0008005000e013401d83b702da00340a483a3075a00da003c043001a536c02686bd0d6600a40198097010d00165fd8001800201140218387001e00541848313000e32ac023883510c6001400980210036005c0128950800b) (q (ReplayFast.packedGroup 1 0x10c011804500860004001804d005e4bfc3a785f30039000e02180010046010c0008003000a004402a8048800b010c00083870045000602180050002) (ReplayFast.packedGroup 0 0x12270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34350 : (runProg 6 (evenMask 217) (s34350,get4 s34350 0) p34350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h38 h40 h78 h88 h94 h96 h100 h102 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z7375 u118 118),(R u1 Z3 1)⟩,⟨Z950,Z4747,Z950,Z950⟩,⟨Z2015,Z5344,Z2015,Z2015⟩,⟨(R u63 Z2811 63),(R Z6884 u10 10),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z179,Z3882,(R Z7540 u88 88),Z179⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨(R u108 Z2178 108),Z5649,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3017 u90 90),Z6997,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4160 u78 78),(R Z7693 u94 94),(R Z404 u88 88)⟩,⟨(R Z1389 u95 95),Z5039,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,(R Z6135 u10 10),Z2364,Z2364⟩,⟨Z3201,(R Z7098 u10 10),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R (R Z7832 u40 40) u118 118),(R u79 Z658 79)⟩,⟨(R Z1763 u102 102),(R Z5185 u78 78),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2551 49),(R Z6735 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R Z7213 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7423 u94 94),(R u65 Z29 65)⟩,⟨Z1010,(R Z4768 u20 20),Z1010,Z1010⟩,⟨(R u100 Z2075 100),Z5399,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2872,Z6909,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),Z3988,(R (R Z7566 u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4919 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5832,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3080,(R Z7018 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4204 u20 20),(R Z7729 u94 94),(R (R Z508 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),(R (R Z5058 u20 20) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6423 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7117 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4500,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1848 100),(R Z5205 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2634 113),(R Z6768 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7245 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨Z1052,Z4792,Z1052,Z1052⟩,⟨Z2112,Z5436,Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R Z6946 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4049 u78 78),(R Z7605 u40 40),(R (R Z298 u78 78) u102 102)⟩,⟨Z1274,Z4947,Z1274,Z1274⟩,⟨Z2315,Z5864,Z2315,Z2315⟩,⟨Z3110,(R Z7044 u10 10),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R Z7751 u40 40),(R u79 Z555 79)⟩,⟨(R u26 Z1505 26),(R Z5082 u78 78),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2495,Z6615,Z2495,Z2495⟩,⟨(R u63 Z3267 63),(R Z7136 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4664,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z5254 u20 20),Z1871,Z1871⟩,⟨Z2684,Z6817,Z2684,Z2684⟩,⟨Z3536,(R Z7277 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7519 u88 88) u94 94),(R u65 Z127 65)⟩,⟨Z1081,Z4832,Z1081,Z1081⟩,⟨(R (R Z2159 u10 10) u44 44),Z5504,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u26 Z2978 26),Z6972,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z353,Z4104,Z7648,Z353⟩,⟨(R u26 Z1306 26),Z4987,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2347,Z6035,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z7081 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z602,Z4309,(R Z7797 u40 40),Z602⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5124 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R Z6703 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7169 u10 10),Z3320,Z3320⟩⟩,⟨⟨Z864,Z4722,Z864,Z864⟩,⟨(R u38 Z1934 38),(R Z5304 u20 20),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),Z6844,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R Z7330 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R Z7393 u118 118),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4751 u20 20) u78 78),Z961,Z961⟩,⟨Z2025,Z5348,Z2025,Z2025⟩,⟨(R u127 Z2834 127),(R Z6891 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z188,Z3886,(R Z7545 u88 88),Z188⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4903,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2182,Z5689,Z2182,Z2182⟩,⟨(R u63 Z3031 63),Z7001,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u78 78),(R Z7701 u94 94),(R u65 Z434 65)⟩,⟨Z1394,Z5044,Z1394,Z1394⟩,⟨(R u38 Z2368 38),(R Z6155 u10 10),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3224 u118 118),(R Z7104 u10 10),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z691,Z4448,Z7850,Z691⟩,⟨(R Z1786 u36 36),(R Z5189 u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z6741 u10 10) u40 40),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,Z7217,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7440 u94 94),(R u65 Z34 65)⟩,⟨(R Z1017 u88 88),(R Z4776 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2084,Z5404,Z2084,Z2084⟩,⟨(R Z2882 u40 40),Z6916,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z4002,(R (R Z7581 u40 40) u94 94),(R u38 Z251 38)⟩,⟨Z1185,(R Z4925 u20 20),Z1185,Z1185⟩,⟨(R u108 Z2275 108),Z5843,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),Z7023,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,(R Z4232 u20 20),Z7733,Z512⟩,⟨Z1452,(R (R Z5066 u20 20) u78 78),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6535,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7121 u10 10) u40 40) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5214 u20 20),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2647,(R Z6793 u88 88),Z2647,Z2647⟩,⟨Z3495,(R Z7250 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7497 u88 88),(R u65 Z70 65)⟩,⟨Z1064,Z4796,Z1064,Z1064⟩,⟨Z2121,Z5440,Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R Z6950 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4056 u20 20),(R Z7614 u40 40),(R u15 Z305 15)⟩,⟨(R Z1285 u90 90),Z4951,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨(R u108 Z3114 108),(R Z7049 u10 10),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z565,Z4292,Z7763,Z565⟩,⟨Z1510,(R Z5087 u78 78),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R Z6639 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R (R Z7145 u10 10) u40 40),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4680,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1897,(R Z5288 u20 20),Z1897,Z1897⟩,⟨(R u100 Z2690 100),Z6826,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3547,(R Z7290 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7523 u88 88),Z139⟩,⟨Z1085,Z4837,Z1085,Z1085⟩,⟨(R u108 Z2165 108),Z5508,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2992,(R Z6980 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z375 u40 40),Z4116,(R Z7658 u118 118),(R Z375 u40 40)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z4995,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2351,(R Z6059 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R (R Z7085 u10 10) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4318,(R Z7802 u40 40),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5134 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z6714,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,(R Z7177 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨(R u38 Z1944 38),(R Z5309 u20 20),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2750 u118 118),Z6859,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R Z7345 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R Z7400 u88 88) u94 94),(R u65 Z20 65)⟩,⟨Z967,(R Z4756 u78 78),Z967,Z967⟩,⟨(R u100 Z2061 100),Z5356,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2846 127),(R Z6897 u10 10),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3978 u78 78),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u1 Z212 1)⟩,⟨Z1132,(R Z4908 u78 78),Z1132,Z1132⟩,⟨(R Z2214 u44 44),Z5703,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7007 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4186 u78 78),(R (R Z7710 u94 94) u118 118),(R u65 Z446 65)⟩,⟨(R u26 Z1410 26),Z5050,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2386,(R Z6207 u40 40),Z2386,Z2386⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7108 u10 10),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨(R u100 Z1796 100),(R Z5193 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2597 49),(R Z6750 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7226,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7450,(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z4780 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2093,Z5409,Z2093,Z2093⟩,⟨(R (R Z2907 u88 88) u118 118),Z6929,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z263 38),Z4028,(R Z7590 u40 40),(R u38 Z263 38)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4935 u20 20),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5850,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3099,(R Z7034 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),(R Z4242 u20 20),(R Z7739 u118 118),(R u15 Z524 15)⟩,⟨Z1469,(R (R Z5070 u20 20) u78 78),Z1469,Z1469⟩,⟨(R (R Z2476 u40 40) u44 44),Z6559,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7127 u10 10) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4633,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1857 100),(R Z5219 u20 20),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6799 u40 40) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3501,Z7256,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R (R Z7501 u88 88) u94 94),(R u1 Z90 1)⟩,⟨Z1072,Z4801,Z1072,Z1072⟩,⟨Z2134,Z5452,Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R Z6955 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4069,Z7627,(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z4959,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2330,Z5991,Z2330,Z2330⟩,⟨Z3119,(R (R Z7054 u10 10) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4299,Z7767,(R (R Z589 u10 10) u44 44)⟩,⟨Z1520,(R Z5099 u78 78),Z1520,Z1520⟩,⟨(R u113 Z2526 113),(R Z6651 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7151 u10 10),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4696,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5294 u20 20),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2695,(R Z6831 u94 94),Z2695,Z2695⟩,⟨Z3564,(R Z7307 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3873,(R Z7528 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1089,Z4848,Z1089,Z1089⟩,⟨Z2169,Z5634,Z2169,Z2169⟩,⟨Z3003,(R (R Z6985 u40 40) u94 94),Z3003,Z3003⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4124 u20 20) u78 78),(R Z7672 u40 40),(R Z379 u40 40)⟩,⟨Z1366,Z5001,Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R Z6075 u40 40),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3177,(R (R Z7089 u10 10) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4344,Z7814,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6721,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7200 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z914 u90 90),Z4735,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1977,Z5314,Z1977,Z1977⟩,⟨(R u38 Z2765 38),(R (R Z6867 u40 40) u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3639,Z7354,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7409 u88 88) u118 118),(R u65 Z24 65)⟩,⟨Z1000,(R Z4764 u78 78),Z1000,Z1000⟩,⟨Z2065,Z5362,Z2065,Z2065⟩,⟨(R u127 Z2852 127),Z6902,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3984 u20 20),(R (R Z7562 u88 88) u118 118),(R u65 Z226 65)⟩,⟨Z1167,(R Z4915 u78 78),Z1167,Z1167⟩,⟨(R u108 Z2219 108),Z5819,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3062 127),Z7013,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4191 u20 20),(R (R (R Z7716 u40 40) u94 94) u118 118),(R u65 Z452 65)⟩,⟨Z1428,Z5054,Z1428,Z1428⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6363 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3234 63),(R Z7112 u10 10),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4484,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z5201 u20 20),Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6761,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7238 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R Z7472 u40 40) u118 118),(R u65 Z62 65)⟩,⟨Z1037,Z4784,Z1037,Z1037⟩,⟨Z2107,Z5414,Z2107,Z2107⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6935 u94 94),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z294 u78 78),Z4042,Z7596,(R Z294 u78 78)⟩,⟨Z1235,Z4940,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5858,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3106,(R Z7040 u10 10),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z543 79),(R Z4252 u20 20),Z7745,(R u79 Z543 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5075 u78 78),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u108 Z2491 108),Z6587,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7131 u10 10),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5241 u20 20),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2678,Z6808,Z2678,Z2678⟩,⟨Z3519,Z7271,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R Z7511 u88 88),(R u65 Z115 65)⟩,⟨Z1077,Z4812,Z1077,Z1077⟩,⟨Z2142,Z5492,Z2142,Z2142⟩,⟨Z2965,(R Z6964 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4094,(R (R Z7636 u40 40) u94 94),(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),Z4964,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2342,Z6019,Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R Z7067 u10 10),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4303,(R Z7779 u40 40),(R u108 Z595 108)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5119 u78 78),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),Z6691,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7157 u10 10) u40 40),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4710,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5299 u20 20),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2717 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,(R (R Z7313 u40 40) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3878,(R Z7533 u88 88),(R u100 Z174 100)⟩,⟨Z1093,Z4890,Z1093,Z1093⟩,⟨(R u108 Z2174 108),Z5642,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3013 u90 90),(R Z6991 u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z392,(R Z4130 u78 78),Z7686,Z392⟩,⟨Z1381,Z5035,Z1381,Z1381⟩,⟨Z2360,(R Z6095 u118 118),Z2360,Z2360⟩,⟨Z3197,(R (R Z7094 u10 10) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4356,(R (R Z7828 u40 40) u118 118),(R u15 Z630 15)⟩,⟨(R u38 Z1730 38),(R Z5179 u78 78),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2547 49),Z6728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7205 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z940 u20 20),Z4743,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2004,Z5324,Z2004,Z2004⟩,⟨(R u38 Z2773 38),Z6880,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3647,Z7366,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7379 u40 40),(R u1 Z4 1)⟩,⟨Z951,Z4748,Z951,Z951⟩,⟨Z2016,Z5345,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R (R Z6887 u10 10) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3883,(R Z7542 u88 88),(R u100 Z185 100)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4900,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2179,Z5650,Z2179,Z2179⟩,⟨Z3018,Z6998,Z3018,Z3018⟩⟩,⟨⟨(R Z405 u88 88),(R Z4164 u78 78),(R Z7694 u94 94),(R Z405 u88 88)⟩,⟨(R Z1390 u95 95),Z5040,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2365 38),(R Z6139 u10 10),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3203,(R (R Z7100 u10 10) u40 40),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R Z7838 u118 118),(R u79 Z659 79)⟩,⟨Z1765,(R Z5186 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2569 113),(R Z6736 u10 10),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,(R Z7214 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7434 u94 94),(R u65 Z30 65)⟩,⟨Z1011,(R Z4769 u20 20),Z1011,Z1011⟩,⟨Z2076,Z5400,Z2076,Z2076⟩,⟨Z2874,(R Z6910 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z238 65),Z3992,(R Z7567 u94 94),(R u65 Z238 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4920 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),Z5833,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3086,(R Z7019 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R Z509 u90 90),(R Z4208 u20 20),(R (R Z7730 u94 94) u118 118),(R Z509 u90 90)⟩,⟨Z1440,(R (R Z5060 u20 20) u78 78),Z1440,Z1440⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6435,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7118 u10 10) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4504,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5206 u20 20),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2635 113),(R Z6782 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R Z7246 u94 94) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R (R Z7490 u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z1053,Z4793,Z1053,Z1053⟩,⟨Z2113,Z5437,Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R Z6947 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4051 u78 78),(R Z7610 u118 118),(R (R Z299 u78 78) u102 102)⟩,⟨Z1280,Z4948,Z1280,Z1280⟩,⟨Z2317,Z5865,Z2317,Z2317⟩,⟨(R u108 Z3111 108),(R Z7045 u10 10),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4268,(R (R Z7752 u40 40) u118 118),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),(R Z5084 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u108 Z2498 108),(R Z6623 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3269 63),(R (R Z7138 u10 10) u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4668,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),(R Z5255 u20 20),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2685 100),Z6819,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3542,Z7287,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R (R (R Z7520 u88 88) u94 94) u118 118),(R u65 Z128 65)⟩,⟨Z1082,Z4834,Z1082,Z1082⟩,⟨(R (R Z2162 u10 10) u44 44),Z5505,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u26 Z2980 26),(R Z6975 u40 40),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z356,Z4108,Z7649,Z356⟩,⟨(R u26 (R Z1309 u10 10) 26),Z4988,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2348,Z6043,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z7082 u10 10) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z603,Z4310,(R Z7799 u40 40),Z603⟩,⟨Z1659,(R Z5125 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z7170 u10 10) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z887 u20 20),Z4724,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1941 38),(R Z5305 u20 20),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2743 113),Z6845,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,Z7331,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3683,Z7394,(R u1 Z8 1)⟩,⟨Z964,(R Z4752 u78 78),Z964,Z964⟩,⟨Z2027,Z5349,Z2027,Z2027⟩,⟨(R u127 Z2837 127),(R Z6892 u10 10),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,Z3946,(R (R Z7546 u40 40) u88 88),Z194⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z4904 u20 20) u78 78),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2187,Z5694,Z2187,Z2187⟩,⟨(R u63 Z3037 63),(R Z7002 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4178 u78 78),(R (R Z7703 u94 94) u118 118),(R u65 Z437 65)⟩,⟨(R u26 Z1397 26),Z5047,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2375,(R Z6159 u10 10),Z2375,Z2375⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7105 u10 10) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z692 u10 10),Z4452,(R Z7851 u118 118),(R Z692 u10 10)⟩,⟨(R Z1787 u36 36),(R Z5190 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),(R Z6744 u10 10),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3439,(R Z7220 u40 40),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7441 u94 94),Z35⟩,⟨(R Z1018 u88 88),(R Z4777 u20 20),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2087,Z5405,Z2087,Z2087⟩,⟨(R Z2883 u40 40),(R Z6921 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z4004,(R Z7584 u94 94),(R u38 Z256 38)⟩,⟨Z1186,(R Z4930 u20 20),Z1186,Z1186⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5846,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3095 u44 44),Z7031,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4236 u20 20),(R Z7734 u40 40),(R u15 Z513 15)⟩,⟨Z1466,(R (R Z5067 u20 20) u78 78),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6539,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7124 u10 10) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4624,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5215 u20 20),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2652,(R Z6794 u88 88),Z2652,Z2652⟩,⟨Z3496,Z7253,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z7498 u88 88),(R u65 Z71 65)⟩,⟨Z1065,Z4797,Z1065,Z1065⟩,⟨Z2122,Z5441,Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z6951 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4058,(R Z7615 u40 40),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),Z4953,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨Z3115,(R Z7050 u10 10),Z3115,Z3115⟩⟩,⟨⟨(R Z586 u10 10),Z4296,(R Z7764 u118 118),(R Z586 u10 10)⟩,⟨(R u26 Z1517 26),(R Z5089 u78 78),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2514 49),(R Z6643 u40 40),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7148 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4684,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1911,(R Z5291 u20 20),Z1911,Z1911⟩,⟨Z2691,(R Z6827 u118 118),Z2691,Z2691⟩,⟨Z3550,Z7291,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7524 u40 40) u88 88),Z141⟩,⟨Z1086,Z4842,Z1086,Z1086⟩,⟨(R u108 Z2166 108),Z5594,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2994,Z6981,Z2994,Z2994⟩⟩,⟨⟨(R Z376 u40 40),Z4117,Z7659,(R Z376 u40 40)⟩,⟨Z1341,Z4998,Z1341,Z1341⟩,⟨Z2352,Z6063,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R (R Z7086 u10 10) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4320,Z7804,(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5135 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6717 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z7186 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z911 u90 90),Z4732,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5310 u20 20),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u38 Z2756 38),(R Z6861 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3632,(R (R Z7346 u40 40) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R Z7401 u88 88),(R u65 Z21 65)⟩,⟨Z969,(R Z4760 u78 78),Z969,Z969⟩,⟨(R u100 Z2062 100),Z5359,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2847 127),(R Z6898 u10 10),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3980 u78 78),(R (R Z7551 u40 40) u88 88),(R u1 Z213 1)⟩,⟨Z1153,(R Z4909 u78 78),Z1153,Z1153⟩,⟨Z2215,Z5704,Z2215,Z2215⟩,⟨(R u127 Z3056 127),(R Z7009 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4188 u78 78),(R Z7711 u94 94),(R u65 Z447 65)⟩,⟨(R u96 Z1425 96),Z5051,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2395 u102 102),Z6219,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7109 u10 10),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z696 u10 10),Z4460,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u100 Z1797 100),(R Z5195 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2598 49),(R Z6753 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R Z7227 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7451 u118 118),(R u1 Z41 1)⟩,⟨(R Z1022 u88 88),(R Z4781 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2102,Z5410,Z2102,Z2102⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6930 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z267 38),Z4032,Z7593,(R u38 Z267 38)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4936 u20 20),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5851,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 Z3100 108),Z7035,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4244 u20 20),(R Z7741 u40 40),(R u15 Z525 15)⟩,⟨Z1470,(R (R Z5071 u20 20) u78 78),Z1470,Z1470⟩,⟨(R Z2477 u44 44),(R Z6563 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7128 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5220 u20 20),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6802 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3505,Z7261,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R Z7502 u88 88),(R u1 Z91 1)⟩,⟨Z1074,Z4809,Z1074,Z1074⟩,⟨Z2135,Z5484,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6956 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4072,Z7629,(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),Z4961,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2331,(R Z6003 u40 40),Z2331,Z2331⟩,⟨Z3124,(R (R Z7057 u10 10) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4300,(R Z7768 u118 118),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5100 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6659,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7154 u10 10) u40 40),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5295 u20 20),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R (R Z6832 u40 40) u94 94),Z2700,Z2700⟩,⟨Z3566,(R (R Z7309 u88 88) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3874,(R (R Z7529 u88 88) u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨Z1090,Z4879,Z1090,Z1090⟩,⟨Z2171,Z5635,Z2171,Z2171⟩,⟨Z3005,(R Z6988 u94 94),Z3005,Z3005⟩⟩,⟨⟨Z380,(R Z4125 u78 78),Z7682,Z380⟩,⟨Z1369,Z5032,Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z6079,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3194,(R (R Z7091 u10 10) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),Z4348,(R Z7815 u118 118),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6723,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7202 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z915 u90 90),Z4736,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1990,Z5315,Z1990,Z1990⟩,⟨(R u38 Z2767 38),(R Z6868 u40 40),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3641,(R Z7355 u40 40),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7412 u94 94),(R u65 Z25 65)⟩,⟨Z1004,(R Z4765 u78 78),Z1004,Z1004⟩,⟨Z2066,Z5393,Z2066,Z2066⟩,⟨Z2855,(R Z6903 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3985,(R Z7563 u88 88),(R u65 Z227 65)⟩,⟨Z1168,(R Z4916 u78 78),Z1168,Z1168⟩,⟨(R u108 Z2223 108),Z5823,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),(R Z7014 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4192 u20 20),(R (R Z7717 u40 40) u94 94),Z455⟩,⟨Z1429,Z5055,Z1429,Z1429⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6379 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3235 63),(R Z7114 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4488,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1845 100),(R Z5202 u20 20),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2624 113),(R Z6762 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R Z7240 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7485,(R u65 Z63 65)⟩,⟨Z1046,Z4786,Z1046,Z1046⟩,⟨Z2108,Z5415,Z2108,Z2108⟩,⟨Z2912,Z6938,Z2912,Z2912⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4044,(R Z7598 u40 40),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1236 26),Z4944,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5859,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7041 u10 10),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4254,(R Z7746 u118 118),(R u79 Z544 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5076 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u108 Z2492 108),(R Z6595 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3264,(R Z7133 u10 10),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z759 15),Z4652,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1863 100),(R Z5244 u20 20),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2679 100),(R Z6811 u40 40),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3521,(R Z7274 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R (R Z7512 u88 88) u94 94),(R u65 Z116 65)⟩,⟨Z1078,Z4826,Z1078,Z1078⟩,⟨Z2144,Z5493,Z2144,Z2144⟩,⟨(R u26 Z2969 26),(R Z6969 u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4096,(R (R Z7641 u94 94) u118 118),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),Z4965,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2343,(R Z6023 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z7071 u10 10) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,Z4304,(R (R Z7780 u40 40) u118 118),Z599⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5121 u78 78),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R Z6693 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7159 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1931 38),(R Z5300 u20 20),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2718 49),(R Z6838 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3579,(R Z7316 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3879,(R Z7536 u88 88),Z175⟩,⟨Z1094,Z4894,Z1094,Z1094⟩,⟨(R u108 Z2175 108),Z5643,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3014 u90 90),Z6992,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z394,(R Z4140 u78 78),(R Z7687 u118 118),Z394⟩,⟨Z1382,Z5036,Z1382,Z1382⟩,⟨Z2361,Z6099,Z2361,Z2361⟩,⟨Z3198,(R Z7095 u10 10),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4360,(R Z7829 u40 40),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),(R Z5180 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6729 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R Z7206 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R Z941 u20 20),Z4744,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2006,Z5325,Z2006,Z2006⟩,⟨Z2775,(R Z6881 u118 118),Z2775,Z2775⟩,⟨Z3649,(R Z7368 u118 118),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7380 u40 40),(R u1 Z5 1)⟩,⟨Z952,Z4749,Z952,Z952⟩,⟨Z2019,Z5346,Z2019,Z2019⟩,⟨(R u63 Z2815 63),(R Z6889 u10 10),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3884,(R Z7543 u88 88),(R u100 Z186 100)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4901,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2180,Z5651,Z2180,Z2180⟩,⟨(R u63 Z3024 63),(R Z6999 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4168 u78 78),(R (R Z7695 u94 94) u118 118),(R u1 Z424 1)⟩,⟨(R Z1392 u95 95),Z5041,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2366 38),(R (R Z6143 u10 10) u40 40),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3209,(R Z7101 u10 10),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4440,Z7839,(R u79 Z660 79)⟩,⟨Z1782,(R Z5187 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2570 113),(R (R Z6737 u10 10) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3433,Z7215,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7436 u94 94),(R u65 Z31 65)⟩,⟨Z1012,(R Z4771 u20 20),Z1012,Z1012⟩,⟨(R Z2080 u102 102),Z5401,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2877,Z6914,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z239 65),Z3998,(R Z7571 u40 40),(R u65 Z239 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4921 u20 20),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5834,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7020 u40 40) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4224 u20 20),(R Z7731 u94 94),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1444 u90 90),(R (R Z5061 u20 20) u78 78),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6443 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7119 u10 10) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4508,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1850 100),(R Z5207 u20 20),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2636 113),Z6790,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R Z7247 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7491 u88 88),(R u65 Z68 65)⟩,⟨Z1057,Z4794,Z1057,Z1057⟩,⟨Z2115,Z5438,Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,(R Z4052 u78 78),Z7611,Z300⟩,⟨(R Z1282 u90 90),Z4949,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨Z3112,(R (R Z7046 u10 10) u40 40),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4284,(R Z7753 u40 40),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R Z5085 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2504,Z6627,Z2504,Z2504⟩,⟨(R u63 Z3270 63),(R (R Z7143 u10 10) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4672,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),(R Z5256 u20 20),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2686,Z6821,Z2686,Z2686⟩,⟨Z3545,(R Z7288 u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R (R Z7521 u88 88) u94 94),(R u65 Z129 65)⟩,⟨Z1083,Z4835,Z1083,Z1083⟩,⟨(R u108 Z2163 108),Z5506,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2981 26),Z6978,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z359,Z4110,(R Z7650 u118 118),Z359⟩,⟨(R u26 (R Z1311 u10 10) 26),Z4990,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2349,Z6051,Z2349,Z2349⟩,⟨(R u127 Z3154 127),(R (R Z7083 u10 10) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4311,(R Z7800 u40 40),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6711 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7171 u10 10),Z3325,Z3325⟩⟩,⟨⟨Z902,Z4725,Z902,Z902⟩,⟨(R u38 Z1942 38),(R Z5307 u20 20),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2744 113),(R Z6846 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z7343 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7395 u118 118),(R u1 Z18 1)⟩,⟨Z965,(R Z4753 u78 78),Z965,Z965⟩,⟨Z2028,Z5350,Z2028,Z2028⟩,⟨(R u127 Z2840 127),(R Z6893 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3974,(R (R Z7548 u40 40) u88 88),(R u1 Z200 1)⟩,⟨Z1129,(R Z4905 u78 78),Z1129,Z1129⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7005,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4180 u78 78),(R Z7706 u94 94),(R u65 Z440 65)⟩,⟨(R u26 Z1398 26),Z5048,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2377,(R (R Z6163 u10 10) u118 118),Z2377,Z2377⟩,⟨(R Z3226 u94 94),(R Z7106 u10 10),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z693 u10 10),Z4454,(R Z7852 u118 118),(R Z693 u10 10)⟩,⟨(R Z1788 u36 36),(R Z5191 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),(R (R Z6746 u10 10) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7442 u94 94) u118 118),(R u1 Z36 1)⟩,⟨(R Z1019 u88 88),(R Z4778 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2089,Z5406,Z2089,Z2089⟩,⟨(R Z2884 u40 40),Z6922,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z261,Z4020,(R Z7587 u94 94),Z261⟩,⟨Z1192,(R Z4933 u20 20),Z1192,Z1192⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5847,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7032 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4238 u20 20),Z7737,(R u15 Z518 15)⟩,⟨Z1467,(R (R Z5068 u20 20) u78 78),Z1467,Z1467⟩,⟨Z2454,(R Z6543 u40 40),Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7125 u10 10) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5217 u20 20),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2658,(R (R Z6795 u88 88) u94 94),Z2658,Z2658⟩,⟨Z3498,Z7254,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R (R Z7499 u88 88) u118 118),Z87⟩,⟨Z1070,Z4798,Z1070,Z1070⟩,⟨Z2130,Z5442,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R Z6952 u40 40) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4060,(R (R Z7616 u40 40) u118 118),(R u15 Z309 15)⟩,⟨Z1287,Z4954,Z1287,Z1287⟩,⟨Z2328,Z5955,Z2328,Z2328⟩,⟨(R u108 Z3116 108),(R (R Z7051 u10 10) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4297,Z7765,(R (R Z587 u10 10) u44 44)⟩,⟨(R u26 Z1518 26),(R Z5095 u78 78),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2524 49),(R (R Z6645 u40 40) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R Z7149 u10 10),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4688,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),(R Z5292 u20 20),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2692 100),(R Z6829 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3551,(R Z7292 u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z146,Z3868,(R Z7525 u88 88),Z146⟩,⟨Z1087,Z4845,Z1087,Z1087⟩,⟨Z2167,Z5596,Z2167,Z2167⟩,⟨Z2997,(R Z6982 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z377 u40 40),Z4119,(R Z7670 u40 40),(R Z377 u40 40)⟩,⟨Z1362,Z4999,Z1362,Z1362⟩,⟨(R u38 Z2353 38),Z6067,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3165 127),(R (R Z7087 u10 10) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4322,Z7812,(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6719,Z2541,Z2541⟩,⟨Z3335,(R Z7188 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z912 u90 90),(R Z4733 u78 78),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5311 u20 20),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u38 Z2761 38),(R Z6865 u40 40),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3633,(R Z7349 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7403 u88 88),(R u65 Z22 65)⟩,⟨Z998,(R Z4761 u78 78),Z998,Z998⟩,⟨(R u100 Z2063 100),Z5360,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z2849 127),(R (R Z6899 u10 10) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3981 u20 20),(R (R Z7555 u88 88) u118 118),(R u65 Z221 65)⟩,⟨Z1154,(R Z4913 u78 78),Z1154,Z1154⟩,⟨(R u108 Z2217 108),Z5705,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),Z7010,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4189 u20 20),(R (R Z7714 u40 40) u94 94),(R u65 Z449 65)⟩,⟨(R u96 Z1426 96),Z5052,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6231,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3232 63),(R Z7110 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4464,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1798 100),(R Z5196 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),(R Z6757 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7231 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7470 u40 40),(R u1 Z42 1)⟩,⟨Z1023,(R Z4782 u20 20),Z1023,Z1023⟩,⟨Z2104,Z5412,Z2104,Z2104⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6932 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z276,Z4036,Z7594,Z276⟩,⟨(R Z1205 u20 20),Z4937,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5852,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3101,(R Z7036 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4246 u20 20),Z7742,(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5072 u20 20) u78 78),Z1471,Z1471⟩,⟨(R Z2478 u40 40),Z6567,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7129 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4640,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5221 u20 20),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6804 u88 88) u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3506,Z7268,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R (R Z7505 u40 40) u88 88),(R u1 Z92 1)⟩,⟨Z1075,Z4810,Z1075,Z1075⟩,⟨Z2136,Z5486,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4076,Z7631,(R u79 Z334 79)⟩,⟨(R u26 Z1293 26),Z4962,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2338,Z6007,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z7058 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4301,Z7772,(R (R Z591 u10 10) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5101 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R (R Z7155 u10 10) u40 40),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z5296 u20 20),Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6835 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7310 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z172,Z3875,(R Z7530 u88 88),Z172⟩,⟨Z1091,Z4887,Z1091,Z1091⟩,⟨Z2172,Z5639,Z2172,Z2172⟩,⟨Z3008,(R Z6989 u94 94),Z3008,Z3008⟩⟩,⟨⟨Z383,(R Z4126 u78 78),(R Z7683 u118 118),Z383⟩,⟨Z1371,Z5033,Z1371,Z1371⟩,⟨Z2358,Z6087,Z2358,Z2358⟩,⟨Z3195,(R (R Z7092 u10 10) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4352,(R Z7817 u118 118),(R u15 Z621 15)⟩,⟨Z1712,(R Z5176 u78 78),Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6724 u40 40),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7203 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z917,Z4738,Z917,Z917⟩,⟨(R Z2001 u40 40),Z5320,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2768,Z6878,Z2768,Z2768⟩,⟨Z3642,Z7359,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7421 u118 118),(R u65 Z27 65)⟩,⟨Z1005,(R Z4766 u78 78),Z1005,Z1005⟩,⟨(R u100 Z2073 100),Z5394,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2859,(R Z6906 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3986,(R (R Z7564 u88 88) u118 118),(R u65 Z232 65)⟩,⟨Z1171,(R Z4917 u78 78),Z1171,Z1171⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨Z3068,Z7015,Z3068,Z3068⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4194 u20 20),(R Z7727 u94 94),(R (R Z506 u78 78) u90 90)⟩,⟨(R u96 Z1437 96),Z5056,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3236 63),(R Z7115 u10 10),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4492,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5203 u20 20),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2632 113),Z6763,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7241 u40 40) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R Z7486 u118 118),(R u65 Z64 65)⟩,⟨Z1048,Z4787,Z1048,Z1048⟩,⟨Z2109,Z5416,Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6943,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4046,Z7601,(R Z296 u102 102)⟩,⟨(R u26 Z1239 26),Z4945,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2291 108),Z5860,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3108,(R (R Z7042 u10 10) u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4262,Z7747,(R u79 Z550 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5080 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u108 Z2493 108),Z6599,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3265 63),(R Z7134 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4656,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5251 u20 20),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2680,Z6814,Z2680,Z2680⟩,⟨Z3524,(R Z7275 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R (R (R Z7515 u40 40) u88 88) u94 94),(R u65 Z117 65)⟩,⟨Z1079,Z4830,Z1079,Z1079⟩,⟨Z2153,Z5495,Z2153,Z2153⟩,⟨(R u26 Z2972 26),Z6970,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4098,(R Z7642 u94 94),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),Z4979,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,Z6027,Z2344,Z2344⟩,⟨Z3149,(R Z7072 u10 10),Z3149,Z3149⟩⟩,⟨⟨(R u108 Z600 108),Z4306,Z7793,(R u108 Z600 108)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5122 u78 78),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2532 113),(R Z6695 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z7162 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1932 38),(R Z5302 u20 20),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2719 49),Z6840,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7319 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3880,(R (R Z7537 u88 88) u118 118),(R u100 Z177 100)⟩,⟨Z1095,Z4897,Z1095,Z1095⟩,⟨(R u108 Z2176 108),Z5647,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3015 u90 90),Z6993,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4142 u78 78),(R Z7689 u94 94),(R Z400 u88 88)⟩,⟨Z1387,Z5037,Z1387,Z1387⟩,⟨(R u38 Z2362 38),(R (R Z6115 u10 10) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3199,(R (R Z7096 u10 10) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),Z4362,(R (R Z7830 u40 40) u118 118),(R u79 Z656 79)⟩,⟨(R u100 Z1752 100),(R Z5181 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2549 49),(R Z6731 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7208 u40 40) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z948,Z4745,Z948,Z948⟩,⟨Z2007,Z5326,Z2007,Z2007⟩,⟨Z2806,Z6882,Z2806,Z2806⟩,⟨Z3651,(R Z7370 u40 40),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R Z7381 u40 40) u118 118),(R u1 Z6 1)⟩,⟨Z960,Z4750,Z960,Z960⟩,⟨Z2024,Z5347,Z2024,Z2024⟩,⟨(R u63 Z2826 63),(R (R Z6890 u10 10) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3885,(R (R Z7544 u88 88) u118 118),(R u100 Z187 100)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4902,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2181,Z5652,Z2181,Z2181⟩,⟨(R u63 Z3025 63),Z7000,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4172 u78 78),(R Z7696 u94 94),(R u1 Z426 1)⟩,⟨(R Z1393 u95 95),Z5043,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2367,(R Z6147 u10 10),Z2367,Z2367⟩,⟨Z3215,(R Z7103 u10 10),Z3215,Z3215⟩⟩,⟨⟨Z679,Z4444,(R Z7849 u118 118),Z679⟩,⟨Z1783,(R Z5188 u78 78),Z1783,Z1783⟩,⟨(R u113 Z2571 113),(R Z6738 u10 10),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3434,(R Z7216 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R (R Z7437 u40 40) u94 94),(R u65 Z32 65)⟩,⟨Z1016,(R Z4772 u20 20),Z1016,Z1016⟩,⟨Z2083,Z5402,Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6915 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z4000,Z7577,Z247⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4922 u20 20),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2274 108),Z5839,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,(R Z7021 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4228 u20 20),(R (R Z7732 u94 94) u118 118),(R (R Z511 u78 78) u90 90)⟩,⟨Z1447,(R (R Z5065 u20 20) u78 78),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6507 u40 40) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7120 u10 10) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4510,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1851 100),(R Z5210 u20 20),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2645,(R Z6791 u118 118),Z2645,Z2645⟩,⟨Z3491,Z7249,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R (R Z7494 u40 40) u88 88),(R u65 Z69 65)⟩,⟨Z1058,Z4795,Z1058,Z1058⟩,⟨Z2116,Z5439,Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R Z6949 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4053 u20 20),(R Z7612 u40 40),(R u15 Z302 15)⟩,⟨(R Z1283 u90 90),Z4950,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨(R u108 Z3113 108),(R Z7047 u10 10),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z562,Z4288,Z7755,Z562⟩,⟨Z1508,(R Z5086 u78 78),Z1508,Z1508⟩,⟨(R u49 Z2509 49),(R Z6631 u40 40),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7144 u10 10),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4676,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1875 38),(R Z5257 u20 20),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2689 100),(R Z6822 u40 40),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3546,Z7289,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R Z7522 u88 88),(R u65 Z130 65)⟩,⟨Z1084,Z4836,Z1084,Z1084⟩,⟨(R u108 Z2164 108),Z5507,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u26 Z2984 26),Z6979,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z365,Z4112,Z7656,Z365⟩,⟨(R u26 (R Z1312 u10 10) 26),Z4994,(R u26 (R Z1312 u10 10) 26),(R u26 (R Z1312 u10 10) 26)⟩,⟨(R u38 Z2350 38),Z6055,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),(R (R (R Z7084 u10 10) u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4312,(R (R Z7801 u40 40) u118 118),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6713 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7172 u10 10) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z903,Z4726,Z903,Z903⟩,⟨(R u38 Z1943 38),(R Z5308 u20 20),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2745 113),(R Z6856 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7344 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7397 u118 118),(R u65 Z19 65)⟩,⟨Z966,(R Z4755 u78 78),Z966,Z966⟩,⟨Z2029,Z5351,Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R (R Z6894 u10 10) u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3976,(R (R Z7549 u40 40) u88 88),(R u1 Z211 1)⟩,⟨Z1130,(R Z4906 u78 78),Z1130,Z1130⟩,⟨(R Z2212 u44 44),Z5702,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7006,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u78 78),(R Z7708 u94 94),(R u65 Z441 65)⟩,⟨Z1404,Z5049,Z1404,Z1404⟩,⟨Z2380,(R Z6167 u10 10),Z2380,Z2380⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7107 u10 10) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z694 u10 10),Z4456,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1789 u36 36),(R Z5192 u78 78),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2593 u118 118),(R Z6747 u10 10),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3452,(R Z7225 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7446 u40 40),(R u1 Z38 1)⟩,⟨Z1020,(R Z4779 u20 20),Z1020,Z1020⟩,⟨Z2090,Z5407,Z2090,Z2090⟩,⟨(R Z2885 u40 40),(R Z6925 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z4024,Z7588,(R u38 Z262 38)⟩,⟨Z1198,(R Z4934 u20 20),Z1198,Z1198⟩,⟨(R u108 Z2278 108),Z5849,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3097 u44 44),Z7033,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4240 u20 20),Z7738,(R u15 Z519 15)⟩,⟨Z1468,(R (R Z5069 u20 20) u78 78),Z1468,Z1468⟩,⟨(R (R Z2475 u40 40) u44 44),Z6555,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R (R (R Z7126 u10 10) u94 94) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1856 100),(R Z5218 u20 20),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2669 u20 20),(R Z6796 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3500,(R Z7255 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7500 u88 88),Z88⟩,⟨Z1071,Z4800,Z1071,Z1071⟩,⟨Z2133,Z5450,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R Z6953 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4064,(R Z7617 u40 40),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z4958,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2329,(R Z5959 u10 10),Z2329,Z2329⟩,⟨(R u108 Z3117 108),(R Z7052 u10 10),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4298,(R Z7766 u118 118),(R (R Z588 u10 10) u44 44)⟩,⟨(R u26 Z1519 26),(R Z5098 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),(R (R Z6647 u40 40) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7150 u10 10) u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4692,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1919 u102 102),(R Z5293 u20 20),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2693 100),(R Z6830 u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3563,(R Z7305 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z152,Z3869,(R Z7527 u88 88),Z152⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨Z2168,Z5628,Z2168,Z2168⟩,⟨Z3002,(R Z6984 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R Z378 u40 40),Z4120,(R (R Z7671 u40 40) u118 118),(R Z378 u40 40)⟩,⟨Z1364,Z5000,Z1364,Z1364⟩,⟨Z2355,Z6071,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R (R (R Z7088 u10 10) u40 40) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z612,Z4340,(R Z7813 u118 118),Z612⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6720 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,(R Z7191 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z913,(R Z4734 u20 20),Z913,Z913⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5312 u20 20),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u38 Z2763 38),(R Z6866 u40 40),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3637,(R (R Z7351 u94 94) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7408 u88 88),(R u65 Z23 65)⟩,⟨Z999,(R Z4763 u78 78),Z999,Z999⟩,⟨Z2064,Z5361,Z2064,Z2064⟩,⟨(R u127 Z2850 127),(R Z6900 u10 10),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3982 u20 20),(R Z7561 u88 88),(R u65 Z225 65)⟩,⟨Z1155,(R Z4914 u78 78),Z1155,Z1155⟩,⟨(R u108 Z2218 108),Z5707,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3061 127),Z7012,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4190 u20 20),(R (R Z7715 u40 40) u94 94),(R u65 Z450 65)⟩,⟨(R u96 Z1427 96),Z5053,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6343 u118 118),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3233 63),(R (R Z7111 u10 10) u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),(R Z5200 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2621 113),Z6760,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7237,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z7471 u40 40),(R u1 Z45 1)⟩,⟨Z1025,(R Z4783 u20 20),Z1025,Z1025⟩,⟨Z2105,Z5413,Z2105,Z2105⟩,⟨(R Z2910 u88 88),Z6934,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z285,Z4040,(R Z7595 u118 118),Z285⟩,⟨(R (R Z1208 u20 20) u32 32),Z4939,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5853,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7039 u10 10) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4248 u20 20),Z7744,(R u79 Z539 79)⟩,⟨Z1490,(R Z5073 u78 78),Z1490,Z1490⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6575 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7130 u10 10) u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4644,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5240 u20 20),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6805 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3517,(R Z7270 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7510 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z1076,Z4811,Z1076,Z1076⟩,⟨Z2141,Z5490,Z2141,Z2141⟩,⟨Z2961,(R Z6958 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4092,(R Z7632 u118 118),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),Z4963,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2339,Z6015,Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R (R Z7066 u10 10) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z594,Z4302,(R Z7778 u40 40),Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5115 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6667 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7156 u10 10) u40 40) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4708,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5297 u20 20),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2707 49),(R Z6836 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7311 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,Z3876,(R (R Z7532 u40 40) u88 88),Z173⟩,⟨Z1092,Z4888,Z1092,Z1092⟩,⟨(R u108 Z2173 108),Z5640,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3012,(R (R Z6990 u94 94) u118 118),Z3012,Z3012⟩⟩,⟨⟨Z390,(R Z4127 u78 78),(R Z7685 u118 118),Z390⟩,⟨Z1376,Z5034,Z1376,Z1376⟩,⟨(R u38 Z2359 38),Z6091,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3196,(R (R (R Z7093 u10 10) u88 88) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4354,(R Z7827 u40 40),(R u15 Z622 15)⟩,⟨(R u38 Z1729 38),(R Z5177 u78 78),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2546 49),Z6727,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z7204 u88 88) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z935,Z4739,Z935,Z935⟩,⟨(R Z2002 u40 40),Z5323,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u38 Z2769 38),(R Z6879 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3644,(R Z7360 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7422,(R u65 Z28 65)⟩,⟨Z1006,(R Z4767 u78 78),Z1006,Z1006⟩,⟨(R u100 Z2074 100),Z5395,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2860,Z6907,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3987,(R Z7565 u88 88),(R u65 Z233 65)⟩,⟨Z1174,(R Z4918 u78 78),Z1174,Z1174⟩,⟨(R u108 Z2269 108),Z5828,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,(R Z7016 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R Z507 u78 78),(R Z4196 u20 20),(R (R Z7728 u94 94) u118 118),(R Z507 u78 78)⟩,⟨(R u96 Z1438 96),(R (R Z5057 u20 20) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6411,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7116 u10 10) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1847 100),(R Z5204 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2633 113),(R Z6765 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R Z7244 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R Z7488 u118 118),(R u65 Z65 65)⟩,⟨Z1051,Z4791,Z1051,Z1051⟩,⟨Z2110,Z5417,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6944 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4048,Z7604,(R (R Z297 u78 78) u102 102)⟩,⟨Z1273,Z4946,Z1273,Z1273⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨(R u108 Z3109 108),(R Z7043 u10 10),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4264,(R Z7750 u40 40),(R u79 Z551 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5081 u78 78),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2494,(R Z6603 u40 40),Z2494,Z2494⟩,⟨(R u63 Z3266 63),(R (R Z7135 u10 10) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4660,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1867 100),(R Z5252 u20 20),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2683 100),(R Z6816 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3525,(R (R Z7276 u40 40) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R (R Z7518 u88 88) u94 94),(R u65 Z126 65)⟩,⟨Z1080,Z4831,Z1080,Z1080⟩,⟨(R (R Z2158 u10 10) u44 44),Z5503,(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨Z2977,(R Z6971 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z349,Z4100,(R Z7645 u40 40),Z349⟩,⟨(R u26 Z1303 26),Z4984,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2345,(R Z6031 u10 10),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z7080 u10 10) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4308,(R Z7794 u118 118),(R u108 Z601 108)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5123 u78 78),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2533 113),Z6699,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R (R Z7168 u10 10) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4720,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5303 u20 20),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R Z6841 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7321 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z178,Z3881,(R (R Z7539 u40 40) u88 88),Z178⟩,⟨Z1096,Z4898,Z1096,Z1096⟩,⟨(R u108 Z2177 108),Z5648,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3016 u90 90),(R Z6994 u40 40),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4144 u78 78),(R (R Z7690 u40 40) u94 94),(R Z403 u88 88)⟩,⟨(R Z1388 u95 95),Z5038,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2363 38),(R Z6131 u10 10),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3200,(R Z7097 u10 10),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R Z7831 u40 40),(R u79 Z657 79)⟩,⟨(R u100 Z1753 100),(R Z5183 u78 78),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2550 49),(R (R Z6734 u10 10) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z7212 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z949,Z4746,Z949,Z949⟩,⟨Z2009,Z5340,Z2009,Z2009⟩,⟨(R u63 Z2808 63),(R Z6883 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,Z7373,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34350 ok34350)
