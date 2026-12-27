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
private def s26218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667269148) (lf 57349) (lf 57349)) (node (lf 319523) (lf 102259682131992) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 1117015860944044108) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389615675) (lf 76969035464716) (lf 8389615675) (lf 8389615675))) (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 1116978477548535836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14295916741) (lf 936825694683004940) (lf 14295916741) (lf 14295916741)) (node (lf 3326229) (lf 7305712375291212873748) (lf 3326229) (lf 3326229))) (node (node (lf 82209907429036952849072140) (lf 123156242071648) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 8043645202929371578414) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 882810541734133802) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211591) (lf 990902974870536228) (lf 3211591) (lf 3211591))) (node (node (lf 12550627475) (lf 9664299024) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 123158187999296) (lf 516143) (lf 516143)) (node (lf 1621361843598295080) (lf 990906273606893648) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3506559) (lf 1044949469739221040) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335435) (lf 11275624488) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 15033171992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 860264503768612872) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007727) (lf 936825693676109836) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 100066832859176) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 828743701672427540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260709) (lf 7748515297854340235284) (lf 3260709) (lf 3260709))) (node (node (lf 1204243) (lf 1008885487810838544) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 8265069182209072152622) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 882803389875388466) (lf 1827023) (lf 1827023)) (node (lf 3162451) (lf 7674674288259443916838) (lf 3162451) (lf 3162451))) (node (node (lf 86322065875085) (lf 9150512881256066826256) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 8265105220901695832128) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958121) (lf 6789068426640514777096) (lf 1958121) (lf 1958121)) (node (lf 10939924496) (lf 7453367412465659838520) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 9463472261) (lf 1116999921649516590) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 756690507627036700) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206673) (lf 882780300131205128) (lf 15101206673) (lf 15101206673)) (node (lf 8658067577) (lf 7453367388276404027404) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731940485) (lf 117660831105100) (lf 9731940485) (lf 9731940485)) (node (lf 1369121227842846736) (lf 117659019165736) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 104575551798932480008470554) (lf 12818186276) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3211569) (lf 107756703318052) (lf 3211569) (lf 3211569))) (node (node (lf 46731190542357) (lf 7084333429808762830864) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232299) (lf 9150449851752004452406) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539291) (lf 6936804527508742930474) (lf 3539291) (lf 3539291))) (node (node (lf 778267) (lf 85770228695064) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 116562057658446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315699) (lf 765686706665242632) (lf 16846315699) (lf 16846315699)) (node (lf 107212852920344) (lf 8117477222917199183932) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 7822284264148849655836) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929188018558074372242) (lf 860278797688422412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3285391) (lf 846758097832935444) (lf 3285391) (lf 3285391))) (node (node (lf 13892706443) (lf 1117009268907638868) (lf 13892706443) (lf 13892706443)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 68725987057755) (lf 120959097602084) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277117) (lf 909828284765110308) (lf 3277117) (lf 3277117))) (node (node (lf 14429905047) (lf 837748700628860944) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 864793391358541882) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 990899676537126980) (lf 16040927463) (lf 16040927463)) (node (lf 3309929) (lf 882808885621522480) (lf 3309929) (lf 3309929))) (node (node (lf 2214830097) (lf 927837185984806936) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 136354072559706) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577880247) (lf 8117414143935113560072) (lf 16577880247) (lf 16577880247)) (lf 116561319460888)))) (node (node (node (node (lf 155659) (lf 981891931620196380) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 927847081589604376) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 8265105228598277226574) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846119099) (lf 909804095509135372) (lf 16846119099) (lf 16846119099))) (node (node (lf 92368641532038) (lf 981890282822516800) (lf 92368641532038) (lf 92368641532038)) (node (lf 11745452171) (lf 8265105201110486532124) (lf 11745452171) (lf 11745452171)) (node (lf 14832803989) (lf 990868890211549196) (lf 14832803989) (lf 14832803989)) (node (lf 3440925) (lf 7453313349478921994260) (lf 3440925) (lf 3440925))) (node (node (lf 114908697059469) (lf 702640708586242064) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 11677564974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329564) (lf 1044940128319766570) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3342663) (lf 765703199339659302) (lf 3342663) (lf 3342663))) (node (node (lf 14698373275) (lf 119856431841296) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 963875879145537600) (lf 1564847) (lf 1564847)) (node (lf 16712016041) (lf 1044950569250971730) (lf 16712016041) (lf 16712016041)) (node (lf 107212047581200) (lf 7305739413381651562546) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 7158066364012550996100) (lf 1008898686447255592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 123151745384472) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 105012487553032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105591) (lf 7305712370893166362636) (lf 2105591) (lf 2105591))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 102265856147496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8120967255) (lf 891817739512496148) (lf 8120967255) (lf 8120967255)) (node (lf 3211559) (lf 8560280123490093989908) (lf 3211559) (lf 3211559))) (node (node (lf 5570453523) (lf 7084252365015470014480) (lf 5570453523) (lf 5570453523)) (node (lf 11511308769138242289688) (lf 8265123225404600696878) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890896033) (lf 936846585403932722) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293523) (lf 7453331373773036159014) (lf 3293523) (lf 3293523))) (node (node (lf 103914386137229) (lf 981863891926204432) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9150566950839874437184) (lf 565315) (lf 565315)) (node (lf 2105553) (lf 74770012209160) (lf 2105553) (lf 2105553)) (node (lf 927831143100301328) (lf 7674755362948341383224) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13221601413) (lf 878304194132918326) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 8264925057125391384604) (lf 31339370061863) (lf 31339370061863)) (node (lf 47834460741651) (lf 936853734980976648) (lf 47834460741651) (lf 47834460741651)) (node (lf 8658034753) (lf 7453376395475658784780) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 123158389325900) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 11275305000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 105015977410596) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227955) (lf 115454224236580) (lf 3227955) (lf 3227955))) (node (node (lf 10537312403) (lf 8264925050528321617936) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393267) (lf 123157516910646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8117504234619358806058) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 11274616856) (lf 1319055) (lf 1319055)) (node (lf 116561454579844) (lf 136353267253326) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990869) (lf 882780298319101960) (lf 1990869) (lf 1990869)) (node (lf 100066497314840) (lf 7453376426261984362564) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 864776898684125212) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241820755) (lf 76972189679628) (lf 6241820755) (lf 6241820755)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 7600842263877932630150) (lf 1008923977362178134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515669) (lf 819750798014988334) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 860280998456541222) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440961) (lf 882808885621522468) (lf 3440961) (lf 3440961))) (node (node (lf 3825410069) (lf 8264979093723850162192) (lf 3825410069) (lf 3825410069)) (node (lf 12953559227) (lf 119859250413626) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 909835982755938374) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 990895278289027120) (lf 3252619) (lf 3252619))) (node (node (lf 4362346521) (lf 1008901980485435416) (lf 4362346521) (lf 4362346521)) (node (lf 58829174317131) (lf 16644014200) (lf 58829174317131) (lf 58829174317131)) (node (lf 2039929) (lf 8117477194329896861704) (lf 2039929) (lf 2039929)) (lf 123156241842200)))) (node (node (node (node (lf 1204357) (lf 1116999920441557020) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1008911876090232856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 8043744303011894837332) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020102025499227422780) (lf 747674507178983436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033271307) (lf 1116999922857476160) (lf 5033271307) (lf 5033271307)) (node (lf 1548459) (lf 1116978477817331740) (lf 1548459) (lf 1548459)) (node (lf 5839151175) (lf 81370236092436) (lf 5839151175) (lf 5839151175)) (node (lf 3359007) (lf 8560117993903508357140) (lf 3359007) (lf 3359007))) (node (node (lf 114909770817677) (lf 837748699420622864) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 119858445107246) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 103360468844592) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 909818389160394790) (lf 3260747) (lf 3260747))) (node (node (lf 33537319477261) (lf 927820693310636048) (lf 33537319477261) (lf 33537319477261)) (node (lf 70922862534705) (lf 105561438388288) (lf 70922862534705) (lf 70922862534705)) (node (lf 1957999) (lf 630578717843881992) (lf 1957999) (lf 1957999)) (node (lf 783715955024183312) (lf 8117414167024857743410) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 2483101701) (lf 95668450983982) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1008923970718318616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 105012487651336) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431))) (node (node (lf 42333143932933) (lf 15033983072) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 7600923341861002149928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510256153) (lf 936830092729516052) (lf 6510256153) (lf 6510256153)) (node (lf 3244331) (lf 882796790993436708) (lf 3244331) (lf 3244331))) (node (node (lf 12013723795) (lf 9150287701274697891856) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 7084387493895012302902) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 882806688410271800) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277145) (lf 7674728331454972461094) (lf 3277145) (lf 3277145))) (node (node (lf 8117288054694580748428) (lf 756690501989793816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1116998269026631744) (lf 1614019) (lf 1614019)) (node (lf 7718199347) (lf 936823494652755976) (lf 7718199347) (lf 7718199347)) (node (lf 1008913528579162128) (lf 7453367414664683094076) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 990896930509520904) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17249018049) (lf 8560199054298754662412) (lf 17249018049) (lf 17249018049))) (node (node (lf 3154239495) (lf 963883580894396494) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 1116985074618302504) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 108864469516324) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359031) (lf 846774590507466788) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 954863184882860086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 891820484734795844) (lf 7047258149) (lf 7047258149)) (node (lf 3473761) (lf 945853783786012720) (lf 3473761) (lf 3473761))) (node (node (lf 1269903) (lf 1008898681950502936) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 123159530176596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147479) (lf 1044909887320358920) (lf 8121147479) (lf 8121147479)) (node (lf 105564055535640) (lf 8117477227315245695044) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 13745036271623) (lf 981891933633462330) (lf 13745036271623) (lf 13745036271623)) (node (lf 101166412513416) (lf 117658213859356) (lf 101166412513416) (lf 101166412513416)) (node (lf 46734814781461) (lf 860290892316508172) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293453) (lf 882786895388868628) (lf 3293453) (lf 3293453))) (node (node (lf 44533509398543) (lf 117660831416406) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 860290894061338662) (lf 53332555702301) (lf 53332555702301)) (node (lf 3547567) (lf 945859281344233508) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 864770298393133072) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 8265105217603160948794) (lf 1581245) (lf 1581245)) (node (lf 15503777959) (lf 990900776048754758) (lf 15503777959) (lf 15503777959)) (node (lf 3375485) (lf 990899676335603760) (lf 3375485) (lf 3375485))) (node (node (lf 6510092321) (lf 864791188308672536) (lf 6510092321) (lf 6510092321)) (node (lf 119860593516738) (lf 963886874261880908) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905775456441) (lf 666609713886167052) (lf 136905775456441) (lf 136905775456441)) (lf 10939760664)))) (node (node (node (node (lf 1204359) (lf 819747502097350696) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 13825064984) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300615) (lf 105012756471820) (lf 114912858300615) (lf 114912858300615)) (node (lf 1056891) (lf 828739301008605196) (lf 1056891) (lf 1056891))) (node (node (lf 11476770955) (lf 107215269625920) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 81370236190740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522847) (lf 7674692292762348781588) (lf 3522847) (lf 3522847))) (node (node (lf 936828446616682632) (lf 927820693310210064) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 927837185985052718) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 114362027737136) (lf 778319) (lf 778319)) (node (lf 3408207) (lf 6936777503711955402790) (lf 3408207) (lf 3408207))) (node (node (lf 51131384569869) (lf 79173159321616) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288176160) (lf 927847084676726848) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1958063) (lf 7453115184498247565320) (lf 1958063) (lf 1958063)) (node (lf 837759150552727568) (lf 7231970454783723536440) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 4630618117) (lf 981891932828155950) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750395921) (lf 860288693024784392) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958111) (lf 7453331359479384997900) (lf 1958111) (lf 1958111))) (node (node (lf 86321394720907) (lf 1597564) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189333009) (lf 864783495753891880) (lf 26941189333009) (lf 26941189333009)) (node (lf 1549291054145634328) (lf 1044940126843371540) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3457327) (lf 846770192460890148) (lf 3457327) (lf 3457327))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780456) (lf 864791189114060854) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 936853738202202168) (lf 942181) (lf 942181)) (node (lf 3391835) (lf 8560226090190170095654) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615890572) (lf 864776894657298456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 14630469708) (lf 1613893) (lf 1613893)) (node (lf 1990835) (lf 6789149491433807593480) (lf 1990835) (lf 1990835)) (node (lf 89619862355984) (lf 8560172059089269456956) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 4764917767) (lf 1116999922186387510) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128485) (lf 8264979100320919928860) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211795902611) (lf 860268902083624972) (lf 118211795902611) (lf 118211795902611)) (node (lf 3162371) (lf 747678904554389524) (lf 3162371) (lf 3162371))) (node (node (lf 9731956871) (lf 113260637421646) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 954855488301465640) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 114362027737124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277113) (lf 945853783786012708) (lf 3277113) (lf 3277113))) (node (node (lf 12282159251) (lf 9150404794865009737744) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 864793388137316410) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 936856481008582724) (lf 7047274535) (lf 7047274535)) (node (lf 3162467) (lf 891813885987192880) (lf 3162467) (lf 3162467))) (node (node (lf 1564815) (lf 837765192095219736) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712130791) (lf 7231970428395444469768) (lf 16712130791) (lf 16712130791)) (node (lf 10939367448) (lf 8560280149878373056580) (lf 10939367448) (lf 10939367448)))) (node (node (node (lf 9740061028098951421958) (lf 1116999922454822970) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127555698237576) (lf 10469998620) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995510293) (lf 891789698409218060) (lf 51132995510293) (lf 51132995510293)) (node (lf 3490065) (lf 990873288056373268) (lf 3490065) (lf 3490065))) (node (node (lf 44533509398541) (lf 119857707188314) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 9150422825756193669166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 945860936248999974) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260741) (lf 936856480001851428) (lf 3260741) (lf 3260741))) (node (node (lf 10537361555) (lf 8043645186436697161744) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 113262583201856) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004648) (lf 990902975072010314) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3539325) (lf 936859778536783920) (lf 3539325) (lf 3539325))) (node (node (lf 12953329809) (lf 1008906378532012056) (lf 12953329809) (lf 12953329809)) (node (lf 44535388921925) (lf 1117010363385823308) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303956185273) (lf 7231790286609372577804) (lf 141303956185273) (lf 141303956185273)) (lf 837759151358033948))))) (node (node (node (node (node (lf 155653) (lf 927831143905607708) (lf 155653) (lf 155653)) (node (lf 352291) (lf 102262903357464) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 7896161339924160348238) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255135803) (lf 801717702841630732) (lf 8255135803) (lf 8255135803))) (node (node (lf 79174032212100) (lf 105564055633984) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 85770229088284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916693) (lf 945860934504169484) (lf 14295916693) (lf 14295916693)) (node (lf 3424537) (lf 7748434233061047418900) (lf 3424537) (lf 3424537))) (node (node (lf 82209907429036952849072136) (lf 123158389555296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 8265006131814288850990) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 882798991828877354) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227975) (lf 990906273405468708) (lf 3227975) (lf 3227975))) (node (node (lf 14698111123) (lf 113259361976336) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 136352327729216) (lf 1581247) (lf 1581247)) (node (lf 16712016103) (lf 1044949469739343952) (lf 16712016103) (lf 16712016103)) (node (lf 3539327) (lf 1044956066809086000) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597579) (lf 92369916100648) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 16643981336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 630578720997998600) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007711) (lf 990868890009862156) (lf 1007711) (lf 1007711))) (node (node (lf 13624369291) (lf 14228414548) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 9150404808059149271080) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272597) (lf 860290892853379092) (lf 6510272597) (lf 6510272597)) (node (lf 3309861) (lf 8117450179329202356244) (lf 3309861) (lf 3309861))) (node (node (lf 1543675923) (lf 1116971880478343184) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 9150512897748741242926) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 891817741525762098) (lf 1843297) (lf 1843297)) (node (lf 3195219) (lf 8560118003799113007142) (lf 3195219) (lf 3195219))) (node (node (lf 121506572230797) (lf 927820696397660176) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151776) (lf 9150548936441364922432) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958097) (lf 6936642379230459625480) (lf 1958097) (lf 1958097)) (node (lf 13087408144) (lf 7674728341350577111096) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 10000343173) (lf 95668451377198) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 6862972507520915324956) (lf 31338833174565) (lf 31338833174565)) (node (lf 123159329751184) (lf 891817738707189768) (lf 123159329751184) (lf 123159329751184)) (node (lf 8658067553) (lf 7674728317161321299980) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537279629) (lf 119857706909772) (lf 10537279629) (lf 10537279629)) (node (lf 1369129474381381648) (lf 119858042454056) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 104576584825608357357961242) (lf 105015306240036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244337) (lf 108856349163556) (lf 3244337) (lf 3244337))) (node (node (lf 10182728842672787832836) (lf 95667175669776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 864791192335286326) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1044940129259290680) (lf 1990887) (lf 1990887)) (node (lf 3178845) (lf 7231970447087142141994) (lf 3178845) (lf 3178845))) (node (node (lf 86441664369572614215221262) (lf 819747494782369816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 117661569302606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16309182643) (lf 801715503818473480) (lf 16309182643) (lf 16309182643)) (node (lf 92369915805720) (lf 8117504244514963456060) (lf 92369915805720) (lf 92369915805720)))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 8043645193033766928412) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929206032956583854226) (lf 747674510333100044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3293443) (lf 1044916484390027284) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 116559172304980) (lf 11745222791) (lf 11745222791)) (node (lf 1466517) (lf 7822239238048180518958) (lf 1466517) (lf 1466517)) (node (lf 53332555816989) (lf 120952655151140) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 936849882931986468) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 7600896307069098344464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1423172670715281436) (lf 12482871354) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 891816085010481200) (lf 3342697) (lf 3342697))) (node (node (lf 4362346525) (lf 954858784151683096) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 14630748250) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975)) (lf 117658683621400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 954868679756480536) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 9150548944137946316878) (lf 51132458639373) (lf 51132458639373)) (node (lf 138004951417018) (lf 936825693676011532) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 92368641532036) (lf 1008911880586788928) (lf 92368641532036) (lf 92368641532036)) (node (lf 12550758539) (lf 981870488995971100) (lf 12550758539) (lf 12550758539)) (node (lf 14295802005) (lf 1044940126306500620) (lf 14295802005) (lf 14295802005)) (node (lf 3473693) (lf 7674674278363839266836) (lf 3473693) (lf 3473693))) (node (node (lf 114908697059465) (lf 756683904919994384) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 113261375242286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155868) (lf 105015306240048) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162443) (lf 801731996492890150) (lf 3162443) (lf 3162443))) (node (node (lf 1286173) (lf 123154966773776) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 981890277923455040) (lf 1581121) (lf 1581121)) (node (lf 136355080093864) (lf 1044956066809110620) (lf 136355080093864) (lf 136355080093864)) (node (lf 734172510832263184) (lf 7748461271151486107698) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1089541) (lf 92369916493864) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 136347495530520) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 74773166325768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583))) (node (node (lf 15944059559947) (lf 14631067738) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 837761894768394280) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510272537) (lf 891794096455729172) (lf 6510272537) (lf 6510272537)) (node (lf 3309863) (lf 91262686642212) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 9150593962542034059310) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564942032) (lf 945860937054306354) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342675) (lf 7674692302657953431590) (lf 3342675) (lf 3342675))) (node (node (lf 121506572181645) (lf 9150593946049359642640) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 981890280205271104) (lf 581699) (lf 581699)) (node (lf 140753462165712) (lf 828737101985251336) (lf 140753462165712) (lf 140753462165712)) (node (lf 927848735286345744) (lf 8117477220718175928376) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13221666949) (lf 864791194952532022) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 9150368772665060474908) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438020456222141603906) (lf 936823495659749384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8657838145) (lf 7674755338759085572108) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301739535) (lf 136352529055820) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 927833887450169384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439131) (lf 103360468844580) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277107) (lf 120952453464100) (lf 3277107) (lf 3277107))) (node (node (lf 10537312389) (lf 9150368766067990708240) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 891816086688284732) (lf 1990819) (lf 1990819)) (node (lf 3375457) (lf 846774590507466800) (lf 3375457) (lf 3375457))) (node (node (lf 1564833) (lf 92364077334552) (lf 1564833) (lf 1564833)) (node (lf 116561454579844) (lf 13825441870) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040021) (lf 909801896485978120) (lf 2040021) (lf 2040021)) (node (lf 107214597963800) (lf 7674737355146901635140) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 13355901063) (lf 954865386523361338) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 10469605404) (lf 128105521160359) (lf 128105521160359)) (node (lf 5704933445) (lf 860285394758287372) (lf 5704933445) (lf 5704933445)) (node (lf 3260681) (lf 801722100888240148) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 1117010366271782998) (lf 1187857) (lf 1187857)) (node (lf 1548437) (lf 7084387489496965791790) (lf 1548437) (lf 1548437)) (node (lf 53332555767885) (lf 105014500917286) (lf 53332555767885) (lf 53332555767885)) (node (lf 3473729) (lf 891816085010481188) (lf 3473729) (lf 3473729))) (node (node (lf 2214797321) (lf 9150422809263519252496) (lf 2214797321) (lf 2214797321)) (node (lf 1548475) (lf 136351925076026) (lf 1548475) (lf 1548475)) (node (lf 16040911015) (lf 936857580520210502) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 1044938474622779440) (lf 3449251) (lf 3449251))) (node (node (lf 6509830169) (lf 1116988373152940056) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 954876376337989708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032761) (lf 8117504215927661133832) (lf 8121032761) (lf 8121032761)) (lf 123158389325848)))) (node (node (node (node (lf 1335429) (lf 89620667662364) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1116998268757737496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 8265123247394833252438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 14020102025499227422780) (lf 6789149493632830849036) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033517067) (lf 105561438289955) (lf 5033517067) (lf 5033517067)) (node (lf 1400973) (lf 6715398561528040243240) (lf 1400973) (lf 1400973)) (node (lf 5839151127) (lf 860278798225293332) (lf 5839151127) (lf 5839151127)) (node (lf 3408159) (lf 7231970434992514236436) (lf 3408159) (lf 3408159))) (node (node (lf 114909770817673) (lf 864770297587499024) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558569) (lf 123156980039726) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 107764957872176) (lf 794719) (lf 794719)) (node (lf 3293515) (lf 936839987327270950) (lf 3293515) (lf 3293515))) (node (node (lf 33537050976269) (lf 981863889644388368) (lf 33537050976269) (lf 33537050976269)) (node (lf 96716463925156082222497824) (lf 7896134310629814681664) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449731119) (lf 6789032397843495747592) (lf 7449731119) (lf 7449731119)) (node (lf 878297594512916496) (lf 7305793456577180106802) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 4630585349) (lf 107214061273134) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 1117010363385823256) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412365) (lf 74773166424072) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056383) (lf 8117396131735627300876) (lf 2056383) (lf 2056383))) (node (node (lf 9887580933094851559428) (lf 16644333688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 7822284270745919422504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 945860935041040404) (lf 8120868889) (lf 8120868889)) (node (lf 3260715) (lf 936839987327189028) (lf 3260715) (lf 3260715))) (node (node (lf 14161207443) (lf 702640715028725776) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 7822257256844736544822) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564843680) (lf 891817741928415288) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293529) (lf 8560172046994641551398) (lf 3293529) (lf 3293529))) (node (node (lf 8117414157133615939732) (lf 783712100156669976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 13825065036) (lf 1630403) (lf 1630403)) (node (lf 2023667) (lf 990866690986508296) (lf 2023667) (lf 2023667)) (node (lf 1116982327450206224) (lf 7674728343549600366652) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 4764803079) (lf 981884785264377910) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 7822239228152575868956) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 990866691188293640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105569) (lf 8117504218126684389388) (lf 2105569) (lf 2105569))) (node (node (lf 5301723143) (lf 963883583041880142) (lf 5301723143) (lf 5301723143)) (node (lf 12550824083) (lf 92367298854952) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 108858027065380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 882803388063301668) (lf 3424567) (lf 3424567))) (node (node (lf 3691192343) (lf 7600878292670588829712) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 8265105215404137693238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 909834889686761540) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 1044932977064558640) (lf 3490145) (lf 3490145))) (node (node (lf 1564827) (lf 1116985074618007576) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 136353669906516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147447) (lf 7231952413996934955016) (lf 8121147447) (lf 8121147447)) (node (lf 107215269134360) (lf 8560199085085080240196) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 22541666230281) (lf 1008908582051905594) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237606) (lf 119857237147676) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241820741) (lf 882810539720867852) (lf 6241820741) (lf 6241820741)) (node (lf 3326221) (lf 891794094777827348) (lf 3326221) (lf 3326221))) (node (node (lf 26939175837705) (lf 1008926174237950042) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796951) (lf 7822257252446690033710) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 882810541465698342) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178821) (lf 990895278289027108) (lf 3178821) (lf 3178821))) (node (node (lf 3959660571) (lf 7600923328666862616592) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 1008908579434659898) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 1044943978019749958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391869) (lf 1044942872669356080) (lf 3391869) (lf 3391869))) (node (node (lf 10805813393) (lf 12214255640) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 1008922871206674508) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018089) (lf 6567707499954620760076) (lf 17249018089) (lf 17249018089)) (lf 13087244312)))) (node (node (node (node (lf 1335431) (lf 837761900606865448) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 14227767320) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967755) (lf 105014501302310) (lf 131405666967755) (lf 131405666967755)) (node (lf 1056887) (lf 846753699786522636) (lf 1056887) (lf 1056887))) (node (node (lf 13624254603) (lf 1335372) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 7600842277067709333544) (lf 26941189349415) (lf 26941189349415)) (node (lf 999917328870719638) (lf 860285395295158292) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 7748479269057321205780) (lf 3178789) (lf 3178789))) (node (node (lf 936836693155233932) (lf 954842291477086224) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136297) (lf 1008901980485681198) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 114355585286192) (lf 1843423) (lf 1843423)) (node (lf 3457359) (lf 6936804525309719674918) (lf 3457359) (lf 3457359))) (node (node (lf 85835946946058649289785356) (lf 7896134284241535614992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268019740704) (lf 8265096213702441074752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055)) (node (lf 878304191582781456) (lf 7453331383668640809016) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 2483200005) (lf 1008901984982138926) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 92369446043676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206735) (lf 828737104602660872) (lf 15101206735) (lf 15101206735)) (node (lf 1958079) (lf 7674692288364302270476) (lf 1958079) (lf 1958079))) (node (node (lf 9731940491) (lf 113260637044812) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622097) (lf 11274911784) (lf 35737416622097) (lf 35737416622097)) (node (lf 12691900407449786155032) (lf 1044916484390510612) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3506479) (lf 97859890708516) (lf 3506479) (lf 3506479))) (node (node (lf 7748434236364146507923) (lf 756683907336044560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 936849883938816056) (lf 876647) (lf 876647)) (node (lf 3440987) (lf 846770192460939306) (lf 3440987) (lf 3440987))) (node (node (lf 270363) (lf 10469212184) (lf 270363) (lf 270363)) (node (lf 11953940565911115702338) (lf 15033172044) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577880275) (lf 6936723444023752441864) (lf 16577880275) (lf 16577880275)) (node (lf 79173159247888) (lf 7453376421863937851452) (lf 79173159247888) (lf 79173159247888)))) (node (node (node (lf 4765048839) (lf 100066497888310) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 9150422815860589019164) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361361107) (lf 666609717040283660) (lf 133605361361107) (lf 133605361361107)) (node (lf 3187075) (lf 81367081975828) (lf 3187075) (lf 3187075))) (node (node (lf 11745239183) (lf 113262784905294) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 8265105207707556298792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 114355585286180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359035) (lf 846777889042399268) (lf 3359035) (lf 3359035))) (node (node (lf 14429642899) (lf 819734305340571664) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 7822284280641524072506) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927751) (lf 945863686705791044) (lf 7449927751) (lf 7449927751)) (node (lf 3342691) (lf 909828284765110320) (lf 3342691) (lf 3342691))) (node (node (lf 8191210140627507527822) (lf 864786790262095896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023044231) (lf 136353804124246) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712130775) (lf 7453331357280361742344) (lf 16712130775) (lf 16712130775)) (node (lf 13086851096) (lf 8117504252211544850506) (lf 13086851096) (lf 13086851096)))) (node (node (node (lf 9740061028098951421956) (lf 102265521143866) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 954848888547278876) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 909832137485139980) (lf 121510330785989) (lf 121510330785989)) (node (lf 3178773) (lf 1044916484390125588) (lf 3178773) (lf 3178773))) (node (node (lf 44533509398537) (lf 119859854671962) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 837765196524503086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 990896932522786854) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293509) (lf 990899676335603748) (lf 3293509) (lf 3293509))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 116561118134336) (lf 532543) (lf 532543)) (node (lf 1621353597059760168) (lf 1044946177043005514) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359103) (lf 990902974870536240) (lf 3359103) (lf 3359103))) (node (node (lf 15100813457) (lf 1116992771199516696) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140427) (lf 117656066375756) (lf 51132727140427) (lf 51132727140427)) (node (lf 1153058410315186360) (lf 7748299120674179547148) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 864780749122306076))))) (node (node (node (node (node (lf 286725) (lf 963877533110681628) (lf 286725) (lf 286725)) (node (lf 417827) (lf 12885426200) (lf 417827) (lf 417827)) (node (lf 51132727140421) (lf 8043735292514105196622) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315739) (lf 846753699786424332) (lf 16846315739) (lf 16846315739))) (node (node (lf 756683911430455428) (lf 107215269232704) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 7896134290838605381660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804037) (lf 945832893937762316) (lf 14832804037) (lf 14832804037)) (node (lf 3375389) (lf 7231952420594004721684) (lf 3375389) (lf 3375389))) (node (node (lf 82209907429036952849055752) (lf 136350381604984) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 9150449847353957941294) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890928797) (lf 891806191083634730) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260743) (lf 1044949469739221028) (lf 3260743) (lf 3260743))) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 12885917760) (lf 1564859) (lf 1564859)) (node (lf 15638257833) (lf 990907373118521426) (lf 15638257833) (lf 15638257833)) (node (lf 89619861889040) (lf 6936804531906789441586) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 1335443) (lf 963862690173468712) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 1015832) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457138689183988937637950) (lf 1044912086343614476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624500363) (lf 14228676692) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 819747499480105000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120885333) (lf 882810540257738772) (lf 8120885333) (lf 8120885333)) (node (lf 3326245) (lf 7748542319452104507412) (lf 3326245) (lf 3326245))) (node (node (lf 3422724115) (lf 79173158895632) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 927837189072076846) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 891810589130145842) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227987) (lf 7231970444888118886438) (lf 3227987) (lf 3227987))) (node (node (lf 88521223348365) (lf 8265096187314162008080) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 963875881695756352) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2105577) (lf 8117233999950018412552) (lf 2105577) (lf 2105577)) (node (lf 89619861962768) (lf 7748515317645549535288) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 13221568645) (lf 107214061666350) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 8658067521) (lf 8117450174931155845132) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537246853) (lf 119859854393420) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 105015708942372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162419) (lf 111055640854564) (lf 3162419) (lf 3162419))) (node (node (lf 10182981044251920580612) (lf 7600842263873569800208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 12214435894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1044936275599810616) (lf 1892547) (lf 1892547)) (node (lf 3244381) (lf 7305757423382114566186) (lf 3244381) (lf 3244381))) (node (node (lf 1319067) (lf 837761893560287256) (lf 1319067) (lf 1319067)) (node (lf 14228693186) (lf 119860592590926) (lf 14228693186) (lf 14228693186)) (node (lf 16712098005) (lf 828737101985349640) (lf 16712098005) (lf 16712098005)) (node (lf 95668450738200) (lf 8560226102284798001212) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 11208351879) (lf 102265520750650) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 8265006121918684200988) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056095482002) (lf 860280996711710732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3318163) (lf 747678905225494548) (lf 3318163) (lf 3318163))) (node (node (lf 13892706439) (lf 981902379597906006) (lf 13892706439) (lf 13892706439)) (node (lf 12685090965) (lf 8264961095818015064110) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605901) (lf 127556167467044) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375425) (lf 990893079265738788) (lf 3375425) (lf 3375425))) (node (node (lf 31337759285257) (lf 7822257235954015617040) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656265465914) (lf 113262180548666) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 909830483788398640) (lf 3285391) (lf 3285391))) (node (node (lf 6509830173) (lf 963865983540641816) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943)) (lf 117660831105048)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 1315073083908046852) (lf 963875879145439256) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12249052440094493409292) (lf 963883578277150798) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1711438235534573660) (lf 990868890009763852) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 9150593952646429409308) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990909030104334484) (lf 1044912086343999500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490077) (lf 7748461254658811691028) (lf 3490077) (lf 3490077))) (node (node (lf 88520417976457) (lf 783705503086870544) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 116559910174766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666338460) (lf 105015708942384) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195211) (lf 828753594659766310) (lf 3195211) (lf 3195211))) (node (node (lf 15944730714125) (lf 136349106503696) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222010417) (lf 1008911876090331200) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449960491) (lf 5460866824533992112136) (lf 7449960491) (lf 7449960491)) (node (lf 878287698908119056) (lf 7231970451485188653106) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 872488965) (lf 11678277678) (lf 872488965) (lf 872488965)) (node (lf 127004935774343) (lf 8322121752) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125265038) (lf 860278797419986952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105535) (lf 7231952416195958210572) (lf 2105535) (lf 2105535))) (node (node (lf 42333143932939) (lf 14631329882) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780147877691534) (lf 105564391079976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885273) (lf 909832138022010900) (lf 8120885273) (lf 8120885273)) (node (lf 3162411) (lf 828753594659684388) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 702640711807500304) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 1008901982364893230) (lf 12416639145) (lf 12416639145)) (node (lf 1013431976714698912) (lf 1044940128856637490) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178841) (lf 7748479278952925855782) (lf 3178841) (lf 3178841))) (node (node (lf 121508719730837) (lf 1008885489690476560) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 9150593972437638709312) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 846751500763168776) (lf 1990771) (lf 1990771)) (node (lf 963877532305375248) (lf 8560226100085774745656) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 882786900221427845) (lf 878307492667850806) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128487) (lf 783712105391308828) (lf 57727649128487) (lf 57727649128487)) (node (lf 102157552558725185994768402) (lf 945860934235734024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105593) (lf 7748542315054057996300) (lf 2105593) (lf 2105593))) (node (node (lf 3154239499) (lf 10939760716) (lf 3154239499) (lf 3154239499)) (node (lf 12550856883) (lf 954855485617045544) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139083) (lf 107764957872164) (lf 138003542139083) (lf 138003542139083)) (node (lf 3309875) (lf 127550328537124) (lf 3309875) (lf 3309875))) (node (node (lf 14295474325) (lf 783705508321542160) (lf 14295474325) (lf 14295474325)) (node (lf 138001260044443) (lf 963870381587398710) (lf 138001260044443) (lf 138001260044443)) (node (lf 133056343589026) (lf 1044940129527726140) (lf 133056343589026) (lf 133056343589026)) (node (lf 3408225) (lf 882803388063301680) (lf 3408225) (lf 3408225))) (node (node (lf 1826977) (lf 954855485616750616) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 16644980948) (lf 936823494652854280) (lf 16644980948) (lf 16644980948)) (node (lf 102265520603160) (lf 7674755369545411149892) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 13356032135) (lf 963872585778118714) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 113260167282716) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933397) (lf 801717705861644300) (lf 5704933397) (lf 5704933397)) (node (lf 3293449) (lf 828743699055116308) (lf 3293449) (lf 3293449))) (node (node (lf 26939175854093) (lf 1117010368419266646) (lf 26939175854093) (lf 26939175854093)) (node (lf 103366442500244) (lf 102266258800686) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057749) (lf 860285396503117862) (lf 68725987057749) (lf 68725987057749)) (node (lf 3506497) (lf 909830483788398628) (lf 3506497) (lf 3506497))) (node (node (lf 3825410057) (lf 837748703850086416) (lf 3825410057) (lf 3825410057)) (node (lf 12685107357) (lf 12483264570) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 945864786217418822) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 909834881834975280) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 95665833492504) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 963883575726948428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130793) (lf 8560226073697495678984) (lf 16712130793) (lf 16712130793)) (lf 136350381572120)))) (node (node (node (node (lf 1597573) (lf 107212853706780) (lf 1597573) (lf 1597573)) (node (lf 1315106069256880132) (lf 105561438289944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 9150593984532266614870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1711436586065559612) (lf 7674593209172499939340) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 9597722763) (lf 105564056027200) (lf 9597722763) (lf 9597722763)) (node (lf 1548429) (lf 6862972514117985091624) (lf 1548429) (lf 1548429)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440927) (lf 7305757411287486660628) (lf 3440927) (lf 3440927))) (node (node (lf 720655664502898824) (lf 9663873040) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 136351119769646) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 107758515421232) (lf 778331) (lf 778331)) (node (lf 3490125) (lf 990883183661023270) (lf 3490125) (lf 3490125))) (node (node (lf 51129237020685) (lf 1008885487811264528) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241712) (lf 8265069192104676802624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1958119) (lf 6936606350433440595976) (lf 1958119) (lf 1958119)) (node (lf 819744752043212816) (lf 7748515314347014651954) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1409392645) (lf 927837191689322542) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 1117015860944044056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523155985) (lf 860285394489851912) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663))) (node (node (lf 9887797105876965343236) (lf 16644595832) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 8265006128515753967656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967193) (lf 945837291984273428) (lf 8120967193) (lf 8120967193)) (node (lf 3309867) (lf 1044926379994693668) (lf 3309867) (lf 3309867))) (node (node (lf 12013756563) (lf 6420223621556246741008) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 9150422830154240180278) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 891813887665029176) (lf 843877) (lf 843877)) (node (lf 3342681) (lf 7674737338654227218470) (lf 3342681) (lf 3342681))) (node (node (lf 8117414157133615939724) (lf 819740897712504856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 14227767372) (lf 1663171) (lf 1663171)) (node (lf 2056435) (lf 1044909887320260616) (lf 2056435) (lf 2056435)) (node (lf 1116999919636250640) (lf 7748515319844572790844) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 2617368583) (lf 1008913531129298998) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 7084387479601361141788) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953392339) (lf 1044940126038065160) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105537) (lf 8560226075896518934540) (lf 2105537) (lf 2105537))) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 7896161319033439420456) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 111063492804644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3506487) (lf 891810587452260388) (lf 3506487) (lf 3506487))) (node (node (lf 5838675991) (lf 7822239221555506102288) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 9150593966940080570422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 846777889042399280) (lf 3514795) (lf 3514795))) (node (node (lf 1237135) (lf 92367298560024) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 14228095060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 7674674271766769500168) (lf 7986667575) (lf 7986667575)) (node (lf 1335320) (lf 8117504248913009967172) (lf 1335320) (lf 1335320)))) (node (node (node (lf 9740061023700435124228) (lf 1008913531397734458) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 123155772080156) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820693) (lf 882782499154460684) (lf 6241820693) (lf 6241820693)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377))) (node (node (lf 44531361882121) (lf 1008926176385433690) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258007) (lf 7896044228741662457902) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718556749) (lf 882796792805621798) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195205) (lf 1044938474622779428) (lf 3195205) (lf 3195205))) (node (node (lf 6107144219) (lf 7822284257551779889168) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 1116994970491748410) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 1044943972181205062) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 936857579513495600) (lf 3416479) (lf 3416479))) (node (node (lf 12953329821) (lf 100060658843672) (lf 12953329821) (lf 12953329821)) (node (lf 113263322349706) (lf 116556554731596) (lf 113263322349706) (lf 113263322349706)) (node (lf 17249018041) (lf 6789068428839538032652) (lf 17249018041) (lf 17249018041)) (lf 756694358065217564)))) (node (node (node (node (lf 1597575) (lf 864783498371137576) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 14362001432) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 107764958093380) (lf 114912858300559) (lf 114912858300559)) (node (lf 1056863) (lf 882782497342357516) (lf 1056863) (lf 1056863))) (node (node (lf 11476787339) (lf 1597516) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 783718702461075496) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553951382) (lf 801722103908155412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 8117414150532183326740) (lf 3195173) (lf 3195173))) (node (node (lf 936836693155233928) (lf 963849490866044944) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136281) (lf 1116988373153185838) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 127556167467056) (lf 1827035) (lf 1827035)) (node (lf 3490127) (lf 7231952430489609371686) (lf 3490127) (lf 3490127))) (node (node (lf 85837127663781805736280084) (lf 8043708236831480463376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 9150539929242110165056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911023) (lf 666607514057605128) (lf 16040911023) (lf 16040911023)) (node (lf 864780748316999696) (lf 7748479288848530505784) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 4630683653) (lf 1008913530592428078) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 756690504405811228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573265) (lf 860290892048072712) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445859000902036996286) (lf 7748479264659274694668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537246859) (lf 113262784528460) (lf 10537246859) (lf 10537246859)) (node (lf 35737416572945) (lf 113260972589096) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956272664) (lf 105014500835364) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3522863) (lf 101158828245028) (lf 3522863) (lf 3522863))) (node (node (lf 1220629) (lf 6715398548333900709904) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 7896071254737473241142) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 945860937456959544) (lf 942183) (lf 942183)) (node (lf 3473755) (lf 936842186350526506) (lf 3473755) (lf 3473755))) (node (node (lf 778273) (lf 85767007469592) (lf 778273) (lf 778273)) (node (lf 11953868503918561476612) (lf 16643981388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577880243) (lf 7674593206973476683784) (lf 16577880243) (lf 16577880243)) (node (lf 107212048400400) (lf 7674755365147364638780) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 9597689991) (lf 107214598537270) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 105563585773596) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 105012755988492) (lf 133605361377491) (lf 133605361377491)) (node (lf 3219847) (lf 801722100888141844) (lf 3219847) (lf 3219847))) (node (node (lf 13892722831) (lf 963886881576763476) (lf 13892722831) (lf 13892722831)) (node (lf 12685090995) (lf 6863008546213539004462) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 115461539381284) (lf 1810525) (lf 1810525)) (node (lf 3506491) (lf 882806686598234148) (lf 3506491) (lf 3506491))) (node (node (lf 12282159239) (lf 7084387473004291375120) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 945863680263340100) (lf 7986798663) (lf 7986798663)) (node (lf 3178857) (lf 936849882931986480) (lf 3178857) (lf 3178857))) (node (node (lf 1318945) (lf 11677319192) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 14362312790) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712130743) (lf 7674692286165279014920) (lf 16712130743) (lf 16712130743)) (node (lf 113260637044760) (lf 8560280153176907939914) (lf 113260637044760) (lf 113260637044760)))) (node (node (node (lf 92918464454791) (lf 107214866972730) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 963856087936237596) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832804051) (lf 909804096918732812) (lf 14832804051) (lf 14832804051)) (node (lf 3277077) (lf 6789203541226405904404) (lf 3277077) (lf 3277077))) (node (node (lf 82208726765350394861289480) (lf 1117015863829921888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 105180088500219139439820828) (lf 1044940128051331110) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3342661) (lf 1044942872669356068) (lf 3342661) (lf 3342661))) (node (node (lf 12550643867) (lf 9150449830861283524624) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 117660629778496) (lf 516155) (lf 516155)) (node (lf 13282196222757368004648) (lf 945870277333106768) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3383707) (lf 945870276460675120) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 864793387331960856) (lf 15101075617) (lf 15101075617)) (node (lf 44535388921869) (lf 1008926169741606988) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056315) (lf 8559955859918876213260) (lf 2056315) (lf 2056315)) (lf 10940022812))))) (node (node (node (node (node (lf 155655) (lf 981874339434151964) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 105558217064472) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 8265096221399022469198) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315707) (lf 882782497342259212) (lf 16846315707) (lf 16846315707))) (node (node (lf 92368171745412) (lf 927847087293972544) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550791339) (lf 954848891231698972) (lf 12550791339) (lf 12550791339)) (node (lf 121510330671253) (lf 990896930777956364) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 7305739396888977145876) (lf 3391773) (lf 3391773))) (node (node (lf 79724190736521) (lf 136352529088632) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 864786794288775214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155924) (lf 909832139498405930) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293511) (lf 1044956066809085988) (lf 3293511) (lf 3293511))) (node (node (lf 14698111115) (lf 117657408552976) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 927847081589702720) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 1044950575089516626) (lf 136904835915945) (lf 136904835915945)) (node (lf 89619861536784) (lf 7231952437086679138354) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 1597587) (lf 981877088682983464) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 117653516156952) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532684431) (lf 666607518017028104) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105595) (lf 7231925394598193938444) (lf 2105595) (lf 2105595))) (node (node (lf 7453250302387237781643) (lf 14362632278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 7084387486198430908456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167513) (lf 882786897200971796) (lf 5839167513) (lf 5839167513)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407))) (node (node (lf 5570207763) (lf 6862891436130552741904) (lf 5570207763) (lf 5570207763)) (node (lf 11511308769138242404392) (lf 9150548926545760272430) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 141302345474257) (lf 909832140035276850) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277139) (lf 7305757421183091310630) (lf 3277139) (lf 3277139))) (node (node (lf 121506840682637) (lf 9150566924451595370512) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 1908945) (lf 747672307484622856) (lf 1908945) (lf 1908945)) (node (lf 107212048007184) (lf 8117450199120411656248) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 10000375941) (lf 837769597188259894) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 909832137216704520) (lf 50033618231379) (lf 50033618231379)) (node (lf 8658034785) (lf 8560172032700990390284) (lf 8658034785) (lf 8658034785))) (node (node (lf 702640716170477700) (lf 123156241842252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 136350717116456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 101161445556260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195187) (lf 114354578391076) (lf 3195187) (lf 3195187))) (node (node (lf 10182981046450943836164) (lf 7822203192758487072784) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 882810542942093372) (lf 1892515) (lf 1892515)) (node (lf 3277149) (lf 7748479281151949111338) (lf 3277149) (lf 3277149))) (node (node (lf 1319063) (lf 864783491727163416) (lf 1319063) (lf 1319063)) (node (lf 13222035588) (lf 123159127523406) (lf 13222035588) (lf 13222035588)) (node (lf 2040051) (lf 846751500763267080) (lf 2040051) (lf 2040051)) (node (lf 107214061027352) (lf 8560280145480326545468) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 13355835527) (lf 927843788759089210) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 9150449837458353291292) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 105012756086796) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 8560036929110215540756) (lf 3326211) (lf 3326211))) (node (node (lf 13892968591) (lf 1008923975214694486) (lf 13892968591) (lf 13892968591)) (node (lf 1548473) (lf 9150404811357684154414) (lf 1548473) (lf 1548473)) (node (lf 51133398229021) (lf 127550328922148) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408193) (lf 1044936275599491108) (lf 3408193) (lf 3408193))) (node (node (lf 1677893641) (lf 7896044212248988041232) (lf 1677893641) (lf 1677893641)) (node (lf 1423205656265465884) (lf 116560715481146) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15638257831) (lf 909835989198389318) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 936852081955274800) (lf 3482023) (lf 3482023))) (node (node (lf 2214797329) (lf 981880382318559256) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 15033401440) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577650871) (lf 8560172030501967134728) (lf 16577650871) (lf 16577650871)) (lf 119859854393368)))) (node (node (node (node (lf 1138821) (lf 1116982328255512604) (lf 1138821) (lf 1138821)) (node (lf 1315106069458231330) (lf 981890277923356696) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 1711438235534573628) (lf 1044912086343516172) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 2885787659) (lf 1116998271643877440) (lf 2885787659) (lf 2885787659)) (node (lf 12684976269) (lf 1008892086760243228) (lf 12684976269) (lf 12684976269)) (node (lf 1761367) (lf 105013292859412) (lf 1761367) (lf 1761367)) (node (lf 3522845) (lf 8117396136133673811988) (lf 3522845) (lf 3522845))) (node (node (lf 114908697043081) (lf 819734300642705424) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 117659421818926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135106716) (lf 105015977410608) (lf 123160135106716) (lf 123160135106716)) (node (lf 3244363) (lf 846767993437683750) (lf 3244363) (lf 3244363))) (node (node (lf 33537051025421) (lf 9664692240) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862567473) (lf 1116998268757835840) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181262891) (lf 630578717038575624) (lf 7181262891) (lf 7181262891)) (node (lf 756694357259911184) (lf 7748479285549995622450) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 1409359877) (lf 13087653934) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 963883575726948376) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 7453313345080875483148) (lf 2056439) (lf 2056439))) (node (node (lf 42333143965709) (lf 15033720928) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 864783492532666408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967253) (lf 909808494965243924) (lf 8120967253) (lf 8120967253)) (node (lf 3195179) (lf 846767993437601828) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 8264843985735028801552) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1116988373421981742) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 882810542673657912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211609) (lf 8117414160427787976742) (lf 3211609) (lf 3211609))) (node (node (lf 6936696433977169445004) (lf 1116971880747565072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1008911877969543232) (lf 680003) (lf 680003)) (node (lf 7986896947) (lf 882780298319003656) (lf 7986896947) (lf 7986896947)) (node (lf 1008895936393117712) (lf 7305793462074738245692) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 7084369465202851627036) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 945830694914506760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249018081) (lf 8117477196528920117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 5301723147) (lf 954876381639639118) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 1008898681950797864) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 107758515421220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326259) (lf 828760191729549348) (lf 3326259) (lf 3326259))) (node (node (lf 954848892909928580) (lf 7084369458605781860368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 1116992771199696950) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3440993) (lf 936846584397054000) (lf 3440993) (lf 3440993))) (node (node (lf 1269911) (lf 963862685005709336) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 119860995244116) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023543) (lf 990866690986606600) (lf 2023543) (lf 2023543)) (node (lf 107214866432024) (lf 7748542345840383574084) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 1122313) (lf 981886984287633466) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 116558702215196) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995624981) (lf 860288693293219852) (lf 51132995624981) (lf 51132995624981)) (node (lf 3326217) (lf 846758097833033748) (lf 3326217) (lf 3326217))) (node (node (lf 26939175854089) (lf 117658683932758) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 837765193303277614) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 860288695038050342) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522881) (lf 936852081955274788) (lf 3522881) (lf 3522881))) (node (node (lf 84626873552489231146975240) (lf 105562780467216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 954865383906115642) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 936856480001851440) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 837769590141796376) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1117005965339246668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130745) (lf 666609713080860684) (lf 16712130745) (lf 16712130745)) (lf 136352529055768)))) (node (node (node (node (lf 1138823) (lf 783718705078321192) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 622616) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1008923972597448790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1711438235534327868) (lf 8560036924712169029644) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 10403029131) (lf 105561438314560) (lf 10403029131) (lf 10403029131)) (node (lf 12617859212) (lf 7084333443002902364200) (lf 12617859212) (lf 12617859212)) (node (lf 118211661586583) (lf 105013292957716) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490079) (lf 7453331363877431509012) (lf 3490079) (lf 3490079))) (node (node (lf 7674566190327676371080) (lf 79169937670160) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 11677958190) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 108858027065392) (lf 778327) (lf 778327)) (node (lf 3359055) (lf 1044926379994775590) (lf 3359055) (lf 3359055))) (node (node (lf 51131384569877) (lf 1116971880478769168) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 9150512907644345892928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958095) (lf 7231754255613330292744) (lf 1958095) (lf 1958095)) (node (lf 878301992559493136) (lf 7453376416366379712562) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 2483134469) (lf 927848737299611694) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 6715371533333206204444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 801715506838388744) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023615) (lf 7305757406889440149516) (lf 2023615) (lf 2023615))) (node (node (lf 9887797112474035109892) (lf 1335420) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622121) (lf 9150449844055423057960) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272724) (lf 990873288258060308) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3359023) (lf 93461709930532) (lf 3359023) (lf 3359023))) (node (node (lf 14161240211) (lf 7084306408210998558736) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 105565330604086) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 909828286174543928) (lf 876645) (lf 876645)) (node (lf 3359067) (lf 8117477210822571278374) (lf 3359067) (lf 3359067))) (node (node (lf 8117414155484147122316) (lf 837755296490422296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 14362001484) (lf 1728707) (lf 1728707)) (node (lf 1990867) (lf 747672308155727880) (lf 1990867) (lf 1990867)) (node (lf 79173158985744) (lf 8117450201319434911804) (lf 79173158985744) (lf 79173158985744)))) (node (node (node (lf 2617434119) (lf 1116992774085738550) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 102265050841116) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605092925651) (lf 1044909887320743944) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248821441) (lf 8560280119092047478796) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956875) (lf 1117005970372755534) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 8265096200508301541416) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 111057050353700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211577) (lf 909824986230177828) (lf 3211577) (lf 3211577))) (node (node (lf 5838921751) (lf 8264961079325340647440) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 936856487451033668) (lf 7047274567) (lf 7047274567)) (node (lf 3539297) (lf 882806686598234160) (lf 3539297) (lf 3539297))) (node (node (lf 1564823) (lf 819750793317302296) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130803) (lf 8560117987306438590472) (lf 16712130803) (lf 16712130803)) (node (lf 1597464) (lf 8560226106682844512324) (lf 1597464) (lf 1597464)))) (node (node (node (lf 9740061028098481635332) (lf 1116994973108994106) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 136349911810076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5704818709) (lf 891817738975625228) (lf 5704818709) (lf 5704818709)) (node (lf 3457297) (lf 936830091722620948) (lf 3457297) (lf 3457297))) (node (node (lf 26940249612301) (lf 1117012567442522202) (lf 26940249612301) (lf 26940249612301)) (node (lf 93694038668630720082395158) (lf 8264979110216524578862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995575837) (lf 909832139229970470) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227973) (lf 909834881834975268) (lf 3227973) (lf 3227973))) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 6107389979) (lf 6107389979)) (node (lf 1548445) (lf 12885524544) (lf 1548445) (lf 1548445)) (node (lf 1621361843598311524) (lf 936859779543466058) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506557) (lf 945864778902454320) (lf 3506557) (lf 3506557))) (node (node (lf 15100813469) (lf 954863182198259736) (lf 15100813469) (lf 15100813469)) (node (lf 119860392116362) (lf 1008923970718318668) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712016057) (lf 6936642381429482881036) (lf 16712016057) (lf 16712016057)) (lf 819744752848519196)))) (node (node (node (node (lf 1204363) (lf 878307491728326696) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 14630469656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967751) (lf 127556167467103) (lf 131405666967751) (lf 131405666967751)) (node (lf 1056831) (lf 909804095509233676) (lf 1056831) (lf 1056831))) (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 7084369471799921393704) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553853078) (lf 860288693830090772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227941) (lf 8560136008302017871892) (lf 3227941) (lf 3227941))) (node (node (lf 936836693155217544) (lf 981863889643962384) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953443865) (lf 95665833738286) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 882810542271004722) (lf 1827031) (lf 1827031)) (node (lf 3539279) (lf 7453313359374526644262) (lf 3539279) (lf 3539279))) (node (node (lf 85837127663781805736280076) (lf 8265069165716397735952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 954868682440998976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040714415) (lf 666607514862911496) (lf 16040714415) (lf 16040714415)) (node (lf 878307490117713936) (lf 8117414170323392626744) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 4630814725) (lf 1116988376039227438) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 882810539452432392) (lf 14027448465) (lf 14027448465)) (node (lf 2105473) (lf 8560136003903971360780) (lf 2105473) (lf 2105473))) (node (node (lf 86321394720901) (lf 116561319460940) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681310224) (lf 116559507521576) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 105014769303588) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178801) (lf 103358119936036) (lf 3178801) (lf 3178801))) (node (node (lf 15944596496403) (lf 6862972500923845558288) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 8265006136212335362102) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 945857083193573432) (lf 942187) (lf 942187)) (node (lf 3490139) (lf 6936777505910978658346) (lf 3490139) (lf 3490139))) (node (node (lf 221199) (lf 963856087935844376) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 1015884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846315731) (lf 8560036922513145774088) (lf 16846315731) (lf 16846315731)) (node (lf 89620666875928) (lf 7748542341442337062972) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 10134560903) (lf 864793393975787578) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 864776895462899740) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 76972189581324) (lf 133605092909203) (lf 133605092909203)) (node (lf 3260675) (lf 828743699055018004) (lf 3260675) (lf 3260675))) (node (node (lf 11745222795) (lf 1008922877850550356) (lf 11745222795) (lf 11745222795)) (node (lf 1515699) (lf 7084369475098456277038) (lf 1515699) (lf 1515699)) (node (lf 53332555817037) (lf 115455096930340) (lf 53332555817037) (lf 53332555817037)) (node (lf 3522875) (lf 891813885987192868) (lf 3522875) (lf 3522875))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 9150449853951027707962) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 990899682979577924) (lf 6912794663) (lf 6912794663)) (node (lf 3211625) (lf 1044936275599491120) (lf 3211625) (lf 3211625))) (node (node (lf 2214830105) (lf 95662612267032) (lf 2214830105) (lf 2214830105)) (node (lf 963883583311200390) (lf 123159932829786) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880279) (lf 7748479262460251439112) (lf 16577880279) (lf 16577880279)) (node (lf 113262784528408) (lf 8560280156475442823248) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 92918464454789) (lf 12886237248) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994520702000933650442) (lf 981870486714155036) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510330785941) (lf 936853735249412108) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293461) (lf 7231925398996240449556) (lf 3293461) (lf 3293461))) (node (node (lf 82209907356971112272592904) (lf 1117015865977405536) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 864786791067549742) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890978005) (lf 1044926379995160614) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162439) (lf 936859778536783908) (lf 3162439) (lf 3162439))) (node (node (lf 14698127515) (lf 864770301614358544) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 119859653066816) (lf 516151) (lf 516151)) (node (lf 1621361843598311464) (lf 990906280049344592) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3473791) (lf 990906273405468720) (lf 3473791) (lf 3473791))) (node (node (lf 303139) (lf 12482723864) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 119855089664076) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389615707) (lf 747674506507878412) (lf 8389615707) (lf 8389615707)) (lf 13087506460))))))
set_option maxRecDepth 524288 in
private def p26218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e37186ce8cc71d2433147338e921cca338c7490ce11ca63a487288e371d9c38d46b98ece1ae23b2c7750ee51ce63ba87388d331df434c46678efa199a39bc77d0e6d1c5e3be87168db71df436d46d18efa1b423a3c7650e8d1cc63b287308dc31d9437046d98eca1b623a2c7690e891c3e3b4870e8d871da4361472f8ede1cba36bc76f0dad1b063b786c08a831db42a046598eda1962390c76d0e4118963bf86248eb71e0c31247598f02189234cc77b0c4915063ac85408d2f1d6c2a041c38d2e070a34ac69903851a4634a81c28ccf1a440e1400b8cce002a331c6630015197e32f800a8cb31964005508d8096121c1e5434586fa0d121a3c37d068d130e28a84c28827146420944178a32105a1f5c3ad07d511461d784509d4f11dc75343c987620f221d2c1fd074941ce10390729fc70ec47f15075841227ea829c3b720e940ae325902aa06f163c8295031876a40c2814c1f72051409e1da90368a3b0eac813408b8712022a157c389055d0ad61c482b4885f148421744d38a3a134a1e5c3b107950f161d883c487e70ed41f943f1876a0fc2214c521085110b6290842c86130e1c184430d870e0c32187c387061d0d5e1c2835686a30e141a8434f870a0d3a11dc207047508de1038236847b081c11e4465876e119211ac20704690f8e1d983e28943147c250449f8a3e127a24ec51f09390c1e1c3830686170e1c1854ff181be3fc216dc20b05b50a36104828c87c30ecc1f043dd87660f721efc3b307bd0fd61da83f487ef0ed41fb4463876e118a24cc51f0931126e28f849a873f0e0c1cf43a187060e821cec383073914be28d852e89b7147426d44d78a3a135a26ac51d09a9136628e84d89fd70ed47f5452d8a3614b2295c51b0a5514c628d8530a027147c809501b870e406a845c049078d1c4e02587128ed716642d546838ed61a0a158c235047615ac15846938d26070a844c03d07811b4e3b586d293a704944e9508781c6037c01443c187520f0273cce791ed2064c71150858712036c0455083833a1a3e378868e879301141e450818ace162a83fc4b3095e1294518507d8b2a153283dd07b20fa271c18b89c2a0fb0c8c18e8a9ea0f70c9418d832113e141e606181b69b4b41e46d28197033236326d2cda50326366a83ccda31b2a06546f05077823e1bca4e9c3a9007a051482783c086330c644e94aa382f602f40d749fb876a15321a9c38506a50c6618c831f062a2a8a18ccab706322d024e9c9fb13a60c4c5095075825e118a839c061047541c62b7856b0c790b2610282c888c30edc0978460a0df0edc230506d8aae014c2be807720d71d84336c7490cd941a61038567046d0d561c28354a0cf07cc061811a85670e2415950658a9e15f2831c2af0b3b16742a643bd87520ef2830c4ad09562f921d2c6570749417e2a783c09fa3102420383fd1fa14176256905b962a2e0c15d898ca0b341646e280f51c31416607c80fb1b25415e73681671b89415631786270bf519961d6858f0cca414e101809305091bee3a486faa0a3403c0a2467f8e9219fa827c6fd0d031b8c340504d8a86182a7fbc5711fed412e31986310c5e08c418781d5056941261c1865703fa0e82823c65703fa0e8a822c645072d410e0fc83a29fcb030c05e8fe500ca00a2820c6ad0d3540fe08f867a8a67195c29945f98be217e431e46c581260a0a08fc76d0d89046608f81c9023140f60b38e708a67146c0fe853285f30dfc17c502b86f640aa16cc0291ff20b6418546b78efa1ada81dc74d0d0f1dd434350399d8e3c4c1228dcc8473081c11c503781360fd27fbc2071fed1816302854ca06b0e0c1d2503382ea1312215c52101ce10aa818c09b07ed40be28981f120561494816c6ed0ea71d543a9502b83e20e6a814c51b0a0a14ba0dcc51d070a182431e41b7836e07140dc42138aa2084a813c55f00b60f52812c07520471a74334c76f0cd140860878084a03f196c379501d84b2084210ac1ff0429406e2f3816106151c2e385876d0de5406600b800f202f043c04150158b4a168431e50138bce058424e5011828e403e350867d8eca19f22f9c1c30e721dd434945ed8bda17cc31e408b8b320aca044c08b001a0222806c51b0a65402e1da80a507e910ae2cf842aa0130e2415850078a42167c2174fe58342069405e81db0256081c0638029034206947f2475f80d600a2393c52108551c1e3a487068dff1db4385465b8cb61bfa002c00500021564110471387621c4a356c76d0d591c3635a870c8cc3198439347018aae0f4a32ec65d0ebd1b2e33086ca8d6b197438046a98d521dbc363466587da199435a50058ede1aa2389c48b07950ab61c482ac878f0ec41e346658cca1c4a801c6a90ede1aba353c76d0d4d400636486b18ed21ac27ffc5590af93ff63a886778ece19da7fdc15b02be00a27fcc15d02b200a21d1c38307453fde036823a9feb1b6c3be877087330dec1cc4ff380fa01fc0144ff18c5a18ac14482b0946712c425784a314653fbe0e381cf03693eae7f78fa708023eaa7f7c40308163e827f6ca2b180212ac5fc4feb82f605fc1fb4fe9840e00742a2823c842307fc1084fe78c5a189c0be83529fcb01a40ed4fe380920f2a753c46b08e63a9a6cecfe31b3a00b40188dee9b3b3f8c6ce80371b193f8e01780350076363a7f0c1f1072d) (q (ReplayFast.packedGroup 6 0x33c40ec81cb008e0a4c674833d06c640dc0c58cf70136409c06391af887e04728d6d08b19e546ae678838d19d546a61e38cf2a11b423467951a7807646960a2900f0425468e2ab805307a9468601d8145201e08428cfc62d0c6e17ea8cec55720c9466e2d88129089d466602283c6a32f095c67551958b6e414a8c9c387071246460308234a21310ec884477f887e1dfa8c7c37d0c021a628c6c6d10dc9462e01f83bb219e08422e0c209040e0aba2dec5c10b7946263008612a30f00ec1065185815e07840cf51838566089c2a6518183f6110488450fb83921c9a3a9c0d521f506ee3a986e30a4a06ec262517f80ee1d7e811821081b3076c099875e81af035c06c8028a2fb14148bdc64f20f545e684d839aa2ef05cc3008344a2eb179418751738c861384292517189be0f9c2198fda86eb0dd41d1510d83de10dc886516f89e6067a8b6c4fb224545ae3528696a2af07e48ab516984b63b328b3c4f3224545962a983c0a2c70cd43289034a2470d7c8915161a2c2458c77382571ebd458e132825f1d7945866e28dd704b236aa8afc601215d45761698352a2b73fec24f5159863a054c2e982faa2af0dc41ce5061944241845ec5145a28a288a8aac1610941454e1af90aea2a3453c5ed84b51439453e25484ab1445450e32a9142826f12d47f64133826e04cc0ed4a8b89de13c426f8a8aa29b115424c514ba29613bc27989bca29728b427889c0a29305340d7514789622f4a8a2c4af14352a1e27784f109d62a1a8a1c1f906e20e8a8a0c00f002e021a89fc1f70a0a14b2607cc0f135610cc4d04c0f887210d4607513d870a05f40ed45318a0214c289dc6070a9944e64be8437172d44a62cf80e7085942660f890988d1310cc21c898282033ff4080422f81c608bc159419b88aa1272082c1e1020a066a076c17306fa0784344819b01da03cc348868302dd1a2634486850d06199c077816e9803167c89446578cae14ba546c5ff0c252a065408a8d09f63002540c4f309de2a0289bc043010544d638d8750a26705540e1513182c2127a897c0cb01922c8a857c643215d44b684382b2a2570edc1da84d4a253039c159471f8d2a1c7a893c68f033d449634686dca24705cc30090b7033d44861be86db0cce0d140a882c50615447e22a9012a1bf0da486f504581ce4112339c6730df944762cc82932011446e0fb852ca1f30e1487c511983a2047288bc17f0a0206d284ac1f1212944560c48352a22714947fe90e4a2231ce43a6510f8732067c34686eca21b032c080510ba19e0f02884c6532019437e8708287074607140e490dea20f1954821417b82f205ec7f950dd82e60d7c86e51058e721c62881c5650a9942f6322835d217944067118e1d07fe387a87fc5df0c7943f61f390fb8b26105287cc60706a616f62de863ca1ef07d487ac65507450a962c982a4a1e715f4878c65d0d3943be7f5842ea1db00e405b50eb80c6020a7bdcf7b0816100c7b64f7b9ee210047bd50e986c219141cc50e783c2438c7f2c35f1fc9439606482bb0201438e27986430a49438614386270c560d540e890b8a1bf42e43188354a1bb18041a350db8c8a435a86cc6550b55435e1cc90d58c26434e3b286e6a1a3089418681d50115433e35286fc8c07180c1f384c4a19b3fe418650cb81aa105a864c4310a55431e30484daa18b030405d8028a187136c26c84550a1d3f9630084f30c863f92860c2bb019242f285fc047018d42f61cc909b020142ee06d90b9850e4022349c7370d091a1e3438692a16f184c347c68f0ef142d60bb8603068d42ce12280fca163018411c50af9fca1492856c567047142ae0fb900ca153165c06e85ab205e10b2853c17f09b142962b883e2a1471b8c3bb50a18312182426c509f8282067284ec635093d426e33c86eca133192c1cc509781b6417a84ac64b073240b68168524a1273dc42038e22a077067c81d8524a1231964379508f83f6403283dc1f70a5d418e06d828720bf166480450458b3e4022819c593054d40be2b2858a820b0414345c6770d15408633086f8898717fc261501d88023be27f2c6130eca1d327f0c2531d990e961c183a48f0707d481a478183861d623bfc59708591df600b80808ef717fc3aa47758b320aba3b9c0471fc90b661c382d88563081c158476f8712418a3b6c37b205d1da6019905e8ccb024c3324319a0f60c623b3c37b20891b162c786c48eab1454819470187561c02109c1ff04251d2602090208e7f154480e42c7840a0b1a106c1ff04190e6e1bd839a854b0e04152428184060a02142c20305090a0e101828287df0eb41f745258a2614921e7c3ab079d0f561d583d485f70dfc17d42238402088a10fc201043d08861008220854f0e0415343ed875a0fb217ec37f05f90bde1bf82f685530e04154420f83fe083a13fc20304fd0b2e10282ca8de30dec7f0439786f60e5a1cac37b07290e4e1bd8392877f0ea41df43bb87520eea1e1c3a90785113e1d7844e87a30eac1e843d387560f4a1ebc3ab07ad112e1d7844a88a70ebc229444d875e1132260c5150981131628a84c4882b146420a46958de21a52377c6f10ddd1b7e37886de8d7b1bc435e41c38eaa070a346c7550d191c563aa87148e3b1d5438e46e38eaa1cfa33cc7550cf1002e371800a8d4b1b8c35246738dc619ca337c6e30cdd) (ReplayFast.packedGroup 6 0x289c6288b4d17130cdc5fc4b4d870e18dc0668ce903ae127c5a68383171218b43249159096a1b445fb86e520520e5c5fd836114f9341e3898c9e809303341e28049078d33f6330870499f71544879821299e700c41094c51870e0e0c679403582d230e46748c430aae00d40548467047e30a42a882110d361a8c34e865b0cfe19742be84ad07aa121417380071b4a051a4dfc0a918a226fc2408c4c937f072c0e98491137e12140d84cf98a3203540e14cf7921e0c5c4894cf38b960ce2678c66d18ef059c03b4c47824a4692024c46719d20e141c38389001a003c008802b009601140248235047a08fc2a185550ace0b6c63b8c471ae6310c677cca919a2348c2a8812504221a8c33f8ceb82ce0512623cc471972323c2a88211195b1a7432e857a988f0e141c382db08ce311c6148c35024a0834351867f028e31460ca848518a1311e1c2838705b60e241468ceb07ee311c201809119de07fc02983ab070a0e1c16d8cad0cb619641ea8127024a123c2328d2a99df12146704c77870a0e241468c8b18ee308462e8cef00a60fd4109840f0e031a6c32d87008a8316c42a04cad8d36461a623ccad1ace341c6238cd51a4e0eac101808f00a60494676918699df322c62c8c7718d631ec6108c5d18ca0eac102812500a6024c1098ced8cc61a8a344c689178e10d44c54ceb8c66074c240848509ad33a61c38389197b15c4036823c9927020c630c017018d30b601f855307861bf435282148eb705b403b40cd8eb6324c06682e905d646ac6774c1b8356053a05bc0910d4619c405b4b6fa21608525adc557079d2ade263903094ab018c1f1475b8eb6119c23b8c1a90c31a8c33f881e8eb732f401d875b10c233ec52a86a30cfe05140a3869b023e03341c2816919de0b9c16f8cf119da0d6c1b082cb16de16c423e8cf894c316b41654a55997a00ec10a855319e6466453048618eb632f401d8861185a2984351867f028e05140cb816514a929866168cbd232e461a52accf105ce33ba430ccbd00764664679855310c21a8c10a4861997a1d6c01d867f2352051a40fc16902890d962ab8540819b0334678829506c911be031901686cb31840668cf1197a0d9467e838319d6096423782e704e62aba237c0cd19e20ddc237836519fa32f467582590aa2207c01d82150d3e1b0c05782c288df0d9467e8cbd19d609640668cf1070628e4068c2e704e5033665e836519fa154440f803b042a1a8c338867f0eb604f41c281cb03a60e241c18359019a33b40688c61035e064c52a8147067a119c674828d001e023405280b719ee0f2c43040d1819a33b4068833d052633a2068c81f019a33b465e836519fa154401d82150d421b8434d811f0eb60e141c182cb06c616c40cb8cf919f611f484680d116b503361b28cfd197a0e141c182df027233bc67c825d08de0334530446f997a0d9467e82df19de0d642a8881f00760854351867f0eb604f40e581d3070e0e0c63081af0326293c0a1831d233e299a066ccbd06ca33f42a8881f00760854351867f0eb603340a3847108de33cc8468cfa819b32f41b28cfd0aa2207c01d82150d46065c1af8cfb019a11c48468cf294c309cc553481f99260ba440f4861880233ca40fc36519fa33bc2f5881f197a0d9467e8cef04ba0e141c18a61154d207e1718ced19de32f41b28cfd04ba154410782eb19e21a7432e8383067a33a410488610b8e298440f85790aaa1532530c36504e5218665e836519fa33bc12e838304e62ada1b2c3650eb632f401d813d10c214e42a98cf3220646cc0a3867b0e4246d453081cb03a6422c0d84a6199f618b40e5838314c229a4240852f19f229942708450a36b072c0e98383211a12145308377035d46ce65e88610aa633cc1b291a919f646c624283c4a35306540cb8c61052a33c2881c86108ce32f42a98c1b878a33ca430ccbd06ca00ec10a86a310c2440c06640d188ee33ca066c383173e19fc65e803b0eb6051c0a281df03fe306c1c28379070e0e241c185cb1762225c5b08b43160e45640b981530daa070c06880cd0cc521864309103997a0d9401d82150d421b64351867f0eb6119c23b8cf32352050c7f19102a35b16dc2e651a988ce059c23b8c2d079233ca881cc6108ce0d9465e8141032633c41738cef08da11dc67c8cf30b6e17342f4832904b60f246164861997a0d9401d82150d461bec33f875b028a051c430910318c2064c67882e702d233ba881ccbd042a1a8c37d908d078233ca846c4851fc521861b28cbd007633ec0ca84fb18c20f0c8d6475b824e049467c8ced02730e141c381390b860b6a1b2cc9305d60d941718cec86cb33c465e838507120e0c1b2829318c233ac1468037011a029467b875b10c21a8c338871319e6100405b835f1721218665e820d04aa0ba4677475b870a0e0c5ac84030802423467d436599e21d6c0218cbd070a07641c18ce9067a217c430829706ca0f1c6798553007e085434d86a10d5a047c3709037050a0d8c67b8009011a062c81382cb018e16b4881877e86cb0cf465e8385070614dc29f858f19ee026c5ac83f706ca085401f91a886cb1a6c350811f0dc20b2c1b18365025213ec67c84c719f51d6e8d88cea8d7b1af43ad51b1997a30b40188257041a1a7c36191b118c203cc16151b1997a30b40188257041a1a84370869b0d5a))) (q (ReplayFast.packedGroup 6 0x8f400c800d01862a9c244814e954f0e1c1c48fe9040e18cc0e98ce107fe335481884d712eb16dc2a643678706031c4b8818b035605341b38ce109ea25d2224ccc1071a30a40ec81cb07060454224896e86c7154c1c383890ace08f40279069047e09b410886a30cda0d8c3ad8c3086c7154c1c3838920d208fc10886a10dc21a8c37d866d070e0e242b3823d009e41a411f8aa700ee1a8437086a30df60d8a553c16d06c70bac1c3838920d209b41718c350ace08f400c8017001a30f41c68c3d070a0e241e08467029e062c1b1833d051a30ba514cb37063a2e0a334c341070e0e24834823f04da33a46a78ccd187e00c4553820c8abb0d041c383890ace08f40279069047e09b42ae8ccd187e3294018816500ee19a434e820c8abb0e1c1c4906904da159c11e8019009e08fc674855d0aa600fc5148c2519520844553c6a30cda05b46b34a29807e154c10886a30cfe19b423b8169028a04943b0807718691d861c283870dfb16e416d455d870e0e24834826d047e33a46688c29191e00cc0b28d670cd619f42ae8477028915760928127198604e466e455b8356031a2a0c08f012234040b58d52889333040798c5c87ab00fc621438f851a0a5a1a0c3870712159c11e8017009e0034834823f04d609b46748cc51a5e30e42a9803f04221a8c3368075068203ac0638387071241a4135826d1872331401f823f19d2154c10886a30cda1bec1e08341071e06ac2398d40871f0e1c1c4906904d609b461c8cc5007e154c2b3823d009e08fc64f8cf10d4608421a0cd331a1a31bc0298d26867f19b46b340ef806a03bc17bc2f70aa2153c66642f79ac6154c67240ef806a0334674854103fe0f546b18d73007e1bf46838c5500a61d84108869b0d4619b437d807700ea0f0468e81e70cb61ab40668ce91ae600d46b18d0718aa014c18883a9183e0e141bc8387070603bc0798c8b05260a546848d4d067e112419b8a9f154e054c17b433f83ce307c1bc82bb071e1b146bd9027081e0f4c1e8853b0ab615740aa828106820cfc3c04449983e033467481d7070a0e1c31b8389070628a4598833d1a5a04e456f827d0942361c32c8449167928a61c283790706054c17b84b316bd0bde19e833f05ee1a4636986908ec3315412b8d1c8dfb350c37e823f04b6464c62a46fd9a8600fc6748d73070a0e0c10886a30cda1bf462a80531a5601d465c82e305d634b46a68d1d04f203cc1c68c8b154e0a4c3b046fd807e084435186fb070e0e24030823d0a86467c37e4761867a342237ec3c108ce17321eac0cd006a15041ea85e9169a2d9c37e8b67070e0e2401f82110d3a1974514806f0ec2155413c8236945328a42bc4b67847e097412f919318712d3606685e9070a0e1c1c48d07066e08d411b8b4d002e15541468b6f0ec2097c61a8c2f0b960ba41738c25187a11dc19e8b668ec300fc3b04b6f819a341c01a8c3f04be1bf23b0c2110d3a197483243d5819a00d42a083d508ce1d843b1c03f16dd1d8601a80cd0dfa08fc12f9193187d1bf60668ce9006a353c2ab8cad041d0f5606680350a821bf41ea87630d4a083a37ec387070608fc12e825f23260ce461c43d5819a00d467483d5137e353a1eac0cd006a1504674803f04221a8c37d83c107aa1bf48818ca88dfb11c48d68d6c87ab033401a8541007e084435186fb078211dc06680350a8231342ab803f04221a8c37d83c10cda1a6c32d83d52206309468385eb193d0f560298d67094e0f522a0cccd0a82339437e876119d233442ab8387071217342a18237047e15ea3b0c7610df643cc6479103870e0e2417485cd0a8608dc11e806104f143ce01e83c1171311c48d68cdc8dfb33a466883870712119c879823f0dfa30a4030823d137e1d743b0865b0df60f041dd8001007231745c48cd507fe3384244803d191d26fe2ab857a8dfb155c029846707521da4379865b07aa1bd432e86fd0cde00cc4df919ca1e70e1c1c18319067233122a0cce919a233941c38389233e341c19b8c29046a08dc5a680170032150c66185cb070a0e241468cbf040a014c2ab83a921e61bcc32d83d307aa103c24783f520de335466e858f0a8143ce1d4876905d23fb623b8c8e989b00fc62682109acf014c03b4d2b8076059412d917e9a4f03cc03a4d238b6e04bc241906e9a0f09a48c94cefa1e6083a626c69d0cba4672621d10b04212d361c28387071208d411b801916992fee37d83c097e302641464b898aaa409c20783d2945333a41c383890aaa155c11e80611885289e35186fb077d26fe256807682d70e141c48049814a0a3201ac0cd19d2075c1c38637071201240b5849f1712289c389908b078e00340228235188631546128c21006a26fa513c63719d2075c24f838707120f2c00680110096011411e8c251886150c8378c4d092211b45f8413794522fdc09b8a26971303341c38389171105ae02480cd17f605aa515ca2b17f32fe45a74bfb99d20e141c383890e260f1c1e2800d002200ac2338235047a08fc2a1856705b62fec6778d7297f7072c3168491142e12ac0b38bbb196611ec2974a29891e3fb425484ad14512fe618a831d171d2e262b3823d001a0f1a5a6c54305b505ae1c380490c6e033467481d7093e0e24513816b02ce05b46838b4d07962fc400684b3171208d25a6c637019a33a40eb849f1a0e) (q (ReplayFast.packedGroup 6 0x113c0b384ad187e09bc17b8fff1ac509f601a8b67007609f46a3820d024a119c34d86a3023e19fc16481470b62065c6ad847d1abd09f601d8125006a198c10f408d811a09f41504329823e1a6a10fc3290d36084429c853505921aa410f43298d4e047c1944663851e19a2150c29518e509f60468105052a31640908c6b04fa0a44632427d824a30642a9803f075211dc13e82e718dd09f601a8201070a0de41c3838907060bc41218b3315c62cec108834305360a8413e83770d46198c5298b5100ae078c874866b8cce1b92319c1e3221d059609481648a7b154c228c03f042905962d88450811b041404681651a8d09fe67c875882cb328c01f85530e1a00d410882411a1d02360828121006a05946398c6b18b200fc2a98125042a1a6c351869d023e19fc32e82ed011a0b2c29e85ad0b9a17a42fb8c8b048e4192046c125011a11dc0a3408d867a319409283a9070e0e241c1835f06b62d0c583803504020e141c4821b0cb202341464165820a04840b28ca51a3e0bb42ae8d01067a344c0928035070a0e24120829b230e2a5434d8337023e29842e64165807e154c10a86a30df605943708c9a82cb00fc2a982150d36047c356832708ee218419e8165050209fc29f8009059505960b28034864f154c3b141658536325a082c121199a31740828165064e323c1748cc4864f33246618327031600f40928477028e19ec33e811f0df2157465f833d059611be29c83c0877701042374327999200d41c283890706157465f8cc1067a0a6c57d8a4306c22baa0b2c29518b9041662e81050cd60eec2338cc3006a0bc41888385070e0e0c66482ed064e337409785b708c618cc0b28cbe8c67011c31981d302d6306c26c4327806a0bc42d8812905921b1c36b8cc104920e34193466b85d63fb21ddc5e908ce0eec5c48c8e8777330c2ae8cbf006a0bc41c2838707060bac664816599820cf41c68b30820b330c01a82f118ba18cc0e981050a7205941dd866b191e1a844fb8cdd091204a467084d7059240c43668cd50e5212fc228466b824a00f40a2903f05910eee2ae8cbf006a0bc41c2838707060c8c1dd8b3082cb157465f816507770cf414a8cc882cb0e141c38b350b962cca082ccc3006a0bc41c2838707060594647810516762ccc1758cc906ba2d42082ccc302ca323c082803505e218b40e583870906122466e852f0b6204a416486cd0e52113c2558b48820b323c01a82f1020a04a43508cdc820b323c01a82f1020a27dc241848919ba33842d88405059241dc1dd4105991e00d41788c5d19b22fc45a68b5919ba00cc2d882c90d9a1ca422889f7070a0e1c1c1814d0cd627bc4f8890f136a05dc1ad810497e30c4401a8217070e043c66082710492270a5acc03505e22d3466e85b105922fec36649f7870e27da5a6c03505e21a8240fc1ed21791a861c3848313ed05960b28c5c8cd70e1c1c4838313e2275c15d890e8653087c29e82c882cb04f4188829505d904861c283870242317417185b905be0b8416d8cc51992004400c855d197e05946608035070a0e241c1829b071a2bac522835f160d0596664855d197e030c6628c8f006a0e241c1816519820a6c1c689da82cb05940418c2882731a9c1104121827200d419485531ab60b7c1718d2f194a090c01d8121230e1a8c33f858788da207a194c139006a0e141c382e30b0e00fc33583291906316409384710b720b7c16d8c6f0022006412182110d4619fc0a2816501063082194c329169a0b7c3504b4d88ee0f5259ec5b90b991d860208c928db3004400f80c68d432cf401a432996b20a5401a8243007e328c10886a10db20e141c385b905b6004400c8c97071a1d842f4832902da020c6124761862200d410b838707060c6404182708cd7161c171866b0ec2316401a824301d600fc170821119461a7c3618c97169a21862ae8c948ec319ac2c38477024200d401f824310c20842090c1210ec12dbe1af8b308cd7161c171866b16b200fc09c82df1a7a11c46214b5985be327a335c03504820b7c686458785c619ac6b18c73194a2d642c34b678482344a5acc0eb007600d416f82e11a5e351c12182110d3e1b0c6898b4d16b1161e2c38b598aba34022c3c0351a26090401d82110d361ab4100829b0d8a354c04d83b51a2604e41058633070a074c1c3838907060b842dc82df1a8e0b6c697903100220e3426b854d018e2a5c2c385030b992d3614d838d057d2cf612082431a19289e01a821704e119ae171866b0272289c659846b007e00d41238aa7a216084a513c66b007e00d412382130e1b1a8c37d86e188ee0f02335c035048e083c639869b0d3e1a9c361866b187e01042ae8d011a2600d42ac824705360884160804f01d6020a335c69b0d4e31cc01a8559048e0144110855d0cd3340414d8d128abb0e141c48bf088931124019802d18e5112661f803918410fb6632816b18f50d9e38683ec86c7408c8c343418b6e41ba077c38507120e3a066ca27042100d60668387071200d4077906904da0d042ae866906c600fc0198c2886c70e1c1c48567047a005c006906904da0e0c1b18cc105d633241c6844906ce03ac06381ab154e2dda1b3c387071241a41368567047a00341758cc905c6330c6148017009e08fc1c2838300ea19ac3708367167a2d6419e8293197d2cf61c383890ace) (ReplayFast.packedGroup 6 0x1f4c18e884ca3d31e5c18e8788a3cf18d4114901b02c2310c8db84a09b7b36f412b8eb2a3cb0f9c0ba8b34a3c7006c1f051e1840e09c2335c15302e619aa8efd1bd20f947760e3849ca3b70cb48da511585aa44528ecc30b0612057411c51d783aa04728eac1d50235474e22b849ca3a313e40ce51cf859a0d4a8e6c20704160c228e5d18f0c020d7c3b88610a393166c2a651c785aa0d4a8e2c45b18c9470e1b68352a383011c0a751bf85a20c228dec4572377127424c815f07c146e61db83b3093146de10583b70b8615328dac2d1061546ce02080869ab708241038d5aa357115c24c51a9879a31aa64acc9504c245828d2c35d2311465e3019105a20a33828cac4db039e1282347c5ff02ea0676308868f0339464e2e8827ea31b285c2198a18a30710cc5bc5177886631aa8b7c4b515a145a612c82411b7d459632181eb18d52d460938b509e73459478282411e71459612c824d1d654556132824b04ae3ad273ace7504e9451e05783611935451625a897c981f303c4cb51358ba6463a898cb1d086a2c8a893d127163610d45905127886e10e458c5117859a406a887c161061d0dce1b990f6a2171564656853c8d8f05cc0e146ab8d561b1a881c1c509ad44061968272a1fb3bf412b8de69bdb37b413282591b6143ce0e7830ea05b054c6414ded9e0a095c6f646f18c9640b437850e997062e0425a8a0483f30ccc0fc50e58aae33ea1e1c03f078535b60298d6d137d438e21e908e8ebf00c43af4135826a076a86bc55f07ad4096018866900a64092354c6a9137d43060b0830ca17b0ccc1d250a5807e084209cc1390d35426e00c8082a11313644bc40cd807e03327fecffd01fd1b1e2af86c6a0ef071c806505383c60d843b3503f8e721b9a81ac175224e2a32811c431201906060c08ff2a023098c1248eb4a00701a411d4fff9ffe375c1268db89fff09941258f229fdb017c2504fe980da08e27bdcda7049a36d2738c64903d239c279acce922891e0631586350bf51c1e2e981530f01088680182208d571aac383851c9ceb01b41f04d41801e3502738d159231a0e5a6c3c6ad0d8935ce0ea81149adb41ac03a41f983f240d26b3c0630d65357e0be83529ab7036c1564d41802e020a69ec1f3035d34ce20d90269a57018c1f04773840e1dca10ac5b1042916762ce918285b3152416c414582420512575c03d15d52a9e2a78aa6988f00ec6234c4d8a9e3132693c1e522dd341e0f690c08ac315842a64cf9806e0842679c54f21111b262ac86c894c300e45304cf1870233e2674c4b5228d338606a90fc8c0705dc3014cdd83da4392659c553196508a60ae822899ab0d7c8bb453183ee14c2668c1e321d133260fb911699870794871476987521da2362c2030d891bc632586f0997f120c8ca477f81ba1dfa659c03f077d32a60e281d10235328e2ab85591e69327e64f8ca310f60d6c4094ca386ba0d843fc4c9f90be22541af87fa993710d406581ed0ece426c07f4c95a2c209541318db49927131c1fb4c8f8bce44c21bac5610ac618f20fac1f506e9320e2e982f898f7140488d4c71813202548044c6b8a4a44d420b4c6582fe135a62cc06b07bd31560e781c70361310e2b483e0987b019c0ed422984520c3261ac26104ce45a2617cbc109622862612cbe718432f542588a24828b051463947e5806a09141208c308fc71f8c3f2854c9837078c0f681e9121123f62f4906091d723ac25588fc982b144c28b8c14946b28cc51a8a33094e305260cc5ab04ea2fee2ca823c97e318c4393476d8c961db232bc1fd0cad2e260fd844102352d9e18b8315146912fe25f840314fd2d66030808296a300ec8088210969b15442bd4b4980020f0259dc7070d45161e093858695d711c45754aa7807e2a9a37ac0370e7d0f4e20883d28aef15dc37a46738ce60efa59ac71f08292cce0308086966312fc0b245778cba15da1e9c05b0abe0f4a32fc6610cbd148628f852113692bae20083c295c7434c3074a6188160f0a529c30b061a0b444fbc22b0a990a9606a82a493df12e439786f48ebf1d7c03d49b580c60f7a4bac6430c2d2186304818906a91d8e1b0835f13f91ca629a83c08e1b19142ff90d68df73dec88046e19be239d42008e708daf081c13946cd80da4292365c64d0bf51b262a7857d8bd609442be46c780b60882359c56507c11ac612c8cac8d5343c410846a18a0e05fc287467d82fe136a334c25f19e5198e2ab805307a515762f3915487db005c1fa4329851606141a7421582520b2c1948214850b00ec19e8125050a1acc35686cb0d360b2c29c8214828b05146354281a0420f0a13ec241042105160a282eb18e10516174803f0aa6085434d86ad023e1a8c37d8145064e09f463282090d4e00d4316863718de0bc41218281059216b42d88c83076e17342a685830bf50a061048035000e04a41118c830aaa0edc4ba427d867a40dc63d847308d6321c64185b7098e414a0a3c03f22c90516233848309120f0c6418c870b6204a41ff82cb067a0fb2046c105028a02342338326828b0234082812118e60a5468f8035194a09f41788d2f024a00ec6a38145042a14dc29c855d1a020cf48c382cb04321b243588280828b351c68f8ca5024a00ec233869b0d461a74390867f0cba051c0a281971abe314411f812508ce00d423e8d5b0b62)))) (q (q (ReplayFast.packedGroup 6 0x28243e98a0713b615346709115141d252688a854c925f2d0c15d8ae8924f2cac2cb81f90b2218d44d2918d12f624844a489ad125e25a44cf8c1b0646249c4ab81730c02146406a8767065a485a8c6c9a51656165c0fc85910c6a482425a8909121a249448c84f301aa12a4257891d1236245c219918d24560f348a649a59656165c2ca80ff03f218c41b582970b4608248f58921244e12cc2e489a4a3d747ac25a89090f12249448c891722960d842a684331f86445428551df865a47e2595c59703f226ac8ef8a4b165e491c9248b2b1985492692482bb1fca2be2924cfe516bd491e0fc89ab14962cbc279883f1122165c2ca80ff0c620dac2d189e5164e153405791150a16394a922cd4120c1490e0a681b6a13f13e484f5089a1ba1b6c3b8918909ba13a48444929924e24a41af895ca4831b4436d91591feb0a6c86e4b879fea437207fc62b170e23f407f49ed93da0aec50a518d924a243448c8917123e24442729196a14f140485348fd8b4642aa07fc62b170e07d407f81f911fa28448c68920a47f48fc3d748fd83f203fc3158b8703ea23f291fc88b057620ea47ec8fd1355255e912897b133e26b44ab896903d214642e9835d231e1b94909488d8f6220f415d888ca44b1924912523d819603245904a13967e0aec57249ab942626aa91dc041018d48d65c684fb175d451e26e852a97172e2c5c85131857629245968b1b228e2c825d1c97902ea24a2493c35d06c2249a5c3c1f90b423184916906096330cb4880822b0a9a0b448984a8183d2077c4944a0d86d60d5207fc62b246e165c5d180ff13cb10e421b8b1905762e1a07fcba30b2e2a0407f80c5017a12d425481ef0b2218d44f282bb01921f4450a8a0714122834277923493cb07bc2c886350f8a27b44ef89e113ca13bc0659235a2b60f3491540ff950212d45d185a103f207bc2cb864701523184830806f01fe19dc3a8914b0a4903fe0f780ff096a032c06489e0a35312d43c4513185da17240a74bef84f209cc030922c92e325044b9897119c225e25d1ca8103f241725c7c27904e601845fd460d8eca1832448c8910f692cae21c843717dd2c9e5c782bb1639292e53382bb14952a060fc862b246e2cac315923723be07e441f8b2f0c86165c89781eb0b2218d454080c5017a44c42558b2705762e5c5c791a917452c9e32185910c6a2c8c58e8b27235313bc8d4915a8bab0e0415d8699168217545d15139960a0d7457c4a818c5648dc0fc8b2f0c86165c89781eb0a4616840548c61150241840378ffd226344e415d91309ffb3ff42924b2f965e0aec5d851df83f2263282ec4b5122920be2cb863520ba12cc41791dea3df0aec91a91ef13b948e63448980a46f0dc48f651f98c6218d41b582cd23f20d4a8f7d05d096647ba91ac2bb162941de83b91b4a46713ec4cb523182a2054c8da8958934f05d40b989a6a1af016c86b522d8082020a4ebc2bb13ad33de9168cf7245f0c8c18e894ea45b25f4491831512b148ae3218c6aa4530aec0f6921313660d844f6489191220aec420483f911e0aec41f52278f5e1ec483e521f8fa60aec3e3482f905e0aec44051f5857628128efc87f16f6477c5be51ef8b2e18d4417882d23de2c324d3c96b23ea269a8caca11231b0aec4f44b2b93d6248a509cb2b05762eb24f5ca13057627aa674cf3519d212cc5e84e75802600840634b1396260aec4c54c61801a31820fcce7503f24634061807d0b2e310c2d191d52139115e31a84992372115a8c6d18105b1357e1bb8149035d07e68c081f899df18c431a91949947328c2a88cee8c73463451041f983f2165c2ca832d23ce0b620fcc1f9062239d403e8bfb04e618c431d86390c6a40524ffc84d062e1f2a0fcc62b03f239d46af8a230b2e18c43eb8a210faa26ec5028a170c8e48248c684f10a4a1d5c377839706b20d6c4ff8181243d47d61b591149abf39d48fa86350b2e16546af52258c822eba42cc891062a216242bc88f062a215a6afc8b511662f946af907c9ca30ffc2058e50a43f0d4c90f8354a4470d6c576432986d60b34194522184f60a5a90fc20b05160b4c7f940a78516029a0c0c185030148760fd80dd087a046a90dc30b04d20c3a90cc0a10519485e89086e4a42b12d445752138c920e5a908ca6516ba0d7c5d7520f825e053a906c5a3023139d631d86310c7218d42cb8595202a168c8c08f4105b239d424f4a5786ba295a332c33d0cc90a3e318828f06a60a32905c06917f548260f881e503d626e2903c49f05b1481625984ad1799129650d8a1d094a288a901cc8f05b148060f980c30229475e2b483dc9ae7071c6b9506184ea09e41968bfa968f456c16cd15120c105560aa8153168d08a611482d8a2b746e48ad4f41838e475a5fec4fb09d22ff278dcf1b05363d028ffc097012a076a8fec06707c147ee89a86e4a233071488c51f9839e0c2a674cce917c9460e5c0918316ed47de00f814ea3eb12d447e4b9b896a2e6a8f9d1cd109547560e391d49feb3fd48c451f18b2a165c31a84b3095a1e8c3d0898523be261a8f7d1df161d23f62ca85970c6a12cc47e91bb11622f44457845788ae41f28f6c333073d46ae2598b7a973712cc5cd4b8b89d22e2a8a7c6010bfe2d7488a8ba69abf34ac79a914f23562f6a1b6c36d05aa357a8e2c503238947ae25a8912909b) (q (ReplayFast.packedGroup 6 0x1362076c0ff06fa186c16080ed043a16540fc882e843b077c2cb8323057612cc1b087670dca1b9c3b283e9043a006c41a85a120c20d9441843e98b2e20dc00e83610b424184419836580de02bc64d421d8db61904315821d06d6168c1b2914723110d962ca854d0b2e18d457991bd095a2bd210ec597052e168c13d866b21ba2bc420b8aee81db1654315863506ca225444c854d043a0d641b585a316c2187c0768311063a41dc49740ed8b2e2e6428c88990b2a22542a6863501da05045cf91bd095a2e9210ec8990b2a22542a685ad160e225c4498597173208fc14b85a10b46402c3358b91051a02bc21a800f002e007c72a8e0b1c962c642a8820f07d224bc5fd86a50d2e087470a436583be165c2ca863506f60c8c15d8843108a2c942a6851901960d9490986ed08ae0dac57d81730386187e0a8815323b624ba22bc597164a168c58f8417815e10d471d4365908a210c1ac835b15f6168c33542c384120a5a160c61b03be0df42cb859501fe07e42c88635058210c420b864108ae0d943ce894112e61e7c1c080d50a32153430f836b12ba05cc3008707129e0cb4161461f8f3e1e742cb8631052e09ec805866b12ba4864844436583f2186c1608431082e115c0ef837d0b2a03fc315863506461d9c372861f0a321b041b583650f221e5c2a686bf065a41da35fc1df06461d9c37284b303f2164436386bf03be0c8c3b386e5096649042e489648d8f190449f913512791b060fc80ff0c36105c22b81df06461d9c37387650dca1b6c320829704f64374360896109f6185a360c0ff052e08242d081f9058210c41be862b23be19ac00a801d01063062335c5950c6218ac2a682d506a60714806461f83be0c8c3b386e70eca1b9436d86410b2e251438f836b12c6490466a8953058a0cb480d84ad1335115e32081df0b2e1654318859106b224a41b091df0f3a25044b9879f129e15341c080d50a3244545d189790bfe1c1a20bc1f9131d0b0630d81df0b2a03fc0fc823f0b2218d430f86410cd61ecc28c80b506d6168c1b282c1062248bc191831d23e625043cf895d0a9a0e040b98601058746d40a88161038625dc2e88758858307e411f80ff03be02d41b583650a3219042c882c112820b0c4ae83810d8205cc300869d0e0e253c1968e311dc600dc10642c183f208fc07f81df016a0dac1b285190b2a164431a837b0ece1bb4372871d0db6105c20a83cd0f2e1e442a682c108ae0cb416891b5203612b40a886c712cd115e259845724821afe2e4895488af2594256845712cd0b06160893f0d7e361c86e4791840e1e443cc85a1248244043ca479783be1e4c3cd81730c024904594879686cb03543c98791096641f42e48946816b165c2c882970b42168c1048fc51c763bbc805855103fe00dc37a8fbd0d361a8c34f83ad012219c436180b505820b0c1f4840101aa0c8c3b38fb30dda0ec438e907d082e16b41b247b38c82077c2cb863512e6251419187670dca1b9c36d87650e3e0dac2d1896302e6180492090dd12a60a741968d3b22411c7e2cb87ab0f5218c414b827b132241f486e84fb12c62a3488a899c8cd7077c2cb863106b224a41b091df0f3a25044b9879f129e0e0406a851920fa054c88a897117461c7a30fc1df0b2e164431a87b912fe1ef44a689a306f60c8c06a85190c3e484c37686e50e3a105c20a866b06d625b40b9866720fa05440a991db12b519ae2cb89a30f7a1eec3db87b90b42168c7e28e3b1dde266483e85510dea155c1f485ad22d5187e2cb89a30a320dec3de87b903be18c42c8835906b625b48ef899920fa256c88a815323ca26a230dc37d0f66186c18881f9107e224431586350b4641f483b85a1171d186e0fc8597124e1ecc30f861b0fa5187e21a8b268c37165c897883f03f2249c28c889103be03fc4ac89a706d6168c83e897d0cd6186c30f8645160a2d7c5a0817302a6070c36a86dd1fea0bea4bec32d12fa38c2335c66b05762d7c5a0815301da05042e48b9c8cd7077c5828af915ce0dec3358396934f168c71d897d815e2c9a4acc83f0b2e18c41ac836106be0a5c5af85a3164e402c83e80af222a392c1f38ba88f6707e42cb89270a321f4c0ef863512fa252c322836101aa1ecc1888cf723f225ac0b9860122421dc491991888f6707e42cb8927129603543e9897d06c219141bd87b30a3222440ef83970dda41f40ef86310c6a269c0e1815324620cb44ac49a18b220a5c2d085a304f63f1477782a9042e328a493c9a116460aec5cb47d3965e26ba1bec62b246e0df2111c05b04450df64938ae9232a249c57489a50b2e48f4595922503f203fc3e985910c6a079c5248b5d14ca2e541be835f02e6180428c870714260cb48908685246a46145c64a4983ce48f41bd83230576292457b8b2106c205cc30085190ece1bb437281c302a62b94594c32d22412ba60fc80ff1656249c3e985970c8e482457489ed16520aec50489b913fa2cb621b90e6965326cc4ec89e109e63f9421b852495d312d459547d38b2e1654318836b23be0a5c2d08209171e0c443e99225111a284c2a685d3222a0b541a98171232a26941bf86310b22079c0a98ae916062e9c5ca914f0a2a09fa574c2bb2262292458d8b2901e60d8427d9034934b2ebc15d8b2c8fa70dac323920913ca12d48a585250e961d5c38b86ef2452) (ReplayFast.packedGroup 6 0x478a4b9c54323f91bf637e82ec92433d7c4908ebc92e3018c04246bb839207440618d3d1abe052c06b42a5854a1d4c38e86ba92d7193c80649698b12259e32685aa92cb154c23881272341258e676820c92c30724045495d824e04947ca495b8d4234f42874959832a0664737495786e2411a4aacaa914760d6c5564953814a01248ae80288bab1754908447f835611fa4a7c1e7150125362ef91d2929717848da4949863a40b24a3c609222925162c990ca86db181c1b6493f8bce4302498c5711fd103661d980d8925f146459a492780c6017c903491f80c63fb248ec91d123e28d2492cf1704863b32491c41f188524861238f0c91d7004400c80868fdb1fa447587ec8fd324843f484ad11cd248625a84a90fc5247e83f891d97a22f4c2548bcc923728f4555835b155d225e79c88969233004c00d80869223018c621490f87f23d823a2c1cf09ad1bde3a286f692130ffc72548fd9c160fe4704485990b238122b5c56b1ed52266204840b1edd225e7638f81048e3c4a2b5cebf048e3c3a11bc56b046d20961438a0c8fa720943e94893955a2b1c19189c89123129c56d42539b8a3d7c1298f0c911b2ab43b68ac490b33ba42008eec904b45548b48f7a8f871f0c41284ab1051215e12d8db6909b024c84848438a7a433c659483f908620fc6da8da704a236aa41fc83f04ba090c6df483f907e375a421c84304ce093c12d8eb49087210c75682531dcd210e12f82451e4520fe1238db8906b15641238cfa88ff011c23f920e8fa720c46e887d31b5120c64188fe11d5520c612f82451e2d20be6e8825d1b511f4e12f82471b6d1f4655e843315891f265ec84a714411e7e1ad879e8f8b2b1c56284a915811eee19c82dd221d1ede5a387b3916648543ea47ab958e2b1425a89c88f4f2b1c55f84af15891e7e0b986328f2f05d40b98b68894b12949028bd3094e2f6a3c8c1e90fd1105e5b38417064627e2363c1e903c626ea20ac6c708291c7e79a8ce9144103362a980cc8e0f0c5c19189f48d8f27fc191884c8d8322d425a88b08d7f3cd45dd469990ae1fb234bc323062e1f22335c32d239a294a30fc32d239a058486091b513ed045e0e381d5022d186e30d840507f63ec230dcfc107f23eda2eac5d506ba0d8452c45d596e60d6c54745ad850e05f41b7835481ff139407f419d8c0205cc0ce445b81520a5a22bc19b0a15105e5b38b54882b21643f7437d86fa0d741b08a5a86fb2a441ad8b74855310047d441f9925225fa076c1ef06f902d631580ed11fa02d20bbc50120f503fe322835d0c06428c8c440b58c5603b40fa85970b2a18c405a80ff13da27ac30d921f0c8205dc3e889db1422281c2a681ef13ca13bc292874b0e2e33843a98a0f07ca19f422d845d1466282a0bbc62b03ea186c06589eb0c82487c3188591057607b43e289e9224e277c2a684ef0a4a1d2c38b841507ca0f9c4f3867d08b6117451989e281ff02d431580ed03ea165c2ca80ff03f2079c22b82a91356223491e923f134a153431581f5172a146491286310c6a0ddc8a7836d052e2d74805921902ee0cb48da8fef0b9216dc26d850682ef2c0c1c086310b222cfc3838177174e19f422d8b9a855312d42cb80ed06ee03fc14b900b04f60b0c05a862b03ea16844f2851308ae079c2ca81f90c62164444887d3124e44bc59384170a9a190c277836d0a4a2d7c3a586010d6e1c5c1548ce1042e2ea4880867d08ba175222bc0b503ce168c31580ed03ea165c2ca80ff03f218c415d912708ae26ac446923f134a4894191854d16360ddc1b6829715ee402c1ae8fbd1c76484c20186e70eca462222bc0b50b2e0aec89381e70c5603b40fa859501fe07e43188377058612d420bc8910fa62c9c2a684ef06da2be489c915e816b18ac07681f50b2e16540fc8631016a245c492891312421e24486892312321e1c277864103e210cc2a685250e961c5c3a98ce107ca247c33e91c508ba28cc48d40b58c5603b40fa81f9016a45144bd40b58c5603b40fa859701fe07e4318859106ee0a5c80580b5181e0c8c25a89ad132a489c1b6896912ae0d741968f9b07fa38aa1f4c7ab08661e9a05ac0ff01da07a40fc823f07d212d41bb81e90b2e18c44d6899f244e02d41ae836d12d10fa61bb82c30c5607d42cb85950c62164444889ab0fa6249c4a589970a9a190c06a84ef06da48ac292896b079a1d2c1ae86b713410df605784f1207503b61f480ed0c5648dc1be89b9057626ca1bec1f901fe0df4076841708ae0d641f4862b246e27b42d686010b2e186c065851913d6190431a81e102e6187c19691210ee2184c27d8a070576277a30fc9ed0b5a18042cb861b0a3219042c885a1171e0c4430f918f0ba6275c4f8461f93da190437287712452184c27d8a068c37278415d8a088b5b27f415d89d888af0a5c2d0828d002e491220bc36b0586168c3eb866a87d318ac91b81f901da2424492891306c2306c49183e90b2e246428c8641121a0e043c387890b2a164431a832d23f215348da91e71222054448e81730c02464a1f4c1f91226165c48c85191246190448683810f0e1e242c8890f19ee174c90986e50d32463c2ff8911123e1654318836b129103b6315923701d90d96057912281db03b41b28a4b03f2165441781f90b2a47bc1b2c0ed03f247c449842c19c6203cc6ea421d89fe))) (q (q (ReplayFast.packedGroup 6 0x14ec3568282827304e410848cf9262039c4f547dd82fe07dc28081b28b8b176c24c45118b8a1532212d07d0b55108e35d9066856b14b429581c50c9e25ac2db84810b99061e15a85190a2a2f14218842318f60ad43118519038206f430e8517030e150c4d78a6d0862108c29982b50c4614640e081bd0c3a109422a8bc117962de42688a18884b10c42118533056a188c28c81c1037a187428b8b93181a28bc1b084d1180613fc54083230a21061e218842318f614cc15a86230a3207040de861d0a2e061c2da85b70fba2e4c54288cf09fe1092467cc0d13fa300a3eec2b51645061e21884230a660ad43118519038206f430e8517030e07dc4d78a3111a2236440187dd110e115426888ce946310c428b861d037a070428c8623056a108c4d783b70a9927f62688a2e935f061c0fb81c50a6625ac27f85cd1606300c5c98c0d145e1344542496b89ae189c29541878a5a25ac27f85cc8307061c0c146f78082294a211c5130a320ad45e343cb8dee13f215ac431056a18a44d791b9164a108c1e58513160d26be2118ae68a232b8c909442589ae071429643cb8b920f2a211c65305690f2e15a86530c9a1c7a15ac431056a10941e585b70b66108c57a8b190939108e1e585b7084a14442188b2908462c121e5c431084a26bc1e582b50a2622bc4fe43cb876e0ed41d983ca93fb2c942a649af856a2bd2473c45517a122ae8c3803b024a4142212cae7056b109407590c909ba10c480685332156072415a84ff15ed0ad621890ab0a66109486484dd056a29bc5bd8b271769109686485150862109427f908f1311109615a8431211e261215ac425056914c62da85b718c90ad615a907f0a611dc60c4860906a514c62128513056a145c51882b5084a305428b851311562a2447388e90a2a304c3118511038206f430e85c70f06305c8e48ba10a6226bc0dc8b71151a1dc43bc86db0dde0d143b382c506220c7c18a8adb16a627f4184822b0c092a3630884f517ed26be2ee8b5317ee0c5427a83968a63145c28988e711d214546098531135d22ae28b851311ce23a428a8c130c4607040de861d0b8e305c8e488ab06be2dc4298c9ab0371109615a8425086214c431181c1037a187428b853316fa29c450e8bdd09a30d8445544278aca2952212caf9056b109428a851317be0ad40e49022884b0ad40e48431201a0ad40ec8511084e275c289843109a2109421483b5115e2c82212c62f092a1092268c1d903aa1444218863d09a20ecc1ec8513115e1812268c4a109a210a2213c2b503aa18d4213849e94cb152c2e648ab89f242dc84f42b58a2a144c21882b514ca18d445585b7093a071c8068bde915718d48dc88ab2391299615a851108621c9c2168b2907b220ea455c515115520ee1da8afa856b119c28885130862165c393842d076a0f641e28a8d1652153483a8207056a29946818cf5165620ec14d8d14965714ac2638b030b99299631181bd0a2610c420288af0a66423c855882d10fe1e843fe88b705762992594c9d70b6e2caa546c431085a0f6439383b50a22144c594889b0a9a2a34595c5b303ae1272594c3b50b6e131c2a6852b118d2a363028a8d0c792c9e5ea8623038218741b090b723092c962a1854707b22c820c1c18300512c8e22e85df23752c868e4842d03aa27a42a64b19839e07545f884da960f22bc2a6442583a2109426d4b05893612640ea863508592c0e4b585db23b90e5e86a839695f726942a64af98a2a145c5eb4af78a3214540e0861d178a2dfc5f18bb914e626242cb8361015e1c9c31989f7057641145884af58a2a144c5ef4af3a3320462578c1d509412bbe0c490c6879733bc214404b80960f2a574ccfd07a12b9e28b851317b12b9605183f69523004c012814e951f003c8fb45638ac62a362ef854c9503146428b851318163024327852a8e6b1a9439a4a6586c2436a385c03907d61c2c1df4a5b8a321454049858f07dd0fae28c851507d5296681083c094a7026c0144a4b8a2e144c0b3846d0972283c390872c9493025404d8726946b146428b8b5a94671cc425c43eb81220faa509c19509f9283e28a8517024e11323a1c3eb0dfe1d0a505c12f00512826329852a93ff014c1e8427d8b620b2203ac55304f900b601680748de307c43784689a4721a245dd8437176527f61c385dd0c790bee2e7863505f6085c15949f98b3225a24fbc0a507ed27d62cc85ab0aca2784822842b0a3e16641c489d720e927c621f80db011627ae03689ea93db160c2a649eb8ae20f824f4c5e3093d1a4e2ff83e702ea1a4c3aa430584760c1431e46938d2646124f3c17321ba44948c249e58b7e16ec31e49e38bbe18f42df84a088f711ec1e249e18d6615948fe806d0115276e2b3823a93b3285c4c080731575275e2da85b30c7926ce0a4814b210d26be60b835d16e126b606a9032924b425c1498924935717642eb854c8f07194419a8782935307b403982bd22f2040a4d3c43b0b2e194c2d549a580420fda4d1cd3918de101c69749a1815202324cfc49700f701ac1f140798bb6127a000c07b000201e2492c0db17112486490892504ba0944755499d8ada18f24c8c6cd0566167c8eb497f8b8200a48438061056525f612082551e4525ee009801b010925e60f683988d7b14641c085930d7a0a9a0a1c03b0422403c0a149778a8e) (ReplayFast.packedGroup 6 0x413429784c909392c663668c01136927d6044864d01b627c44fa89909597300462182b288af115c2874ab986be2e1a55ac18501112ac620c83f4912f225c07c840713012a8e4f2846294ab2ab415d8a988f7740bc2d54441859a0c3a126c56d0bce29520c2c063123246cc551824d0766450c0c287bb07c2150c3d584410ca610923ddd21d0f550616031914123662a8c126893109da06144da921d05b1061619c85e7148a1eec166838e814f06140534aaf81ba10fc08d4aa3849a40ba54bc4f303ca42ba54aca951c1200e477b4a95806e00fc720497d8ada176c52a44ed92fa404454a424d964e044c8b1824c89d713ac1208aa289d7385c12c8dfe849b2c9c21f9199088210c42e58d6712620f341268a97153213ac5658acd13962b4c56780d50b2607a432284ed18d513ae562864b03e22abc27784eb15b12abe58c8abc952f2a5c5588ab9138e2ad45958aae849b0f341268b2315f92cae06a859309de4592591cb85170228145bb8b7909de2c8a126c24d056e2c32593c0630766193448885ab0aca359c52a80dd164d24462cb8910964f19348d9891923aa046c4f68a4f039616fc3ec4b2580c646ca591c64303d62c62590c2db05d911261b88448963303542c99176902f20743c782bb102d2c1e1bb81b68c37186c7e18fb3081638ea582c64309e62e1a581cc0107e9254e024836b12a52be62db846295ef18a424e4af59802402a574d16f13952b7e2038039077d093656d8477049a2b7c1318259152a0ba472c4adf849a3ad473382e912f90936124824d04822a541748e6295bb19342124adb95b63ac41268efc95b709641208f32954709347074a9d83920aca54dc259154d2a564be8ead049a3b9a4bec25912f92a4e2db89fa951b02f45474a898b3202d2540c6290c6a16aa529c25507ab154c1ea464f8c9e176c2fd49fd81ba165c4fe4a4f8bb61272526c1e509c61492522c5e7221d15f62ac857c8eb70144127875a8d0711f43414a438aae32b2519c4cd07ed28c620c89ea945f27dc82283f2941728cc382441d813e10741f949af899a0fc2043c04300c209b4043496b88320f1c00783f492b310641f0494180a61244574844c867f0cfc351493d881e198a341c5b7098e118a0c6c225056505be06585190dd21bb43418679038605bc0c680fc8d23054c3488948833f05cc1af819e926b13a481a490d84be4092442c1b3211a06ba42bc71300091f6e2638cbe8fb3147c87f473f8152349a37ec5bd05b51abe1af9188877b10041de46718086282a32cc0351852092c66045798c8a05d4274863289bf137c1f385788b1b1784168830e8af3149488884c48a831944224c335073d0de632a839e855310dc66142a18c0e471a076c43901d90a0e11b90690b5509f612182451b89088642b8f0c84372214441802884031f6c3ec802882d704a413e415982b2407477f415987fa101c77b4145856e256209cc62f06a504d60a28c5c824304847168e3107f238ba090c1211f460ff47d04121880e0aa207bcc8f126224fa068c3890ca6166431e40b3870e056409a80578bba0c2a02ac43b223500160028d13070a0e2402a896b05260a346398057199a00dc01a8241041a1a6c351867105be347c1748389070a25ac0248d5301220eb41ac80350402072c1c38383194a2a8c0c981250166196415d821b149d015e1c283891a2601544b5828d003e0a4c639800506b20e1c37e8d13006a33341208037000a34bc10686a30ce20e341c2838912d601246a98091070e0e0c02b80b305c6347c1788b6f006a0e1c1c182f11685015e66680051a5e344c1c680350482085c1c3838301f2355c1718d1f05e22a7c2d3827280ab344c01a8005070a0e1c1c4838300aa3404149828d18e6015c1748d2f071a2b7c17882e31a3d015e1ac838503960e241c18ca51546064c5228a4306ba293202ac03506b20e141c3838904f60a5c0548121011a347c19e8add05e20ba469740059a2600d46a382911a0225ac0028c3f00a2092c14a8c730892088466640059a26351c002829112d6340401a829518e6333409c80370482354c36286ad0d360832002cd47006a085c0688d470542344c01a8d63049a351c148896b1a0201546a986c50d5e1ab4802869b199a001439f40558a8202a468980351ac609342ac8c1d070a07641bc81cb070e0e241c183e502d634044b58a9515262a5c66682f7006e1cfc110869b0d461a7402d805700aa1ab4338865d1a9e0a0c2c680f701d6046c05984310832078c0b9892f153503de54b893501ee15e454e83170c9247ec909413982d602a466680370a8200d40ec81cb0712344c4b582410272016c6a78d67121a10646978d57023609bc07c89348273340401a896b048204e2486c16b12d60e1c1c48d670832355c4d78941071a351c15080f9127a0c544864941806a0e1c1c4838315be250417880f90242347a4d7c9af1ace07640e58a2f083228c41378d13023634bc1c682951a8d28c66b3841900c607640e591b3023528be6b3863b03b227f621f8726935f359c31d81d9135e169c39349af806a07640e5838707120e0c20c816b023625ac0548adf02420bc468f496b806a0a6c68049598626086478648d192b237c40cb8e1a8a7729ec5fa84f317e514de01f803d1cb908860478139827214dc29a8221050504e610881390d36)) (q (ReplayFast.packedGroup 6 0x1f9c3ef84a10c8e10cc1f387f30bfe06ec36a87590b261f1c0cf831705f507ae1d983b709360b140f584b5101a237c0e381cf06ee45220f5c3b3237218d41da83b70936075421781cf0c5e136c48d84dd11fe204447b88d703d61d2c39b8603238621e2182c68505f30be4452401d803a22a4182848f0e320c1424784a709d612ac3f08305091e129c27584ab0b961fba275c8ff0b96237a253c4ad09521faa247c2f9077b1f5c25388a4860b0c141de84ad0fad0ef600e88a8860b00741de83b50dba123c47684eb11ba13fc46088f111ca0c141b988d307ce38e405791810f590c161b0830489d71aac27583048d570ec438b874f1f1a0b8c74944eb86c223c2247c48f0dba0ef435583611171123e1de848f0da21b7c20084eb0b96232a182c305110113ae36f874f09d6123a3a7c3b70e2e11ac7c782e31d351ce644b87e08e33128c25387ea8e2f0ec41db846d08ee3ed2371cfcf09223f2236fc3b107660edc7da84911f5d1b76458801d0d211b461d983b71c6e124471e46919152124e25587d6891f0ecc1da83b71f7612447df42fd87ce0e04670859301aa1c6449787390926130200ec01d123622d20f5c1eb1196241c2199172803b0ef41d983b70936071c0e7801d091e12d425787e105fa45243e042fd89ba062c17e448f877a00741d983b70936071c0e784dd0fd612cc46f914905f9007648d8549003a173417cc5050ffd00768dc862907660edc24d81c70b9e157448d831b02a20e8417c86d10dca1b540e783b50c5e136c0ea8635091e0ecc1da842f004e007401180150402231445e81df02ea137c6788832891f46e431483b3076e126c0e3900d0862173c2ae891b063605441d082f90da21b9436a871d0dc607541da8635085e073c31784db09ba123c3f387f308261f7a247c3b3076a10bc1db84db03be137c247869120a61aae82388808d23236c67088fa89bf067c829921306b642e443e448f908a20dc41c841387ce1dea1d0c3b3076e1574427431b86220e8217ec2fd07660edc24d81d5076a46e431a842f039e18bc26d855d096a203442a88c911ea23540ef817506fe252428a86910daa032c06a86e30f6220f430190bb10e90bf61d983b7093607541da91b90c6a10bc0e7862f09b605442e7891b0aba123c013801d004600543f387cb0fde1f7c3e087eb040210cc0f281750c8e0f9c29284df0e9e1d2c31086d30e2e320c17e8ce108260c6c35546858fae19ee48d84b3116914de12282411b85113e12d83d4877b1a1417582e705c20ec41db86dd0dbe12441de8ed31c4e39fc7c3803712ba161c0b4867b0e42113c29c91a104aa3d321dec6dd0a6e0ef473e8e5d14a639aa1dec3b5064e3b3c7018ed70b0e413c1de46df87620ecc1da8f971f263b547408e291f1214dc2a98aeb209e161a36ec3b1076e3e5476c8f8b14a63d42342c3b70d0a11ac23b82eb05c23a0a342c3b1076e0bac1708e7f08da3e52140c03f0aa60ffc1408b308abf154c852455b8bba0c22165c129067a0b2c800903688a705f41a744158a2e145422943a1874210522a0c553231513b601180150ab510de80f83c087d30dc41bc42238abe088a1d1c4ed12410dce1d983b50b2e10ec21442a990122b2c40a419f833e450c440419f9102067c1b987fe839b19dc3a88524833f22040e683e90552067c1d983b712ae0e8c42e89030aba12ac47843a393e20e8c126885087470e8c4ab8b2d049a21521d1d0df049a21220cfc2a921be0fa40f089f1003a15141da83b705de0dfc0a9837112ae15040cf886910ea1464065843719861d2c333817102ea21c426d86270c6248dc1d1823b1539067e26e89f1114205cc0a9837f03c21464065866703861a1436e819f21ba02a4910454186e2240c25a8541120d0aa61f489f10552032c3ef42a987d20aa412687ca855327c425090df055205cc3e744a18a321f7a154c9f109421d5c3ef87f312ae0aa43f544a186fe0bbc86f81e10a9200742a283b3076e1b7c34a815102ae1e0c11d87f30f9e1f8c86e84a104f618d415747838a9215141d983b70fc61284314923687d30fa44ab87b087d313743c1878d21be1e6c58283e903ca454c3de43e993e20fa2582c6010f791e0e3c191a90f692b6e1d883b70ca3053424641cd839a2202224c65108912b2e48184e311f50c1619a9048839b2ad41b886550b32437c1c48549003a151487a8379038a07240e6912b0116182c1824ab58caa48da347c8f510ea0d7c3474809901213a427988f4901320342708808955702bc0cf49f5850e0a5a45fc501117d27c62cf83b3076a039c2174925839e071c0d9491b8bb646e2470c5970851233e0e2852e917f05fc8954897896a12ac44b88e10bb6237244bc4ab2372237230dc0e7200d13ae20088be82f305e40a481b2849b0dc41958378808b2ad4275824d156a0114467891113d61c9c0448911163227d43dd86530c4e450403191b319520fdc26b852188aa1c7a126cab5008a233c7fb824d1632058404489f1124a419c22b44eb93e2022206fc6530f5501162908ab512222c644fa8c01210a359c03183e1159607240ea8775050e2c8c0428045008601042b680df03a219543298775050e09ec84285a905222c0c0d7845709d6225c4aa861a912f2aac5698a3d159e246c58244eb95b6225c2754b238ada0e243dd863d0886) (ReplayFast.packedGroup 6 0x1b9435b84470c420a9c10c8345108d111e2a48492855313ac142818b193e22dc14084470dda1ddc1548545892619140f18cd1056e0b0c40d88290152459a154c85f1116180432182a8888f1a3427582850316327c45b82810412111c445845b1a4d111e346854519a21b9c3b2844710e613cc4ba44478d1a111c2a2c493056e0b0c39f8828888f111c27984fb118d131628b91328503062c8c08280888f33443738765072b19148d24313886a2332142c4eb0926082c10482fb06a20d3c28485fd02e207140be8395112a20ac42d88f910260adc1898219050a111c26284e71199111e249873d0e821ae437789ad205623648848900850b0e54415850910b6124c10c84eb112a0adc1058207041205141428f0e872b082c104834f02fa14242758493040e0e5422385450432180c3fd82b7058618540a282859d563c24785858f01260a141748e648c2b124c15b82fb0432081c306d0311e21180e24984eb041608241a7817d072a111c284854504320bec1b0888909d20a5c17d88890926081c81886031e6e3c5415c879d13fa220c1f388868c07142c8c08e748a8b212c1b087f6888f20741b087f4872b13ac2498545072a08642234545841608241a7817d06a217f428482fb0926212c42988190fee0adc0f184e921b50e562758395088f082c104834f02fa0bec40e88270fea19140f18446872b13ac17d820b04120d442fe834f02fa071431384930a8a1fec40382b70c8a0c4c1ca86e70eca184c26e84e10a5e202a2a2c00b040e0824105834f02fa07441a886310bfa0bec27584930a96151c2a28f2f0a922224441850b15f63ca41f3888708761c9a2aed037208214f22a4c2b703c6436a2a2c2fb09f613a446144eba20e13aa284c20b040e08241a8834f0c5e43ca276c4ef104513ae32a81f50501137e0a8830689831fc425a8904868b152c10582070a8e29141a2832f0fd90d161058207148a152c2a3855b0fd90bce30081f106fe144c0b98cc309e61d2c37886db0cce0bcc1a244af8c4e41ea253c35d12f1128618f89a8892720b4247c20704121dd2234c167188d111e1048297015224d2211c20b04120dbc22943bd81860b0a17dc18905f50ede1db846b08da3a121dbce8d08ee3e921dac6170c3218521d9c00b08450ec62b3826d20e50e9e06e91ae8743168c2d489d686e72f9c5fe8a7486af154c2a78ecc8637002c30389ec860b234473c42fb84160824304835685f3078c0f0879c859707942788439015e3ff2154c4f30c250a0673a82c284ff3b1c6268f6e844309f41104215857626b20f5cfab1c65067e7ec8e4708063f4a067c1d5085d009e1b582cd05d9008e1129100803b164c13f40158c1a1d32005c3b107660ed41db800b002a15748dc849b123618a431781c70a5e134c00e80230e72123401382eb05d20aa418d8fa7064e3b92013c3b700160ec400e80230ca21ce2011c01d002a246c067401d87660edc00a849b038e002c8dc86290a5e240c00583b7076200541d9849b038e46e4314852f0fd6246c47f84b3003a1234171813d076a18bc26981cf0c822b6c154880d05d6077c1a9868e802b002c2a485450d22008c3f188e9002a45ec56d88ed0966237200ac00b0d22008c4748657110215142a487e307620ed41db8805002a119c24685cb11da0ba417582e3064623c41b08f991f363e147cf8edb05023e7200ac023100a15142a487e30016009c1d88015076e23740a781411d4e3a8c2348ea08047008c2e583bc80471f5c25688b4801707ac45484931162002c8c0837303d622a4011801509da031c0c588bf115a227417c88a1076a0edc22383e7033e11dc75241eb842a062c18281ea842b002c0118015018e46048dc862f076a0edc1d9849b039e136c28541eb92361b043eb41bb8b620b2a067c4b103d5002e00580cf1161002e249800a819f033c005419f87620ecc1da83b70dc5034e2a88214819f0ef444e84ff08ce46041b988ad05f222843d183e7015e0ecc1da83b71c921244726400b8016227200ec89711bd002e1d988a9237218d41da83b70936075421781cf0c5e136c1d0837f038e0544314891b0aba007426e81bb019e40348c084310d0a034c3f387df0f12078400540d391520ecc1db849b038e033c34291b90c5240342189181003a06ec1d0837f03aa054431a891b0aba13740ef80d300160ecc1db849b039e0ed48dc862f09b622b2005c3b1076a0f9c54a800a81a70ecc8dc8635076a0edc24d81d5085e2282005c1750a2a0e9c005873d0e821c6c37786950ea6032c3c987b523d2137a067c01d115206ec0c583b3237218d41da83b70936075421781cf0c5e136c1d0837f02a2246c26e83a70762142423382fb03be033c47f88f711ae10cc1f38a9500161cf439b871b0e961d4c29288410c96067a067c15107620ed425a88f511aa0f9c54a80cf086210d48ea87b0819f05d428a81df06fe0e9c005873b0e7a1d04369871b0d2a45643a980cb042e20f484287b0801705d4102875509821884094919b125e1cac06780d300150bee10283a707620ed43f587ef0fce1f7c250864703ca05d421983e7149a2a543a587370cce130406780d30252197c8cd41bb92360c140dd867b0fd607ae25787ee83770ecc8dc8635076a0edc24d81d5085e073c31784db07420dfc0a885cf123613740f587eb0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x158e00585628307002c0c144258016109230cc00b12fd185e00586ba8c2b002c4d54613801626ca307c00b2199183600589ec8c07002c33545df8016187a0c0c00b030105ee005817a8baf002c8e445618016158206bc00b01ad1676005859c8b9f002c89d4579801643122b5c00b20f9156e005876e8a9b002c3b9454b80163fe22a4c00b1ff5151e0058ff28053002c01445458016153229bc36120a6434c1da4509840e1f4c11f8918898b00741b8879c872700741ac84930702082c103837706e2216c43d88130f72253c44a8a4502e603241c988ef098a1bb2276c20b040e0cbc2ad43a987522b7c01c9090895322cc45784a9114d13ae2ed86ca898318c42d544a78c8a129a209c4e50825111e1b0857884fb090413e442388021c2a1f2c51f165101d601f8074851f026414742018a9608020c5c5d703150ef62ef818a87371f9432c418d8b320632068c51b01a10e660c38cb0868b061c68d4343830e356219ec18718950bd60c38d8285df061c6c042c3830e34a2154c1871a750a9e0c38cda8547061c6404285830e35da140c1871af908a60c38d6a833b0d7c0ce422383de3ff2100c5e10451062e2a191bc830b45544184171862a39c20b5c2e70039053e1bb801c8203217c0b987fa81fb040427980fc8203201c270880a81fb13a447940858c8a25e4668878a803b03f4042801d029e06140b5801d030a081c1388209058613ac2a5820b0a8e04040b88c9f06a20d3c31781c5039e0bb4532828506c2203c73a84890906043c296849d0fd105c6161801b002605c20c2c20704e20b0c275801b0026142464f81718186020a0b5c4eb010a03f400e8200829f021407e801d0586081c845823f09d6082c00d8547030a062c0b8814f1e1e3d84178853d0d361a9c1118f6307c62914100414f830a021407e801d031605c41618207211608fc27584930a96082c01282bb029e3c9429e869b023e08041778a4502d63cb4837846707a9080634b81010d31053e11f84930416009410385470412004c178829b1e8614f434d86a7023e088c0b58f451e8e267c183879505da030c241814e82e3124c103820902e23afa0c5c493040e082478d8f5482e33ae414d8eae803b0c4410482c309d6124c1c0820b065a0cdc0c582850c8a0d8410082a3193e1efc40787f705f60d441a781530ba640c440385fd02e2145400e828110050a8e161828506ba108c3e6887714ca12d40f88872850b02a4249885b0fe224140f481530c92174c14280c30f720aec1cd86ed0cf213042598cdd1202238c218913e850b13ac24983810416082464f82fb06a20d3c81888f90bfa05c428a801d11b20a064fe8e748317062c45b41f18ca640a20c5c2c30c8a062c10087670dce07c43b2860e83e3082c10485fd0bfe18041a887f90f9a21dc0f8886f0fba12d4439420183da07a43c380c30f7d07c63fc87cd10ee0534259886a8317191482986e70eca0ed427d860f041608242fe860106a221920c2c4930416081c1048f3f1e960a6c78c41018b121b5a07ec4eb10fd0216275849300360824009828501fa021440e885f0586040464f80c30f3a0ae40c2818b067a3adc12280811b81062e105801b00263aec0408536830b082c10382091e120cf47854101858613ac40e83e509260a6400d820702020ae43ce89fd110e062c75782571b7606143a48f2708223caa0c5c49304120a6c1208eb882030b0c275881d040e15ac44185a72116243c7b3408581fa0f9414284eb0926081c08082b7010a0b0c0618c9f13fa3c3c75f856b048a169c6e38f672116359c7b08f6307f2104445d408582020a1424982b7010a22dc1ae8862810b006c10380131e1e3afc12280851b8d040614284eb09260e0414c820b040e0824415881b054e191408088170f1e3c3c6888f3b1e9603240f684a705460d0c37686e50386463c0a882f50b9e0c3c40c4101858602a432280c310461fd40f1916c81fb0a14275818b01fa04043fd84eb103a124c1de879d0572081c0f8410189d6081c1a28101193e0a9c1de81f1858625ec3e985a718f626943068ec5048a372a080c4eb068a008408081fb1eca44241fa410189d60d141618f65204e40c473a850100a903f60c5828509d603f41008345020224041ae88728203080415381010c9613ac64f8493077a07c427787b9019210e425087f083e323341ae8864820308042758c9f04120ef414b864b03e2124c054810106ba0a0488987988203124c3dc88cd01920402153c82b06ba206a100c4eb193e082440e88951116190c15482970926030c10082b90f3903f60c584eb092603f440e88950ff6222c15482a705720b0c061879c855313bc44142a789d622543218209052e080624980a90186220c3ce80c903de040621c81010a4903f60c580fd1026240416180a90c96124c06188cd0f7210e468340fd89d6062c1a28493040e191415486ed0dce19e43b282a707320b0c0548447018608043d780c903da03f478782451d7d080624980250036008400981f109de1e9406480fd00e60802223c80b09de20021ccc4ed10510d162498299056e205c16180c30fe90aa61cc90990f210a9e322818b050a184c24982090c02206c43987f9056e425414b82818186219421c879883170a1427584930316327c45b8281055206fc0b9885f103621cc2a282b709e6) (q (ReplayFast.packedGroup 6 0x25bc15b893886370e1418d85088d8312041e246bb862a0c8c5a743fd9c3a3dbc1fe8f6c8d5f422c57946ab8ac6456a353c4950992132c284836512450f0e2a983c28d2f01a403281da8d2b097c1ea46918aa6274a347c1a103b50cc64988cbd0662406a345c5c90a8906260c4835506a6402c8db8aee86cb0d94347456986ca15a2337c3650cdd0e861b283a08cf30d94551466786ca1bf2059c365016518f61b289e28c230d948ff45f986ca27922f9c36513ad0dd61b283748b7b0d942de40d986ca03622f6c365227904ce1b281328b770d9487c454d86ca41c2295c3650a99147e1b285f88a3b0d942f6451b86ca4052284c3650c79076e1b281da89db0c4461a8c95105d138e320861089c337a46f1840b1b31128e25184e115ae12ac56a44e189622242251c9cd139e128c4e844df86ca1a3c1f0421b9516086a262c5430b760c3c90d90b08923172c16c43ad80c209b4856436589220eb42e583648923146c28f84138f92128c2588a1c87670cd45be84ab14090eb628d851f07272f445e684ab14350da607a890c86cb146c28f82d8862711ac1ea42fb80620144122807685f3124417c8cfd23350be6248851c830b061453c429b89562f7210dc21b1506138453f421b89c613cc5ff41ff884a07962c28544833b05d428a80cb0be6104a0c2ca5714b9053e3b189b706ba26e2080c5c70a8902c61bb83b2815b24c46474085978e01665e184ab14310086139808880370164249801d040e006c1b8836b10be0084423816b028900861058207148a13b443687cd095a21da00dc01d06ee1ff400e83771cea02c40c28085003a0dc41bb80ad00b2124c15c80c9004a006c01082070026086c05781230d160402058c085003a0dc41bb80ad00b2124c15c83590162180486d84dd09f613cc02c8509118e169c2d2852a81630164058833b0926021415c8207119a02bc7008e110432090c1c987f0816300741bb8e74810b016411f801d06b202c43dc84c506d60ddc32280850f321e2c37387650339040670090b31c2101660a780590f7102b60f681e10ff501660a781e5092603240808059003a0d641c0837706d6061443d881303da05cc2cb80ad068a25a4482864912f21bb40e181ff02a61fc20ffc185003a0dac3f883230725079624982bb030b00741b88894829f04040c2849303ca0aec0a78059003a0dc41b5885f0b2e02b44b4888f0c821fec0f0802500360084009821b09f60d920f2c01d06ee007400d80130f161e9427d84c506d619143cc86af0ef21bbc8298311010647820c2c1850f41067635784fb0f49061608080ad003a0d64012801b0042004c0c2837706e20dac400821b10ca078430090db09ba13cc50488c6830b0164056859712d20074459837706e20dac32087fd10fe218c05784fb0f3d02b600d8207002602b2080c78f003a0ddc1b8836b0fea20ac080881d10363344376868d0246208a080c4930532040202cc01d06ee1e8402c8185100610d440041858f4201640c2831311b1061635387a100b2061421a889a830b1e84249801d06b2221c15d80850dda0dac34688671176048e0f084fb155503f622a849a80b3007402c814f0246061407e836b10e503f600e80fd033a0dc400e836b10bd067600e835909260aec84a84f309e2138c43282fb11f103f600e835909261fe417d836910261fec07e82bb21290616091879906d60072091c14f00b200741ac819d030a1e2c3d781230f3a425427987b8830b00741b881ff03de124c064819d0676053c00e83590042081c0f290990dda0a5433c83f5020601bc1d686ab0d2206120f2c1e50ff507fe02c88ae833b053c02c8493003a067415d829b03fe0dc4445429b803a0dc43fd41ff803a0dc4249819d057607968738894833b053c02c84930f521ebc28c80d502461e7415b878f0f721e743c5817303ca00741ac84930702082c1038cc305e61d2c3ca832d09be199a091c38b0989040634b8817056e1e7202cc207020201644bd878f0fa61a44058c78f09260adc262405982021ee43d4814f0f16007400d8207002642f43ce82f90d760dac3cc8059015b169c041827480b31e2c0b98645047e1e1400e83590926081c3d284fb072a448c0ce8b870eee02c4056829b0e3a33c4759894500b2048c0ff4101829e1a9c00e84930d2a0aec1b5810109260aec3fd8895003a0d64012801b0042004c10d84fb230a1a343bb83b48d2b053c34a86bb829e006c010801307ea39d404183ad847e00741058207041209d413885a705ca38847898f3d1e9e3b1c6e68f791b3a39dc028808f075a04940ff46ab8926032440d882b0fea207440f80af10451a5e24982990572205a34ac6a7003a0d64249869705761a543228d070ffa02bc44d46a786e2007234cd10508251a5e2498207103a25ec3e982b90d211a56103897b10561f4c348c5a720711a3e0358c3c8d0b0624304836b239d039607280288cf7031405e8548898705d41b084c30cf61d040b490828cf705d4261903f20a519c6498842b13d519be2b283c7001a003c1f183f70ac6181480a41ff83fe258a335c4ff0a5e071c0cd45818066468c02987090cb619bc3ae8077096646722bfc5810a6a15fa32fc02f18ed15a62b4899c8017002c56e46598016254a328c00b2259188600586708a23002c288461f80161bda302c00b0c09) (ReplayFast.packedGroup 6 0x5ac8c0801506220b9c88381170b963094053ca7517762e04050c4fb0a6d01fe03f8385014e1d4a00ac0a1002a04c406080bb051e0b9c00e852303030b642a4813985b21c7c4a685450b0a1ec44f489eb04e904c605080c1017602a414782e7003a0054291826f022b01f4087810d020e46642a38a810ec60b64058c54909390286173828f014204642d485a7087e48346b98115002a0074291827513d618f416c40a1802a0a3c1739107003a0c44137826900fa01fc14b9085016210c421f85a30b52042c08982d301420e140c0828b0b761d4c0ed8545136a04c409c85728143402c14680a10a460b6438f838b09ba086c22a84d48717148c87486f1030a0d841aac35b16d90b4e1738015051e09bc13490850162148c3c8871e81630a5c8cc807f00fa007411f84c1195202c48ea8a810cb227f41aa828b05a50d56291828d003e454422b849d093e430c695821b0a86118c23383551faa3c0c5538fde86ab148c31c829b0f150c6e2d38118851f0cdc00a418b8a462a1c2584015802a05ae8a18338802b05ac00a4059826619e200ac61500b2168c0c5828f0862193417391072412005214ec2571e0d005617485cb0f36308414e80150bfa14244d08114853b13bc2798a6a851f48041bb86168317450c32680590862043c8a0818b2412168c30a82e70b9603bc61085090bfa0054277853a802b190c00a852483170164087852306ee045e17485cb12b641e202cc11700b224644bb8f4100f21f5425588a680b3450c1aa8117074e193402c80b1071604642919183241202ec1fa856b0b3218c42c885f122323d041d9831b0316127422b90c3079a30842e18c2f043648ac147876f1e920a747bf43a78c9a016408b8355071617c42c187410a3e15142df91bb07650e2e08c876b05060a543e9910715590d561d381171ace450402c831b07650a6e3e08fd10ea9016614d81190e82446402c85a107a61f1a02cc0c3022e193418885ab0b0617c41498295212e0d5400e80590a8a17e48dd429b822e246405886dd1ace0ec484285a105350c6e35580790182475214dc5f10b06045c32683110636151402c91bb00f2075c2fc405980b20a6c15bc7a1142d0a6e219829b0a460adc3ce429ba29613bc14d42b787161bc43b68185056e488a36ec919074f193412741178c9a27f43bf8597074e16ac0e585830be2146c36a8119022e0a5400e46d5a282246430283f68a77148c258d14b096214ea2a6c2252109002e10b8035040e193414184c11502002c2a685b923b10b2e16585088443088475e8dab04963ab213ec599046d0886110827d04ae09546dc458f9a1a090466243f39dba090478e40a381460fca05fc6dd0daa163a05cc0b9017e00a23e5cebf185a3d823e4c4c90a0d0f4e1e9801c874f2abc3bf8b25074d093e3e385aa829305240a58028822f181441d83f7206216fc00b8117149e0f8a122c035048a093c1218c28848b00d461c824519891f1e2ca81008a2300d42a643218a220f12056c0ad14890c7e18f8a050642288a3e0cfd51fa23912049cf3b1ec23d9c7878f6301263d923dfc441067110462088f648f7b0d3c82647b995922b142798a3a8f6b3bcc6f0825f1f8d04d609a808c8f030ce459046bd81aa1af20acc1590f02381a3d8c3d90efd0fee20483fb080a39023d7c7d30f8913b627691608d8f2ddc5df86c721b51eb621f87948f5317cc2e647a58816101c6bf421995760864584463d8c7a27a42a247a38bc615ca3c0c15911f918ce30a831a828b2c2455d81451689163e7638f1304863d721e9c2e70f010d9e2a185cc864b1924319431f864a0c7c5c1409387f2163c049841106ce0f4a10cc21916891e862558bb68f3f17cc30645fb85b21d642c545dd8bba0cbc2fd479d958a27242558ac08f37172c1e24799948a27ac647479585b2480c4f58a448f272eec5df8a6b09e62eec84a8b7686a7053c4e04315862a288c4f9831714090b4e1a982d30a8d1e46089810f003a05ec8a4437384360dca18aca29062a0c8c5a5478f87fa101c1fc8e1e8f1b285c5dd878b896a2ef23c4c5c90e3d1e1e5b58b1517c2465c5e44785944a28144dd8447143d1c1e515831d0e0e281a18ec31d17f11e0e0b4816d1b3d1dee2de860c86171784185477392de26340b889508edf2c048b88afe8ec7188404681328eb315944f447578c6e075c24f475587f2393a3a9c1810a92076a08ac1cb03b204523a8c7d30f55130631384c08e9f1a5c11a474d822204240ed474b8bc2142230cc0170c311d26329920289270c3416e830e84770a6424983890a120acc2f0856f04751aee7718edf08223b8207fc0ff13111866006861885971f642f18544837f06fc16545e5967e1d245d6431d8d760c7459c43e18ad20f822f0c5e50bc215122f7c5ef0bea14223a4c31d14211d060e581d902391cfe019854f1ad91cee39d8e3a8e7b059c6ca473b81f203cc6ee4739803a07440e48613035d1cde10b80350b7a151230cc0190c311c760e881b3839206ca0d1c1a70346076a354c03f0aa609643544355803a0d5238cc4670e3d1c5e82e898c8e170cb465e43558b9e0d5237ec64d0f0216aa37bc54d04791b8e30a86ca8237072c0ec811a8dbf181426941318262058a1d7c98705762df21d5c3ab075e3dda36ecee31eba090479046d58492095475946d19286))) (q (q (ReplayFast.packedGroup 6 0x2dec5ea836114dd041e083810b07fa0f4a21fc60b0bdd10ce23b846b1d3510462088e45032e37e220bc37d14cd10460cc81931d450ff620589088537073c14d43fb81520ba404643f3803a06a454843b187aa3af20f5cfab03d60ec41ff8e2e87b73afc1ea8f6087a7390c2018fcc879b098c12a8f04856f0adc5dd4085810a3b8a1d9d09d0c790ec67d58e2c875b141492143a789e229e21d1cac1158e12b44e44397839210ba1c5c3870e950c7e581830a841b14f41068037007637e218dc42f061727dc3b8804882b7127c24c815b0d050c1e4e2835d13a90c065598ad906c228fa179c36116ad0b7659e82ec85ab0c7c449423184620a3a169c5bd02310b3e2a7857707810b3616682cf1df6100c70342cf87fe100470642cd9c123bdc2058f008537071c0d7428f891e1512083c431020d090e2e184c484771704328415d89f60572119c5e70bbd08be247859c82d7123c2ad41598c0e05aa090c1590241080610b851082df079c0b741818c8a13420aec35f13cd051600580888233002c00d85450ad615ca074c78f07fa3de42008e20815b406c11891b680fb03a40ed40578da20ae415e8afc8087003c3be4015857a2dda005d1810016005403e864d0bb9002e00a80430b4e002c0ae8f4123664752005c07d002a002c197805680fb005403e800b00860a4c05641139ec610447b340ada12e02b416c40db8616081c183407d801600543d6804301b601f4005801523aa2a0418789312405042e0838fdb1ca610047ea410787f60a6a06dd085002a08c46ad868b0e3d01f603e8119087e0054005879480fb036c00a843f00f9036e8ea800b002a036c1d68a45061e12a42f040db8b4a010c2d08015045e170484280db046208ec2da85448167375412b8ee280ff005c11c407d9ace480a005c07f021600541c3810700fa0a4c84b80bb041603042a585e100860c3400585b9022204242a280b3046615e2085c015065e01fa083c64d041616843bd407f80fa005410580430bc20b3c16885790a8a15ac119807f0aca480a03fc57300c60f6c3d7407d802a082c03e81070dc601fa083c20b0bc20e1c2d085a50b4e16f48ea85450ace0c3203fc07d002a082c2f0807f05a20b342a28107021635cc18685712405042e0218015021645041c7810d8462022a083c20b002a0b442a282cd00fe01f42f0804323aa0464186823122820e3a07bcee307aa3e8a042c2591f5901fe148909700fa005402180f705b101f600a832f002a0bfc842830104161784021807d0b4e04648a082dd08820e3a03ec01505fe4214180820b0bc201f4220838f008645043a8407d802a0c0417f820b0bc2124a021c015065a005402180c101760a54100801d0a8a1784115860e808700542a68387008601f436b807f045615144a583a123a901fe2a68043220201f61d685a723aa0c1c186820b0bc1010e8f081191ae648342f085a906160c341158736802b010c00a807f0b0a16842d385a5052a00742a2824300fe0a5400e8043002a422c06080bb015201f408681070a8e1d8c04285630161021604282d880ff010c00a80850b4e47542d285a700fe0b6206ac5f9093901fe38f894d0f6607fa00ac043002a1b5c042807f01b61e242ce407f8086005436b808500fe02ec060827304f232f40878a81168d01fe021801500fe09e205fc4170bc901fe0218085002a1b5c05f80d5087e044c0858273197a01f411e856f0b52085c01a86f705b2453482683f100fd03568ea8a810086021400a8273197a481a05fc71f010b005402185890dae1b8a021c0d5051e02142d08042810b010c06a8145010a0a5400e85a50b4e030405d87bb0d561f12042c145002a455c18c80150086169c06a9069052a00742d28145018202ec3dd877f204e1dfc1109199030202fc3558137010a0fe435d8f1f04823d6a147c293212d09263dc8ac50de22ab2121c7410be5051606a8043052a007408040d58086035418d411b84421eaa06ac0430b4e046c2d285a101aa00743cf814483e738ac2038f9882b300d41218249198105168ea85fa8243163c01a40d5802a455c090831900860ec4842801522ae051400a9157008616842d28121076242142d3919903e627f40ac835906ee208454c8aa115922b145568abd14761f4431980d505e62aa20acc0bf02b205120f9c5830b4e046c147877f0daa25f428d415982b209543c741218086169c8cc85a50762421400a915703e642a4147812102890a3e8a083f48203160c08041f38086160c48c810083030fcc7ab4043808607ca0bdca3b15920d84556404382f6010c8319191030105160a28b7684a73ffc129421b9eba3d5c2038e188087010c0f9c01509da05ec3d5404382f600548ab81f3212e421414890730a8623ac59980430f0107ce8c8817b030300541d187aa82f7005436586e30bb6081c1d187c282d70b541a8413989f604560f180a68187100c27040a78c8a0e5a00ac0c3014e005413780c1017616248c08295003a0602053c2e7002a00740618337014e030405d91810301029e0618337002a030405d80a905ce00748c08114802b030c173801d23020cdc00a8d73027100568c082e7220e005418880a701860b9c19b801d230207cc0bd91490e3d045e3228ae30ecd030e08b80c3230200541888295220e029a098c7d30945029e0538be6822f) (ReplayFast.packedGroup 6 0x179c2ea419f89be39440cf4379840e01b401440a3899e028a187c7b51de63e4474e8c471f8d058e36c8c6102c614ea0cbc19706f106de28181b680fb006c2a5807d061d179e2f390fc879b0f347b74459803e1164058427f9f0209fc7ba459b8f4a321c2028c7e89630ba424643ab87563dc2249c4931b910eae1ea8eca84070eac1ea8da91d9a396c7618ec51d923adc019876900a6049c101884c882f306c4dc43cd88ee39da0dfc5130a2e146460440b38962105c0594085837e0f3404241bf9f023b1c12e8f5c81db06fc07644e9840208f2160c85907aa0b021b3c367235a0c22209d0270c0d0d4e86c833885e70d4c0f5429d867204020cbc19711a103e607c829d059a096426f40f98df60bca07ac5fb01f203d2105c22b04150bee0b382fa85f3104c1ea8ed11d5e3bac17c8ef0895712ac749439f89d20e7a2c8c59b0b211c761968144841308242a246338016006a2cec64d0c65082e10587368987123c34541898c1206220cec1e103390e7e0f484c2830307a40c040ad815a24fa1cec39f073a18ac87d41979b4a09942ce81971c7d1c2e7d980cd1ddd03e607d80f91b351536572854d07ed14ae10b80350a550ef631483bc8c07178430147018dee09d21adc713078a14140db41f983f224a44b6835b12651b765c58a5e89cf266449684e913250ab627382ad14d11b5e0ec863b0e4d186e63890090e3a031a11bcff70c3608da1b4cd9f1be239ec73983691cb5139e27384fb17550ab62728a6281eb373c07a8e228227044c15646d584de0512368c01121351aee48f84a485673edc2a08ef2855f0abc15982930b811aae070842c863f0c7c14b418383060c2234bc337028919e6031922c8cb305ac65e4651860609d2071c99101c6039c1ef46459d26059c6ec463d839214ba31cca0d06a513860e7894c83d708840f5424b849609046d840c38c72138406183ff1b2d18e637d82570599041600283d5020906ce2168feb036518d6002839b07aa330230bcaf50091027604e842e8b3b06540cc8e9e8aef0f6c2ce82c101e603346d643798f6a369418282650aed0a76179829d04ca09646d9429d853a0de2307c16b1261181e80582968bf73dfc72980f31bd517c61ea8d968bcf099412c8dae8bcb1dcc48a43278baa0c9c75f45df81d20ff22eec6fb14d517567608f7304be3722181c70b12610ab675f8f6b1b8e3d8c33480530e0101f634b830300f905ae82289eb02d625cc15643559c020f5470e42f385e60d522e1c5c321263dfa2e1c8991c3a101471045c183a207240d7435f9bda3b1c7c0825f1b990d5676580cd1ee10bce7658f8304be373a0c2c18506aa0bcc19d835f030916fe77a83271f7108de4988235046e019421740e587b2323a070c0e101c916d65bb857914d5167670283d51c6916461ec87a28b1f0ef424e437986f236d22bcc35b16c515de75481931cad0d4677783271f650d3e1a8834f0c4e233a2b9c7b51de60f547db44f78ae613e427b8ad28ae7290427a8a3c86ab0d545c244db8c52136a292c2171fee00d424f86290765137e7ec8e5708023f7226dc62f0c6a0b2a255cdf708023a5a209cf251f5e3e3417c8fb487db00e470543bd8c5e18d431b82ca876315a42a2439387fa1e4a1bcc8431bcd0c2630284da85a728e40578936849305ec12442c19bb203cc71a425386ca076c26f80e10051088639d80f901f636520f5ce1b1ece03d46e3411b800a033466041018016006c08086e3020209dc0f5811b0ca6002c00d82210876168c1d28319070e178418484ab05a50886080827703d6046c329800b00360e945408425237e0c6210dc3ed07bd07ae08d82c1020209dc0058253127208842d1843b0436194c00d86e3074613cc1de83790a8a14bc0f587a30ada071c292849c86f32af481484ff14760fc456180af07ce38ba160c10104ee002c41f8221058224e2110c101107e09dc1bc421b820209dc1298aba820309c4005801b0202046c1d282d50b4e002c10d82210ae6104a110c21b02360e9400582930eea015c68684128437169c005822104360b0449c83931301086e6e2821b13b108862c583670442046c1d2800b08ce0a4c3ba83b08ae70b0412289a3127515ae4c08b7705762c222b1c34b0c15104e2c1864d0016006c2d085f30a890de600582950526104c1bc877500ad104e7ab8f0d1ebe3af41ab910a87270e4c2b184070825158e6c9824b1c250c7e052831e8ab706ac85f454d813e076a08dc00b0036046c2a1c6e30016006c080411b823609c42a1411b84e2046a2a3c3e905a9150e16c893f07d20c6229dc611018d015e02b853a82e3285c5a28b7702e22ef21d8c53b07623d5a06ac7590a8a158c06a453b94aa24e220bc25504c236c211dc5990475104e6ea824b1e410e4e7ab8dd304963c721bec41307250d4e2ea814f096a0df20a7c14f06a628541ad8a0286fb0df420b452588aa0fc228fc4ff2099144682b89c889e72afc4e484b3158d12ae4f584aa839b073488644f180161a22268c00b088513166d483271b9112c67638dcd04b63d72160d05905823d72186c5e1061912ae49f83dd18b215b418644a98f06415a249c3d51b51118e019803d1b41115e8098ff70932126c2b79002882f105c5af835f176110fe2fa85f3087d0ff65df8b7706c229aa0cbc1971bf90f4e28581068217)) (q (ReplayFast.packedGroup 6 0xc4407c82e7006a085c1c4838301de045c02184dd0fa6015c446410d887601f4218810d0229045e01a8217070a072c0e980ef052e06d4021827b0fa6034a08ac2e7000a00d410b838707120e0c0778297008609ec3e98abd1532015c10c82a50802319a086c07d01f300d410b8385071209d46a082e7071d01f62d3802b00fa006c22183a10a8a1a5c04482690b220b6203ec02b0b5201f4072d22d0ec2017c02e81a320f501f601591990876168c2d484310742051400d85450aaa0b9c14b827b0d2e1734233841301f20ba44ab871d062208fc03e82cb077a17f4335904d050e039423e852f03ba04541fe82b30f960ab42738117021904560cf82cd0aa232b410640e588ce006c2c7815101ca0ff42b587ca821b0aec58f40e581ca2164106869d0cba2d342df40e58bce03942a5819d015e0d841aa810b85762c5a072ca6d14e6291c52e892b07ce0aec152407d8da209a411f82e708261a5c2e682df136a0464317807d08fa119429781c509b101f6233829712ae12c426e84ff05f20ff40c282870a7601f41aa80c30c0e12b45c1836117d10276031913680fb06440c7402b80fa16a41d085a30056110c14990450036422c2a282e905be0b9c04e833704ea19442e682010ade039424682d9240e11540e787bc81cb11f40cb409d8526411400d854505d20b9c04e810b01ca172c19785d9021a249408a84a3023b0f6424f41158fa614941be410d98c208d43e985910945039619c80e505b1042e173801b06560cd40db409d8036151404e850f0b9a141c35080c5017a069c19785ef0bb213243a780b1026102762e5847d047900ae03e83a1003615142d185a9052610ec813843b12ae422c05482e905be0b9c188802b047e0cb419b8275044e173410b89eb040215bc2339029013a14bc1a781c7209a066c0c2857302e20f6c29d84fb061e030c2568be8813b40a423384dd08fa13fc24c853b013a181c06184ad170614dc5f440c3875e2c3a04ec4930f0a080c81e402b8876155484582e905be0b9c188809d0bd2172c19785ef0bfa030c630802b0a5e0d3c0e4905f05621f4c4aa813909ee015c7b4402b8a5200aa061c4530fba10fa015c4dd0bfa14343b884c90056255451d8aad022a2b22015c7d3099e115c0b18185005608b204ed08b01520ba416f82e70b9a40a4233801b06721e641c5904b013a0d3c02b8185064e0f6a04ec46709fe015c2628785023a059c1d1825f1cb501f6174810b009a0b9c03e82970742006c2a285a30886030c196833704ea089c65e856f013a0a2c3db40c385d201f42d483a10b46006c2a2810b021a2c1c02682e7052e110c18881f50b960cd42f785d90bfa030c20c80a522b60df20fac2e9160e0b9c218831103ea092419c87d3240608c418141f580360cac0dbd0f5038e1eac16c85250fa50436173829708860ba416f82c10b8207d4086832d04ea089c65e831a821b0b9c174829b021a172c19785ef0bb2141c3e484cd093a08dc098410d85ce0ba414d85c105be17340db833913ee04348ba8303085d0b06173829708860b7c287850b08fa172c3b8823d04ea089c04e423d8f560b6422b87d282170b9c03e83a1003615142d4879b0d82042c1968275044e32f42b7819789320b62085c10b0672404c16c410b803643d40e3858f05b101f600d83050b520e842d1854500fa03e617482e70b820a6c1d68cc903ee17b421f85cc80fb0b9c21d841312ae0ba4188807d047a172c19b85ef0bfa030e08580c302722aec51d89c9028212aa061c19701f2030c535410b82f6042c267847301f108f629781c705ce104c4ab82e900361734233823d047e09d411389eb0766177430385630a760b341ea84110c8908f629781c90826147c2ea407d85ce0a5c13d855512ae0ba46ce82df086214a403e85e90b960cdc2f7850d0ee213240c280d3099e08b621982ce81a72aec5548a3b12720574564407d89ba0b9c2098957052e0ba402682df0b9a119c23e84ff00fa0ce411f8275045a089c10b89eb0ade08f424c833b0652158c29d860701a60b042f240d383be063c06981670be2363a069cd9d01a636320c7c0af031e0bf2194c3db0ac614ec1aa81930dc101f600d85e1071641341438329069a01f2182c2e905be0b9c218801b23620f143cd86c1078e0d6c32b85c9001e16a421d85450a5e104c0ee81c5038e072426a858f060a147c13a8227071e0cec6ce853b0ad636943038167097e034e36e8def1be637f40698dfa8dbb03cc0c7819905fb26244c3898305fa250a303c9dd23ea245228fc339021a015a182c3050a7512fe25f873d1bed12fe28f81671b4a37846ed84bf1bbd147e74e84031d2d0c3e28f830e823b04746e8419d94ba2dfc5bc819d17090e7e4c4892b122a25bc1cf898e8bf73d4c6e1825f1d75179e1bf837b166d177618285dc8bab1bec180c9d9098904e61808acd156628fc09c8ad88a3f26ec27d8a24855b0ab436e423d8dee147c11e40ff9306257c4b7898f01fe26022add0bf0ab641ea2bbce011b22097c71242cf859e16fa2b1c98107fa15da2a5c96f06c2263a0fdc1d5240d02763288049013a0a3208ec1671cf503760fd80dd087a0472223ca7717062f842238be88a7729dc53884ad1375055e2de85630a1105560aa8a1d02ae27ca125c24b1b790a2e1b5828b052d137e2b483e2899f) (ReplayFast.packedGroup 6 0x20c2418489039618b429781d70c6e1274248408385d2011c0828a27021e00d410b863704e6162404141058c7618dc0238a27001625a4041d1ad010503c69168061031d039654086530982166428440d58ca61daa058cfdf1bd63c0c34a8fd4814b15e45bb409f813e194c80681cb0016006c30a80a50f8e1422052c08f0981027e329900d0396071c85585330016006c04f858f077a0ecc23d80a50a1a25342a281ff076215c4044860b08820a72052c45d09920ec204fc4a509fe1374329808f0b5616542cb83dd07e2002c00d8425013e1dac80681c50a660354058808900ae029206ac359054102c6329808f0b562a242cb83f1001640340e581dd0a6602948cc80e501d202c2052c36b0225027e04786530ed61294233900d038e077485585330016006c05285ab0b2e180c04f40a580161dac02b8089003616ac21285950b2e0fc404f858d0472003463083c701d20c0204fc1850bce055429d80ff0f2e0294303856b0186027c2568786814b0294058cbbf17721c345bb40a5815e06741928446813f061c2b580f10d0e4612047c08f014a169c2d285a10016006c2f981fe8127136c24c408f811e051409c408f811e0dc42d38533014a16942d0800b003643d40e380d508920b62047c143014a041405885a70b4a1684005801b0126023c04f8293022a10b42148a4903aa40c451980d50c1218142c181511ece3d847b48405026d054621681c9030a03140bc86aa822b02a434490271ede3d9c7638f3d1ef2210c1ff811517ce263c5648bcb170a192c3b680cb04b6088a08ac11517022de44b781ef0c86073208ac35d0ab9027e05880a5020a050c04985a70016027c344815113022efc5bb8bb317762aec32180cb0942285a04fc0a50b4e16942d0800b0036027a047c0a50b4e16942d0800b00360d641488295011e027e21684290392075404f854d01aa28cc30285c30b0604da047c5fd0d1238847638f6f1e7a154c0478151177e2eec54b811482a303a44d785c28127050c05281050bfa18bc05885a70b4a168450490ab201a13740e381c9085a26bc0498359052a03a43634093828a169c2d0800b00360544149911d18c242b40808093030a16743df415181d226041fe81ea8287029408285a70b4a1684005801b028a050c02b912902c642ac80681510392159c82f911d217218141488185044203fa0b1c5a70016050c2d08145014a169400d879f0016015c84081630f55050e05281050c5e169c299837121ea071c22492068163169c05891b1141104162d2800b0036146c1ba86150b1502c61e3800d0016466409c83c5014a169c2d285a10036041464783b309b645344ed81c7093202c42fc86890c1a04c43d541058016006c16c85830641029600580a50b4e16940e5900d03b20e241c185a1020a10b434480571a31041608280a5084e04e2082c00b0b4a075c2d0801b0eb20f942a240a58b0a162411f85a70b4a072c80680350b42002c00d8545020a080c62480510286001466c8553014a0f520a1c1d70c6e050c903420384de34e408dc38707060c52082c00b003616142a28589047e169c2d281cb201a075c0ec863707120e0c2d08689085a1b5c0a18005020a109c031849d129a117c22e861f0a0e166c2b5811a820b00141c48383040615ac203810508ce0f9448e4203800a00d46188cc10c6a01442a980a588ce33a405241398aca169c2d285a10016006c2a281391262050c08085f70b15050e2b283c7078a003435983e3129a07540eb866f0e4d04e61c4813901c617e422b4071800e01c40a141fb84d205120fac00b12e107c62ac80750d3a19742a982410af506de149816a805b014c01641b584da05120d9c55104be290c33441a78596137a0cfc49d003a19ec14d41918366409a0c7c273028904ae095874c816f00dc05b8cf882e308fc0a284ec82df167c21589f72011058e11f8c0102a21a2409841518016194c299900d12c2015a09ccc0113c104c61259038823307c4268411787060e1c18c4115807219cc876410d8aca2562083c1330d0502d627f84550cd614bc3179102816310a421681d50a99020e35d8082814b00c48bf404d81f20cb42608a81009a029413a80b10526196414a8337003602d434480d18b2e07ec21640b586660cdc16c871f240e119c0e7867b0c720d42058c65301a2142437b920b18c201940d1911a814b013407c8a81066e48b43b0805f00ba018c0d1911b240d0136086827501f22a042608333066e0cb400d80b5020e0ba416c804d04ea2a0417382df052e0c2c0528227152602c2083c27515020cdc08a89eb05b21c7c3c6849908fa041a08ac8e10856194205ac2170ca6034428486f7215602d42cb801707ea03a41fe8170821b04341348d4101f22a042608333066e0cb4188801b022a0b6438f878d01d20fd42c8868a822b179c6a0806f0036194c28490ab201a165c48881dd038e0fd41d980e902aa14ec5df8bb31302285c5bb83fd02de1d9a086c2e701f20cdc54485ab0ca609a46a08333052e043460082df063e0452086c0f915020cdc54485ab0ca6043414b82691a820ccc11f868908260b7c08a89f5055e061471d8fbd0e1610047d94115851a15ac7f3877107a5043619b8927226d03e62d380ef80fa03bc84583fa81df01f401a821701de46641e2827518a103be086807d0862)))) (q (q (ReplayFast.packedGroup 6 0x5600a83e9002a195402485990016023c05040158016005203ac08f0ed5005600a8aba809301540248ab5001601544ab8995159e0ae458d404980aa0124224807515d212d400589df0572245a03ac00b132e2b4415c8b1c8093015432a91ed06e2015200ac0151301010e11f81450fa500b601691991d26002c024402d805a39bc6d180751d3e099404180431d2501d603a800b014a3a4c024c02d030e0122052c431005a39bc357908b233208844c0408d8d5e2602041d08b1bee00b473791991b4603cc0058980809300b4737898116ee0af4021c0cd1cc100b60168da323323a4c73780431d3a102c1ff84051bee3a5c74c80410526026c699810f0c3648ec87b8054808739840168da323323a4c02180491bee101c03ac5a71d310126002802d1b46002c08a40439d3e00b46d191991cde010c7378e9304b2157c34e865d153615fc21985e92359010e74f8e9308ce2a6a016c02d008646c474e4043805a422c7308df70812100c74c8e970b4e25ac74f81b31d2900b67498e6f1cc2095c2af83d5005a1a6c233843305261ab473491ad0892015414c90450d8a409c74b402d9cde3a4c730855f0d4619b46fb8297095603cc203802d20163a6420c8e94806b063c4a78416800b0e241c180550086325c01a8d0d000a0e140e581d307060b9c6878885233230c40b3814e8087020c01ac311000a00d41c28387070604840219199186205b44e189c705e20c1c68582e11a1d010e08d8311000a00d410b82710b960f22002c135000a00e40218035009201d468682511982084c34e865d0d9101d600580430aea18ec31680a080930e241c18054808700141c2838900ea010c047808d191610046bd8049052d010e03a8043011e34240468c8b07120e140248d7b1a9a0e0c0828ce505ee029405b408d815205d2021c04304f601d422d808c808709ec03a8043052d01d604782eb006a001468e8ce500ea1a6c08f8cb902fa00e41bb80351a3a33941208c1f042e0e1c1c182e105ce34b41398d43024a0bc4163821f059228dc54f8aa5053e16bc0ca8391239505f60ba8c8a826b04d40bac043011905360c98e20825b023c4b3412b927210d455e41238232470208ec5270a1d0466096812b0db1042e2a789be81df004422c40c38bc6047203ec1a500861a3a02bc75707650156005801b00ae048c0778055029a2c4a02ac0ef20b6192402b8a8906f6194c2b5815d086210ec02a8943130614642c9898f00fa262467085ff09ca1c6c8cb819d0c4a257c061895080ab042c02b8a890ca6057421d80ef0576291c58b805515da0db408c85cc8217015c544865302ba10ec21880ef02ea042c02b8a890ca60574218843b131e05d62b580ef00fa05d44a189830d3226220bac4fb06c20aec58586931621009e196802681df015c0be8a8901de05743298b81029b053482d415d811e16aa077cb85086205f482d8afd0702015c32080ef170201f421d856b16fe2de428a85ff09ca164c67091970e362d5c0ce8625166e030e2e8832d222e030a0a6c4b50c0d03be291817d21d1028607785aa80fb15ac03e837706d602844b78a5d16ae13ec05781e102fa416c3209122814301f41b5837702ea24ac4af860102e602842e586070302261203ec0570346028402b81a320b619042b5896f00fa05740f3860680fb25bc02b81a320b619042b586530036181c0f3814d14ba02bc8b68b57070a251c03e81fe829b1f740a691aa82bb25bc544865302ba02a40c48b5722da05dc52e4189852621820aec65319920a5c0478a5d04f616ac139815d08762d5c0c486090401068e329801b0c2a162419b87c7037209e46a080f1071d02860ba856b0ca6416c303832302ee028449541758ca60aec0be8b1700aa2bb43428ae102ea181a0bec0570036048e30a8589066e1b2a02ac6070ad60d74300905b03da0aec19192130dda1b9c34687650246291c0fb84e309ba13d4296805502322c320bac0570ad6416c54482bb02ea068c576417582a60c8c15d817d148e414c1b084fb0dd21bb41b586d30d1a320c8c282c502ea1dc4588417d8576006c0be836f0b7607fc21d811909662c320d1c56b064607b415d835d24261bb4259868d161a048c8148a46833b0dfc32085d30c49065e2cb84f0831f077c0f081e31225061e1b890f503fa11243c6417982f2191c912417997ca192c5c1416382c63c142a78ef882c715442a98fd68043008413b4155847e05120a8c57d20d61d6a0a1c2670bd605b483641398832409a08bccef0cfa10bc3178af081cb039427d84ef14e903961d38be680d30394026c00b011e03bc034804c822b48b43b0805d00be068a034c62d0229019610b803518c2019403481a281cb0cb404783c723320034072862b0c6218ec2cc870081cb4664243847b066e0ccc196800b011e03bc08b838901ca09d42608a8105b2085c8cc908b0932127432c81cf038e0a4441281af05e607e42f24117a33211ec005808f01de0cdc2d58a810ca2194c0cb41158c7616aa082c23f028a0e6a041c2e91a19010e04182e90086350c66280351a1a07c442b40838106010c174919f022d010e00580430bee045401a82170e260402021c0830c5a011c174810503ea1d5c09080430ab61f1208ac0830289041604182e90c5a072c12281050916423429787a6820b00d410b81008107) (q (ReplayFast.packedGroup 6 0x14544c48985130601e62368079029e3572067c5190a2a13fc5398bc5177210f40578988818701640dc8013194e021c28a85170a2629d45ef81931a92143c23384551aba283c391872f097205a41738d3080b306e40098ca703ea146428a85130186016407e8bdf178e22bc2818bd100f311b46ae85b7098e17342eb80cf00f103f628a85010a0a287c5e7816702d212cc6208d310d2e2f8202cc5190a2a03f429485270a0214145e28bcf083e108423680591ab903f628c85150a262f7c5e388af0a06107c1ec8a210e3e05a430281531a61030e0fa81b90a32145406181f7036205fc21d8bc4818706e462a85190a2a144c5ef8bc7115e14c40618544802707d40dc85190a2a145c289801302ca137407e819917be2f1c5ec88af0a6205fc2a285d703620f641cb4199802631540fb81b102fe145428b8bd7078a1b0457b902881fb004c26e8c550a2a145c4b580fd03ee06c40bf8bd70d82126a07ec96b0026137462a85150a2e144c1e28bdf01fa2f620b2c1b9236232dc8cc8c530d8207e2009c013010d00b623a807c802746648d883c5078e1b04233801303be07f46138cb7196a0664016816505c232720b2c5190a2a04a40b289410e4a32ac387896b195e100c1f541fd832a314c0fcca4b1b09077e8d885190a2a145c2898a6d14ea29c453981df07b225ac36f41f58372021c28a851306860e640fa91b105de065453a82b514e507d68d88b06837307d40dc41bd8c46146428a81c1037a18742898bc5178e2f042808527176629b45e580af23a2260c1ac836120862de20fac0870e26333c38985a7026a18cc6b285451a2a15442aa86b10de907ae28b851305d234c466785eb02da19a439a84bc83cf1c4c6a841b98e260d0a0dac1d7037233d40da8c40831b28d40dc8c56810f079c62d80870e2631d2043cc5f03ce316c0438c8503d614542a9803f07821bcc390816505c631b2043c08718f2079c62d82eb003a07d40c68c8883eb079c62d848303d6021c0fc8c7883d711cc644846b190a021c63c81e718b60bac00e818c810f079c62d808708ce11ac64282eb0b6e00742e682e90a85021e043865b0de607aa043c1e718b6075c0dc8a3518c6308c0438c8c831b079c62d82a30b6e32fc26485a9031907be2d881290829079e0f381f51919079e0f38c7d03de119c10186f30e42283c64281fd18ea0a8c0f88c7908322ac41f8801708aa0f7a101c1fd18ea07bc23381ea83ff153c1e041e783fa31d401e81ef08ce079c644808f08fa3234642854f14b2283a0f3c1fd18ea0ffc0f341fd83de119c2408c85024e283c39586812332308c0178cea83f30a8c28c81f883df07bc64482a30a3211d41e28c7503ea32340f88c7903f32ed45e083ff083231f20fac5a7054507be0f791b118e907be23b81ee83e3071467941ef854614642898bc117a214a488441eb828e317a0f3c01518d101f628b851302ce282c0dc405d80be017403e41dd813602640ee41e5806600f461341d98a32145c28984b90e5a1cc432d86f903b1078e3a386f907860a9a0f0c5151771077e8a68629016906fe28c8513037e115460341d78a32145c86b40918122146428a84030e86075a0eecd0314b635520edc015068907665a483d083af145428984031425074e0b48731097507361de914c83970a8c177840b0685071680f8a34838713444d7852702e506e628c851713fd06be12b821080b7155c28c8517048e016c1088b3b07ad0576544815c834f19a4018833e823309d41818278800b001408c41a3800a069a049c005012500ae002802a831f001426f4107800a041a0abc00502ad063600283b0831300141294059800a01620c3c005059505f600287a882eb00143a64173800a0f820a9c0050bdd053e00286a6829300141b24137800a15a209ac005074104ce0028666824b00143084123800a17ca090c0050b79036600280d8823f0014099411b800a147208ac0050a11041600281da814b066c22a8744809300140d08149034a0d9201ac005024500560248015006a023c0114035809200d408a86270b5a3fc432986290b32046c0528619020a123c1bb814905da16e408f82da822b001402485990236002c00a848f02ba023c08a802082370014024859900160054247811b014217cc0f2411b8236012401a808b06ee1ce4062823b091e04143148653023f1afc07781368237005413580490b32002c0828121014102de1919212806b002c00a811b0ca6012401a84dd0b3202dc0028015023e0124247808f04e6045611383a10a8902de050826b0c7a022a01ac0b7022a16d401a8105023604d40a78153024a2ddc53592130dca1b6c0248015044a1dd413d818d03a2185c2598b6302e642d41a390dd17fe17f410e8bf482a7012400a82250eea09ec4de8a07140228b43248ab8829f04d405b81150b6a00d40828707029e281c90986e70eca28041ca8a2c829f02dc5bb80b7020a1c1c09a811f023610ec08a85b5006a0dec90986ed13022d145b18a6b1766054c0b985190196070a09ac1051779049605b80150092123c188831d0bc24342090c6530f19047e024859902ba194c08dc1050f1904560248599002a123c14390b90eea074411385cf1049041600a8049066e001424785890c9a16642f98545044e09ca05bcab5002902a69168296814b0054041c08f04f1) (ReplayFast.packedGroup 6 0x1e0038100803f023c00180130a32145c020805b003e362417a8cbb021e04bc00d808107a2013c80c80288103023c009801f00b6339c65d80031b1200b432d86f3028e11fc2398d8a803f00b451a865b0eba155c02d8003012632d466f8081003d024e0168a350cb61d7438287310aae016c04980a3016a32842f5906504c6326205ac0130a2e144c663847f0bd6338c23984b681470ba46484093805a28d438486a50a9e1142040c5eb04ba419202dc02d011e11dc0f88ce7005a11dc0f8808f0aa6051c0ec86f302d2196c6a281d703f633fa016c08f0122000c0098d5d1aca28d4381870f005a2adc6aa8a5b0526340a016c091011e35946b0805b188200b40f58ca680b702441a1808f1aca28d4381870f002607740018d5d021e006c91d805b194e0174310405b8122000c6ae808f1aca28d4382873100261c0c38781dd010233d466785510076016a040c3430026043c02085170a26001c0308ca708ea12e40b4808104d234c202cc47700f900e601c8cb508fa32da01cc4890906361200fc2e91a7d001e097852b217d000e001803908ce11b4003805903de007a01cc003002600e439186b503ae01640488343194e33d403e8c410082043c5ac4091a116004a02cc7230d6a000c3898a35036a359201cc003141e07bc009803900b2021e8458ca680b3122c1718d208073001c00fc2e30e263482003c0131fc6329a001c5190a2a145c235801f089a112c0018006803f146428b87230cc21ad437c83cf07a214d45a44013803e028c0678087002600e428c85150a2e11ac02c844d0896001e0038539086e0f4202cc0130146033c00f846b010e00e428c85170e46198435a86f90e520f3a00fc0a3003e024405a811b0a52041c02c8013012632d2051c01f012202d408d85290a4e106405189af0281041e263841d020d033e00980591956024e23b811b003e02d429380870a2a024c5e79029019d024e08d80b50122145c27f84c71146024c5e640b5822e021c0098059016a32dc20581e0822f016405a8117011e32ea08bc0870026016405a8cb70816045c048811b003e146428b813d176a32ac07e8419178502d608b80910236007c0098519011e16a40a48d8b03e235c420c821b07e202d45e041498236007c2d4907b022e004c04385150a2e102c0ca8a7b14fe03f453e413d8026153c0438039038a0efa08bc059023a004a048c0590026045c048811d88ee11cc65b4091810e045c0ad811d07d61bfc379805900260f0c0488c90823b045c0ad80590026021c28a85131af232bc08e819509fa1d1c37c83c319ad045e08d811709fe01640098087027a100400a814908ee32620a4c0870026100408d801f0a3210ec5f5413d8236047408b84ff0a322f040a4811a822f007c28c85150a2e04f40b28c11022e30120b2c087003e046c28280ce827b021c0098515023a10045dc411d80b2004c23b8cae8237144c08d8bba822b11f42648495023a045208dc11b010e144c057800b1315046e08d851314e9046e02c8b070a2a144c5ef8165003e140c5738117801616a42cb808f02fa03e42754059803e04f4268817f027a016408d815b0d42143c0b9801f15ce06b400e818106120f6408b4181835a00741b385db0b6e13242eb85a90229046e09e811a82ff05cc09e80590a2e144c244848302b6134c26a862f039e066c5fb41738a2a144c5ef813d80b2145409e848902b62ee428b80fd176d056e00980870802102c6bc413d80b2004c043815b0802102c6bc801f027a021c21d81bc82b7188c28a81c1176a2ee450b815b0a0229ac5df82e9074a05fa0adc5151772016400990a102e60ba417583a502b505fe0c08b7682e712bc853415b8b6a210c665411b8a262eea07ec0b50c5203f202cc11b003e16a40ad84830016006c02c858f0126071c20c852f09a1016628b851317b2002c00f80870a32145c21d907b00b1056e00f815b0836169c2d4863302fa0ba4371415ba0160bac14b41498876007a08dc01f023610ec28b851317b2007c08d841908361f6c244815b0b8a18a40be411b89121f6c0a4811b02b617142d985cc829305240b2c4d1003d052600f80a3135e14a42938141829205ca08dc5190a2e2f0a00fc01f0732004c28a851705c60b0c08d8281025206c4226872b0d4a066208dc01f028205fc00e8399091216dc65f8165235a132408d82f4836311ac00941998a7a0a9a0bfc2eb0731050600983b90396076a00fc141050216dc00980870a2e144c0bf82f5033211f400f85cd050a17a42fb840107d60aa4388847703a5066604380130772145428981cb05de11e40ca81e309f905fe0a0828100260ee404385150a26153c0b281cb05de11e40ca83cb14c10596009854f010e007c2118284803f324c00f86828283021c009803908e2283c33086f9011e07fc17a409199c6024466b411b8ac2046a07ec6270149030e2d3800b01f209ca03cc41900c6070a02cca8517da02bc4cd401383ea06e404385190a2a145c289801317ae2f645e1843d176e261c0578a710a0205fc0fb81b0802706e40098ca703ea021c28c851300b201e46b0819514da10ec53a407980b206e40098ca703ea021c28c80c30a52149c06780fd00f22ed46538a6b0282285a07ed0e3178229b40a08a1880f3146428a801b01fa02bc5368a7300f229ba07ec01b0a32))) (q (q (ReplayFast.packedGroup 6 0x96401a8e85081611cc2a040359cbe00cc6fa8e6d00823a4437a869b0cb63a3c1e38015001e100c01a8e88808300b42d38e8a806b00f46d0802d1d1625ac1fa893d1d0d00ce8458e851d1e00b47458e6d002a0ffc7448139204e3a1c20780330b4e3a42019c03d1b4239b4231854f0cc61c2435281af1cbd00b6016803d1b4100b6016808f1d2100b60168e85086215d401a8e6c805b397c0198df5077239b401e8da1005a03341ea83f9080a3a247478ab7076d00ce2038032807b002c8cc8e85011e3a440448e6d17de00546fa8407081610047458e8f1d1201e474386a91cbd00e68db80da806b3a4474580fb04ca01bc3578279127100ce00a8e6c805b095c1308e5e8053002c13e83390caa0282010c08f0016008200fc60509ae11742a2401d832a39da00cc2010471000e001819c8027017c89b4009a1e2042a003c18b17ce29d427c8bd0800b023c00380050df9001e002864d0016006c2fb824e800b002c00d80f90a85000e009800319ce000c2d382a68007002400c8c33000a0064004801d187605a4001801318ae1594003847704aa22ac4b28c37236e313a00ec0030026002400c8c570aca001400384770bee162c11f83d480330014003847702ce0202009c009000a001c23b801302ce30ac54d8c32802700140038477007a145c28989ef03fd00260098041001643ac001c00300123114002800708ee334c04081691a6a1b5402c8d748013000c002800708ee059c0408cd2800f000c009800721163542003c091000e31041a183bb0025001e04880071aca169c1a140078122333c3348091000a292c6ae85b702ce145c28986a30e6612e425e84670bd21732002c013000e021c0038013000a02f400980990136011c547800909160b8c1758d5d1aaa340c69081bb1a91001600c87130026011c0048d5d05c60ba469080051a610026241920e800b0d0c0048013008e04a42d881ef0e561b3c16482f1000a0de467a40198012004c0d4801d0091002600181e6800f000c00980070b6e0024023848308c2007c0148019024a00b424b8d4b0352483a00cc013090616dc23080190036011c014847f241e14bc024862922b500b600984830b6e11840018519013602641718125092e11fc6928d711a0a35a41ff8664805307dc907401f8026120c0238029003e069490740298026120c2db84610032006c0978cbf008e000c04a80e1005206fc033847308fe35c200fc013090616dc2308019008e007c04b81a1018d007e00984830b6e118400c801b008e04145468548803304bc023920f07e606840d280b901ae057c0824009800e000c0098399195600240888109023e006400f8467023a0d0457c84cb092e05d200fc5150a2e144c5ec88e717bd006600981090222043c28c85150a2e03745e18bc5113e030405d845501b22f04265811c8013001c28a85130012006400f852117bd007e00c800319560e6400385190a2a007c5e28455178204742948527029d007e21d839880330e6428c85170a262f6421d8bc28013002400c801f005a000c65583990a32145428b851317b22f1c5ef8419083e32bc0198152805b002400c801f0bea000c6558399000e111400985190a2a145c016803517ae2f0c0bb84190db232bc5db834107fe00e201ac0090032007c2fa800319560e6400385190a2a00d45e2845517820474294814e806b00246138019003e000c65583990a2a106420f8caf02a600cc4c48073066e2b0a019c00708aa132408e8cb707fe2ed2016c5190a2a145c50f8a1d143211540bb841f1436045408e401f9976309c28b8513194205b42f58a1d1442193c51140198b4e0e62004c003195619e400940078006004c0038cab001619e40038cb508d6000c65585170a2607940048cbb00fa159425b85e90b16324411f83128013001c61381e5196a11ac019800902da3282004c7690de61c840f782df1939001e005805d003e001c0b6805b003600d4003805d02da00b400980470006145428981470de61bfc39080091ade159400c810d0d66060c21d8bde8013000c00985190a2a145c226844b001214fc1f782e91a6a34dc2b28019021900d6003805d02da00d41748d4480bb00d4005805d011e315a00cc01700310176001913700c601741144019803642fc0358019008e06840d2818880bb004c80c923b00ba44da003c02d007e004c01982810102119c23980068103145c28989ef028d00ce28b851308d601f425c402d854e145c2898cdf08d60204615803300fa12e40b6802c80fb145428b872d0e621c8437c846f089500d601a807d054e02060018013021e0274669407d806a004c023807d02aa0c4a03ec0031ade0a0403190170025016654d8d16806b00d4627846b1856051c379872103de0b8c61b40358a9e145c2898033003e0f0437c8731097205b434a802d85d2331a00fc01308ce11ac2398281000f36140d580348007145c001808f005a007c0c6865b0de6001c6278d890ed2160412f8cde800f023c00f802d000e0bd419e80590a9e00cc0a1839900b70ba41544059803e00b4047847700fa07c462b4007800e007c016808f00b6153c65d805918ad016e003800b003e00b40f2808f031a196c37983c108ee309c65d814301f23282003c091003e16dc0098047090611841f9920f05d2068402d854902ea001a02dca8d0025) (ReplayFast.packedGroup 6 0x1664047836b00bd005600a803100aa023c00d837704f209cc0309137044e0bb42dc8544802b023c018805500460614028876b13f218fc0168279002a00bc03780e5003a014c02e402f811e00542789045052209e4149919903e500b6047803100aa1dac31f89f9004608fc13c8273233200fc0378061226e00bc072801d00ba014c01680f680a7014c67b405d94ba2944495831700c90146047803100aa006c026c273008b089c01dc1350a8900de00380db04160c32018c00707d100be0478fd7005e002c0008031053200ec72180071f4605ac13182911f663be40b1838d041e1a7c36182bf01e63794022806304e60aac1138291000e44dc261803705b900ee01881b7005d00c6018800100aa0dc4003802f04e632f4366901b13d608ac13c80630016006c054839d1a8201444fd40319fae00bc00080451262379479880071f463be40b1803102a100be0478017005e002c0038083011e03c2017c0071df200047d18255005e023c7eb85eb1f9643947eb401f807613ca00eca7702f22f94076898c800f01740268007003a023c005833701f2007c54080c5017a019c32987b680cf42ac033405d809a0074047800b13d6007c33c8274809b0ba400580f90b2e001c005801b025a007c14a80c5009a10a4216805d0d5640c40c881d50a062adc59e813a809b007c0058679003e00740478293208a046200fc01d009a001c00f814b160e01a41e2401f803e0072003c01d000e4664026400780d60074047800b01f213041968275000e194c06a84e880d70074006801f878e0132003c01d011e09d400580f9003601c4003830313d61b341ec80751fe2039c215822f07ee013400f84e10789001e038801d011e002c07c8a8109820ccc19b823f00d6422c0034071803a01a42874007800e1c640384007800e0dcc07280a5056d01c605883ab09e244a402a406b803a01341e28069011e002c07c8a8109820ccc19b82d909320294222837301ea0e7a033c4d109e20574000406594ba29d421c86f080b3168c000404f8b520002014c063031d007600580f90033023c00bca81002e1b2c00b814509da00d43d54017803200742cc80170052065c00089c900aa2b1422484b5158d00a600c801d0b32005c2cb800b12ae00a200cc32f0032013c3a485aa809f093400585970b32005c014cabb0256016200cc00b00360064014854505a21634522807a80530064021832f0982037c09b401d92ce0d4a00cc9311fee183c3668671051208c4517845d08ad005e0218017050619340144017808624c41978749002e010c17f832b028a0d7c49884c1001616ac00c801d001a013c1e384cf00aa0d5c08985fb06ee0b9414a820501d20da42bb8a1714d6260409f80ab0751005e197832b008624c4260800b00360d649018653134e109400c8413001a0f1c02a801702b20db414985de802f005c1ac800b071e0614032911a80bf0a1c870904509a216aa02ec1d121dd016e4988ff70d9a02b4809405980aa0002029c0ed017d014616b828c8097012c27a8ac880972afc020c5cb0f562b2402584e5158645f45638041139212b4560404b947613ec564403b958a00ec1d1404980660152023c1e9016d009601280ee807f00541c9403d921602bc4d8403b80822b0a01bc5c7045d00ae01b85a7233200ec005802b010500ee01b87130b4e466400a800b01f213b425489ca806f00dc8d88a090f1900de04680eb0036193404785ab0b2a0c8201ac09f141100b623b802c805f00bc01f80371c8500be1f68ef8803b16642ca859700fe0fd2000c001005e3e0402480471cee3b1c2a8801d006a119c2408f7d024e0b7c04291a0800300040238e7702ce00f201ac049079200bc7c08dcd008e39dc0b3835f003a3b1c2a8804905c23f8c7b38e21006a1d7c0c98070803b3b1c0178f81008e39dc7a7801d1e26081c0258dcd06be00ec0b3846d034e3df47ba85b70ae21512025cf4f00a60004233814500773b1c0178f81008e39dc6e6835f08d100760178f81048e00740238e77005e3e0401d824704261a8c336805305f63732000c04b047e00bc7c08049008e39dc763803b0aa201646e6805102ce3d9c10986a30cda197c00080711fc6053202cc04b00a70f240244051805e0b9c13c404b809600bc0238e771b9a059c02484811efa049c233823f1f02469c763404ba332012200ec02f1f0215440238e77009212047be84851efe119c5a8908b003900be0238e77009246646e6802f00963d7476380b3230e1a8c33f85870d823df2025c5f70096420402491991b9a17dc025902f1eea014c0238e7702ce3b1c09880348097011c73b8049233237340b38ec7047e09ac7898051006901260248047079a3dbc763815507a901260238e771b9a059c1e68f6f1d8e1a447a782df089e3d72023c713008e3dbc763808f07aa08fc0a2835e808f011c7b7846b1efa348c2db8ec7007e023c2338f8105c6173417485e9106a021413f8f13066215c4147404788ce012a020c4ff01f9007600e8e20807b05146e6403580760d8c03b4033811e1664005801b0c9a02842a1402d805a3a148d88032805b010474880351bea00f46d0802d1d160ee40808e6d002a03cc13284010e7e3a245188e86806b00f41dc8e5f00823a440808e6d04f21aa4149860f1d0d00ce0198df51d1e397c73680411d22)) (q (ReplayFast.packedGroup 5 0xe0008431006900060018005001e16a40008597001a10bc0ea843b0016006c02b82d88007003c003800b0036150c00480030b5248dc061803b04560c52004c0070016006c2a18001001e10ec006871f05b207341fb8d410011000e00580890005002600780150b4e00340038dc51ebe3d640d98ebc80070004007843b0b4e002c00d800709da150c3d54001800600540278059001200042d38007010613b455d804b002a002c00d854302fa119c1d5854709121442004c015000e1c4c0478083095213b44e44003801e169c8cc800d000e051411f8015000a000c7ab8f5f1d7a3d64004855e8007003c00384d1074a051400885a704e616a42d1806f0016000c18a800b003600dc00980268007085c00d8003002e33dc07f838b0456181200bc0170192032c5854003802a2de45c18b8515fa2d5c3208601135a164c35e86b90006174459b823316f9005e00a81ed020619d433b86b70dd6005c2538b17135a2f2a00bcb65042a2bb2008c5a7000e09cc005801b0089003e00a8000801b023c003800d04e60034003800b011e27ac4d3801b0ae21514366806d001e2a04260801704f244dc0088cbd01ce05bc22e849d033e073c26b85c90a1d004686881610486404a007c00d000e002c00d85a30b5200842b881230a8900360a280190b52168c003805b002e002c00d810121160f1c38983c5003a0a5c006800f0022048410481a30ada0d2c0ab838f0266447c0714017811e008c00b808f0056007c3664023811e008c01280070d9a09ca012c0230b52023c00380250d9a26d40148043134e41543e240258046023c005801b000e0a44307854302020f1c00683df134e0b62011c025011e00ac00fc0232026007a012c1450b52168c005801b000e0ef402d8187127e04041e28713003a00941a481328057001c0104023892e023c2b880070072007e00382730522196200ec02306e2008c0169199011e0d64005801b0772001c00f84ed003a00ac1e285430862010456383b506ee1ddc3bc87150dde103401e804705a500b601680070b4e466400f84ed159100b6047801c8047001c176401f800e020a00ed199000e020c00b4015801600c40038015028a005400e808f008601543ba827b050e034c04581c903a2006c080861306ee221200ec01d003e012438b8015003a01243d582bd21d1007e00a898b158a0af45c0401d80aa00cc00a86530a46022400d82d5011e269c00e89eb004614bc26e802d12722ab4279801f03da40a42ff817b014d00b604781708047023c0e3805709da0e8a00ec01515922e1415e898e802b001c0188055011e006c00a804d01a900560188055002a) (ReplayFast.packedGroup 0 0x1c005801b0a86023c0008431001a2a0400180d109e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26218 : (runProg 6 (evenMask 217) (s26218,get4 s26218 0) p26218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4154 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4993 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,(R Z5812 u102 102),Z1931,Z1931⟩,⟨(R u63 Z3128 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4516 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),(R Z5163 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u122 Z2170 122),Z6075,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3420,Z7098,Z3420,Z3420⟩⟩,⟨⟨Z377,(R Z4718 u126 126),Z377,Z377⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨Z2378,Z6310,Z2378,Z2378⟩,⟨Z3644,(R Z7268 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6639,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3885,(R Z7549 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4214 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R (R Z5017 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R u63 Z3238 63),(R Z6952 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4560 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,(R (R Z5237 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2241,Z6123,Z2241,Z2241⟩,⟨Z3493,Z7131,Z3493,Z3493⟩⟩,⟨⟨Z406,(R Z4747 u76 76),Z406,Z406⟩,⟨Z1412,Z5484,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6411,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3697,Z7336,Z3697,Z3697⟩⟩,⟨⟨Z702,Z4881,Z702,Z702⟩,⟨Z1655,Z5739,Z1655,Z1655⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6736,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩,⟨(R (R Z4010 u36 36) u100 100),Z7644,(R (R Z4010 u36 36) u100 100),(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4364,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z5072 u126 126),Z971,Z971⟩,⟨(R u120 Z2076 120),Z5991,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3265 63),Z6993,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4600 u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5271 u36 36) u100 100),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2317,(R (R Z6178 u82 82) u88 88),Z2317,Z2317⟩,⟨Z3546,(R (R Z7205 u82 82) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z472,Z4802,Z472,Z472⟩,⟨Z1456,Z5606,Z1456,Z1456⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3741,Z7423,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4920 u76 76) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R (R Z5761 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2956 113),(R Z6779 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4052 u76 76),Z7708,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z987,Z5141,Z987,Z987⟩,⟨Z2133,Z6038,Z2133,Z2133⟩,⟨Z3324,(R Z7042 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z341 79),Z4668,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5433 u36 36) u100 100),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2351,(R Z6218 u82 82),Z2351,Z2351⟩,⟨Z3602,(R Z7230 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z557 79),(R Z4840 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R Z5662 u126 126),Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6555,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3799,(R Z7512 u88 88),Z3799,Z3799⟩⟩,⟨⟨(R u15 Z760 15),(R Z4958 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1814 u100 100),(R (R Z5781 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z3057 127),Z6835,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4172,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,Z5824,Z1939,Z1939⟩,⟨(R u127 Z3166 127),(R Z6909 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4534,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),Z5179,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u122 Z2181 122),Z6087,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3454,Z7110,Z3454,Z3454⟩⟩,⟨⟨Z383,(R Z4733 u76 76),Z383,Z383⟩,⟨Z1389,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1389,Z1389⟩,⟨(R Z2396 u102 102),Z6338,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3651,(R Z7293 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4863 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5719 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u120 Z2691 120),Z6663,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨(R Z3976 u76 76),Z7569,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4238,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,(R (R Z5025 u76 76) u102 102),Z951,Z951⟩,⟨Z2024,(R Z5962 u82 82),Z2024,Z2024⟩,⟨(R u127 Z3249 127),Z6962,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z247,(R (R Z4568 u36 36) u100 100),Z247,Z247⟩,⟨Z1155,(R (R Z5248 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u44 Z2248 44),Z6134,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3500,Z7167,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z426 1),Z4757,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1420 u26 26),Z5499,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2495,Z6423,Z2495,Z2495⟩,⟨Z3704,Z7345,Z3704,Z3704⟩⟩,⟨⟨Z714,(R Z4897 u126 126),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5745,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 (R u118 Z2899 118) 120),(R (R Z6750 u82 82) u88 88),(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩,⟨Z4018,Z7660,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,Z5098,Z975,Z975⟩,⟨Z2087,Z6002,Z2087,Z2087⟩,⟨(R u63 Z3271 63),Z7001,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4608 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),(R (R (R Z5276 u36 36) u100 100) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2327,(R Z6190 u82 82),Z2327,Z2327⟩,⟨Z3557,(R (R Z7209 u82 82) u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u90 Z491 90),Z4809,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1480,(R (R Z5613 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3756,Z7470,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5766 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6796 u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩,⟨(R Z4070 u76 76),Z7733,(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4484,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z5147 u126 126),Z1004,Z1004⟩,⟨(R u44 Z2137 44),(R Z6047 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨Z349,Z4680,Z349,Z349⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5442 u126 126),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2358,Z6234,Z2358,Z2358⟩,⟨Z3616,(R Z7238 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u44 Z581 44),Z4845,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u86 Z1528 86),(R (R Z5667 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2632 113),Z6571,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3854,(R Z7518 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R u15 Z764 15),(R Z4962 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1874,(R (R (R Z5788 u36 36) u100 100) u126 126),Z1874,Z1874⟩,⟨Z3071,Z6859,Z3071,Z3071⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R Z5008 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1978,Z5838,Z1978,Z1978⟩,⟨(R Z3200 u58 58),(R Z6918 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u1 Z201 1),Z4548,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5192 u126 126),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u44 Z2191 44),(R Z6103 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3460,Z7115,Z3460,Z3460⟩⟩,⟨⟨Z394,(R Z4739 u76 76),Z394,Z394⟩,⟨Z1394,(R (R Z5468 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2401,(R Z6359 u88 88),Z2401,Z2401⟩,⟨Z3666,(R Z7312 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z685,(R Z4868 u102 102),Z685,Z685⟩,⟨Z1624,(R (R Z5724 u102 102) u126 126),Z1624,Z1624⟩,⟨Z2806,(R Z6717 u88 88),Z2806,Z2806⟩,⟨Z3990,Z7584,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4334 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5043 u76 76),Z961,Z961⟩,⟨Z2030,(R Z5974 u88 88),Z2030,Z2030⟩,⟨(R u127 Z3254 127),Z6975,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z265,(R (R Z4576 u36 36) u100 100),Z265,Z265⟩,⟨(R Z1179 u88 88),Z5260,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2255 44),Z6143,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3521,(R Z7178 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z446 65),Z4766,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,Z5587,Z1429,Z1429⟩,⟨Z2504,Z6455,Z2504,Z2504⟩,⟨Z3729,Z7355,Z3729,Z3729⟩⟩,⟨⟨Z719,(R Z4904 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5752 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2932 49),(R Z6757 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4036,Z7689,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5117 u36 36) u100 100),Z979,Z979⟩,⟨Z2108,Z6014,Z2108,Z2108⟩,⟨(R u127 Z3297 127),Z7013,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4626,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1265 90),(R Z5283 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R Z6198 u82 82),Z2338,Z2338⟩,⟨Z3572,(R Z7216 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z512,(R (R Z4828 u36 36) u100 100),Z512,Z512⟩,⟨Z1495,(R Z5637 u126 126),Z1495,Z1495⟩,⟨(R u49 Z2545 49),Z6535,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3761,(R Z7495 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z748 79),(R Z4933 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R (R Z5770 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3024 63),(R Z6803 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4078 u76 76),Z7744,(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨Z146,Z4496,Z146,Z146⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5151 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨Z3378,(R Z7085 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z363,(R Z4692 u126 126),Z363,Z363⟩,⟨Z1343,Z5446,Z1343,Z1343⟩,⟨Z2363,Z6250,Z2363,Z2363⟩,⟨Z3620,(R Z7242 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z618,(R Z4850 u102 102),Z618,Z618⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5694,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2636 113),Z6587,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3873,(R Z7527 u88 88),Z3873,Z3873⟩⟩,⟨⟨(R u15 Z768 15),(R Z4980 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5796 u102 102),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨Z3106,(R Z6887 u88 88),Z3106,Z3106⟩,(R (R Z4118 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z5013 u36 36) u76 76) u100 100),Z922,Z922⟩,⟨Z2004,Z5879,Z2004,Z2004⟩,⟨(R u63 Z3232 63),(R Z6947 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4552 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5212 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2236 u108 108),(R Z6115 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3467,Z7121,Z3467,Z3467⟩⟩,⟨⟨(R Z402 u88 88),(R Z4743 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1402,(R Z5473 u102 102),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6374 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3682,Z7321,Z3682,Z3682⟩⟩,⟨⟨Z691,(R (R Z4875 u102 102) u126 126),Z691,Z691⟩,⟨Z1630,(R Z5731 u126 126),Z1630,Z1630⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6723,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z4002,Z7633,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,Z5062,Z966,Z966⟩,⟨Z2045,Z5982,Z2045,Z2045⟩,⟨(R u127 Z3260 127),Z6984,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z275,(R (R (R Z4588 u36 36) u100 100) u126 126),Z275,Z275⟩,⟨Z1188,(R Z5267 u126 126),Z1188,Z1188⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6158,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3540,(R Z7191 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4774 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1445 u76 76),(R Z5599 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),Z6466,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3735,Z7380,Z3735,Z3735⟩⟩,⟨⟨Z723,(R Z4910 u76 76),Z723,Z723⟩,⟨Z1712,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6767,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨(R Z4046 u126 126),Z7694,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z983,Z5134,Z983,Z983⟩,⟨Z2113,Z6030,Z2113,Z2113⟩,⟨Z3317,(R Z7037 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z331 79),(R Z4646 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z5297 u126 126),Z1277,Z1277⟩,⟨Z2345,(R Z6206 u82 82),Z2345,Z2345⟩,⟨Z3585,(R Z7221 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z550 79),Z4836,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5654 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6543,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3765,(R Z7503 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z754 79),(R Z4954 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R (R Z5775 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u127 Z3049 127),Z6829,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R Z4086 u76 76) u102 102),Z7763,(R (R Z4086 u76 76) u102 102),(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4508,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5156 u36 36) u100 100) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2154,Z6067,Z2154,Z2154⟩,⟨Z3397,(R Z7091 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z369,(R Z4706 u126 126),Z369,Z369⟩,⟨Z1364,Z5452,Z1364,Z1364⟩,⟨Z2367,Z6270,Z2367,Z2367⟩,⟨Z3637,(R Z7250 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z645 79),Z4854,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R (R Z5709 u36 36) u100 100),Z1553,Z1553⟩,⟨(R Z2669 u56 56),Z6615,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3879,(R Z7539 u88 88),Z3879,Z3879⟩⟩,⟨⟨(R u79 Z792 79),(R Z4987 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1925,(R Z5805 u102 102),Z1925,Z1925⟩,⟨Z3115,Z6891,Z3115,Z3115⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5001 u76 76) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z5817,Z1933,Z1933⟩,⟨(R u63 Z3140 63),(R Z6904 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4518 u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R (R Z5164 u102 102) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u122 Z2172 122),Z6078,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3434,Z7101,Z3434,Z3434⟩⟩,⟨⟨Z378,(R Z4720 u126 126),Z378,Z378⟩,⟨Z1375,Z5460,Z1375,Z1375⟩,⟨Z2381,Z6311,Z2381,Z2381⟩,⟨Z3645,(R Z7274 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4860 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5715 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u120 Z2678 120),Z6643,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3886,(R Z7561 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4218 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R (R (R Z5019 u36 36) u76 76) u100 100),Z941,Z941⟩,⟨Z2015,Z5955,Z2015,Z2015⟩,⟨(R u63 Z3239 63),(R Z6955 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4562 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z5245,Z1142,Z1142⟩,⟨(R u44 Z2243 44),Z6126,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3495,Z7133,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z408 1),(R Z4749 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5486,Z1413,Z1413⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3699,Z7340,Z3699,Z3699⟩⟩,⟨⟨Z706,(R Z4882 u126 126),Z706,Z706⟩,⟨(R Z1656 u88 88),Z5741,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6737,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩,⟨(R (R Z4012 u36 36) u100 100),Z7645,(R (R Z4012 u36 36) u100 100),(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4366 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z5090,Z972,Z972⟩,⟨(R (R Z2078 u100 100) u102 102),Z5994,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3267 63),Z6994,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4602 u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R Z5272 u36 36) u100 100),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2318,(R Z6182 u82 82),Z2318,Z2318⟩,⟨Z3547,(R (R Z7206 u82 82) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4803 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1464,(R Z5607 u126 126),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6482,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3742,Z7434,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z741 15),(R Z4924 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R (R Z5762 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2958 113),(R Z6793 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4054 u76 76),Z7714,(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4474 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5143,Z988,Z988⟩,⟨Z2134,Z6039,Z2134,Z2134⟩,⟨Z3325,(R Z7050 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z343 79),(R Z4670 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5436,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2352,(R Z6219 u82 82),Z2352,Z2352⟩,⟨Z3613,(R Z7231 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z562 u76 76),Z4841,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5663 u36 36) u100 100) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3800,(R Z7513 u88 88),Z3800,Z3800⟩⟩,⟨⟨(R u15 Z761 15),(R Z4959 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5782 u36 36) u100 100) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z3061 127),Z6840,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5005 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z5826,Z1942,Z1942⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z6910 u82 82),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4538,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5186 u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u122 Z2182 122),Z6090,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3455,Z7111,Z3455,Z3455⟩⟩,⟨⟨Z386,(R Z4734 u76 76),Z386,Z386⟩,⟨Z1390,(R (R Z5465 u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6350 u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3661,(R Z7307 u88 88),Z3661,Z3661⟩⟩,⟨⟨Z671,(R (R Z4864 u36 36) u100 100),Z671,Z671⟩,⟨Z1606,(R Z5720 u102 102),Z1606,Z1606⟩,⟨(R (R Z2697 u100 100) u114 114),Z6691,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3978,Z7572,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z35,(R Z4250 u126 126),Z35,Z35⟩,⟨Z952,(R (R Z5027 u76 76) u102 102),Z952,Z952⟩,⟨Z2027,(R Z5963 u82 82),Z2027,Z2027⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z249,(R (R Z4570 u36 36) u100 100),Z249,Z249⟩,⟨Z1167,(R Z5249 u102 102),Z1167,Z1167⟩,⟨(R u44 Z2249 44),Z6135,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3505,(R (R Z7174 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4758 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1421 90),Z5504,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2501 u108 108),Z6426,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3706,Z7346,Z3706,Z3706⟩⟩,⟨⟨Z715,Z4899,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5746 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 (R Z2910 u88 88) 120),(R Z6752 u82 82),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩,⟨Z4020,Z7663,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4426,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5100,Z976,Z976⟩,⟨Z2104,Z6003,Z2104,Z2104⟩,⟨(R u63 Z3274 63),Z7009,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4616 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5277 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2328,(R Z6191 u82 82),Z2328,Z2328⟩,⟨Z3559,(R (R Z7211 u82 82) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u90 Z502 90),Z4811,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R Z5615 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6499,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3758,(R Z7490 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4928 u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5767 u36 36) u100 100) u126 126),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6798 u88 88),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩,⟨(R Z4072 u76 76),Z7734,(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4486,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1005,Z1005⟩,⟨(R u44 Z2138 44),Z6050,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3355,(R Z7082 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z353,Z4686,Z353,Z353⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5443,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2359,(R Z6238 u88 88),Z2359,Z2359⟩,⟨Z3617,(R Z7239 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u44 Z583 44),Z4847,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5670 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2633 113),Z6575,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3861,(R Z7519 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u15 Z765 15),(R Z4964 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,(R Z5789 u102 102),Z1893,Z1893⟩,⟨(R u44 Z3091 44),Z6865,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4186 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R Z5010 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1998,Z5853,Z1998,Z1998⟩,⟨(R Z3201 u54 54),Z6920,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4549 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5209,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u44 Z2193 44),Z6106,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3462,Z7118,Z3462,Z3462⟩⟩,⟨⟨Z397,(R Z4740 u76 76),Z397,Z397⟩,⟨Z1399,(R (R Z5469 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3668,(R Z7313 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z688,(R Z4871 u102 102),Z688,Z688⟩,⟨Z1627,Z5726,Z1627,Z1627⟩,⟨(R u63 Z2826 63),Z6719,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3992,Z7588,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4336 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z963,(R Z5045 u76 76),Z963,Z963⟩,⟨Z2032,(R Z5975 u88 88),Z2032,Z2032⟩,⟨(R u127 Z3256 127),Z6978,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4582 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),Z5261,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2258 44),Z6146,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3522,(R Z7181 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z447 65),(R Z4767 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1431 90),Z5591,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2505 u108 108),Z6458,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3730,Z7359,Z3730,Z3730⟩⟩,⟨⟨Z720,(R Z4906 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6760 u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z4042,Z7690,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z5120,Z980,Z980⟩,⟨Z2109,Z6015,Z2109,Z2109⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7018,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4628,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),(R (R Z5284 u102 102) u126 126),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,(R Z6199 u82 82),Z2342,Z2342⟩,⟨Z3575,(R Z7217 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z518 15),Z4830,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z5639,Z1496,Z1496⟩,⟨(R u49 Z2551 49),Z6538,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3762,(R Z7498 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z749 79),(R Z4935 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5772 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3025 63),Z6819,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4080 u76 76),Z7745,(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨Z158,Z4498,Z158,Z158⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5152 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2147 44),Z6062,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3380,(R Z7086 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z365,Z4694,Z365,Z365⟩,⟨Z1344,Z5447,Z1344,Z1344⟩,⟨Z2364,Z6254,Z2364,Z2364⟩,⟨Z3632,(R Z7244 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z621 15),Z4851,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R Z5704 u126 126),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2645,Z6590,Z2645,Z2645⟩,⟨Z3874,(R Z7528 u88 88),Z3874,Z3874⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),(R Z5798 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 Z3108 122),Z6888,(R u122 Z3108 122),(R u122 Z3108 122)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R (R Z5014 u36 36) u76 76) u100 100),Z934,Z934⟩,⟨Z2006,Z5891,Z2006,Z2006⟩,⟨(R u63 Z3233 63),(R Z6948 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,Z5214,Z1130,Z1130⟩,⟨(R Z2237 u108 108),Z6118,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩,⟨⟨(R Z403 u88 88),(R Z4744 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1403,(R Z5477 u102 102),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3684,Z7332,Z3684,Z3684⟩⟩,⟨⟨Z692,Z4877,Z692,Z692⟩,⟨Z1631,Z5734,Z1631,Z1631⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z4004,Z7635,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,(R (R Z5063 u36 36) u100 100),Z967,Z967⟩,⟨(R u120 Z2064 120),Z5983,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3261 127),Z6985,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4590 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1190,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1190,Z1190⟩,⟨(R u44 Z2265 44),Z6159,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3542,(R (R Z7202 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z455,(R Z4775 u102 102),Z455,Z455⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6467,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3737,(R Z7400 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u36 36),(R (R (R Z5757 u36 36) u100 100) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2952 113),Z6768,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4047 u126 126),Z7697,(R Z4047 u126 126),(R Z4047 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4466 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z5136,Z984,Z984⟩,⟨Z2115,Z6031,Z2115,Z2115⟩,⟨Z3318,(R (R Z7039 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z334 79),(R Z4648 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,Z5299,Z1287,Z1287⟩,⟨Z2347,(R Z6207 u82 82),Z2347,Z2347⟩,⟨Z3589,(R Z7227 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z551 79),(R Z4837 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z5656,Z1503,Z1503⟩,⟨(R u49 Z2606 49),Z6546,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3774,(R Z7504 u88 88),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z757 79),(R Z4955 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1811,(R (R Z5777 u36 36) u100 100),Z1811,Z1811⟩,⟨(R u127 Z3050 127),Z6831,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R Z4088 u76 76) u102 102),Z7799,(R (R Z4088 u76 76) u102 102),(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4510 u126 126),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,(R Z5158 u102 102),Z1023,Z1023⟩,⟨Z2167,Z6070,Z2167,Z2167⟩,⟨Z3412,(R Z7092 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z372,(R Z4708 u126 126),Z372,Z372⟩,⟨Z1366,(R Z5453 u126 126),Z1366,Z1366⟩,⟨Z2368,Z6278,Z2368,Z2368⟩,⟨Z3639,(R Z7253 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5710 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6618,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3880,(R Z7542 u88 88),Z3880,Z3880⟩⟩,⟨⟨(R u79 Z793 79),(R Z4989 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1926,(R (R Z5806 u102 102) u126 126),Z1926,Z1926⟩,⟨(R Z3122 u108 108),Z6895,(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4168,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1935,Z5818,Z1935,Z1935⟩,⟨(R u127 Z3162 127),(R Z6906 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4520 u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),Z5166,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u122 Z2179 122),Z6079,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3451,Z7108,Z3451,Z3451⟩⟩,⟨⟨Z379,(R Z4730 u126 126),Z379,Z379⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2387,Z6315,Z2387,Z2387⟩,⟨Z3647,(R Z7275 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4861 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u120 Z2680 120),Z6659,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3895,Z7567,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),Z948,Z948⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u63 Z3247 63),(R Z6956 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4564 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R Z5246 u126 126),Z1153,Z1153⟩,⟨(R u44 Z2245 44),Z6130,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3496,Z7146,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4750 u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5487 u126 126),Z1414,Z1414⟩,⟨Z2478,Z6415,Z2478,Z2478⟩,⟨Z3701,Z7343,Z3701,Z3701⟩⟩,⟨⟨Z708,Z4885,Z708,Z708⟩,⟨(R Z1657 u88 88),(R Z5742 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6744,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩,⟨(R Z4014 u102 102),Z7646,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4368 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5091,Z973,Z973⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨(R u63 Z3268 63),Z6997,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4604 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,(R (R Z5273 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2319,(R Z6186 u82 82),Z2319,Z2319⟩,⟨Z3553,(R (R Z7207 u82 82) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R Z483 u26 26),Z4805,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6483,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3745,Z7435,Z3745,Z3745⟩⟩,⟨⟨(R u79 Z742 79),(R Z4925 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5763 u36 36) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u122 Z2994 122),(R Z6794 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩,⟨(R Z4062 u76 76),Z7715,(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4478 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5144,Z989,Z989⟩,⟨Z2135,Z6042,Z2135,Z2135⟩,⟨Z3326,(R Z7054 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z344 79),Z4676,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1326 90),Z5439,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2356,(R Z6222 u82 82),Z2356,Z2356⟩,⟨Z3614,(R Z7234 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z579,Z4842,Z579,Z579⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5664 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3823,(R Z7514 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z762 15),(R Z4960 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5784 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u127 Z3062 127),Z6841,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5006 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1950 u54 54),(R Z5827 u126 126),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z3198 u54 54) u58 58),(R Z6913 u82 82),(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨Z194,Z4540,Z194,Z194⟩,⟨(R Z1075 u117 117),Z5188,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2184 u108 108),Z6091,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3456,Z7112,Z3456,Z3456⟩⟩,⟨⟨Z390,(R Z4736 u76 76),Z390,Z390⟩,⟨Z1392,(R (R Z5466 u36 36) u100 100),Z1392,Z1392⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6354 u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3663,(R Z7308 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z676,(R (R Z4866 u36 36) u100 100),Z676,Z676⟩,⟨Z1617,(R Z5721 u102 102),Z1617,Z1617⟩,⟨(R u49 Z2713 49),Z6713,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3980,Z7578,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4330 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,(R (R (R Z5028 u76 76) u102 102) u126 126),Z953,Z953⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨(R u127 Z3252 127),Z6972,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z256,(R (R Z4572 u36 36) u100 100),Z256,Z256⟩,⟨(R Z1176 u88 88),(R (R Z5258 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2252 44),Z6138,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3517,(R Z7176 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z437 65),(R Z4759 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1422 90),(R Z5505 u126 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2502 u108 108),Z6438,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3725,Z7347,Z3725,Z3725⟩⟩,⟨⟨Z716,(R Z4900 u126 126),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5748,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R Z6753 u82 82),Z2912,Z2912⟩,⟨Z4028,Z7670,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4428,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z977,(R Z5101 u126 126),Z977,Z977⟩,⟨Z2105,Z6006,Z2105,Z2105⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7010,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4618 u102 102) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1262 90),(R Z5278 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2329,(R Z6194 u82 82),Z2329,Z2329⟩,⟨Z3560,(R (R Z7212 u82 82) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u90 Z504 90),(R Z4812 u126 126),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1493,(R Z5619 u102 102),Z1493,Z1493⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6522,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3759,(R Z7491 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z746 79),(R Z4930 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5768 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R u122 (R Z3012 u114 114) 122) u126 126),(R Z6799 u88 88),(R (R u122 (R Z3012 u114 114) 122) u126 126),(R (R u122 (R Z3012 u114 114) 122) u126 126)⟩,⟨(R Z4074 u76 76),Z7741,(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4490,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R (R Z5149 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u44 Z2140 44),Z6051,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3357,(R Z7083 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z356,Z4688,Z356,Z356⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5444 u36 36) u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2360,Z6242,Z2360,Z2360⟩,⟨Z3618,(R Z7240 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u44 Z585 44),(R Z4848 u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1532 90),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6578,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3866,(R Z7523 u88 88),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4965 u76 76) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R Z5790 u102 102),Z1894,Z1894⟩,⟨(R u122 Z3099 122),Z6866,(R u122 Z3099 122),(R u122 Z3099 122)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4188 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5011 u76 76) u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨(R (R Z3202 u54 54) u58 58),Z6925,(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4550 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5210,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3463,Z7119,Z3463,Z3463⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,(R (R Z5471 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3677,(R Z7316 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z689,(R Z4872 u102 102),Z689,Z689⟩,⟨Z1628,Z5728,Z1628,Z1628⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6720,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3998,Z7591,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4338,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,(R Z5052 u76 76),Z964,Z964⟩,⟨Z2034,Z5978,Z2034,Z2034⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4584 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1181,Z5264,Z1181,Z1181⟩,⟨(R u44 Z2261 44),Z6147,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3524,(R Z7185 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z449 65),Z4769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1433 90),Z5596,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2509 49),Z6459,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3732,Z7363,Z3732,Z3732⟩⟩,⟨⟨Z721,(R Z4908 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6761 u82 82),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z4044,Z7691,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4456,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z5127,Z981,Z981⟩,⟨Z2110,Z6018,Z2110,Z2110⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7019,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4636,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),Z5292,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,(R Z6202 u82 82),Z2343,Z2343⟩,⟨Z3578,(R Z7218 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z519 15),Z4831,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z5648,Z1497,Z1497⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3763,(R Z7501 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4936 u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5773 u36 36) u100 100) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),Z6822,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R (R Z4082 u36 36) u76 76) u100 100),Z7750,(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4500,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5153 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u44 Z2149 44),Z6063,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z366,Z4696,Z366,Z366⟩,⟨Z1357,Z5448,Z1357,Z1357⟩,⟨Z2365,Z6255,Z2365,Z2365⟩,⟨Z3633,(R Z7245 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z622 15),Z4852,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1540 86),(R Z5707 u126 126),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2647,Z6591,Z2647,Z2647⟩,⟨Z3875,(R Z7532 u88 88),Z3875,Z3875⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4982 u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5801 u102 102) u126 126),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u122 Z3110 122),Z6889,(R u122 Z3110 122),(R u122 Z3110 122)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R (R Z5015 u36 36) u76 76) u100 100),Z935,Z935⟩,⟨Z2007,Z5915,Z2007,Z2007⟩,⟨(R u63 Z3235 63),(R Z6949 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R Z5221 u126 126),Z1132,Z1132⟩,⟨(R Z2238 u108 108),Z6119,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,Z7124,Z3489,Z3489⟩⟩,⟨⟨(R Z404 u88 88),(R Z4745 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1404,(R Z5479 u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6390 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3686,Z7333,Z3686,Z3686⟩⟩,⟨⟨Z694,Z4878,Z694,Z694⟩,⟨(R Z1653 u88 88),Z5736,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2850 127),(R Z6731 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z4006,Z7637,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5064 u102 102),Z969,Z969⟩,⟨Z2065,Z5986,Z2065,Z2065⟩,⟨(R u127 Z3263 127),Z6986,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4592 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1199,(R (R Z5269 u36 36) u100 100),Z1199,Z1199⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6170 u82 82),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3543,(R (R Z7203 u82 82) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z459,Z4800,Z459,Z459⟩,⟨Z1452,Z5602,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6470,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3738,(R Z7404 u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4912 u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u36 36),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2953 113),Z6772,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4048 u126 126),Z7705,(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4468 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R (R Z5138 u36 36) u100 100),Z985,Z985⟩,⟨Z2121,(R Z6034 u82 82),Z2121,Z2121⟩,⟨Z3320,(R Z7040 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z335 79),Z4652,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1315 90),Z5431,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,(R Z6210 u82 82),Z2348,Z2348⟩,⟨Z3595,(R Z7228 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z555 79),Z4838,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z5659,Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6547,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3793,(R Z7505 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z758,(R (R (R Z4956 u36 36) u76 76) u100 100),Z758,Z758⟩,⟨(R Z1812 u100 100),(R (R (R Z5778 u36 36) u100 100) u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3051 127),Z6832,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4090 u76 76),Z7812,(R Z4090 u76 76),(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨Z173,(R Z4512 u126 126),Z173,Z173⟩,⟨Z1037,(R Z5159 u102 102),Z1037,Z1037⟩,⟨(R u122 Z2168 122),Z6071,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3417,Z7095,Z3417,Z3417⟩⟩,⟨⟨Z374,Z4714,Z374,Z374⟩,⟨Z1367,(R (R Z5454 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2370,Z6282,Z2370,Z2370⟩,⟨Z3641,(R Z7254 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z647 79),Z4857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5711 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u36 36),Z6631,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3881,(R Z7546 u88 88),Z3881,Z3881⟩⟩,⟨⟨(R u79 Z794 79),(R Z4991 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1928,(R Z5807 u102 102),Z1928,Z1928⟩,⟨Z3124,Z6898,Z3124,Z3124⟩,(R (R Z4150 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4170,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5003 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1937,Z5819,Z1937,Z1937⟩,⟨(R u127 Z3163 127),(R Z6907 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4522,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R Z5177 u126 126),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨Z3452,Z7109,Z3452,Z3452⟩⟩,⟨⟨Z380,(R Z4732 u126 126),Z380,Z380⟩,⟨Z1388,(R Z5463 u126 126),Z1388,Z1388⟩,⟨(R (R Z2395 u102 102) u126 126),Z6318,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3649,(R Z7287 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4862 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5717 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,Z6662,Z2682,Z2682⟩,⟨(R Z3974 u76 76),Z7568,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4234,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R (R Z5023 u76 76) u102 102),Z950,Z950⟩,⟨Z2022,Z5959,Z2022,Z2022⟩,⟨(R u127 Z3248 127),Z6961,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z244,(R (R Z4566 u36 36) u100 100),Z244,Z244⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨(R u44 Z2246 44),Z6131,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z415 1),Z4756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1416 u26 26),Z5497,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2494,Z6418,Z2494,Z2494⟩,⟨Z3703,Z7344,Z3703,Z3703⟩⟩,⟨⟨Z712,Z4896,Z712,Z712⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨(R u120 (R u118 Z2897 118) 120),(R Z6748 u82 82),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩,⟨(R Z4016 u102 102),Z7648,(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R (R Z5092 u36 36) u100 100),Z974,Z974⟩,⟨Z2084,Z5998,Z2084,Z2084⟩,⟨(R u63 Z3270 63),Z6998,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4606 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1256 u26 26),(R (R Z5275 u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,(R Z6187 u82 82),Z2326,Z2326⟩,⟨Z3555,(R (R Z7208 u82 82) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R Z484 u26 26),Z4806,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1471,(R (R Z5611 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6494,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3746,Z7438,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z743 79),(R Z4926 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5764 u36 36) u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6795 u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,⟨(R Z4064 u76 76),Z7727,(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4482,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5146,Z990,Z990⟩,⟨Z2136,(R Z6046 u88 88),Z2136,Z2136⟩,⟨Z3327,Z7065,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z346 79),Z4678,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5441,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2357,(R Z6223 u82 82),Z2357,Z2357⟩,⟨Z3615,(R Z7235 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u44 Z580 44),Z4843,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5665 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),Z6570,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3830,(R Z7515 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z763 15),(R Z4961 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R (R (R Z5785 u36 36) u100 100) u126 126),Z1873,Z1873⟩,⟨(R u127 Z3063 127),Z6845,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4182,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5007 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R (R Z3199 u54 54) u58 58),(R Z6914 u82 82),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z200 1),Z4546,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),(R Z5189 u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2189,(R Z6102 u82 82),Z2189,Z2189⟩,⟨Z3458,Z7114,Z3458,Z3458⟩⟩,⟨⟨Z392,(R Z4738 u76 76),Z392,Z392⟩,⟨Z1393,(R (R Z5467 u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z6358 u88 88),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3665,(R Z7309 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z679,(R (R (R Z4867 u36 36) u100 100) u126 126),Z679,Z679⟩,⟨Z1621,(R Z5723 u102 102),Z1621,Z1621⟩,⟨(R u49 Z2719 49),(R Z6714 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3982,Z7582,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4332 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5030 u76 76),Z960,Z960⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u127 Z3253 127),Z6974,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z262,(R (R Z4574 u36 36) u100 100),Z262,Z262⟩,⟨(R Z1177 u88 88),(R Z5259 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2254 44),Z6139,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3519,(R Z7177 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z441 65),Z4764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),(R Z5508 u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2503 u108 108),Z6454,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3726,Z7349,Z3726,Z3726⟩⟩,⟨⟨Z718,(R Z4903 u126 126),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5749 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2927 49),(R Z6754 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z4034,Z7688,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4432 u36 36) u100 100),Z88,Z88⟩,⟨Z978,Z5116,Z978,Z978⟩,⟨Z2107,Z6007,Z2107,Z2107⟩,⟨(R u127 Z3296 127),Z7012,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4622,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1264 90),(R Z5281 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2330,(R Z6195 u82 82),Z2330,Z2330⟩,⟨Z3561,(R Z7215 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R Z507 u76 76),Z4827,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1494,(R Z5623 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3760,(R Z7494 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z747 79),(R Z4931 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R Z5769 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3018,(R Z6802 u88 88),Z3018,Z3018⟩,⟨(R Z4076 u76 76),Z7742,(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨Z1016,(R (R Z5150 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2143,Z6054,Z2143,Z2143⟩,⟨Z3359,(R Z7084 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z359,(R Z4690 u126 126),Z359,Z359⟩,⟨Z1341,(R Z5445 u102 102),Z1341,Z1341⟩,⟨Z2362,Z6246,Z2362,Z2362⟩,⟨Z3619,(R Z7241 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z586,(R (R Z4849 u36 36) u100 100),Z586,Z586⟩,⟨(R u86 Z1534 86),(R Z5692 u126 126),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3868,(R Z7524 u88 88),Z3868,Z3868⟩⟩,⟨⟨(R u15 Z767 15),(R Z4979 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R Z5794 u102 102),Z1897,Z1897⟩,⟨(R u122 Z3101 122),(R Z6884 u82 82),(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z917,Z917⟩,⟨Z2002,(R Z5859 u126 126),Z2002,Z2002⟩,⟨(R (R Z3203 u54 54) u58 58),Z6929,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4551 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5211,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2230,(R Z6114 u88 88),Z2230,Z2230⟩,⟨Z3465,Z7120,Z3465,Z3465⟩⟩,⟨⟨Z401,(R (R Z4742 u76 76) u102 102),Z401,Z401⟩,⟨Z1401,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3680,(R Z7317 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z690,(R Z4874 u102 102),Z690,Z690⟩,⟨Z1629,Z5730,Z1629,Z1629⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6721,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z4000,Z7597,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4340,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z965,Z5060,Z965,Z965⟩,⟨Z2039,Z5979,Z2039,Z2039⟩,⟨(R u127 Z3259 127),Z6983,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4586 u36 36) u100 100) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6155,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3536,(R (R Z7188 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z450 65),Z4773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1435 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),Z6463,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3733,Z7373,Z3733,Z3733⟩⟩,⟨⟨Z722,(R Z4909 u76 76),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6765 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨(R Z4045 u126 126),Z7693,(R Z4045 u126 126),(R Z4045 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z982,(R (R Z5128 u36 36) u100 100),Z982,Z982⟩,⟨Z2112,Z6019,Z2112,Z2112⟩,⟨(R u127 Z3300 127),Z7031,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4644,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,Z5294,Z1274,Z1274⟩,⟨Z2344,(R Z6203 u82 82),Z2344,Z2344⟩,⟨Z3582,(R Z7219 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z531 15),Z4834,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5653 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6542,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3764,(R Z7502 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z752 79),(R Z4953 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5774 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u127 Z3045 127),Z6826,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R (R Z4084 u36 36) u76 76) u100 100),Z7751,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4506,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1021 u88 88),(R (R Z5155 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2151 44),Z6066,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3395,(R Z7088 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z367,Z4704,Z367,Z367⟩,⟨Z1362,Z5450,Z1362,Z1362⟩,⟨Z2366,Z6262,Z2366,Z2366⟩,⟨Z3635,(R Z7249 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z634 15),Z4853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6603,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3878,(R Z7533 u88 88),Z3878,Z3878⟩⟩,⟨⟨(R u79 Z788 79),(R Z4984 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5803 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u122 Z3112 122),Z6890,(R u122 Z3112 122),(R u122 Z3112 122)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z939,(R (R (R Z5016 u36 36) u76 76) u100 100),Z939,Z939⟩,⟨Z2009,Z5943,Z2009,Z2009⟩,⟨(R u63 Z3236 63),(R Z6951 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4558 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,Z5236,Z1136,Z1136⟩,⟨(R Z2240 u108 108),Z6122,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3491,Z7125,Z3491,Z3491⟩⟩,⟨⟨(R Z405 u88 88),(R Z4746 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1411,(R (R Z5480 u102 102) u126 126),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6410,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3688,Z7335,Z3688,Z3688⟩⟩,⟨⟨Z695,Z4879,Z695,Z695⟩,⟨(R Z1654 u88 88),(R Z5737 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2852 127),(R Z6734 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z4008,Z7639,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z5066,Z970,Z970⟩,⟨(R u120 Z2066 120),Z5990,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3264,Z6989,Z3264,Z3264⟩⟩,⟨⟨Z284,(R Z4596 u102 102),Z284,Z284⟩,⟨(R Z1203 u22 22),(R (R Z5270 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2300,(R Z6174 u82 82),Z2300,Z2300⟩,⟨Z3545,(R (R Z7204 u82 82) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z460,Z4801,Z460,Z460⟩,⟨Z1455,Z5604,Z1455,Z1455⟩,⟨(R u49 Z2518 49),Z6471,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3739,Z7412,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z732 15),(R Z4915 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u36 36),(R (R (R (R Z5760 u36 36) u100 100) u102 102) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2955 113),Z6776,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4050 u76 76),Z7706,(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R Z5139 u102 102),Z986,Z986⟩,⟨Z2125,(R Z6035 u82 82),Z2125,Z2125⟩,⟨Z3323,(R Z7041 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z340 79),Z4660,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5432,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2350,(R Z6211 u82 82),Z2350,Z2350⟩,⟨Z3596,(R Z7229 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4839 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6554,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3794,(R Z7509 u88 88),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4957 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1813 u100 100),(R (R Z5779 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z3056 127),Z6833,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4092 u76 76),Z7827,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4514 u36 36) u100 100),Z179,Z179⟩,⟨(R Z1044 u22 22),(R Z5160 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2169,Z6074,Z2169,Z2169⟩,⟨Z3418,Z7097,Z3418,Z3418⟩⟩,⟨⟨Z375,Z4716,Z375,Z375⟩,⟨Z1369,(R Z5455 u102 102),Z1369,Z1369⟩,⟨Z2375,Z6283,Z2375,Z2375⟩,⟨Z3642,(R Z7265 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z648 79),(R Z4858 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5712 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6638,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3884,(R Z7548 u88 88),Z3884,Z3884⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R (R Z5810 u102 102) u126 126),Z1929,Z1929⟩,⟨(R u63 Z3127 63),(R Z6901 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26218 ok26218)
