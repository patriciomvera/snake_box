import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s32666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 6936804527508742930474) (lf 57349)) (node (lf 2214830097) (lf 1080971124227833896) (lf 2214830097) (lf 2214830097)) (node (lf 68723839311917) (lf 8855401009271242670104) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 115461539487826) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 3244337) (lf 134154378182736) (lf 756688309476966532)) (node (lf 7046897705) (lf 954868685058244672) (lf 7046897705) (lf 7046897705)) (node (lf 99739700883462732043010058) (lf 864783491727212584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792429645) (lf 7674476113383164837896) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 3178845) (lf 14161207443) (lf 14161207443)) (node (lf 4362461201) (lf 92361929850896) (lf 4362461201) (lf 4362461201)) (node (lf 133605361361107) (lf 981901273039798316) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 6789140486433576091660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361555) (lf 102265520603152) (lf 10537361555) (lf 10537361555)) (node (lf 135801968320663) (lf 981902372551442448) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 7822347334334842257472) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3260681) (lf 6936804531906789441586) (lf 1597575)) (node (lf 1400995) (lf 119857706909740) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 1116978477548273692) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 860280998322323492) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3178813) (lf 8560235114981610897478) (lf 13624254603)) (node (lf 1044936279962468488) (lf 136350381572172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 1116985074618302504) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 8117306057544056471560) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3342697) (lf 86321931657349) (lf 86321931657349)) (node (lf 32439284424723) (lf 105557411594256) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443416787) (lf 927847081589604398) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 97865930522636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85835946946058649289785356) (lf 734172511369134104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279021593) (lf 756688303369289752) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853205) (lf 963883575726948428) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 6789167521225479897124) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 120958627840056) (lf 11074084997)) (node (lf 56628540153895) (lf 116559171977262) (lf 56628540153895) (lf 56628540153895)) (node (lf 9445602264933595545760) (lf 7600923335263932383260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803303) (lf 12617244732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017453136398098436) (lf 3195211) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4094009387) (lf 1117010368419266646) (lf 4094009387) (lf 4094009387)) (node (lf 114912858267791) (lf 100060658843692) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161873) (lf 8117369107938839773192) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159239) (lf 3424633) (lf 12282159239) (lf 12282159239)) (node (lf 12685041829) (lf 119852807602192) (lf 12685041829) (lf 12685041829)) (node (lf 16577650887) (lf 9150449851752004452406) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 115458116829196) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719763613) (lf 963877532842246168) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622825) (lf 864774695634190360) (lf 16711622825) (lf 16711622825)) (node (lf 1810593) (lf 1117024657037197388) (lf 1810593) (lf 1810593)) (node (lf 9445872513900345131228) (lf 8707709969688055742500) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 114362497499206) (lf 13355835527)) (node (lf 31338833174565) (lf 954863187500105782) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 8855401011470265925660) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266891) (lf 16376127604) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957193) (lf 3277139) (lf 1140957193) (lf 1140957193)) (node (lf 59927477723173) (lf 83567984181264) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436448785) (lf 963875879145439276) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 7453376393276635529224) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893321) (lf 3506559) (lf 10268893321) (lf 10268893321)) (node (lf 846777896962130068) (lf 981890277923356688) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825608357357961242) (lf 9298023806540972556346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 8560027921910960783380) (lf 16712114409) (lf 16712114409))) (node (node (lf 188431) (lf 954870333855924252) (lf 188431) (lf 188431)) (node (lf 138001260109995) (lf 927825091357147160) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 8855401042256591503444) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 8117369124431514189862) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155655) (lf 17248952513) (lf 7453331375972059414570) (lf 155655)) (node (lf 10805813401) (lf 13086605356) (lf 10805813401) (lf 10805813401)) (node (lf 11658900736126696767532) (lf 756690502258327580) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638241445) (lf 12818907144) (lf 15638241445) (lf 15638241445))) (node (node (lf 92369178402950) (lf 3277107) (lf 134154512400466) (lf 92369178402950)) (node (lf 128104447402149) (lf 1080971125838446656) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 1080956277062221864) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 6051198663690790535176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020234769) (lf 864783491727163408) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 1117010363385823276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 8560027917512914272268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627475) (lf 13086851088) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 1080983764853276688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 8043735284817523802176) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 129752305074196) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3260685) (lf 114361155321906) (lf 1335443)) (node (lf 55528357437477) (lf 136350381572140) (lf 55528357437477) (lf 55528357437477)) (node (lf 516155) (lf 1080949679992455196) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 11140849702) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3375425) (lf 8560235120479169036368) (lf 13624369291)) (node (lf 58827831877675) (lf 963883583041880142) (lf 58827831877675) (lf 58827831877675)) (node (lf 59929625468941) (lf 100059182383148) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 6567788562548890320904) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295474325) (lf 3309933) (lf 14295474325) (lf 14295474325)) (node (lf 11289920815357025861650) (lf 117653515894800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443482325) (lf 1080969471201902638) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 8117396131735627300876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736230924) (lf 107212584615960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416639145) (lf 9150341748868272947224) (lf 12416639145) (lf 12416639145)) (node (lf 121510733455517) (lf 963886874261880908) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245757) (lf 8560054952304818077732) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 738671712145571973) (lf 3375389) (lf 9002947957855609290808) (lf 738671712145571973)) (node (lf 88859811084653856798556166) (lf 117660831105070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 13557555274) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10470137994) (lf 3391821) (lf 10470137994) (lf 10470137994)) (node (lf 24741897609229) (lf 1117012562409111587) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 1116992771199516716) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 7305757404690416893960) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 16443138213) (lf 864791188308672528) (lf 16443138213) (lf 16443138213)) (node (lf 1761493) (lf 1135007169977614390) (lf 1761493) (lf 1761493)) (node (lf 66528440393833) (lf 134149814779916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 9150449853405433495704) (lf 7600878297068635340824) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 140752254009504) (lf 8043735292514105196622) (lf 140752254009504) (lf 140752254009504)) (node (lf 9335178535360133824700) (lf 115459727441956) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 129755660517446) (lf 7305658333200028598407)) (node (lf 2751782921) (lf 1116999922186387510) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 92362064101416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1098993770618060882) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 3490133) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1116976278524854288) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 1135012667535654956) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 107212584452112) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098981675118133396) (lf 116553870311440) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003542139091) (lf 8043744288718243676218) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 91269397528596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319063) (lf 1116999920441557020) (lf 1319063) (lf 1319063)) (node (lf 9224227824150620029098) (lf 1080947480969445400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 9150566962934502342742) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 103365233573926) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 114360618450986) (lf 1106053)) (node (lf 1319065) (lf 107214866432044) (lf 1319065) (lf 1319065)) (node (lf 106115557187741) (lf 819740897712635932) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008067021611172) (lf 9395757068) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 5033271307) (lf 3424567) (lf 129757942218856) (lf 5033271307)) (node (lf 101716168319113) (lf 113262784528460) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576127045770) (lf 7896026211044618059816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 8117233999950018412552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182728842672787832836) (lf 3228003) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7583670289) (lf 963862685005709328) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045651) (lf 1117024657037197356) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 6789167508031340363788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373275) (lf 117658683621392) (lf 14698373275) (lf 14698373275)) (node (lf 35737953558553) (lf 702645107706527768) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556749) (lf 8043744292016778559552) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084797) (lf 7748569341049868779540) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 872488965) (lf 3408145) (lf 129754318340146) (lf 872488965)) (node (lf 10773348921001831055364) (lf 107214597963822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1564859) (lf 9150404801462079504412) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 1044928579018416170) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3522881) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 1135020368882270286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 113254932529196) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 8117315064743311228936) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838675991) (lf 3178869) (lf 5838675991) (lf 5838675991)) (node (lf 16308986035) (lf 138546786959376) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 1080980466318344238) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7674692288364302270476) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 878304192119652376) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719513) (lf 864774695634173976) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 1135023662652096588) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 6936804524210208047140) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 111063291478076) (lf 4764852231)) (node (lf 127004935774343) (lf 136350381572142) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 1080949679992700956) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 14094426194) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154255887) (lf 3440975) (lf 3154255887) (lf 3154255887)) (node (lf 59926403964941) (lf 1117024662070427760) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071971074416623758) (lf 927843783054671916) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014928) (lf 108860778528776) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759285257) (lf 3416479) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443220153) (lf 864793387331960848) (lf 16443220153) (lf 16443220153)) (node (lf 2040021) (lf 8855401025763917086774) (lf 2040021) (lf 2040021)) (node (lf 13872528070710259515496) (lf 8707809035685718540300) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8117414157133615939724) (lf 107212853067804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 67624059232307) (lf 837753098675372056) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 8855401038958056620110) (lf 876647) (lf 876647)) (node (lf 974959) (lf 134151425392676) (lf 974959) (lf 974959)))) (node (node (node (lf 1677795333) (lf 3326247) (lf 120959835799626) (lf 1677795333)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047012361) (lf 92364077367336) (lf 7047012361) (lf 7047012361)) (node (lf 16846250187) (lf 5460866824533992112136) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3473751) (lf 3422724115) (lf 3422724115)) (node (lf 61026049810471) (lf 837755296490422288) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033483997203) (lf 131948912148524) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880275) (lf 8560280116893024223240) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416458905) (lf 107213658325008) (lf 12416458905) (lf 12416458905)) (node (lf 30239992635415) (lf 138546787221520) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 9298276008120105762874) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 8707628896098669903892) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 92369915854888) (lf 1269903) (lf 1269903)) (node (lf 1548349) (lf 7896134288639582126104) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 9150666044325327929434) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 115459861659686) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 129753781469226) (lf 1597573)) (node (lf 352291) (lf 13086851116) (lf 352291) (lf 352291)) (node (lf 139100906021021) (lf 954848888547016732) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1044912086343999500) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3359035) (lf 8117477228414757322822) (lf 5033517067)) (node (lf 828755251310133384) (lf 117660831105100) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162635) (lf 7822284270745919422504) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957302051044) (lf 6789140484234552836104) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10182981046450943836164) (lf 3178857) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7583834129) (lf 1134999473395925008) (lf 7583834129) (lf 7583834129)) (node (lf 1531287651155091538) (lf 1116992771199516718) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 139104933028053) (lf 8117333081340843999244) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537050976269) (lf 131954482479120) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279136281) (lf 702645109854011416) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043788) (lf 9150666030031676768320) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68726792364093) (lf 91270471270436) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 108863999754296) (lf 2483134469)) (node (lf 1026913085091496068) (lf 107215269134382) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96718788228421268288241696) (lf 7896044218846057807900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 12819300408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128654337392778) (lf 1117009268907638868) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858300615) (lf 131948911902764) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926084186217) (lf 6567806576947399835656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282175639) (lf 3342709) (lf 12282175639) (lf 12282175639)) (node (lf 12685090995) (lf 5100650512) (lf 12685090995) (lf 12685090995)) (node (lf 12618104422856248573974) (lf 7822257256844736544822) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 9002857861673805905932) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638229) (lf 107212584878104) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526441) (lf 963853888912719896) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 1135024762163740748) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 8707691955289546227748) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 127555966140476) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 878304194132918326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 8043708243428550230044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 15570821224) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3293521) (lf 13892706439) (lf 13892706439)) (node (lf 4094009357) (lf 83565836697616) (lf 4094009357) (lf 4094009357)) (node (lf 44535523155985) (lf 1135009369000722476) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731804368) (lf 120955406614536) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12684927125) (lf 105558217064464) (lf 12684927125) (lf 12684927125)) (node (lf 136353804877976) (lf 864793388137316410) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712130793) (lf 6125057704176870785044) (lf 16712130793) (lf 16712130793))) (node (node (lf 270359) (lf 878304192388087836) (lf 270359) (lf 270359)) (node (lf 103916399648923) (lf 7600923333064909127704) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 9298140911126400680014) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 8707908128071660404772) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2751668233) (lf 3260715) (lf 115462680232016) (lf 2751668233)) (node (lf 31338833158153) (lf 1080971125435793466) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1080956277062205480) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 6567671468958578475016) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 7583686701) (lf 963856087935844368) (lf 7583686701) (lf 7583686701)) (node (lf 102158438020455122562727954) (lf 963883575726948396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 6272559594774731063308) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 13086588944) (lf 1946378259) (lf 1946378259)) (node (lf 135802102669479) (lf 981901273039798288) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241098) (lf 981890277923455040) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255135803) (lf 8707691946493453205524) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564815) (lf 864783498371137576) (lf 1564815) (lf 1564815)) (node (lf 33539064438813) (lf 8043735262827291246616) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 105015306608690) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 8560280133385698639910) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 2105593) (lf 101166478721066) (lf 90117)) (node (lf 4362346525) (lf 1116999921246863400) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311901) (lf 8855419023669752184856) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 127556167467103) (lf 7852564517) (lf 7852564517))) (node (node (lf 83572078723204) (lf 3162419) (lf 120960372670546) (lf 83572078723204)) (node (lf 7046766601) (lf 954870336271843392) (lf 7046766601) (lf 7046766601)) (node (lf 99740291179273090748661770) (lf 92364077383720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 8117197971152999383048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 3244381) (lf 12013756563) (lf 12013756563)) (node (lf 7583834159) (lf 92362064068624) (lf 7583834159) (lf 7583834159)) (node (lf 133605361377491) (lf 1080980466318344236) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 6936714439023520940044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361547) (lf 107214866432016) (lf 10537361547) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 1080981565829988368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 7896134310629814681664) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 115458653700116) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3293449) (lf 103366038880306) (lf 1204363)) (node (lf 1466531) (lf 119859854393388) (lf 1466531) (lf 1466531)) (node (lf 1135012671898730652) (lf 1134992876326191132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 12819136548) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3244349) (lf 8117504252211544850506) (lf 11476787339)) (node (lf 1044936279962452104) (lf 136352529055820) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59929625501773) (lf 1134999473396219944) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211051) (lf 8560027915313891016712) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537345173) (lf 3178861) (lf 10537345173) (lf 10537345173)) (node (lf 63225878470707) (lf 5100634128) (lf 63225878470707) (lf 63225878470707)) (node (lf 14295916693) (lf 954868679756480558) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 6936804511016068513804) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736280084) (lf 878287699444989976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511056563710617518104) (lf 6715371531134182948888) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353243) (lf 981897974504865868) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 6936741473815424745508) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 127555697705016) (lf 10000375941)) (node (lf 30239724199943) (lf 116553870237742) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151776) (lf 7822284264148849655836) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 1044938474623066172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 85771370446980) (lf 3244363) (lf 85771370446980) (lf 85771370446980)) (node (lf 3020251149) (lf 1135024766928781398) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 954863182198259756) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 12685041813) (lf 131948911902736) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 954863182198439990) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 120955675049996) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386137229) (lf 981891931351760920) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288604825) (lf 954846689523777560) (lf 106115288604825) (lf 106115288604825)) (node (lf 2105553) (lf 1135039055815114828) (lf 2105553) (lf 2105553)) (node (lf 9445872513900345131196) (lf 108862657576996) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 115462009143366) (lf 11208417415)) (node (lf 22542605918217) (lf 963877534855512118) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 9298122869240100470812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 16375513183) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 3293523) (lf 44531361882121) (lf 44531361882121)) (node (lf 59926403915789) (lf 954846689523597328) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418129) (lf 981890277923356716) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896947) (lf 7748524298456525225992) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 1098981675520901284) (lf 1080969471201902608) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357895706) (lf 963872580610654266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 8707601874500905631764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778263) (lf 963877533110681628) (lf 778263) (lf 778263)) (node (lf 138001260109979) (lf 954846689524023320) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 9150566961834990714964) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 6936804525309719674918) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 2105537) (lf 8707709972986590625834) (lf 155659)) (node (lf 12953329821) (lf 100066497314860) (lf 12953329821) (lf 12953329821)) (node (lf 11658900734477227884572) (lf 756690502392545308) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443613413) (lf 9127583752) (lf 16443613413) (lf 16443613413))) (node (node (lf 92369178402948) (lf 3309875) (lf 127558113624156) (lf 92369178402948)) (node (lf 101716168335497) (lf 1116998271643877440) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206509461643) (lf 1116985074618056744) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630434348) (lf 6124985639985762959368) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 7583670313) (lf 92364077334544) (lf 7583670313) (lf 7583670313)) (node (lf 8929206032956583854226) (lf 1135024762163740716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250566740) (lf 8707601870102859120652) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698111123) (lf 113262784528400) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 1117012562409111568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 8855392024062220468288) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 134150351650836) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3293453) (lf 115460666966066) (lf 1597587)) (node (lf 10773096719422698307588) (lf 138549404860460) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516151) (lf 7084369465202851627036) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 11409023018) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3408193) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 32438747488267) (lf 981897981551394894) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052440094493458444) (lf 102258474074156) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119))) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 119852807585808) (lf 12550856883) (lf 12550856883)) (node (lf 14832803989) (lf 1116998268757737518) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 89620398587928) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639129) (lf 83565971079192) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 981901273039798348) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 8707628904894762926116) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3391773) (lf 8707854095871248138296) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 119859854393390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 927827290380402716) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 13556768842) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85771370446980) (lf 3490125) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403964965) (lf 1117012562409111619) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416656582) (lf 1135007169977434156) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057856721) (lf 7674692286165279014920) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443138197) (lf 954863182198259728) (lf 16443138197) (lf 16443138197)) (node (lf 14430150809) (lf 7896134305132256542774) (lf 14430150809) (lf 14430150809)) (node (lf 66528440393785) (lf 8707754992490189996044) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6936696433977169445004) (lf 756694358065217564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1531963) (lf 8043600154838469885976) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 9150539936938691559502) (lf 843877) (lf 843877)) (node (lf 9445872510601273245884) (lf 120957285662756) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122313) (lf 3211559) (lf 134153707094086) (lf 1122313)) (node (lf 7046766631) (lf 1135014320695902262) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 819747494782402600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1044956066809110620) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907356971112272592904) (lf 3359063) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3154436111) (lf 756690501989793808) (lf 3154436111) (lf 3154436111)) (node (lf 16107839694) (lf 113254932774956) (lf 16107839694) (lf 16107839694)) (node (lf 16846332147) (lf 8560226073697495678984) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876937) (lf 89620666875920) (lf 10268876937) (lf 10268876937)) (node (lf 1098981675520786580) (lf 117653516156944) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 138003542139083) (lf 9298122885732774887482) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 9002758786880050085908) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319055) (lf 1135014318951071772) (lf 1319055) (lf 1319055)) (node (lf 9224227824150620029082) (lf 1116976278525280280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 9298140915524447191126) (lf 1990891) (lf 1990891)) (node (lf 1153058960071049406) (lf 7453331373773036159014) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 115460130095146) (lf 1138821)) (node (lf 1581217) (lf 105564055535660) (lf 1581217) (lf 1581217)) (node (lf 139101174472891) (lf 864776894657429532) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 12818939916) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3506487) (lf 134155988795496) (lf 5033287691)) (node (lf 128105521160357) (lf 116559171977292) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173196812426) (lf 9150404808059149271080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 8559955857719852957704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980732527781374738436) (lf 3260771) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362412049) (lf 981877083783626768) (lf 4362412049) (lf 4362412049)) (node (lf 51132995624981) (lf 1135039055815114796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 6936741460621285212172) (lf 16980549875) (lf 16980549875))) (node (node (lf 8043618171440365453450) (lf 117660831105040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023607) (lf 6715317487938654404632) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995575837) (lf 8855401031261475225664) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329366109) (lf 8560226080294565445652) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 134152364916786) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 102265520603182) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 12819251250) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3547567) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167022219) (lf 981901280086278228) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197523471) (lf 116553870065708) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943823) (lf 8560036922513145774088) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 3228021) (lf 5838921751) (lf 5838921751)) (node (lf 102816619585683) (lf 100059182383120) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672326) (lf 1117012562409111598) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 8117414146134136815628) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506572230797) (lf 864780748853870616) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184567) (lf 83567984345112) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053717661) (lf 981902372551442508) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 101166076067876) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 114361826410556) (lf 2617434119)) (node (lf 819747502366670982) (lf 136352529055790) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1728707) (lf 1116978477548535836) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 14093639762) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301739535) (lf 3457359) (lf 5301739535) (lf 5301739535)) (node (lf 4094009381) (lf 1135039060579942512) (lf 4094009381) (lf 4094009381)) (node (lf 1071970524325265550) (lf 954865381221548076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837160) (lf 111059801817096) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84626873552489231146975240) (lf 3441021) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416491669) (lf 102259682131984) (lf 12416491669) (lf 12416491669)) (node (lf 1745049) (lf 9298122883533751631926) (lf 1745049) (lf 1745049)) (node (lf 13872528070710259515448) (lf 8707854071681992327180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414155484147122316) (lf 819744752848519196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558541550665754) (lf 8043618169236979400728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 9150548944137946316878) (lf 942183) (lf 942183)) (node (lf 974943) (lf 8707755005684329529380) (lf 974943) (lf 974943)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 127556905664586) (lf 22541666230281)) (node (lf 3825541157) (lf 954870335869190202) (lf 3825541157) (lf 3825541157)) (node (lf 7047094281) (lf 927833887449907240) (lf 7047094281) (lf 7047094281)) (node (lf 16846250155) (lf 6051162634893771505672) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3490135) (lf 5570207763) (lf 5570207763)) (node (lf 3154485289) (lf 864776894657298448) (lf 3154485289) (lf 3154485289)) (node (lf 102158438020456222141603906) (lf 136347495530540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393353) (lf 2953076752) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123407855638) (lf 954876376337989648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 927847081589702720) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 97866467393556) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564827) (lf 107213658374184) (lf 1564827) (lf 1564827)) (node (lf 35738222026797) (lf 8043708241229526974488) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 9298239996915272777818) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 120957419880486) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 134151828045866) (lf 1138823)) (node (lf 417827) (lf 113260637044780) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 963856087935975452) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 12819005460) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3391803) (lf 7748569368537659473990) (lf 9597722763)) (node (lf 1044936279962468516) (lf 119857706909772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388921869) (lf 8855301938875533361192) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168874) (lf 6936714436824497684488) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10182981046451145187332) (lf 3211625) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11216124835161132335144) (lf 3087368208) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12544308438262509879316) (lf 864793387331960878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 8560054939110678544396) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 136352529055760) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953443865) (lf 9150287705672744402968) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839352759550854397980) (lf 9298239982621621616704) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 114852675792889672658419804) (lf 8117315080136474017828) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 111063023042616) (lf 2483200005)) (node (lf 1368103) (lf 10939367470) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9150422815860589019164) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161833) (lf 12348809272) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 3375433) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578863022218) (lf 1135023667417153620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967755) (lf 136347495284780) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 93467615510536) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 12416606373) (lf 113254932529168) (lf 12416606373) (lf 12416606373)) (node (lf 14430134471) (lf 864791189114060854) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506840682645) (lf 927848735823216664) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526425) (lf 1116976278525018136) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 1080983764853276748) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 9002839860469435924516) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 129754989428796) (lf 11208302727)) (node (lf 1035927981061849222) (lf 878307492667850806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023109831) (lf 8855364982673246896156) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 15570108511) (lf 7449976939) (lf 7449976939))) (node (node (lf 113259295359110) (lf 3162451) (lf 113259295359110) (lf 113259295359110)) (node (lf 7315365933) (lf 83565970915344) (lf 7315365933) (lf 7315365933)) (node (lf 7583965263) (lf 105558217064492) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597586640) (lf 127552476479496) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443220133) (lf 927847081589604368) (lf 16443220133) (lf 16443220133)) (node (lf 1794139) (lf 7600923351756606799930) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 6272631656766815633428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778273) (lf 864780749122306076) (lf 778273) (lf 778273)) (node (lf 103916399583387) (lf 8043645190834743672856) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 9298239990318203011150) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 6936741474914936373286) (lf 2105583) (lf 2105583)))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 120960238452816) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1135014320964337722) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081294923) (lf 1116985074618040360) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792478797) (lf 6789032397843495747592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 4362461225) (lf 981870486713761808) (lf 4362461225) (lf 4362461225)) (node (lf 102158438020456222074355730) (lf 981897974504865836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 10939121680) (lf 3959660571) (lf 3959660571)) (node (lf 135802102669463) (lf 1080980466318344208) (lf 135802102669463) (lf 135802102669463)) (node (lf 990912328639266970) (lf 1080969471202000960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599027) (lf 103364025614356) (lf 16980599027) (lf 16980599027))) (node (node (lf 855771900466610318) (lf 927848736896958504) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723570860077) (lf 9150539907251877609496) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 105015709261880) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 8707908129171172032550) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 9002839863767970807850) (lf 155653)) (node (lf 2214797329) (lf 10939121708) (lf 2214797329) (lf 2214797329)) (node (lf 68723570745373) (lf 9150566928849641881624) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906709733) (lf 860288693024784392) (lf 15906709733) (lf 15906709733))) (node (node (lf 92368171745412) (lf 3195187) (lf 127557442535506) (lf 92368171745412)) (node (lf 101716168335525) (lf 963875884313002048) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233317385788735498) (lf 927833887449923624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630988) (lf 8559919828922833928200) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161240211) (lf 3277149) (lf 14161240211) (lf 14161240211)) (node (lf 7583686673) (lf 819747494782369808) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056162730178) (lf 1117009263874179116) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681428) (lf 90169349013516) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12550643867) (lf 105564055535632) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 1117010363385823248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 8043708263219759530048) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 120956211920916) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3178765) (lf 108863597101106) (lf 1335435)) (node (lf 1351717) (lf 131952334995500) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 837755296490569756) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 11006631972) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3277117) (lf 8117513259410799607882) (lf 13624270987)) (node (lf 32438747504683) (lf 138551552344140) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140365) (lf 8043708250025619996712) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 8707601867903835865096) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295441557) (lf 3244397) (lf 14295441557) (lf 14295441557)) (node (lf 11289668611578869858322) (lf 113254932512784) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206611) (lf 963875879145439278) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549845) (lf 101164465455116) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663781805736280076) (lf 878294296514854936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11511308765289750265880) (lf 7084306412609045069848) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853149) (lf 1117005965339246668) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 93469494558756) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 129754720993336) (lf 11074117765)) (node (lf 56628540203047) (lf 116561319460910) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119008) (lf 7896071240443822080028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835915945) (lf 13289119814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 85771370446980) (lf 3260747) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315234859) (lf 1080983768276009050) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 963870381587218476) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 7674674271766769500168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429905047) (lf 3506553) (lf 14429905047) (lf 14429905047)) (node (lf 16443220147) (lf 136347495284752) (lf 16443220147) (lf 16443220147)) (node (lf 16577650839) (lf 963870381587398710) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 127552744914956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572181645) (lf 1080971123154092056) (lf 121506572181645) (lf 121506572181645)) (node (lf 136902151184553) (lf 7084369463003828371480) (lf 136902151184553) (lf 136902151184553)) (node (lf 1712289) (lf 1135043453861691468) (lf 1712289) (lf 1712289)) (node (lf 9445872513900345000124) (lf 111061680865316) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 120959567364166) (lf 13355901063)) (node (lf 57727112241189) (lf 981891933365026870) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583311200390) (lf 8855419025868775440412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 1044946171204460618) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957261) (lf 3342675) (lf 5435957261) (lf 5435957261)) (node (lf 59927477723149) (lf 963853888912556048) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 1080969471201902636) (lf 7583965201) (lf 7583965201)) (node (lf 8255332403) (lf 8117459179931387346952) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520954912905) (lf 10939293742) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098981675520901268) (lf 1116998268757737488) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825607806998102042) (lf 1116994970222952506) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114361) (lf 9002749779680795328532) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614215221262) (lf 981891931620196380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138001260044443) (lf 963853888912982040) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 9298140914424935563348) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 101166210285606) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 548875) (lf 3162371) (lf 108863060230186) (lf 548875)) (node (lf 1319069) (lf 107214597963820) (lf 1319069) (lf 1319069)) (node (lf 11658900736126696652828) (lf 8855193845887406506012) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15906676901) (lf 891817738707189768) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3326259) (lf 129757136912476) (lf 1138699)) (node (lf 128105521160359) (lf 1116999922857476160) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173398212802) (lf 1134999473395974184) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824868412175078228012) (lf 6936642379230459625480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362444817) (lf 927833887449874448) (lf 4362444817) (lf 4362444817)) (node (lf 8929206034056095482002) (lf 1117012562409111596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 9002749775282748817420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 116559171977232) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 1117024657037197328) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 9150539929242110165056) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 7748524305053594992660) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 120958225186866) (lf 7158066364012550996100)) (node (lf 10773348923201055662114) (lf 138551552344108) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 516143) (lf 7896026204447548293148) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 12819185706) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884532267570048622626) (lf 1080977173353726030) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12249124504285802504204) (lf 105557411610668) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16175194347) (lf 6936723444023752441864) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 131948911886352) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 1135012667535654958) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 9002839847275296391180) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186389) (lf 107212584632344) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622839) (lf 819738698689380376) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 1080980466318344268) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180221) (lf 9002776810074652622884) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 9003002001051137835064) (lf 2617319431)) (node (lf 100616656707719) (lf 131952334995502) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 954848888547278876) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 13960208464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10470137988) (lf 3359055) (lf 10470137988) (lf 10470137988)) (node (lf 33538124898317) (lf 1117012567442522202) (lf 33538124898317) (lf 33538124898317)) (node (lf 936862535504150670) (lf 864793387331960876) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419347153) (lf 8117414143935113560072) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685090981) (lf 981884780365135888) (lf 12685090981) (lf 12685090981)) (node (lf 2040023) (lf 9150539923744552026166) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 8117504218126684389388) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117288054694580748428) (lf 89620667007004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 9150404799263056248856) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 9298113889528636407886) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 127554355527716) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1140924423) (lf 3227943) (lf 114362765934666) (lf 1140924423)) (node (lf 31338833174537) (lf 864793393975787578) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047094343) (lf 837761893560320040) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 85764859985936) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 116553870311468) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8117513223126915891208) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393365) (lf 107212852920336) (lf 12416393365) (lf 12416393365)) (node (lf 1499191) (lf 119852807847952) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 8855419042361449857082) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 93468420816916) (lf 16712016057) (lf 16712016057))) (node (node (lf 1564833) (lf 92369915838504) (lf 1564833) (lf 1564833)) (node (lf 9224227824150619963546) (lf 1134990677303197720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 9150666042126304673878) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 8560136018197622521894) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 120957688315946) (lf 1204357)) (node (lf 303139) (lf 107215269134380) (lf 303139) (lf 303139)) (node (lf 12685107357) (lf 85767007600668) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 9396019212) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3522871) (lf 134156257230956) (lf 2885902347)) (node (lf 128104447385737) (lf 116561319460940) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478159274122) (lf 864783492532666408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 6125057697579801018376) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182981046451145187346) (lf 3309923) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7583834153) (lf 1080956277062172688) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158293) (lf 864791188308672558) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662549) (lf 93467883945996) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 119859854393360) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 6862891440528599253016) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 9298122889031309770816) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 6789149506826970382372) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 103366441533496) (lf 2483101701)) (node (lf 11342749829) (lf 107214866432046) (lf 11342749829) (lf 11342749829)) (node (lf 1581121) (lf 837755297698627612) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 102266058326154) (lf 1080980471888609364) (lf 102266058326154) (lf 102266058326154)) (node (lf 100949364644900102929465358) (lf 117653515911212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8707610875103090622472) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 3277173) (lf 10268893331) (lf 10268893331)) (node (lf 133603213631667) (lf 102258474074128) (lf 133603213631667) (lf 133603213631667)) (node (lf 12617996332616565440534) (lf 1117024657037197358) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 8560136003903971360780) (lf 16712130791) (lf 16712130791))) (node (node (lf 121508719730843) (lf 878307490654584856) (lf 121508719730843) (lf 121508719730843)) (node (lf 101717107875993) (lf 927825091356885016) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135028616763703452) (lf 1080981565829988428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 8117396144929766834212) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 115461338054716) (lf 4765048839)) (node (lf 1035927981128999074) (lf 138549404860462) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 1134992876326453276) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 14765514844) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5301985295) (lf 3490127) (lf 5301985295) (lf 5301985295)) (node (lf 3020201997) (lf 1135043458626453624) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 1080966172666970156) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 114358336749576) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330320810210796666888) (lf 3506557) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16443187365) (lf 963872580610506768) (lf 16443187365) (lf 16443187365)) (node (lf 16711852185) (lf 8855419040162426601526) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259417144) (lf 8707908114877520871436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615890572) (lf 878301993364799516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 94905178124558541550600218) (lf 9297996766251510611992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 9298122896727891165262) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8560226089090658467876) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1677860873) (lf 3195179) (lf 129755928952906) (lf 1677860873)) (node (lf 2751766537) (lf 963877535123947578) (lf 2751766537) (lf 2751766537)) (node (lf 180325276237832) (lf 954855485616783400) (lf 180325276237832) (lf 180325276237832)) (node (lf 15772246187) (lf 6124949611188743929864) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3539287) (lf 5570453523) (lf 5570453523)) (node (lf 4362461229) (lf 85767007469584) (lf 4362461229) (lf 4362461229)) (node (lf 102157552558725185994768402) (lf 138546787221548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731))) (node (node (lf 6789122479188201341064) (lf 10939105296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 963883575726948368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 954868679756578880) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 6936804515414115024916) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237135) (lf 878301994170105896) (lf 1237135) (lf 1237135)) (node (lf 35738222026781) (lf 9150512885654113337368) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 105013293342740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 129753513033766) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8707755008982864412714) (lf 1204359)) (node (lf 1351843) (lf 113262784528428) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 981870486713892892) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3506491) (lf 9002947965552190685254) (lf 10403029131)) (node (lf 1044928033423917192) (lf 119859854393420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59929625469003) (lf 9150449844055423057960) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 90169080578056) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321931657363) (lf 3260777) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124825265393434640) (lf 100059182366736) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1531287651155091476) (lf 954865381221548078) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16712114405) (lf 8707628891700623392780) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569877) (lf 138549404860432) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524816023593) (lf 9297861658262689251352) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 9298276011418640646208) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 8560036937906308562980) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 114361557975096) (lf 9463472261)) (node (lf 30239724216359) (lf 13086851118) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118368) (lf 9297996768450533867548) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032745) (lf 936849883938816056) (lf 8121032745) (lf 8121032745))) (node (node (lf 81000834017453136398098442) (lf 3424585) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 138546786975788) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194665) (lf 8707628889501600137224) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159251) (lf 3375481) (lf 12282159251) (lf 12282159251)) (node (lf 12416606357) (lf 116553870065680) (lf 12416606357) (lf 12416606357)) (node (lf 16577650899) (lf 7822284278442500816950) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 111060070252556) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638221) (lf 954852741401444376) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 1134990677302935576) (lf 16711688377) (lf 16711688377)) (node (lf 1810641) (lf 1117012562409111628) (lf 1810641) (lf 1810641)) (node (lf 139104664395965) (lf 103365099356196) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 134153036005436) (lf 13355786375)) (node (lf 1384489) (lf 107214598144054) (lf 1384489) (lf 1384489)) (node (lf 118211393151111) (lf 9298113862040845713436) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 15839256684) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 3195219) (lf 1140973581) (lf 1140973581)) (node (lf 7315234829) (lf 819738698689216528) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 927847081589604396) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 129751499767816) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (node (lf 16443220117) (lf 954868679756480528) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278219) (lf 7822284280641524072506) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130745) (lf 6789140490831622602772) (lf 16712130745) (lf 16712130745))) (node (node (lf 221207) (lf 107212853313564) (lf 221207) (lf 221207)) (node (lf 138001394393259) (lf 9150449835259330035736) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 9298276019115222040654) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 93469628776486) (lf 2105535) (lf 2105535)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 127557308317776) (lf 92919001325703)) (node (lf 57727112224777) (lf 105564055633984) (lf 57727112224777) (lf 57727112224777)) (node (lf 50032947060747) (lf 1134999473395957800) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 6936606350433440595976) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3490139) (lf 14161191059) (lf 14161191059)) (node (lf 3154452497) (lf 1080949679992307728) (lf 3154452497) (lf 3154452497)) (node (lf 120410953392339) (lf 1117005965339246636) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 8117234002149041668108) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 13086605328) (lf 6107144219) (lf 6107144219)) (node (lf 135801968418983) (lf 1117009263874179088) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 1116998268757835840) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599019) (lf 108861583835156) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 963877533915988008) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 9298113859841822457880) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 105015977697340) (lf 7047258149) (lf 7047258149)) (node (lf 2105597) (lf 9003056034351061729318) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90119) (lf 2105585) (lf 103365502009386) (lf 90119)) (node (lf 4362346521) (lf 4496670764) (lf 4362346521) (lf 4362346521)) (node (lf 11658630518499585654812) (lf 9298140881439586730008) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16443580645) (lf 846751503112175624) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309476966532) (lf 3227955) (lf 129756465823826) (lf 756688309476966532)) (node (lf 92919941079177) (lf 981890282822516800) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 954855485616799784) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 8707493781512778776584) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 3293533) (lf 14161436819) (lf 14161436819)) (node (lf 4362444841) (lf 837761893560287248) (lf 4362444841) (lf 4362444841)) (node (lf 8043744303020015894674) (lf 1080981565829988396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 7305649320498383061004) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698127515) (lf 107215269134352) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 1135024762163740688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 9298086860234290741312) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 127553281785876) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3244301) (lf 111062620389426) (lf 1597579)) (node (lf 24741763391493) (lf 131954482479148) (lf 24741763391493) (lf 24741763391493)) (node (lf 532543) (lf 864776894657445916) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 12819152934) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3350935) (lf 8707854105766852788298) (lf 11476885643)) (node (lf 32438613270539) (lf 954876383787122766) (lf 32438613270539) (lf 32438613270539)) (node (lf 59928820162573) (lf 9150666016837537234984) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 6272640657369000624136) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 3260781) (lf 10537312389) (lf 10537312389)) (node (lf 11289920813158002606098) (lf 116553870049296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 981890277923356718) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 7674674273965792755724) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663780156267462668) (lf 89620398571544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 756688305382555672) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766869) (lf 1135020364117164108) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245789) (lf 7305676355290286866468) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 134152767569976) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 117658683621422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1597507) (lf 9150449837458353291292) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 13288333382) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9463480452) (lf 3342667) (lf 9463480452) (lf 9463480452)) (node (lf 33538124898341) (lf 1080983770423492698) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 1080963973643681836) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 103363220307976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 3539321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 138546786975760) (lf 12013838485) (lf 12013838485)) (node (lf 1108003719927611542) (lf 1116992771199696950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 129751768203276) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 1116999920173121560) (lf 121508719730837) (lf 121508719730837)) (node (lf 136902151184537) (lf 819738700165857304) (lf 136902151184537) (lf 136902151184537)) (node (lf 2105505) (lf 7896161339924160348238) (lf 2105505) (lf 2105505)) (node (lf 9445872513899808129212) (lf 114360215797796) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 127556637229126) (lf 13356032135)) (node (lf 3825541159) (lf 1080971125167358006) (lf 3825541159) (lf 3825541159)) (node (lf 1035941177349128326) (lf 9298275991627431346204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 1044950569250971730) (lf 16846266603) (lf 16846266603))) (node (node (lf 2214731785) (lf 3391829) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 981868287690473488) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220432) (lf 1116998268757737516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7718199347) (lf 8117477194329896861704) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805780629) (lf 113262784528419) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476094877844) (lf 1135012667535654928) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439179) (lf 9298113878533520130106) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 6789149498030877360148) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319067) (lf 1080971123422527516) (lf 1319067) (lf 1319067)) (node (lf 7010609527555859234970) (lf 981868287690899480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 8855419057754612645974) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 8560118003799113007142) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 111062083518506) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 102265520603180) (lf 12953329817) (lf 12953329817)) (node (lf 12953559227) (lf 85764994334748) (lf 12953559227) (lf 12953559227)) (node (lf 16443547813) (lf 860280996711710732) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3359031) (lf 134155183489116) (lf 2885787659)) (node (lf 128104447402121) (lf 1135012670153392192) (lf 128104447402121) (lf 128104447402121)) (node (lf 981897982089117834) (lf 7084369471799921393704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623227781164) (lf 81372987424776) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46730922074117) (lf 3162467) (lf 46730922074117) (lf 46730922074117)) (node (lf 7583834157) (lf 954855485616750608) (lf 7583834157) (lf 7583834157)) (node (lf 1744981) (lf 1135026961187029036) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 91268860657676) (lf 16712114419) (lf 16712114419))) (node (node (lf 14698111115) (lf 116561319460880) (lf 14698111115) (lf 14698111115)) (node (lf 35737953558569) (lf 1135039055815114768) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 9298113881832055013440) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 7748542319452104507412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3375377) (lf 127555295051826) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 100066497314862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 8043600157037493141532) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 11409285162) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117005970372755534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 5100650540) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 91268592222216) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691192343) (lf 3482023) (lf 3691192343) (lf 3691192343)) (node (lf 16308953267) (lf 136347495268368) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 136347495530542) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 103363488743436) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230805) (lf 878301993096364056) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288719529) (lf 837753097467297816) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832803997) (lf 1117009263874179148) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 97867541135396) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 108864268189756) (lf 4764803079)) (node (lf 127005875314855) (lf 131954482479150) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 963856087936237596) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 13959422032) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3408207) (lf 1171471) (lf 1171471)) (node (lf 59927477723179) (lf 1135026965952036954) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071971074416656526) (lf 102259682132012) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419314385) (lf 8560136001704948105224) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685090965) (lf 1116992771199516688) (lf 12685090965) (lf 12685090965)) (node (lf 1761433) (lf 8043744286519220420662) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 8707800028486463782924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615939732) (lf 89620667023388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487963) (lf 7084387477402337886232) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 8043744299713359953998) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 129753378816036) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1677795335) (lf 3309863) (lf 115462277578826) (lf 1677795335)) (node (lf 57728185999399) (lf 107214866579514) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436399625) (lf 864783491727196200) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 1062977062656868447) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 25841409253391) (lf 85764994203664) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 117653516156972) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 8560235080896750436360) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780617) (lf 92369915805712) (lf 10805780617) (lf 10805780617)) (node (lf 31339772796967) (lf 136347495530512) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 9150566947541339553850) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 8117333085738890510356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269911) (lf 107213658357800) (lf 1269911) (lf 1269911)) (node (lf 9224227823600260169882) (lf 7822347312344609701912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 111061815083046) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 127554758180906) (lf 1335429)) (node (lf 319523) (lf 10939367468) (lf 319523) (lf 319523)) (node (lf 16980091067) (lf 927827290380140572) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 990868890211549196) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3277113) (lf 7748542346939895201862) (lf 5033385995)) (node (lf 128105521160329) (lf 117658683621452) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140427) (lf 7600923341861002149928) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7583637521) (lf 1116985074618007568) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045589) (lf 954863182198259758) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537319477269) (lf 131952334995472) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279136297) (lf 7084252369413516525592) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 8855419045659984740416) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329235005) (lf 6936723459416915230756) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8707709980683172020280) (lf 1409392645)) (node (lf 15369314469) (lf 105564055535662) (lf 15369314469) (lf 15369314469)) (node (lf 4362575929) (lf 7822257242551085383708) (lf 4362575929) (lf 4362575929)) (node (lf 8121098345) (lf 1044932977064927282) (lf 8121098345) (lf 8121098345))) (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344099490) (lf 1117009266760155220) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644900102929432590) (lf 119852807602220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 9002758780282980319240) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 3309941) (lf 10268893319) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 105557411610640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 1135039055815114798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 8707709956493916209164) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 89620398833688) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297241) (lf 954846689523761176) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1117010363385823308) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 8560118002699601379364) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 120958896275516) (lf 9597689991)) (node (lf 1035920284480454790) (lf 138551552344110) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839118407) (lf 7896134290838605381660) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621449384) (lf 14764728412) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892706443) (lf 3211601) (lf 13892706443) (lf 13892706443)) (node (lf 7315234853) (lf 756688302966505488) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 1116994970222805036) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837136) (lf 115457848393736) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10330428900450345598996) (lf 3539325) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16443187349) (lf 1135009369000722448) (lf 16443187349) (lf 16443187349)) (node (lf 2039961) (lf 9150566945342316298294) (lf 2039961) (lf 2039961)) (node (lf 16712130805) (lf 9003074034455920082956) (lf 16712130805) (lf 16712130805))) (node (node (lf 270363) (lf 837759151358033948) (lf 270363) (lf 270363)) (node (lf 103916399648939) (lf 864774696439644184) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 9150566958536455831630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 8560280132286187012132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2751602697) (lf 3244331) (lf 134153975529546) (lf 2751602697)) (node (lf 7046766629) (lf 981891933633462330) (lf 7046766629) (lf 7046766629)) (node (lf 1477237857751449608) (lf 963862685005742120) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 9224444023324234301610) (lf 6272523563778688778248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 3154485265) (lf 954848888546885648) (lf 3154485265) (lf 3154485265)) (node (lf 102158438002440724053245970) (lf 954876376337989676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 4496654352) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 963886874261880848) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 963875879145537600) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 101165002326036) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564823) (lf 878304193193394216) (lf 1564823) (lf 1564823)) (node (lf 68723839311931) (lf 9298086838244058185752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 105014769737770) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 134151559610406) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 8707908131370195288106) (lf 1335431)) (node (lf 1368227) (lf 116561319460908) (lf 1368227) (lf 1368227)) (node (lf 139101174472861) (lf 1080949679992438812) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 990873288258060308) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3522875) (lf 8117513257211776352326) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 131954482479180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 51132458688525) (lf 954855485617045544) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 7674584199774221926408) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10537312403) (lf 3309929) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 102258474057744) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 105558217064494) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 9002776796880513089548) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569869) (lf 138551552344080) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524816023577) (lf 756688303235072024) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788972978204) (lf 954876376337989708) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672658288700) (lf 8707610890496253411364) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 115461069619256) (lf 10000343173)) (node (lf 30239321546759) (lf 113262784528430) (lf 30239321546759) (lf 30239321546759)) (node (lf 1153027620231151800) (lf 864776895462899740) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 12819333180) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81000834017453136196747268) (lf 3162443) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251173) (lf 1080981571400237142) (lf 3020251173) (lf 3020251173)) (node (lf 131405666967751) (lf 864791188308672556) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194641) (lf 97865662087176) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 16443187379) (lf 117653515911184) (lf 16443187379) (lf 16443187379)) (node (lf 14430134423) (lf 8043645207327418089526) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 114358605185036) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 963859940656201752) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 819738698689396760) (lf 12416524441) (lf 12416524441)) (node (lf 2105565) (lf 1135026961187029068) (lf 2105565) (lf 2105565)) (node (lf 139104127525053) (lf 8560136017098110894116) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 111063962566726) (lf 11208351879)) (node (lf 2751782949) (lf 927848737836482614) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173319) (lf 8043744272225569259548) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 15838576735) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 3227987) (lf 1140973577) (lf 1140973577)) (node (lf 33538124849165) (lf 864774695634010128) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965261) (lf 954868679756480556) (lf 7583965261) (lf 7583965261)) (node (lf 7852679251) (lf 134149546344456) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 16443023509) (lf 963875879145439248) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961290) (lf 9150449853951027707962) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018101) (lf 90169885884436) (lf 17249018101) (lf 17249018101))) (node (node (lf 778267) (lf 927848736091652124) (lf 778267) (lf 778267)) (node (lf 138001394393243) (lf 9298023787849274884120) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 8043744303011894837332) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 97867675353126) (lf 2056439) (lf 2056439)))) (node (node (node (lf 92919001325701) (lf 3211569) (lf 129756331606096) (lf 92919001325701)) (node (lf 3825541129) (lf 927847087293972544) (lf 3825541129) (lf 3825541129)) (node (lf 99740291233317385855918146) (lf 837761893560336424) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3539291) (lf 12013723795) (lf 12013723795)) (node (lf 7583686697) (lf 1134992876326060048) (lf 7583686697) (lf 7583686697)) (node (lf 133605092925651) (lf 1135020364117164076) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867123) (lf 6272631652368769122316) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107389979) (lf 107214597963792) (lf 6107389979) (lf 6107389979)) (node (lf 135801968418967) (lf 1135023662652096528) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126020867820175514) (lf 1135012667535753280) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599003) (lf 111060607123476) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830105) (lf 981891932425502760) (lf 2214830105) (lf 2214830105)) (node (lf 35738221912093) (lf 8043744270026546003992) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 1564767) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 97867943788586) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p32666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462a8b8c3bb22e1457e331915ea273114489c513b88a244ea8a1c6f92285449e2289126a207180488151218852448289bc451226d1f2e21887caa19716ac86542b584420ad215cc22105710ade11082b6892b114424a448f88a2123a246c45109190e162198384871310cc1c4438b88660e2a282c4530a090fbe21883ee87d310c41f443e788620f9a12cc21f04b1095610f825484b7087c12d450d88a61432283c4530a0d094e10f825288d3113c234438388660e0a1c3c433070d430e21890c2866f088c19b42bd84420af2233c44f08cd118e227846288cb113c232449188a21242249c4510925142e229850a887f10bc21f4441885e110285cc451217111ae227846aa35f183489e42bb84420aea8a8c20b22a143ce21990f2a35b03c419391490231210e4a1884290ab21540f248f3921a23ca448c94311213fc67f88ff6a357082c22151a9907624da8d3c62d0c4a1dba8d2c6910d2617d28d1c18f1ce511ae033862f08d5468611187810ef60cda8cfc0190bbe03328cec5e70042095a8cdc30906162d8a8ccc77f0b561f12284c4530a113fc67f885151ed1465e10e86252282004412c519584060fd48c9c17b0345464628a9082a31f14548424ecd8c0a194a428c8b310a13a360bf877909de1582738c78107d135067e48f5f0a263f2a647c6250ca52f1635786ad0be92e962198139070525064a1894097472f146478ba507262e8a647c39f0732323a5e2c3a1072e0e745e24bcd979a35040ce819f1ce1350674881991d052f367468e7d03363b32284c6f90a112ea65e68ba88a13041c2844c9d88a219d42fa43eb88620faa649c1e703de05d25eec04100b6020243ec8a710f92f365e6839b0722324a5e6cc9d072a35025d4cbcd17520e3c5ee518da30a08240f781cea31703f428551898032008404051878c5a18a43f5432784360c9a8c2c20902e9460e1828d2aa303114c07e8508a2ff1e041f5511d8ff644728bec7ff088145ee22985089047242c4115179807e05ac0435177889e188c2335175a0d641dc2589080a2e7087c3128254a2e310bc107841d08810fb621883eca2df10c43c083eca2db06140e842bb8cea02ac15d443d885e082c21e516b9e3a3c4c1628f369e3b0b6c1608f1ca17f0b6485f51698432023c1584445901611128b3cf431e8e127479e5165894a126c8384e7b81ca03a473d51638fde1e7a8b0c49f2119457e10c809905614576079803b0a2a43b48add0e7022d20ee485883a907b229c41e51598bc617943c651578bb617743c650c58c5e43128aac42f1016084c22051539016084c2215151883e1ffc221514f8fe210e288bc5ff006a445a8a6c5ff0f2a1a328a5c6010cbe08640479103055e21cc42e5149910620d23b4c2390ff21faa3adc75b0ed21faa8a3c099055d220e4a48882a28b45143018601212945167e785ff1fa1450e083850c86e710ac1b951418c12033289fc609227b0114066513b8142123a89cc1870306123a425c951109508e63be877b0be9033610e82388193032400980cc84af087c12b513781421242862c21f218944d6217880507661112894d07f225241b2899c6710922123401291318f0617d2897c42f088944b63bf85ab0f8d44ae0be8562a253128479f51278142124a892c7830a0215f2891d07f09523cfa890c77902fe0f4a88fc4310f12447635687eaa23710c43c587ea83ab084c22241d383a6079c0ea51198bfa08c240fc85f1296207a88bc21505c208ca88ac21510ba08c2889c7810fd544460e480caa21f1fec3e0510d924a2182885c8eb12b620fa884c79309521a32883c7bf0d3544163c985170e11440e10a803905c608ca880c1c70b6943fe32e8688a1fb030c0d581b703f543ee4348922924b24ec49250f9837a030a87bc7950e1143d60ca812a902f205c49a8708a1e71d0c0a2838682cb006c009809b0106056e0b2815b03f543c636486c30fd543be28a80f3023143b63018232a1d7113436f80f309f143a608c90e790c620e64968838a1cb066c25480c0a1c704c439690e182b2437e3aa90dd908a24344a250db8d621b5a86cc42b025e1cbc1ba8755111e256c49e4e738efe15f245fc8bf05ae0b5474348bf9ce60b74752408b813e030a044c08b00220222438c64f0db71d643b387ea8d1f1144438468b8d1e173434546d58daa1f6c36d48718cea02ac24847cb8f120fa207bc0f901ee07ea3e4c7c90fae1f2a40ec81d10e122e648588b8916b252445f480f901e22d286bc13903f521ce4a48872923704ec0fd48e18cbe197480748b7902e2382409c8131235222640b8888910b204c45b486b90d6252c44250d5917e252449150d3929621aa868c86b129621d2434c94910d121de30490728d3f221c0a1c93b10ed04fe09f814300591a6e34f85db0d35433e0a0813d0059433609b81350059110e2178442a1971dfc864c1870af9431e36b86050db143160338258a18710441058442a1830b5c16a82bf1e3942fe16e82c3201542f60f481ef03a142ee820849f207542e60c18187092542de3ed844f08a2134a117c215045d42d654e84ef153142ce3ee87d7030a0faa544d0b11512261c1828a38a16342bc5278301133142be181831912f9018e02f806303f542b6181831916893bde85690af006200d477b50afa15a3a2401c8e70a15b00cc01b803b1ce5) (ReplayFast.packedGroup 6 0x47a2956c83902214aae2fc86bd0d114aa604780bea54f0f3432f9168904f209c43052a5813e0ad2951c11721ce2432950c5d10c7d4a7e01d811721ce08c294ec53b23014a6e37380f509ed4a664968862a52f1bb48c552958866016c129529388521ddc4895291911e22a2947c80907854296277847b0b0a4292946c8010c9a1b4a379c6f70de54a2e3bb87a0a51300ec1155287816608040d252858e5a1d42941c7d90fca1b4a940c72d026214e293fc81f046149f60c8878b0af90f4e0bd877707a548b6109922ca4f71d041c552798e6204cc1ba526f878a49ba8f7c405054a47ba93bc1310e5a14da93ac41b22a549ce2079152a4e30c7c37e8368a4df201489751d387fa474a936d0cf005a0cb41c3526b87721112934c399025e1cbc1ba526785ba0b5c784526585ba0b5c78052639e560b547dc52619fb20b547aa525f828a151a92ec72d0ea5331609781311989496e8b3895d20e10406082810103f5496609481caa2db07448b681830579495e00892558036032a929c185082a072a928c433075e0752927c431030a07ea926c5a50b91492e0c283eca18f1f5c3c28789218e17d2924c075241548be099922ea48f027c903c66b0571195e20c92068cab19542ec8656a48b00f406140dd82f610a410092450342037407088531086054a922c84d1092210c40d80df02a5490e03a8158a4832114449489d913a068a91fc03f010548f609e8382a47744740415239862e0c4463d5237912a1f5291ac50d0a5d1f4646688eb0fa212da919c45308a215ea918c185039d48be3988372a3c7478c468522d90161722915c7d70fb615fc914c1f1099d489e8e881a4913b213c44e51d382f61ddc8e981a4a44b210c4295223809a186488c5221a3a21e7a2b0c17d0ac121ee40c887aa43f1f8c3e351eb841a47aa8fec43123f9487601f911d0059486e03292198a8618ac2345217830e16940e8521583220faa909c0cf103547163fe91c4a4231824329520f8216055a8f6c17b23d948360c08183005947b61fe91eca41704bc0ac47d18fa214e2904c8f9119d481e0c2916ea40b1f643ef87c6a40720b449552018e761faa8ffc47b0d5612d28fec78507d61bce37987eaa3f7082c8fcc809088547de409885ea3eb1e241f651f38efe168c3e351f182f60fd40d251ef82f647b63bb83d4a3d7201c2e451e98cd60ada8f3c8090db1048649a88aa823b048408e802ca3cb235448b51e391de14e28f0c80b0785477e0fa81748ac71de423d8562a2bb10e48ae8158a3bb035425b51db8f1616021e1c20f078644ba8ecc1330a71475e09c8386a3ab010c06251d38f4247464288956a39f05fc2b151cd82720e228e5c2b907dd47263128256a38f05cc04451c5841a16c42e451c3830e15fa8e0c51520f146fe3178468a37b1dd42b151bba21a1a328dcc1910f1615fa8dbc10d034546d63038652a36700f48d8c0a10195466e3bf857ea2c3212c420515d908a22ba23bc45708ed453e88e8084a29705f43ba84ef0ac1451e3118652a26724d44ac4445885e1112895c87d10b5448e105912ea23b015c02c81faa233206442c5109841e44ba882c1e5122d24ee3ba893aa1fb1ac436c50f9808643f20b2c09d02c9439601b90e4a1db17fc88250d98c0643da746c5ff22112ea61cc90d892c7448c83d4961860e466a4afc5b71d192576250916092b71df488e495197462ea24a7c427229d252e10a915c92930b8c8a549438cc6451a49dc5b72255075640381d4925f00ec876490d842a4462485c03d21f123f62289132916700f4042432584360c92115c21504550ab610c82ac8563086415842af84320aba242c44b09090dd621583748497085c1254247842e091a124c2170491120e225848284630854118422d842a08b2119c21504650ca610d83288873109c21c44f7889a13da22cc44908b113ce22684f289f7113427d44f5889a13d22b1c5b70ac512d62dd84b48abf16dc2af48579166215a458c8b31161227e459889e912b22cc44a48479166211a0f2c90d03c923a648688e8909f243442748cb921a232a46ac90d11a9229e48688fc908b2434422400f914e003a433c8a710cd20b6453882c911b229c446481992162062483c90b120d236648588d89057242c41548e39216238a469c92f11a523be4a188ee917b250c45e493592a2253a47cc95111f1239e4a888e691932544464489b92a2226a489c95b1225206e4ad881a91ef256c47b48eb92b623aa466c95b119922664ad8898911f256c447492d925a24d2482c92d1209229649688a4912f24b444b49039276240a461c93b1185228e49d88a2910324ec44048279276209a46bc94b11ad21fe4a5887e921f2524487480d9292203246dc94911b51f564b187d492b325743ea491792c21f5248ac95f0fa9244e4ac87d48baf244c2eb49119222175a487c90f0bad216e48b85d690b324542eb41e590b2079242bc85b03c9214e42b81e49037214c0f2400f9036003a40cc819001d205640a800e90232044007480d901a003a1e9c42907a50f5621483d48acb16dc2b245618b6e1582299c5b90a6514de2dc85368a6b16e429a45398b7214e225bc5bb096d1206225848088ff112c23f44f9889a13e28cbc289232d39c62188e7097bb0a1c5ee517d885e45f2222c213088932761108c9ca2ff10c48bf518b88a6)) (q (ReplayFast.packedGroup 6 0x1ee4411534789ee045c08c85310292067472a87610a5215629a2c65f0d114d0e9998230a683008c99fc015018d4cf600d80c6a4ab00f492a533b832a0322734c0ed1cd14ce62f585dd266f1efc34e52958c0a4a52999c25f080d2e8e5d18e592666384a99ac04d02a201ea87bc5150dbe43da999c40704be10cc21792b51c5a0afc1738b1b18d232b465483191972193465d83931c720a5c7048075077e2eaa998c2e7086e32b2997c43125ed4c6602e92f2a1b31d3c3834e4d82d60222722c17301052e8e709840704ca2e8c486822d0076386c95a834326312e8e709885d10c6218442f887310d224b44408813174638247228e5d0d7a3974203861904ca18cc112823b0fd21f74217863f21b239841a2833f1c7e38e4369829b086e326a722c03d080e1864132932b1c5a391431f84070c32099415f82e704920c6c123804b0726021404183bf1c7139169958e2d080e186413282170d6e1b0415f82e71c9a09244a180551c92391425c84ea974721744348e13080e1864132804d04922e8c72e932b265b0b9c716532b886219ac97b4ba3880e099430c806b10be204c431892d263e18cc1128407047607dc0f68433085e4364730834b067e0a7c0ba8ba31c7143669618e510e9e1b7c71c8339067a38fc70d851521b14ca6171822ea64f197c746532580460cda991c22d221a1a22694c2f7061a34a298fc6bd0c7d4c6e02d92f2a6071bb48bd52e382a203cc08b4e278dae193a478c3911639101e713840711e1208e3b08728880f4c9498f931b0866189412d801d0036012c008917304ba0a3c14492e3086239147118e091cc200d4303834b1c664c9c115886510c6208c4529303029214b43b0812b032a0d7471f8437080e10341e6878f1c5a1ca42f582bca60701ec981932301c2397472a8e13018a06540e18e3f086e1e642065325a63e4c6c219862504b6006c025801122e60974147828925c639147118e091cc24c9430093031cb94c9e15f92df1c594c0e303846f26063932992ce23264a386a734c0f3086210cc96183370dde39a298fd31b0866189412d801b009600448b9825d051e0a2498f8e231c12386c3019325806a05441188865104601ec07080c71c254c7e219862504b645cc12e828f05124b8c7228e231c124c7c23785bd1c994c8e07092d71c254c7e00d8011018e39543018e09006a08c4431892d10ca20ac411801d0096004470982d501c201ec0a4931f264202e405d81950b2e04ac38485230dbe3942990c08f012238b49788e48a63f007400881ed03e6143c095819503a20304210859116614c7630286cb0d314c6e2199173051a38e2981c761252b1b2c32748f19c4e4a5447852fd8a4245ea895c6632256457a94ace5925c6391494a92fca5f70e641cf8cbea5bf10c421982b725be0ad294ac287252923c64788e0d9cb217f471148f191e23962702cc69060231ba478ce271c46383497187dd08661f9c478874725f61dbc305871b1c0a391498184710bc6382402d825aa62b178c34a4e0584ba09ec13e92951c094bee71392fb25c64bf472248f19c4e388c70693152639234e46988f0a62b389c98d9315045a4abc15f8e2ca62b389c9718e450c2e217c40993150c7e1d3c2388e3925f6382298ace2725c6391421986b708e24c547045303a5c6391430b93030d2a217c35b88130c7d4c767138e231c1a4b8c3f181f3086610bc7228e610c2e11c43058e09252a016c97d825d04b638e42f185e5263a1ca498186950a1e14b4290852910ca217c35b8e1b1ca215f472a883b102618fc01d80f3022e04641cc839f1a76163469f531d8f1e1eec3dc8e3f1caa0b4c21b822d10c62294206819d25e6386a98dc25d04fa4a547045303886608c401a93031c114c6671682c71c7d4c5e30587290bd61a5298ac05b04b64c4e2ec93118bc61a62987c0fb066d4c36098925d261743740ab530986320c1469153078cd244da982c60b0f721ca2981c05b04b64c062f1869ca5ff1bb407e852722f54bee14592949c1b38349718e451cb2388c72e92fb25fb11c470452fba5c6391430b92950516097471c82d70d7a1d3c11692f9a3ee18fa888c03d01424442706ce0d1cb24be47308e231cba38cc17083451c7d4be63f487dd085e398472e8e33067e0d1471c8e3f0da610dc35e8ce49c1b383472c52f7813e0af297ac011018d4bce01f92a382d6020a706c43325e6388c7068e611c12397494a828b00b6097471c825b05ae1af42ec85e30bca08b442e886110be220c49288130c7e1d1c97a850f0a4214b47288e1b0dce03d401d92a307320c9a97ace5d0e521e3c97a86870cbe38b297ac431056d383697184330c26185c12d805b1c194bce97184711c894bc621882baa5df23cc48b52ed806a2432975cbeb25d3351c1c883991af94b9e2dd80d503c92b7656e839315bd4a8e07892a2a5cb238c43252e388664b86317806704b54b7e2f192dd8036096a96dc669224d495692a8082a5b307148d852d7838a032a96ac4b90d1d4b4e2b39126a5a314ec967c05d08d14b3600a802301894b2e36e8328a57b065495e52c987fa3332963c893108a055a962c6ed0e514b0e21884332583041c37c8336a57f19a434a52bd8f1e108a95dc9250d0d4ae665d8301165d4ade5b282f71a554ad621892a4a56710dc60952b199ce0e4466452af8862) (ReplayFast.packedGroup 6 0x1b9c192512b889644aa863c7e1218d43662fd90d884db09b499a4d398bfe34e2930c03125414926933926093db0814924496f93da25ba9dec61f27794ca601c9328a7b300ec11851138862444a999c21526654a9e16792a6a3ff03548ff456382fe158a8a5c58922954f3e16893cea7970a3c9e553ad901244ba9a5c13926950f4e1fe83d2a53b148c94e524d841a493290bc20d242d250e10c894283ab10bc0ea492f842a24ba94bc0412759149e2939296a2e31ffc8b853d78772108a4f6c2fd05ee27b29e9d3d305ea4f5617d89eca7a727e41798a1292df25bc1798974a7a300f406353cf811e197c15753cd8ace124a9e5c6070ec2323a9e4c61f0c421faa1b9c72f06e54f1e2d291eaa78b1f943f086fb17894f0e2f385df0c9d4f060328464a77f07bc0f481cca77b199430285f4a7770a5c04453b98c4e119a9dac06103f5419e9da93b908e2419a9dcd3b51daa11b476d53b5a76a3b429dbc29101114ed6833847320c1419e833907ca767186412453b1a0d241ac3c99064a0cf11cc2379066a75f0d4c0e753ad852a45029d5c20702ad270610f844f0c5e08e24dfc9bf138217d29d4c90311bd4e9e82b849d20a14e9635985f4a74717240f381eb0afe1f8426753a18dde1ca29cfc7db0fc21f021e3c805078d4e761058440a3e3080c8f8539b8dc20c9a874c03b21d208c29bad37524b94e661438084a72f0a4404348b9917221929cad0e727154e4e0e191d4a7231084064538f82e6021a9c6d29904614e2e01d8116a71317ac2ee869ca70f027c15c538582520322372c2e70dc94e0e01c85fd05aa09dc117538187fa0ca29bfc6e706de0c9a9bec66b05794dee41f8158a6f309ec48653778ea24dd64a08914a6e722dc40a405180a220329b8c6e10e114c062ec9300a64f0b44993536f92821d529b6c117235346a4384536b870e0e241979369849e17d29b3c4210f894d968a1852ea6c70b9c124536181fa141a8a1c45322854d7e334848ca6bb0174232535b8a724d662388754a6af1e2c0c883eca6ab100c1fe8bce878f083c1e3912ea6a7087c10e829aa37f019c8df534f882e45fa889c7fb22254d2e1da8388a293452419452fd82024bf29a1c05504914cce171892e9a3b0ca434f8d1ca65f238c445532d85be08ca995c7bf25d94c7e3bf8578a5db19ac34e52e78e7e17d2965c66909214af633a8492a3ef47dc11752a1894e038c060417182e2058c0fd46898d161a2438092a0a4bf061c2c051bb8ffa1f0a88cd23706e9434e13e92ec9cab18d43814483812219742414707921a18f43834d39a1ee066449b883b21dd347632f82d122d1345e2388fd29747207442d4811a1a62042241c4a1090513de08b870709ee05245d14c2591ca20f408b4ba38a621d1c2ac4a438e461f0a503c74324bd21b600d849090d700e401a8e7e864b03d4194832504651b96124831d110221b21b8c43926921d4a123c913048324f43aa4095812a143c7118225080e38cc7098e1b04820dbc71c824701e2101c1a88e610dc2097c1b842479c66101c70d824101e200ec71f8247268617342e786011cba4cac71682c7079a4a24194823d110e050c15642479c7e38cc70d80f10076143c432883b0232067472a852906d10906203825f007603c420386e5048d02567118225080e02547198e131c364ad401d80f11c5a090499982e7048d1d8e30186e104620c9c192c88310b9091e192885d0462173c2e5832710d6091a192c86911062e8a120ce23064a384c1128e33080e0dbc71c876304820d447304241880e0dbc71c92b51c5a1b8428b8e550392145c72a8603080e085c218842f08461efc72e82cb0cbe303c4978a07021a21745d5890f077e09046344763880e384c372d2b526590c9670986e5044a38cc2038e13064a0dbc71c92b51c5a03c42188d1d06a20c8c7308603148610c468e803b080e32cc1b882a9054e08fa372d2b50dc74d3c71643718076180c1b88230864b4ad41928e2c847f085c11f8241223110968dd823086e310c4217886510c620ec4968119257a1c22192c431086634e468b82a519850bc607a86e709f1025604a8e3e85df4b9c48b40959c26388c1128094832f4ad471640959c3600ec719840706c20da404a81971cba1804170934310ba217c439881305de38b499785db0bd61ca412f87470ec6396430c931e85df101c1e6865f2695065e995860b1c5a0b1c1e680f1080e10c412f82e7251231fc42e83c111064b2c39440959c36101c21881ed03e61e3c391871b012a397499587b91c5a39540e783cd033a0b9c6124095807637fc30082e126862174431886110e6220c4528925012a38b499786590bc61a1c35e86b70c9e396204ac0f1080e10941e6865f055a0ac4194840908160c9434382f105de025437186e50fee065c1b89104a6a3002c194534f85ce101a9a6c6690d394d2e17382aca69322c44a35347925a249a998c329111a216a961c883114133662018cd89cd307140644e518bb617ac3944ba3848e174c1934225844a2e8c7114e0d8bd617743c7869c97470cec71c83411c2638fc95a82611c59208e434824884c3101c21782c1266108969618407044a2e8c2e785f71c1a180c3008e131ca2398472e833f068a0d2c377932b1c7238fc70d8e2d04c200ec73482c72512217443288db10764d1c28785131caa))) (q (q (ReplayFast.packedGroup 6 0x16f492d54af8b7a3b6482093e505160ae47f982e7202952b630586c5210152aea0986d48e431c8464454a995b22b7e56d82f515bd529ea5383010c96339aa53ccbb0c970f0432545ab8b56470aa52ccdb060232baa51ccdd060232c2a50cce1293f01d4a3d549d997a0c04674549997560c045d85161877207520a9d16102a5521e3079412a3a74c2c3a947a387ae0ada1e2c3c50889069e3418597034e47443d14e9f89ba13846754e858046007406d4e83878a0752702d26b1817302c640cc7f19023236646830705e62cda646cb2105f62c6a640cc7f16022c0c17a8b0898ff31fc184831305fa32b263fce05061a0bdc6404c0ba90a1ac40448e8323f6521c6058c7f05e62b6c59d8aef168a01e431e8b390192135c05b8e9f1d0a182445f4c7fa90a3a0c605948723f62bac58b8ad703fe2c2c06480b718fe526464691530d06165c3f6840f23a62c1a63fd48723f61ac433c86930d8a31faa22c32b160d3a0619590f2981752148fd8e8301121ac435082f706122e846428c0b040a01d426e80d3016203ac41788cd096a11e464180c91d021b14a225421a0321b14808438b828a0e2a741c089290a47eca43949501923a0ca4b94932842527459886932931527631e8b1b0fda11141d38b1d047a2ea2a10c2fd00e632bc27080b30c7a3a043638e849d07032404486b1173e2c046398c711812508426e80b31d021b142de94991d06165c63e54878c8e521aa4dd46516513a7e302860d0d8a3a7aa43c71d290d526620e8a429ec309d47b04c7f991a31fc56b8b0b162e2bac2cb87ed03fe02dc8e99273160d31fe17b8ba1190a320c6458c0b040a136405a85970fda10148e98f31081e31fa8fdc41b23f5323664682f71631525e56c82fd1755525663d8b2f05fa32eaa49caed05fa303aa48cb3105fa32f2a47c3bb225d52361dd9108a91704cc29b4d298f7e48b2606cd291819522609788431282056414180c0a90f1f6c3f283bd0edd3eb6035829c9e1b3eb41618f0c9a53307c1848afc861748e41858d28a90b5104a41c44529030ee417f4ca7994e0c245c64fa1883a1a6a788cfa11e020afc7884fa185aa0b0c7d0547f85863c1293cc42b0e6248dc93c51e38b92079c2be44b7a3c612daa3ec58508f641c2a3dc13128ca51e68858158a8ef0ea41b5547587260302a39cb63280151c62c98f42a8df3f1c15f9010a8db115c832546582625192a35c32b269d3bae7e682751db53a7e775828304ee3a7aa34c12f06e5519e18f83729fab15fc2bc818b22f53bae7ea82751dd5519622b872d0a71518e49a893ea8c3164c0868f84a8bf168c2bf437591220dd20f0c1e1096d51762d89366a7df4fbc672545b88e23f0a93fd27f00f5516607b8146a8af16443d1545582f648969128156a8a7040c0fd54518e5e04bc870544f995a0e7c5d550d185ce4d0c8688942a89b187422c544b82b243743a95449828a0e22a23c0e11da93c5e73b8f1708e23c6aa22c5bd22cd208e411885c9e9700740414e879eaa3a1c2388f4aa887509c06452bba5762182a20cb6328814d0e30e9342a88350049f941d7881e0ada0d4c2030806253a0d3c1a703ae06a2a1fc03b045d290e3f087db148550f61a88444a87707740d15427883646aa9fdd153062925864b0830b27f52586575831118110bfe5a182ff18f22cb417e8cb8862b258418a942718f150e614082671f3950ae3fa915c9a532c5c1888ca696c734a45b14e95846e0a8a13fc27f04ce3a52785d42b1e154576103915ca86f02840635435807a242c91d543180b2151a9f6cfcf05ba3c127e9cf0705ba3f4a5a1d431168525869f68960a86706441f7542d817a3f3a86fc06704ad3a8e74a826b1d453eae39790df13d93e9ea168d17058a3ea42388fa69e173eac1618f0aa8630c2c17c8311160550be9c3942d9d4a3a5e1628e96a8570b741628efea5231fd41039290a807081c9b74d2985f20c441878b3699131f843ed94029687322458a82f31685322617b83091911326e032854308d12d8e6948b6305ea2d0a4b0cc9b12c22c52a13d42719c950a62228ce4a84f0bec65c54238e5e04bc88242ffa8460bfc18b8b1aa84b4344124542396020c14634542180ea01e4580541f897e50760338466a83702740d880caa83315242314d179fb2345c75253e580264f92a0bc45708ee14e447588baa52349a49488438a82b0e4c5d6464b8fb61f9438e864b0edd504e2de87c0a823504463941d9927a251c44788b106ea076421c541188ae31daa07c34d08894dbe21c936f115950362a48b28a817115c29c5239a4722cbaa04d12f04160322a03c63d18f150162389068a80716b43e05401a8020c141818b20a80332b418c8b1aa7ff072406453fd82021432853c58b08f6429a9fdc31715d903063978754817b3f2c24e8fc48007030400180bca2ef01748bb4c9b861a0c2464d4315a7f62c8418a8b00a7f70c5c18c8c6ea7f306141f54ffd9ffa09a477a53f796620fdc58f53f58eda19529f9cce527e32cb49f7c30119714fb6187831106162c229f5cc790c6e31ea9f4cc6f18fa0fdc63653e79f8a12847825323a4d21cbc4479322a7cb006c04153e3813e031a25dc4bb226d4f8602e8466a7bf1b840788328a7bb046400580bea7b703c49cd533592264c8e49e8752a5432bb458f83fd1661499e3009322864b) (ReplayFast.packedGroup 6 0x475a19ac33507d5090639688eb048131fe26e80d3096d302e31b94068a6f14dc91784ed063e1bea3c8c97912ea17d2325c72d0ea9184691c8d10874b521435883a50c22192c18682f51676135c59c464ba90a0e9426a87910c92192ca5a86110daa1764358860d283a4f8470285530aae1a4c60582f716ca32345b34c0ba84234b23c8c611074a52143588791060e0bd46424791a90a1844a5a86b1074a3acc179942f192d18461d284d5296a192ca4286b10bb2184432486d50d26155c60592b90a9e154c74f8463164e2cc43808e048c230e94a5a94850d621e421d2d4b5290a0e943248c80874b521430883a505ea0c3432594b519021ac459d85d90a9e118c59f845720c208dc3628e94874b52d4325948519020e9436a8d170c1e521432594b519021ac42ec854f0aa616f42318c7f273e2c945918b29164e2cc422b859120c9345e2ec94850d62192ca5a8c81074a1b547ce87e10d421f942a785530b7a31fc58d8b2516462ca459380d508ae12dc8328b1d0b0a164c1da91d7165652fc5764c7f8c2252d432594850d621f8435087e5060252946588cb51966034c22b84b720ca32a42c28593076a475c65b94bf181d0e9612e81490d6217dc2ec87e50c1a1b142a78553283a52b468b807d02d605cc14d903d04b60db48eb822d0a12218c44b83a50e9e3e4c4a590a88c2352d4a428c7f0c9252d4860864b0c22155c95b4611a90a52d4860864b18fe1ac42ec861128da2d6c5b386930daa52f43078f9d0a9e50345af546da90a52d43258c7f0d62176417b8d211a5a1a4c36a94bd0c1e3e742a78d25281b115c74acfc305ae41a2308d0c10c22323632594b518fe154ca064611a96a43042ed82f71a3e02d434186110c16183c7a38fcf270e0afc80c4611a18252d43258c7f0bb617643f283bf046e3a5414d807d04b6475c19582b70c225214362946e98ff31fc6468b08a18352d432590c10aae339a860d4b5290a192c5908c7f0c92336ca368ce90aa61a4c36a8cad0d62337406a85d921823e7466f87e10d421f942a785bd19c2115c25b9065197e16142c983b523ae338c60994bf8a124322a5ec7db0fc2504aa36c64919b61ac466e85d9297e52f4305860f0daa3e742a785bd28da3382a5ec649046e1844a568701297952fe2c894bd8aa6337a8f8c0b723e152ee0c381cc9d2b0efc74a54b987ee1ddc380879ea96f036c0fd54b58c9652ce3ed948c9917322c18482f31689322e64582f7162d52be17e8b2298db0bf46365493a9263022a55cb2705fa31d2a48d49118f952a605182b8a413158c90491fea94f035425bc133096d50be26b8c94a3a347440d14eb39a42135c7594e058c163812a10cd2b0e02348a6e5cdaf09ae372a642cc8509ae320a9f6c401073e253a759cd1f060e320a702ce052959345e36a860d1f8d12de22b8731096d1e4668b87908ee709dc12f8eb2848b1dcc12293309fa703cc8744f9da83e4f8414e4e05a12611b48354d1798160bec65884d7195d302e66e84d719b51e4663984d718e11c9e141826904ea3e72325cd170f221c9c6058e0505ea192c5a24e059a2e1c9c6058e050c962d9268bc7910e4e5214605864928423f4c17a8d17168d3f4ea108727290a302c3248e0516ce345e34986d52182521460586490daa13543c885db1a2e0b5c7e9942f27ca4f449f6542fa85e22fa7e9d4850c921b542ed85d900d60a74a0f8fa7270e49242388fd2a8431e44a428e050e4e52a435887ed2842081c17a839f08022cec59c84390d0622b445588ef126a521ea329237167e152459e54219816381439394850f221ac45ad8b590d06135ca1082371a2f302c3c885db1a2e521c9f282b927a23c2aa43c8bf1d4a4e1ca2bc2bf1d795086a428c0b0c9238143938b590d622d6c26b87910bb6176430686c5283a4f9415c946ea83b419ca0e829ca81b52143248b590d622d6c26b868316ba1c042c894ad0daa4c8e2de908c9a2f01aca4286490daa176c2ec829d283e345c15f82d528424e1c74352378fda1c04a2b47918e4e1e4459894850d26302c32486d50fc21f6c3919412a1831f843ed94868f231c9ca4286b1164a16ec70294a91642081c60586490d4208dc3258b2f073e43043c8806b106751eca064791873e1fc421382a3053a20cc1d4823b163a1cbc94892690f2248da860c727181652143248e0529522c843258b2f0d6208dc5918b2509ae0e7c3f88b1b0bb62c9c3808591295a1b54419806b295d20ce151829d075208ec9918b1c8e4f52146058e050bb61f843ed8727061a0bdc5e082370c9634ac4198d2d0d261c8c52184170f824ffc15b8f0ba1823c2a419cd1f016a1ac469084d901a60814341883180ea03ac419883111de2324a328d25294e12b62c884aca94f15246914727a90a302c3248e050fc21f6ca4c94a50e4e0c04a5394ab073e1ac465884d9040a192403a947b196a15246598701295a1b542ed8cb30b2216f476c93e527a2124492d54b190860fc445684388e4f52147028c0b0c921f843ed872729575274349872329551c9e6058e05290a1924a4c8237294e52943588cdd09b2176403a94b10e4e1d2c3628610a13b016c041474b80ea337426c82050a92118ca508ce10262115c84e874f0e96505aa58ce05290a32b43588c0b0c92176c66f87010b2252b436a94af071a0a8c9f293d10922)) (q (ReplayFast.packedGroup 6 0x22c410384388e231c043f683a50d42528ca5285bb09b2164482487290dde43cc3888427060232d49ba8caa8e231fb46568ce129ca333229bc1dd23f6091227fd4af195d09161069473074a1f843ed8d0324ea3394678949f048a502c6894245840e1fd43f08591048a331ca638cd507ee4adca5c42458e02081c3fa872f29da1d4c085893f299e24d4a5c8cd483bb51cc1d287e518da0774122838d073e508497d94c3195a285460986b1085a2f140ff8cdd1a0e325c2dd80d5025a05144298ce111de5192122c8f50d620e943f087db1902524c0ff82450b5a1c9438887c50fea1e441f884390a9222b4477874b09fe0c04a4d8b24848b32041d294070fda32240ff87ed080610e4456894111de22a43c886dd0d621a843a584ff060225cc4bb8b25163a16ec06a872f28ea4a4c3a985fb048913fe4488ca9025e14dc1b984ff19691d2e3c887150be617c41d287e507520cbc8798c97278a04b4276915d24ee1d2a644c1ff0d6232b45098a1519ba2c842168bc501aa341c3588cdd0b7628545098bc51912537c65f812f10a5341e0bb817d2562338a644c3a9065e43cca50474b80ea2ca2388c6af0d62284c50a8b21178a1c4464486c50e96336a47ad473074a339460f949f298a344ca41851b82621cb410387f50806253c8ae88ad11de25049ad41dd98da0e943f087e51a0e1ac428d81dd071a0e7c97d94c3195a28546098cdd178a10b406a81ff0b761c4c1978c9721e61bec09681ef19c213b49a79277199a521447a41dd8a3631b40ee4f75882e3dd2826c5bb0ac61de482641dd9a0e1ac41d28cb329260434860910b0fea1e4438981dd0b063d941f883f51eea2c7c1808caa9ecb07fc7b2843883bb04340ff87e10fb61f141f88439115a22bc421884f02ae077409781a30b2633023c8c6af0d5a0e943c8948906022812885c1ff195a337465f842d01aa16ec0978157107e223c40d837302ee05ec18f934f1999430664083a90fca4f4c65983a50fc21f6c0ff810d22161fd4a448713192e0cbc0968145027a1bec9d585071086168c86054898d5e1ab41d28791178a4c361808a08a2171f843f28a15178a1c4c64b832f025a051437d815719c213b48854d0199ee33b423d8d00a29707a42e4451b98da341c35883a50fc21a843f2930d071a0e7c97d8cad142628546098cdf19d210b45e2810d0b2a1c043f68c97065e07bc0a28ce10e5a452c28d94bd19c613b421185810d1e0fba986cc6d292652446368d07261a501c659810d2911527664b81450ab14c363f293d303fe0e94a038cb30fda0434380943b261a285467094eb17895246636949129275374576549198da5242a44c7ed03fe5222a48c1ff19020ea4a0387ed19660434a44c701287653b465f4cb399be32cc1808b26a80f52745984f758d5a1f8419894e69a0f51cc1d2831519ca307ca108d030fea081c086943b1a2633c4a4f8593280e331c1d48d0707e2105c21c94b119a9341e10387f50fc21f6c3e186fd261a341c879832b069633541fa8f74a80f081c3fa87e10fb604bca7693ab0dfa501aa1dc10d040e100c2ca894f1ecb22b44578843109e50ea636d153083a3d94222838d22a61a841dc83a7081e524ca4881ff0fda31b4214877702f61524a558cc50b721cb49498917122a20fc0f2948901be0562636cb1f18da32aa122c72f025e10b43f681ff111e206c489926906e605e412254ab965231dc17e8cb4a90715246834f65a2a61074a4186af22a611141c683b9074e0d441a7834d04aa3d92a2ac12f28a93d96a4994ab292207fc08687ed0e023d9463594ed825e1cbc8e9512188ae14d22b2c47b02fe1de4890856509da0c7c9e2510ba21649da961d2c3081548561989214a9d7051464b54cf830a533a9e9ca0529860ea49e954e9870e0e140a08256a9ab061420a94d4a9cf53541f48f6b831a0ae27b2cf6504be3daaa72c42d26eb1ddc3969374a9c7526456c54e1a572339aa6fc8911426285465f8bc5025e14dc1b98ce109ff0c7c27f54dd9826536e1808c0ea9b304bc39782eea9af1f6c20794d503ce110aa44cb0129122c72a6ac6ad0fc20fac1f6822306620ae40138bc4a95752ac65954d3a92e2e7aa30c10d28c216f47c054d1a64641faa67c7e1082a492ca6081caa99b1c443e054cb821a474aa64c6650d2d531e0c2841506560faaa62c7251911530e10f8223070953063379386a97f527c9cf543ba876055a28dd2770a36239c47654bd8b721f8435085952296338ca5a8ccd06564852a5ad2930eee0ff44a6879ea29716e48a58775209b23e44ac489d87a60ff40bd889ca09341242de904ca96322bc4279194a95b187c327549f8cca1a629d2c6b5274952160bd8856a8e71adc17f926b28e551be0a48558a8db0814a4f542f86620faaa14c7ed0e021d4aa10c38d073e50a2a0ec019004e032aa06c7e901ee04aa280c5012191502e2d884210f8d437686e93aaa80f52c43e152b7824210e2958c5a1224948e6099940aa45f06149a7424184825192860c8ad0f8a0fc421c4537928214dc37e925c89ff1f843f284ff0e2a1bea7cec63728e93e4e021812a991b1f6c3f283c119193ace5098a150be93a5697d92b09c0b088c22986f90be9345e1dc841d087d26a64d389a90be9325e1978386991b1c3c3b745378e6204cc3f087e511de224429b4c85865e) (q (ReplayFast.packedGroup 6 0xe4c80f4b4980aa5132574c03d01052b765748add073e0e645a44ae996ca2ba41c88b4ea30716bc8f550ad83ce17226cccb4706062e3a69ac403203d2e365c690ad1b320c0469a50ada15a460a5c6cb8d215a2d928b5c017004a03125c9c7e10fb65332546cb9707262e4a4d7c8bd072626ba534ca8d072229a28aec60b0d2903fe07f94528fef1fdc21c510b8fea10e285fc0fd0255429e39287c4a03f1fd49b7501d85ce4d0a7d3c7f528053dd630394ac9ee3189c2314f538e02423a7a7c60529593c661738ff09df33f8c17390009b031fa43f087db167d34ae33684909a4318dc8454c85813a026c0fd496182e644ba29cc0110026036a0d0c96103421f6ca468c8083c31cb422b81e10a7131fea2b8ea4978319bc15c4ba19f4e0afc16b901f203a11c475e4b61814e07ea4b0c1a103ba25843ed83c316c52cfe8c3825a95b70d041f749618fb606841e181dd074a1f9435786ad168a25841da94c3167e0bd456d4b3f874a1ab435787e5298607745b08adb95b62cfa5b0c7e529861ab435781dd074a0bdc4c38b3f990a17d24b0c54f0fb60f0c5b0830d05ea25843588b3b0a9e2cfc22b86af08c60efc81c4b618d621a845b08b371a2a348463f8d2496c31ac435082f716b62d245af80d5096e135c5ac4b418e5a52d2599c16f03f52b7e1048123077e46340e7807f00fa06040c1802d043a088c1b04adb94720c344be4961861a0e4c59948ab8356032a454c32b269e07bc1c348318086032c2b2c023025514de6c084d71ae9146e1cc8eb28a030e7c28d43098fc21f94281896085e70e7ca1d41a1861206840ee82f705e62b5c9358478861306840ee847915b60c249358ba088f32b7c17b830d178106860d0910b08f112d629b883e88f307741d28b6308f20bdc17a8985130e2f145b386b116b61ab43f08b590d3a1a0c26b84b515e614047b88b5c8a032d645ad85010b5e2d8424690a6896b1a0c0ca80b70b2e03247a985bd1e9d11e60ee8b630d622d1423c8b37040e2d1c9f688ab126a22b4477840116762ce4341948688f307745b186b1168a0c3469080d31a5a081468f84d90d0602d441841a183ba0e948998b631a5622a41868a3714722f143588d2101a608143f087db0e26347c26c80b50342517461341a1946e28e45e28f751a3610a43898d1f0d6234842dd87e10d4206541fc817b01922d04691810d0342212444c88cd11ee206c2b284b50262349c23c8d250b46140c2bc4b419a3e1f6c2d694c50d8a17247a681e70b1a449469348a99a5607748998b4516c60e9459b839f0fea081c4bd897d178a1ac459d87e10fb61c4c7ba8b3516720fcc21c88af1152229c44c85651682168c3e287c108421b1457785c903ce449485f8b3c9a5707748998b63074a1f843ed82f705ea26144c38bc50e263dd45a890c1054a34aca2e8af29a570e944c28987178a2d640ee87db032a0fe406480b71e2634ac5ae85ad298a3c64362858d0b922d840f391249a5702dc08685931df23c641ac87bf1e152d168ae8b45061a34aa8aec2f705ea2d92899c41d22a5442e0ee844529021ab48a983a50fb6509ca6b834d21821a740648f0a9ec70ee421f4f5b9eb60b147b150c18cde0ada85fc3ff021a164c7b25049a6161d527b8c59129a13ace3f681ff021a1c04a764d13874e1112683c0c71e153356022808a998f42fc8b54ca7a4ca498a606c2d7057e3dc252dc4150b5126d619c8341054516a619893f88a0316a4280496186621bea45ec9b50732296a3c8c96118190c2e1858ca68e97135ca3043c589ba01d445e41dd83ba1d2c66383c50c9a32343a586af0d5a0e943c88eb2998f07746408cb5877a111245ec45723ba234445e84749913189ca0f49778ede0d24151474ba8e6077417f8b2d078a4fba0eec74b0aa607723a5c9770e9653824bbc74b190207744bb86b10d4232cc1df854f198e32244ab8393196a1bf4380940719aa084435886ad0fb617248e285a30192123466b8d03a07a40ec24d8f2499af52945914cd58fc21f6c3629412998f0e943f293d312e61e4450a8bc4996b32d4644ccdd164213746444cb58fea255c3978753128a23cc66394a3060248e465a4cc7964a48e45944c89995a337467094a7197d31b63dc869c92ef51cc3a593f292e70eac642495799520c0458e474ba96607760ee874b29c523d61018403129e4d24a14474b83ba11141dc94d2848b02cca3841dd83ba0914a708cbb28e634443588cfd01aa1a842a48d0919e6135ca4a84b724a23322122c1dd048a5382388c4d720d914de0be881a848b0774a398d1123f651cc0ee8d11088a0e346828cbb0d6233f406a85bb085a0e9461081ff021a0e9ca6b8cc928aa335a0eed4730fb61a840ee820d048a15242d785c924ea04a4a6793f30d621b14a6294070fda1d2ca5185370b760e7c6568ce1199a519421687108e971fb458d8b2516522c7c21685bb28ca1c46396877725dd14de10294a329420c04a368cb4848b51cc1d287e5048a0e341cc839f2842111465f8a13142a52745e242458a6e077412286b1074a1f843ed94d50e2216c48e284210d8a1f1a388ccb319021a84a0387ed0e021d2ca5194a50b76164438888f5084e0c046548cab0e5e1ddc89994b891eb1fb46568ccd197e10b43bb872f26691c461d487108e971fb45908b23163e4fdc2c894b912ae) (ReplayFast.packedGroup 6 0x219446d882b09f6002c05d415b806a1b7c2f085df0bee010ca7c885d02b600b404f8e2f059608ca0adc6df0b6e16e407680fb09f638d447288df111a230c119832908fe0b2c1e58e4b057638ba07cc6df0c0a397c3048e251bfe17842ef85b70b7245dc02e803f21ea3854a7b802d01da03e427d88df118611fc72584c502b553de02e91771bfe035ca7b54f98bc2177c2db85b9116a236c23f84fb1c9603b4050802ca1eb00fc36f85b70b720b8c01c910310ba219446d882b09e613ec287800b01da02fc0b590f4a9eb181472f860929ea3892a7bc09d02b7056c57454f58bba17dc2ec85b7253a14ec70e92cf08d246fc01d8e0b003a38a48bd82630a1e147c1188e5710ca1e4c4838598a9e71e4c2cc54f18a9e020aa77c6bf09cd53ae04d80a1099d11fe2dd85b70cba11fa13dc27b27b1120604884808b37066c2cd44f58b6e16e407984f4a9cf22d448054e5873e474aa71c6e7064d537e3ff843ea9af1e542ff8686a733010402d9398a9ab10cc39c87eaa57b02ac95e54c380ce530aa69c4210f91191e32386410be9534639b876ea99f36b42728b689e3f201c35885c903d61342786cf0d05aa0afc78f54cd80c6096aa62d00d202e11c475d545b9d3a516c7e654c38c5e119aa5ec54f0e8952d62f185db0ca51bc637a86f10fd552ce39d87eb0dea151aa58c173077202229ddc1732775510e4049442a28f1db48a354af8dd61ba43f5428b82e60a2c04454ab851a323a5aacb8707ee2d52a52c6050c9d528e39a87330be92d4e5a9830d199d528640283bd2245527640091a50e661c343b743b7876e4732a4dc4e90d62525640386d8a4870814921453591d614d2a48c0af0395000e3459203000552260128492a90f105492554858cd212527b8c4631ee2520e31587eaa9034f243274fe784be09cc7f35473802e007c04251e58d56115c3bb91e523b942ae2c384ef215551a609c8174a1cf439c08841e191aa0782932c5e50c9d34c66989264a62b176498a54618b0e3d4aa2fc05d0109517620d83bb2739515e3f087d70da551563f087d70dad514e32386410471513632186490471207e326811b90021b6208ac0f3253d01ee07082d5103e01ea002c11b000a0452a24c2752651356e07980f1205531066208d5b07fa361a7e0cfc1208509b6019826ca1ef17fc87b4d39806e34e295bc205256d50c63bf945e9e9f1b0c7a745a98f0a16a268bc7ff1a2d50561cc9468a42b1e2c90a51dd8d564772994c601265125ce39e897294b71e1452d45ab8efe16aaa09c7432891437e31790de897719b425d46898bf61a22998c21b2661187e3f087db0c3e504ca0a87c2a8430174a1854158e465052a0fc4bf2771504e3619412a6eb1efc3dc836aa25344a477fceff094e126479e4ba7974e507c9ba8d7ca83f0e741d08bd6a82f411481e84a71e49503624c903aa6eb0e6c5f54f37802a007404342e185c23cda751cabf158e13bc55a42e185c23a8a7fdccdb26ea305277fcf47093641d2170c2e5059e0b8477f4ea39d463c0c1658f129d470b8c7514ff980823e6a7ecc03f28193f5e31384c327c13f5628a8f409f3718340664f658a565032779c82d12561a2a650cfd52596008c8bd91a284e33284138827d04c63fe2314c62904a93bc61958e709d6b04347b24eb198de31ec1c98c6a9d4b31bc5cf839f18f53a8e16882e51f453a867508ffb1fb2098c7794ea19d423a941328eb49d4309f4a0b4cd399be30641fa8cd299433ac475082651de11dce080917a84e33f5c1388f9a8e4f1c9c3b98ea2903f207c1154ba7974e32841cf8c94a82f3e7c1388fd8872f0e741cb8cbe86ef0dac1bb83689fdb148c85f4fbfa08e145481f4f979d1e3b7c28a8ed69d9f1b7c3844ead9f2e3b3c74d82651d593e5e7f68fbf04e23e5a7f6c26304fa3fb2a0ac71b0ca5504e30f86050ca1502e391940a94871f843ed87c31486502e3898bc4a80f3aec8088473202d500e763905908e6414a91cc33f0f851be637c9238a7ef18041184e959e16077262dce951761136e62d84df09b6312a62dcc5109ae316a9f9c203169d4fbe10e823500594f4e74a941517753f0681e846d20712e6e6be8d75187e2f5c6bd8d3b0fe604340ff839929d92a365468b9a9e6f3cdc80582c91f814dd61fa83ff199d4dbe1fc8d58a6d704042834a8d873e2a32534c8bd14d14da61a682a0a56308dc34c49af87260e7c5e348bd935e0e7c45e525b80e205628e8c6050d3145fe38d876e9ed70ea4a61936a992f0ea4a6181452892325c9b44d719ce23dac8bf45338e5a14ca633c77702f630c68e887a0973730c41c88b9a94d329a44e34c3b98ce0fdc2018c3a98cf319c1fa8d70a2cf2bc45b350cd83de07d405690cc96cb4ac418c8b6492bb459c92d895d095241d2793c08305393b1679380e11d894d6e02a824aa69304a40e951b78b2a46da9a1c07509ca18dc99ac72d261704c4a0b4af195e22bcc1fe8b50a61316b43e252fb8b4a470a6f2c0750b7a3a425c9c5970b1a164c6f247218b5a1c845c98bc495e30fdc2018af0a5df42046c5c5bd211d34c69848d311b15429e3f087db0b5a429a95bc20703fe2bca958cb65060234da698c3011a6149965ae8b7b06062cf26cccd9916cd498e151829b007a427291cc1070a1546162d187c09b37048c8c24b659b360c146964b4f8e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x169454980f9098e371c6ea84df0e0237446ff8e471ca6374c23785150c9a382c70e911d22f1131e0ad8a610ace168407180f909aa398c2c1856b0b7e168c2d28a930b8216e42438d630d62131ca5686950aae372426f8de09b93397c2538e531c2a145470e80431ec9358e2dc84d509a207e43f58759156e2ea62708b870e022e1255bc4e116ed2a4e22885bb0b72368454b8da91b72313c24387011b6e528c2ab8be5021a2a4c9d284d103f21faa549c1db0b721bec18f8331113a358a530c15b0b6e16e45308a931b6529865308a938ada15ac0ad80870b8216fc54984c509862adc64d8dff03f52ade311862b1c061faa549c4631ee2188c7014a6182b626f62db85b90bef13845c0415b810e038c26a815b0bee26f42468493014a396c6ff8a6109a2170446b4a618fb61f84358854d290126f62fb815b123f02a4249490d8fa6076c0f187cd21c123663f284c30a8d235e2a184c503f5217e2dd85b70a92372240ed3c90be917de2b5856702b6114404380e31cc617dc2878e5b1bfe394c28a8e1d0b7e153c2a685a52902159424886b10fd61a14409c017005204aa2b2c0130ac91a262378e468d0b188439d85f48bef15ac2b3815b08a2021c0718e630a9216fc2a7854d1cb637fc729948127920b2c32988e504ba207434285f70b322a4c35892010be91a166ff8e5b08a21f34878873b0e8615042fa8c9d14c2391c55b89bd1c5e40745d445f789aa397c2538e1521b644da2ccc5bb0a92168c2a68d9f09cf369c3808da48503375c3808dd882b703e433686690bc6038c26a85bf0a9a389a07cce5b010f398c2cc8e4502b6021c24c84a71c963854050826501f2394a132c53b0a3e159c9e685eb0a0903e607c81c50bee3874498851521ed03e623980f8810f056c7228e630b32021c70a82651c9602846ff85bb09aa11cc705805d007a2ba4062816f02c247140e481b303f6390426287951b4d09966ff86bb0bf61a1423987951c16390402e803d0392020c061816f02c23212043c5990d7616ec0438e4b08fe230446b84e6810f056c7228e630b321aec2fd85bb08e6382c02e82651c4a24340438e3b0e9e0a0431f88d9123d09962398e0b0d12387429590f504ca394a344c4731c163cdc171805d089e1aec2fd933310c2217c4928813268a38bc041945f044202ac0a4825d005a1a24076929e9e6f1aec2dd803f1c3a4ccc43288d991b2139e07284e682b7391473185990d7619e42fd86330b72135472b84a302b61e4c72986850a76392c2398e0b1fae36e46da87fd0da139162368e4692734e0c7124921a74a132c26880a101b200b248ec6670cd215e23b1c6690be91c1e2dd85b70132198c24246ff8d321a7435887fb0efe1fac39d92e68b33398c23684731cbe391c705805d0b321bfc71282651ca61c1c28a92f31c39099602e92d10a7617943178509230245ec7148e351c3a0054076826500761d8c1b78e451c751bfe02e85fb09aa1b044868e3b0e9e0a0437f80870c7e246444188db123a394c968853b0bca18bc284917b1c5238d40768f36923b16dc2dc86df0a2a13ec70e80f5068e38d2043c04100ba184c30c84691c520a1c2a780868dff01744868e3b0c661bfc72986df0596236c49890d8921b05cc95146ff8b724b4429d8627292a37822ccc46d08e6391c705805d1cc617ec28790d51ca6147c29192d11cae3874309862f0c4e38a42cc8e3b0e9e09bc360863f123a24b4385878f260116660718e630b6e13540b992a31c4a00ec132890d10ce2424490893925a61bfc2cc859d094a065492a8e148dff184c2f185fb0f1e1bfc34a86b70c7d4b4e2f185fb0c661c243c794950d294a8e0209396a1ab143c02e86df0596236c49890d50e0e389486c8e3b05224e3a383d0d50596236c49888e510ce1b7c02e85fb0e0e4a8c70e50d58596236c49888e510ce1b7c2fd803f008238743838e248d0b197423f90d50d0946ce23f94e709e51c1e01d8706a22b007409540e381c6398a888d1171c8143de46d82ca890316ec2db84809e6f0dbc9cd44f38b6e53ca165c5b70b721b7c27940e381c617642db85b91cb611b42398e471c160174967853b1ca61b7c2a7808901060974017803f00823874712851509e64b9448640e38c0a397c07184a70946126470a8e570596392a2fbc1c50392387487b8e40859702842ed92d31ca63cdc47288670c0a397c3048e250bee0b5c4978e1d0596382c01a82329e6f1b7c2db85b909f603cc70e804325ad038e3028e5f0c1238940718e4708de382c79b885d10ca218445a88d9124a11fc72591151c2a0b5c8d984e50d161e543c98e412222395a8d9c5bb29dd44562dd80e529dd3cde3028e5f0c12389479b91031c293cde3028e5f0c1238946ff85e10bbe17742fb803d05ae24bc70e816b0596395c0ad8e530a4603f485f917b036e06ac29f8c852439056e2db85b90dbe14440ad93a909e50b2e0b5803d0a5607140958f3704ba08b20adc5b70f2614442cc40e38c0a397c3048e250bee53d472980e31c3a145407984f50076239446f883d10ce230c8778117266608c423f81951c2a01e472580f9a366382a071d4f51ca6181472f86091c4a17dc07c8e0b006a038c70a815b00ce38a4131911500861b7c2db85b9116a236c23f84f31c96144496c8e5681c700d436f85b70b72038c171910310ba) (ReplayFast.packedGroup 6 0x21c37686ef0dfa1f042a788d9295e1ac42618a07156e474c5504ab7956e0e646aa84e51699236637686ef0dba16dc2dc84071c0237e46fa80f509f60d5c4728dfb111a4dfa3e0c0870dda1f0409d88d9153737fca5747c18b6e021c37785eb15361f0255bc38d21e62f2c1c98bdb03aa2a8657384e518052a6e08585b7021a2a6c1c6839f073243cc69f9123185d2a6e04386fd0fa616dc0f187cd0ea62514422924315f6083489390b91c760d440e54a9389aa133c2a681a094c3021c37686ef0dba137c36085b70b72399471b8e6701ea13ec46f88c308fe1c1c2408e6f1c62491c70c476388a2182c3b149bd810e182c4c6ce5f121b1264725418b831600b244ec1f1098a1602426c3991f5520c6a4485f48f832f9c2708ae68f0f36f42708b8a8adb15b45c484df16d915b627084e51b75140e28185b709be13945b645038b6e36ec2708b888503132c26687e503ea151a0adc5790af61f8491440e3821a038a07cc19123b5038e0ef81db03c61f341fe8c670a06068a043c15b0b72038c07c8551050215b40438599956e36a22b6c4d509ce16e46dc84e1170d021e07c880309aa0a0492685570aa2038c0ad80870b7616e42b681e703d207ac2e082130afe15ec72d87df0fc214243b684cf070e2fc462b8d831a960e44a1d456d81f2155c07185b90ada2f942708ae48adb056c07180f910061354140924d0b921bfc2c185990ada0ef41f884408dff16e462784e115f116662c180e302b616e42b684031aee13845af456d821a1f3c0ef81db03c61f348db8c310a072134421815500e201e47258e1d1c82126423f8359118e389443393f68503038c14044e78ffa1662184c4971cad03e60718e630b7203e414085a30b420c2455b8e630b722ea2184cdb71b721c046d442818b6e16e44de8db281f3038c2db85b90ada056c26a80f924564e8a07cce0301c715340ad80e31cc6135414091c50ffa0c2407c84e70a0616662d190ad2861140e2dd85b7153a368c54d84cb099e150422d81f904721faa273c5bb0b6e52b47a786b1273e16646d1430982b6021c72d8e4b06123d3c24c8e5e8613056c04380e31cb637fc72584990936125c72f8e151cae1eac9e487eb290245aca0e873b23490a0607186ff0a9a056c0438e630b76135414087db0b7e201c72d864f0c46132c27384df1bb6164472b42818dfe15342a7815b010e038c73185bb0b6e076c26a82810f8249343c38da517d62a845518c531b8a04342ca88310fca1f849d283090a061bec6b2831f113920c626584cf0a76116c0f887830b011e1e2dd8701154a2fb46d38c55098e04346518a610732352421981450e863dac3c386b30fd51f066de87011b7d0a0607185490dfe15340ad80871cc616ec2db84d51cb6392c24c849b092e397c70a8e571e9e1f042da81c51c3a1454729853b09960a023e0c5491bfe153c926869d10621e1c70e87eb0a2a14f472946ff95261bfc2e0854d0a9e152404387c1121a2f8c2638c9f07724eb4a67490d8a921bfc2df8a9302b615345b580e3085e1354270890d0a9216dc265844f0a82116c5bc898d0fd61e0e3c187870be92dae2dd8d9f09c22dca549c6ff0a9a153c2a480870bee168c2d287c1152624863e981db17c635d46d8892118992a4e2a4854d0dfe021c2fb87c10b4a168c2a787d303b613845ae8ae316fe2bdc490c39f1a69243604380e30fc21fa435894811cb51f066d784e116f91bfe2a4854f0a9a056c48685bb09aa137c2708b73124217240f58b7b0c8f1ac4267415b810e038c26a815b0c8e1524916854f0a9a03e437f87c10bee16ec26a84df09c22dcc40ec4511ac6121c49085c903ce07b44c68b7b103a190c898857c9243201c5bd47c19cc6056c07186470a9237242a7854d0dfe135422884df09c2395c70e8511094612947298e5f1c2a14ec07e866925b6010c89b85031e3e265c49046ff89aa038c731890d1b922a4c22885bb0b6e2f9c5f08beb136e121c3808bed0ffa1dfc2e487c103da1bfa549c4d5245a021c0718a9316de13549168d7d060234ba549c4510b7616dc5308399073e2e9c6b98d791a76121c549490d89aa48b40438daf17c635d41cf890d00ea2da24c8c6030a221e5c767464789aa021c701815b245a191c54b845101c6398c3e985b703b616e426f84e116d617240f38211041a2adc5c18b8113222d7c572912515f2154478f84870bea2e14311839f1cd629840ce901e96d71f4c2db81db0b72200c40387fd1bda379c6c98de11bde121c2a9869518020e7c80f87951c4d2a5e2dc8d771b5215442a98db717ca0e7c486807516d5191e701815b08a2021c73185b70b72135472d8f37203a2a5c6d98db7090e200c3ac85c903da2dac2728db50d62191c3c187eaa03b143c2dc84d51eca156440185c9041a3f5e2dc84e115f2164c72b4f6589aa08442ab85c9100e137c6f64f378a1e13543a387010ab208442e488070ffa39b66dc84df1bdd389e3cb8e6c9c0716ec2dc8b759b4216e42dd84e116e937461cf8a60903b11442b885031039372628b8e569ac7195432986231e3d2a4e3a18c9694c31f4c0ed81e30f9a41222fbc54f0a9216dc6f18bf91b120e7c486807516f1131e03c83a11219056e0ad85b70b72131c2b6c5f71b65131e2b6856b0ace29840ad858301c6398c2dd85b909aa16842e085bf0b46)) (q (ReplayFast.packedGroup 6 0x21c37e87d303b6078c3e684e117c635d46d780750f810c9e26a85c9042248b407180870dfa1f4c2db81db03c61f342dc8327170236445ff8ddf0aa201d43e08de8864f13542e4821103ce48b407180870dfa1f4c0ed81e30f9a16e419384e11b5235dc5f280750aa236dc3e0c39f28950c9e26a922d010e1bf43e981db03c61f342dc8b7716be2b942a88521170a39cc93e839f16aa2be20aac5b70b7236441cf8bfe81c7055426a80e30e8e143c19387878b9208442ac4327864e038c04385b70b7213542d187b91b66436c26f8de6864f05543a380e30a1e021c2db85b909aa1e1c39486eb0dd20c9c6f5924d18c61f043f5911b085e10cc6b58d951aa60fd41c988e88f8316e419380e30d6239b2193c0870a1e05543a387870e521ba437580e30b721354473924d064e15ac2c887c10d62137c63047c1a49a1f4c3e685b90fd6446c21784331872311461694b907261b764a9894128510c9e043850f02aa1d1c3c387290dd21bb437586dd274216dc2dc87c10fd6101c7008df901ea13ec472888d064e0ca41b783fd11d337ec1a88dfc8f831ac43c394c90b2a021c28781550e8e1ca407186fd0fa61f3c0ef81db0f9a16e43e0855912e624344c688e9077645541f8879f12aa213c0d284a71cbd26361c988f4921b137c6a848e989be364a3e0c6b101c616e46da87e9010e143c0aa87470f0e1ca437594810f822982473c0e3010e143c0aa87470f0e1ca437486eb11ce1ac46ff87ea91cf16dc2dc8db3010e379c98b867d1cbd20c60868ae723a60fc41c691548f0f038c34446ff874e4552344c0870c0e176422092cf055515b66bb8db905e62f922b5c5b9189d147637586ed2191146635894af03f21ca222ec1910f160faa0aac0e30a1e021c2dc84d508ba055428c85591b6e3d9426f8dff1bda1ac487e94af0c0e168c394451981c6021c2dc84d50aae1d845f284df21fa30020aac0e3010e143c26a924d029215643b082ab08824b3c35a86ff09aa021c3ab850322361d84220806b249a1bf40ed81e3021a055442088e70a32160c28e451983c6076c0438761088201ac08681551082212c2dc84d5245a3f5c6bb8b531b7216548ca45038efe168c3f581ed0b91130e2018ae688bb038c2db85b91bd216dc07185b909aa021c3b090fd021f379c26f8db281c716dc071810f0a9a1e1a0fcc60b0c0e1b42087c45d09aa043c0f585c90b06153c3a380d903f207d404386fd0fa61f3426186330ea2251447486890c0e1bf428c8e0b09da020c2a38281002e1f7c374873f0ec6436ca4044c389aa038c87e850288bb043c0f584d50b921d1c07181f90a1e021c2db84c90a8252bc3f593050f4e1ca430386d10ad911062618e5a81c7043c0fc81eb0a1e021c37e87d30f9e077c0ed81e30f9a135422e94af249a153c2a685c90b46160c98287290c0e1b442b584cb137a150488d844101c515ae26282aa88bb043c04384c908ba1d84155445d821e132404386b108b9130e2398e0a848717842f9872882b72b2c72b410f821e143c04384d50a9a2b240ad82430f8213442a08ab715962632121c4d5099e24344de86b12992397a0adc0871592090c2a7810f09aa493437e87d30f9e077c0ed81e30f9a130c26784cd0d6214ec0ad80f90b0611062b5844118a2139457a456b97da2f445cc8be907fa18dc8b194630ea1130e2a68ac90486043c2a784d5249a1f4c3e084d10a82130c2b58afb17da2e645eb859511ea26bc219883095f7021c37e87d30f9e077c0ed81e30f9a110462a8c35187e0e7c1fb8af9a89611cc7d3456b885e48b42b587ea88831bf408691d3071a0e7c1cc8af91a9235fc22090f295f32b9c1f883fd22aa3562573c595244246da564c10f0a9a13542d18ac909cd2b1608694e48487043c2a684d5249a090c56285a3159317240f38e730a762b22562c10f09aa493412180870a1e153456285830b9207b43e094af0e52182c30386d1159637042728b6e9597128c72f4ac98f821342261c5410986446a562c10f09aa4934121854d0f8213442a0898c956f182c54dca9b0e5126366ff88318fd615ac72b4243810e143c2a6854f09aa133c26684e70d6214ec98b815b01f2160c4c680e397d6314c6e280e31ac9043e26a88310b6e043c12184cf099a1acc358844f0a9a2a84043854d1eea16dc55b89bd09be2b142fa4ab78b6e396c31b8dba952718dc721424388a2043c26a850f010e090c285853b005213449d286070555236630387288883084c1a2844090631ad422d84d08487153426a87c109a2116c12147c1810e1ac4261845d9eea0aae7228e5a84871534228808709aa13442a08543048610cc3f586710556396c3038f6b0ca50aae26a84d10a8210cc3f5867108ba153c2398e531c161f0448f88d684871354268845d0a9e153412184731ca6382c15587c18b82395c0418513007e3872155c4d509a215046ff87eb0ce218cc2a1854f021e143c04385b70b92235c98287a70da2397c3c686bb249e0f8c6018df118ca35546f98ab71d65090e26a84d10a82043c0438dff1cb61fac33884510c0e20c2087c08715261c3c2db80870dda1bbc36e85b90f822b24565854f180a2b9ca5784330862101c9788e011bf237dc46c8d331aae35bc12180f509f6043c155937295cf16dc3588aa19be2137c6de47c18f9a078c0ed85b70fa6) (q (ReplayFast.packedGroup 6 0xaba243c823045d110640486d286e3061c10685a5039d0aae2c3895e83c716242b041df83d244ba0edc8f911d9048625a815681c72f1436c408789aa16e43e681e303b6077c2db85bb0f9e1f4c04386fd01c604846e7885f0a9e15345f98dd705563164a65838d073e3614916883122aa1ef46ec42ab8b76048407185b70b72373c2a68dd70a9e2fcc2638ca505563614193c41b07724552155c5b90b6e038c2dd81211b9e153426a91c51bb2375c2a78bf303b60e7c26f894711624fb467d418f868a43ca0adc62308c50486090854905550486090818f01c6021c26a815b041a471492681870a3a1f5c2bf87290bb644dc90b835d0399056e090818f09aa48b407180870dfa1f4c2dd81db03c61f3419387fd0efe139c2e4845103ce08442be86ed06e211040ad860b0f76328496586690a7a009405085f50a32140c72086af09b6164c70f81991c2d11062b2835d25961f1a1b8cc4b17c2367c6b98ac51b490c9e090818f09aa48b407180870dfa1f3c2dd81df03b61f34155854f064e056c1b843278c164c5c39488070dd61bb48f142ab81c6380a0c7c0e30b7616e42a68b748243038c04381210a9a1d84155935d0881048604385a10b76038c2d285a30b7e048462584891bfe1ca40d094ae824316842d285a3090e153c04385bb0fa6038c0c78327274204845f78bf717ea2f6447a898d071a43cc5e44121810e168c2d087cd03c6076c0ef85bb0f9e1f4c37e80e30b4a121c2a7818f064e1ca42c1856b098614dc6e58403073e0482261c4c315ce0fc490a8c408ad737346ee8ac51b0d146607185bb0f822dca0c7c4870a9e021c3e681e303b6077c2dd87cf0fa61bf4071851909121ca42f5818e8a332f846cf8da7106236920c7c69d0192063a243c0870b721f340ed81df0b761f3c07185c10b7e315c6d0855909121ca4243948f1b050c9e07180870dfa1f3c2dd81df03b61f342d083270913021c30585db01c626f489b818e890f37546e386fd0b2a130c2018bf10aae374c4b981210726352a1b8cc4b064f35cc6d38be10986367a0c7c3271cbd062e0c7818a864f129c70a43098f761a720aac34907d5043e913879e81c7043c071808709aa201c3fe85bf2456121c8ae815b01c6202c40388030b7205542878549152e36dc31b8db482ab043c07184d50b7e48ac24485c710161ff4403880306121f5c04386fd0f9e077c0ed87cd0e52181c0aa854f064e0aac29d927d0a3220741b88dc31af631441798be88a3337145f58d7d1b5e30ec5738c5286e318dc72d4327810e038c3eb87dd0612043c40188070ffa16fc2e384d5245612240aa87290c0e061c46b82aa82ab1ca430385b91b6e36d46d481550ad6061c86492ff22f64cfc0e641558b7236e42ca86371cd5043e0718371021e202c19385490aa60552193c0e310161ff4403810f071a0dc43a38309010e16dc394860b0c0e16fc0ad86890a9e0c9c28c90f31d021be41a28d790b6e0e7c2b68c0718060fdc54944df810e1bf43e987cd0ea5043e07185b70b72201c08784df01c61ff440383710e8e0c2404385990a921ca22ccc0870dfa1f4c2db81db03c61f3430384410a9e01aca258c0289bf038c3fe83710e8e0c2404385490e52182c30386bf0d8239ba1b8c0e3100616dc4038aa08613038c2db83091006201c55080870dfa038c377830910061ff440583710a9e16dc26f838d21e6146628c839f07262f2a28ccbdb073234fa26fc0e30ffa200c04386fd0dde0c2440583710a920c9c40385e50bba193c2a785bf0b6e14646cb84df1af1146637685b70b3237cc28c8c068b331f4c3e686fd0ea6251c45881db22160fc437685b711ea10041fb856d0b5230722b6c5b717a635b428cc6371ba2399c2898e6a86e31f643e985b703b61f342dc8deb1b2237a428c83710b7216dc6c8838d02aa0e4c8eb8d4e8a3316dc2dc83f108060fdc62f90b31ad104863cf812122150c2607184d50fae1f6c04386ed0a320c2493e90c90b3217743ec87d303b6200c40387fd10164afc0ad856d0a9e17dc62a8c51173230d461f8c530c6e0e7c1fb901e8bef17942ee864f010e15b437785f10bd617dc8798c97071a22743fb8daf17d650ec6be47f7810e1bf43e981db0f9a1d4c4a388b111ce2fa45eb93550fed239e04386fd0fa6076c0f187cd289601ac220489d97da37142638ca28bef021c37e81db0f9a2e6c2fb8db117da37146a4810d073e53b22fbc0870dfa1f3c0ef81db0f9a100c2fb889d1b5e2b9c5f5489d8fa6263440e45f79a86351c1798bc68adb1f4c2dc8da91b7236dc6278d770ada26344b98d448b331c5404345198996227426743098b7e038a0fcd289007603c48ad40e3810e0c2429485b901c616640fc84e509c215342a78087061214a407185b709aa36ac3e08dad0b4610bc28c41f98612021c29480e30b6e07e45bc43278b6e15346f1854f17f2021c37e87d303b6078c3e68d89064e17da0fcc0e303f22da2263c63d098d20765f180870dfa1f4c0ed81e30f9a35d44908327873e11cca2541f9810e0c242d1854d01c6135426f832716f607e454d432789be1ac45bd430981c6021c37e87d30b6e076c0f187cd09aa17249168211064e15242a688e716f22b8c5be8b5d073e2da4a25815b0612137c035860b0882207472548e789aa1724193854d0a92084491680e30f83) (ReplayFast.packedGroup 6 0x9c675082710f323ab25f8c20b083e45f25f7c9d5140e278a5f5c7d708852fa62288453263d2f9e5d489e097cb04a42974be386560d8a5f0c5a517352f6e1fe928a97b3157477743b1804200641d8808297a707bc0f481ce97a3114c84185151f092f2e22784510d62134a5e4c6b109952ea64d18021003225b40418ba8977f2a0c0158021003228e44b68bbf13c6153c04189a302562ea603a8ba91db22f1e2898e8e977f201c0138019089e11445df82110b9213a44ee80c513be115c79d9065093e417a5dfc96d0be200ac01085df003211442298083134604ac03a8f97175213bc4f285790efe27ac394876113ba16445c54ba988a63b5a5d3c453174e2ea45df8aab155216145e1c4ef21052efe228845728fa2af25d4c44f08a6419483185131ef92e9e2278453153a2a4454c84ef08ae418a5cdc187246528e61068a38973316442c28ace9717113c5c4d08b1db22e0e2389064947347e450acb4d130f261c50a82f714712d365a6897905ea25f25a6c30d26192a0e4f08b8303ce2d344c791f915062e161868a1e969b2e142ef85ed08a22d3454a4b83970a2e0a5c3c34b0f892e160138019018d2e0e10681d097030cac2b643b387661ce41c381e922692dee2ec85e50c82099a5bcc181023e073a5bbc20b0836073a5bac209249d2db69f38fce8763083c40483b1225d2dae10494ba8ae31fac2b88b5296c31ed43d587ea958b2b1468f82fd16b12d5604482ff19022436404890c96a71bc42854ae795ce2c2a5a6c69912b92bee3d6930095f30ec45d24ab787ee4a2a54dc62b0e6e4b3a3c6ca9b28722ada2b4c5690f192bd633286670fd52b9e64a83011905184664294b686170c2c3084ae587fe2bfa565c731026251e48ec448b8146029433b42af81ae122a003c2c505ce197c9d98007055d2b2640080e285f72b2417e82fb16b92b26691831316792b1618982fb16712ade54d8f9504d63eda550c6d503421a743fd86d8953709dc7f343cf96120e4c58241e5922e0f3c0f24a978fb21f9436c4a93879a4d44158448b8916133a530c13128f24a024dec08300820a6a43fc1dd0da521d643a8b0100f22b6243ac07700ea2e7a1c5c74307150c7643a887f063926e60b793e4936f40944c6c4b9298525ce2f285dd0c9d2586254902d094e16f481449578972119a1dbc739076d252617393ce924317ac285490d841e258247ac5e50bba194a476c40f1ec523a6379833691cf16f40e648d78c161a62458c3d9066d2276301932c90af10ac097885690bf07bc1f5483195c62edc17b8bc2904f34a48a94823901210fa40ec785285d204615a80a316c1200e7df8f768fef26e44db802c8fa743cc2ac47cf8b5209223e6c4a509463d1a3e0c0f529c51bbe2fe822c8dc73f1c24d8fc48d833d543a78f568d7f19a42494689a8b207ea325c5ef0bc21a722fbc7df0a8d17362f485e10c9d14de29b8c5a8b8f00e41198827017116a62f685df0d2916662f185db0c9d15b639c83868ad70cb41c145618fea04c486e864a896b48340e54267978a1b4a130c4e923d5092689485bd12b9065e40882488177038405d40bf806e066405f405380a6397413082dd058a065c7094261880e098471c826700a639742b0856b0dc612d4634456b88620aec95a8e490942384a2b0c2611c72101c1338c71096b014c1308e390ac21fa42179401096a4a349f84561880e10c4219842f195a32fc371836f056e0ad471985eb264912d621992b90726255a243ccc119b60e4c67942618862014c72e826105764ad47098e490942121c2b084b51c7e0bec18182b705ba19641a692671c4515860298e5d04c24ad470982dd085e500421780531cba098495a8e1305ba101c2438433197e08f46378431056e0aec72484a10cb21fa43ee8ce524ce1b4c1498e22896b0b741818301199e0fd41fb8002890f014c72e8261256a384c16e8431057639242508cae84c3014c72e8e2d0dc60b141308e3f069e098471f8e5d069a388c4a4809484c310c4655842f195a1f8c3ee83f107ee0f3465e92391c65014e21881ed03e610bc02983f1255e38b437182c104c232b46558e39079a0fd47198c0f067a5244112405380a6382471f92af0dc638b420381f703da10cc24382c3057e08947118e3306b20d3470d81751c7205441b78bbe890f101c0298e0904d2013471f92af0dc638b4243834d1c4600d41a784b50129121e2198e3f255e1b8c654842f195a101c0298e0904d231a411d81f703da38e414c839106b205d45d54053a55e1b8c7168407086610bc02992971c46097c15f8c69195a32a414b8e39072632ec32694011971014e2b5806b1c7e4abc3718e2d080e10cc2b682c31952014c1a68e3906821582029d2af0dc610bc71682c3195a4c842b584070476388c14d8039071a121c02983bf07822eaca158cba8adb101c11d856d012a0d3c14d456d844a38cc72c84070fba10cc3f3834d06b638e43b78e6106de1d3c68c456b880e396413592af0dc638b42b58e13235e388c15f8c688ad7101c72c826b255e1b8c71682c318d1121e71684070dc6097c243456186de38ca29bc43527a514763b091b48a331aaca5345038cbe1a32273c0472281137e365869a89b7180c9c68ece898f03cc28a84c38dbe13e225ac08f090f121c2e685cb091350941574487845e121c42e85d110e6)))) (q (q (ReplayFast.packedGroup 6 0x1ca456a85a7159a2f844f485950b7a00ac00c908f17a204ac0b58b8a911f30042d38acc908b1144a3e45a7a78609c455c80210032114c551858506e6020c2a785bd17862b021b9c5bd171509c61b9899b14a609c45578c03060a2b42138c3731336154c4e382710b4e2b340108019089e11442d685491582020c03a845719ca3b82259c07512fd0dce1b982710b4e17c401085df0bda179c00c84510aa6152455e89bf0966300c4c98083155201d454c847b1da512ce2f685e706e6154c2ef85f10a9226fc55f8637096616ce0108019010512ce13885530b5a15249e185a708a2264c5ec80751dd10dce2a983730b66268c13885a7138600ac0108027003216b43fb858d12d203140598f4286e716cc13885a708a604c439284b313ca07fc1b9883f0b5a14bc085891502ad0dce13885a70b6612cc4f281ff026216e444788eb108a292c216881b02ee05ec53b946b269e299418f839906e524561d0839f12b227fa422c2710966033c39285a70bbe113c22885ad28ca2aac60194bf09a512ce1388725026216cc39685b9089e1144422889b13b2109c3fa839f2856056453083f1107e210c44787fd0b5a429c3e287710f0224544d8881b019e12cc2698a7107ea277a4d8c17d1361276644d8131130e10744fb883f02b20e34a6f48458b6609c44ec883f108a251447592810e5a27dc3fa839f26b127de44d888f0e4a04c42dc85310b4e00ac010802708a6261c21787ff083a16b410991550a5e1f141d38781180e064c4fb868902fe484a4ecc2710e4a04c42d98453113627644c3841d0b5a4554297838d241d27663928453073e4eac08585ad0a5d26c60bb817f13b24d3ca35831f282a27524accd17130d169e2d38be88b6709c42d984530e4a2f9244dc1ff040a25b2417c44f08a61cb464f47ef81863c423e7c0270032030c7858c4c84e3154c138455da3f6261a170c809224509c617087cf1136008400c93c301061fbc13889a312da279c31b80751db509c63f7854905c21f3c44d93c30aba114c5f081290b5e26c450a852f16ee286437e8271105e08144cc89951a42162c4c4482f938a270c31b8d2126ee162c62047ef8a921f3c170889b0aba143c2298c5b138e27a44cd8129040a09c4297455d8fde1fb4568427197c21574227845112b207c413886a109a62ab43548a3e84e32f844d88b77142a1bf4138882f14324ddc64186371331320e0688637149d20be4cd80d114a509c65f089b112b205dc5bb8a1504e2320c0e980af1432271c560899b15a204c403a84e5103603ae41780ea9433008400c8083278617c42ef85ed0bce114439689bf13262afc5ec8a189907177c2f6845103621a5c1248aa30e5a2a62632c41524612dde2138429085a261c6418a34942b16e42db8abc93631dc43bb877518ca531c4d88995158e2b345328a038c6e2132138cbe10aba008400c808327861bf42ef85e7089e1144489893d12b205dc0f89105142a42dc26994c92162261c891841b074e0e341aa83b904b61d4c1388a02942b26ec0988aa892b32ddc50a455d8042006404193c3089e114c4ac8bd908ae32f46728d1900ea26642ae899a9a33113c22989c7138a157631b8d210aba4282672c44f08a63b942ae8ee2997b265456389c326862b325ecc5f10bbe17b42f38453137e2b044c98abf157a01d431b8bd91a4125662f885df0bda179c228895908ae26fc5608993157e286603a86371dd12566227845120bd226e22784511806226c4b6898b17c216bc2a48995131225644c9489b980617c401580210bbe009c2f685e70032113c228889b134626ec2a48be10b5e26fc4e187f712b3115c23d858b2131226e601850f00420064041889b18be277c5f0807515222aac2c58ed89137113c03a889b08ae3b4244dc54908a2278c5f085af157a2a6423d858b1dcd1f3e17080210032113c22889c913d62f84567854915861f3c5698c031562267c0418aa508ae01d423d8ee08f9f295c182899e85c306541708cad15490bbe22887ce85c306540138019019632e42ef85ed0d3a15240158021004e17b400c8aa30fee2a6450c87ed03fe16e4098872d0a0210144c382b9147a10b4170840f14de1ddc0bd91ef05de226c54889591806310454f42e1a2aa0b841dc919e9363114422989b099730654656c5df0bda114434e8ca5a83a09224fbca35074e0ee452c89f7047a49a2650c3fd2325297e227845314be281c5544c1d889e114c098812f1839327e3978c1c992b113c2298a31140e29225f7c44f08a61cb43978bee85df1aac1774c83830a2dda633cabd140e299234fc6e70d3d31963bb877514ed318e22b91dc98c3034451e4c5f954e16bc4ef4c5b957216bc4f44c598056008401380190fed315e8a98986927711ec49d42c99f7640141648f2c94eb29d407c8abc98a71ce41c2469f81ea0ca61e683290d3e457a628c18507cd024e600854f21690146049805089f716e42db84fa989f10ac21383a2989b25e45138c4b860a2822622c805087d27ee4fe845713f5217e195838507061f7c42f4c418d5228f261cc61d26b530be1ad835f03a530b63ef87c2983b29ac5038ac2980f10ac2168a30980b113c2288bc89807113c22886b109d2132a600c5a317d12ffe0618f0a97f3106c1dd843c97ef0de412c49b1938603e44d84bf5940e29725f9c41d29bd) (ReplayFast.packedGroup 6 0x245c42388f313362b0c2a789c9183a0e64921899e82ff024c06089eb17c2024c06089eb09c62b3c0bf87f524ea261a0bfca5702fe0f5635586a91562300c569417f82fe16dc087882f08521f5444f83d5054a28b2087c45108a61dc43bc925f159d03060ca85f10bbe09c4049872909c603042da84d9021e2a74a308a9489b3024c26c420384e22aec1018ace8183024c060877709b3043c55244438a9e2b0c2278c031562135c22b85bd20c1080610085970b262aea100caa50b2a2a52060c45108a6110c10087df018215e2221c45108a61f5c2df85788403110c0609232821f06540498cac818306542f885df04e2024c39484e3004e00642278451018a043c1778c030182263c4cf898b0e0216f48ba40c181260bbc60185bd0166160c0bd82710126138c22891290cf217040609287109e25541008abb0fda2f6a100c451225219e491b8ab109b23cfa087c58302f617c42ef827101261ca42718aa5152a26243f683fd0e02080408785bd01ca4202221c5f10bbe09c4049872909c6110c2b18aa5152a16547a94563804e00640ca80c50bbe17b4228869d12b9110e0ca844f08a607bc2a381f30126160c2b787eb0d4232b404984e304e22a9454a8a990fda1c042dc8b40883f4e9c82d40c187e20fd42218986812730044ca80930182107c2b18271152a162422784530d4e153c54c84ef08ae16f484f46a793122a540ca802b0042009c00c80830fee04ac0868de48ac7107c25780c1088e024a278c7f31405111e4ee84eb084228e220fc0c103472a446018a3d153e0c144c440c18126265406081a32786163413885bd083e10e64c78a45060a2ad220fc02100320dcca7881e2834703044ca858d012613540bf8c030346158c90488ff12fa282442883f9250d068e4c58a3f05ee2872060c99504e203042c185851506278420f8a1f130e0c344c740c1812613544ca81a30182261c8a889d12412277c601896d060a279a0d1c27113c216c42108a828183138c21a899502fe008400c844f08a6068c2d88439088e23fc4a386a70ac6257c09681e3140e153c45e8857115a210c27884e30fea113c4dd8a5f040e05645c180c090af138c3fa827110ae26ec52f82071f3a442c55683f1177d215e010801909e1111e01080190406223c096844709e3300c04193c31715111e21a84e3089e114c1388559140e22f42988847112a16dc2238451108a41c484190652082259c4dd8a5f08fa13c41e4820702b2496c42b926904ba013c175861d032d223e423889509c610d42db8271088e113c22884530ab214c45038547117a1f94269884520e2420c832904112ce26ec52f847d09e20f241039269025e215c12e861d00aa496c1758196887310e44ca46a78b62138c3fa8435132a1ff42278453128e078c503854f0a8e22f439587df0ea61bf49b344398b6208343fe820303ea07c421a84e304e2113c2298559140e151c45e87df208210840e783570f89080e2a781e389c609c42298845210613bc5548c031d464f0c69041a38126265413884530346153c4f184ef0b7a420a0d1c02b003204ac2de8ba8812726543fe8271004e00642278451238a024c91685c9130e07ac10880c5099a080c0d189e113be25b42c2847b09b2428a0d1d22d04e216340d1898f154e02cc26c8f4c8347261c1fa858d09c617c42ef85ed0bce068c0f189bf111e26ea0f1c7f503c5080e27187f504e200ac010802700322a544ee87f70b120fd40f1c39f1d69024e8e289950ffa138c2c180930d4e270c54f89dd18062a4451e86ab01aa080c4c381e303421b5a101c17f0ef216dc214802b0042009c00c844f08a61fd410183f508722a64503854f14ba508c3fb49c38126160c8e289951386293c4e88c03147e158c47f885113b2261c8f88a089387024c2c191c5132a10a4271845113d2279c5f78c0313be1aac82687f51386261a4f4c6a70b06265427189d9130e0fd45448c03034610e44f48aa888731fd40bf87790b6e10a4396895f11fe229c44f891705d20f520d1c98707ea080c27187f502fe113c2298a070a9e29a421c88af109e229c0d18563021a26ea4f4c4d7241127668e28451138750744e149c78a8a1d12353c0930b0626541388ab5152a300c5538a45241213644c7409384e2024c5228305131d024e27187f30b0647144ca87790b6e10a4227845108a6024c4ee8bef0d4e245c82688a713be257c14089e28d4f113c22886a10d4e132c4ef4093a38a26542718451215e261ca0e8093138744a40f1c7bf22a5024e3f9858302fe1de42db8429005600840138019089e11442298c41147a26c4453895f03c62a640498a0705021fdc52e8a9103fe53624d8c7f3089e114c62089170e5a1cbc5fa8a9893471a9c82649958796009c2f6801914460af44ca80c7153a02d478a82a51495266e277948a9327113c229872d0e5e319a271c4e315452456227845108a63e3c7c884b11f19169e2a7812a89c7138c6018aaf04e22ae42d3891517c22b342de8844922b09c455c85a71336009c00c89e9018a02cc2de94708b4f138c6018aaf13361364013801908a241b423d8acd17c227a4062895889c7009c00c8ad10b4e2a8c48a8ad5238a27a44cd80c509c625660598f3e922b1e3c2d48aa315a219f42d3899b09c641fa447c45108a642922d3c271157217c42ef93c3111e)) (q (ReplayFast.packedGroup 6 0x24c228845314de03e454e41e383c642d2100c0c104e22a52087c0c104e22a54060809308a2114c08780c109c6080426a85f10bbe09c439480c1089e1144229917521120c3c2778a9105022a62187c0c1153908063808aa483c70304049845108a6043e07c8a6e8183024c2288453021e080426a8c05018203e426b8a708183030408782010be2177c13881e30e52135460284e3061e114483b870109ae2ac2187c1e304e2030408782010be2177c39484d5180a138c2f68499061e1c0434e909483c708040f1845106e6104c77f4373889e11441b9905f08a641bc10084d5238a078c06082710be200ac00c930520ee14547bf812b02d611bc7694373840213548e28c0103c6043c60280c104e217c40158019089e1144229849b08263bfc79d8f41260a12c47a48aab0a2a13bc77d85a71551078e0f1820109aa009c00c845122ca47140628f42840308040f1845106e616f4838437388a241b2100c0c10126138c13885f10bbe114422981e3040203e4600872906e629ea100c1e3021e300c06084e304e217c42ef82010e520c3c1b9c70125dd0c3e567847b15610806049810f18060c3c10085b108260f5423d89e506e6288a209c5b128390f560878c030b62277c50e8373816e16f479f430f94ee11ec5384201882e009c00c810f04e2030410080c50f02201c60187c5177e0c3c23d824513150c3e01385ed05720c3a100c4191471078e08780c1012609c42c185850b2608045df8be914ee10644f2410f87aa114c2288093021e29e407c80c109c609c42f885df06e63a8c0f191c50e522b4c380908883c7114c2288093021e29e407c837301822b1c2c285bd03c50dce0878413155a03042298451012629e407c8ac70b0a008400c844f0a9e0a049e1808306e5104e087845308a2024c53c80f9158e030423d84510ac621121eac0c1021e114c228809314f203e45638271089e0f54556847b08263a8c55f8457212d104e4f3802b0032153c095874b13890f56087845308a2024c53c80f9018209c44f380270032114c0628999016651c41ea8ea31e810f56227845108a616f41404201840216441ea89ea861f030432b8be913ca164c3c08e7122de079c187898709c6114419f8ef114ca0e4c85d8f28861f1ffc8be833f0f89080e0b68362821f030427182710be2177c101810f0e5216a4209882e85df1f7c3e24203821e16a41778203130e0c3c2f885df04e21ca406084e3145a104e380867d2129080e060809309c6009c00c880b22a611141f8838d040629ec86180ca840719f436e9236821f024c0878a3505f22842087c781021e080a155d08b1e8a127c83942038ffa177c01385ed0032114434c87c7049216c4065410f8bbe17b422884190d323292060c2ab04e2030455d809314e6261c2099152818309c40498a7309b2043c4f080c1041a080c1558987082247e2155c271170a263a101c9e10f1e16a417781c90406287c200905a840727843c782ef0392315a087c78f19710306138809314e6278420a8a82812709c4087820305561364101810f055609c406084e30fda024c2ef80270bda006422884390d3a031c4ae443993c2177c2f684510872072434e8248887327845f08ab30b161ddc21c91cf11ee253455b8c56887327845f08ab308f6317c601843889b31a0c50f4443a12a41dc2508f488557138c049810f0406110c6568be10be2164438085df04e21ca426c82ab130e423c40585df0bda11442de855d0d3a44a22aec1c9235513662c88701089e1144229872d0e5e298c84785bd22ea0a0452f42ab8b221c043f684352972254c4a09429072622f4532854f0556298a221c203021e164427187010be2177c13880930e52423c2ae8443089e114c5038203021e164427187010fda1ddc06085f10bbe09c4049872908522f844f185b909b2244c350844f08a216f4265917513bd157622184e301822f845f7444386da080c087859109c61c042f885df04e2024c394845108861cb44c9908f20ee11ec2de8a5f2102300c24c85a92129110e101810f0b22138c38085f10bbe09c40498729211e113c2298a07021e138c38082030be2177c13880930e5216d422182ef039241742df83f7130e0e9c9ce4443942a16443f687770852300c2218aab157a136448986ab1495136638087ed0eee24f44a6925d29721e7c1c6898707e24552221c5910e021fb421482ab155241343558a488557114c27790888407138c08787ed0eee17c42ef827101261ca4214844f08a6080c5f08a95153a1c042db85870886281c54c872d21560aac47d88f7114e16f42df8941129a26c448b87510f362a7c35086330cf21b42221c271152a043c10184e317c22a7452e872f02fe2a642a785870b6e1fb43bb842918b20e64a14893d127e244c49a8c412972157454f4203818227720bfc99b03b60aaa087c093154a024c227845302fe281c56185b9018227ac08784e3105e09c455d842908a20f542b78acf12be13bc47d88a711de49dc4e4820308862b4c3f984d9122e2ac435085bd099515be04980c117c227aa1eac58317362e620bfc0c1012627ac1388abb17c22a945cc8093018227ac5f08acf09c610a41388abb021e29ac1ea8ab1154a11ec0bf83f1105e114426c8ad3177e158e2de871089b310a43f989a287ab16dc4178c0314ae2b4c1ea87f30faa) (q (ReplayFast.packedGroup 6 0x204c1de836687630f1c168c6fd044608745288701148201e44d5812507760d9a03cc0790b2e28ea03cc1ff14a21fb41b98a330eee05ec111821d00f227c41dc8367021628146188683147501e60ff8a510fda0dcc5198223043a087c1d08a0505a201e4517838b074e291c1b38131241d01e61b98a3314a21fb40ff8a0505a20e8403c920a85a31ddc0bd883f10822264425893523da069416887a082a707fc0a98ca086e7088c110840f07ce079c5f583e8862708342d781cc861f115c3e841578e5e04bc42188911282055ca0a8753021649c2183c53b237d0a061f583e70ce64e1a138c7570ebe1faa0f1c0a123a905f6027861d04d21b920b2d2f302ca016402b90f881831b1436694ae812724bc01d90e68057181434a40279d8e11c482c40198032009c6258978804f006417c831112f9008623890388033009c2f682b9012605f41e080c10042113c81c802b2086006423892f31d850066049817d0782030480181e30042179c12d8fe5089e40e4015904308e23b0c13882e70042024c00c8a450aaa020a138c093078203048018fe508a6200c14d82e706b6282416090348057024c0be864d04e2024c0be83c10182114c81f87610c9a143c4018557012600ac00c812b0a9a2f8475142718aa22ad20bec1e304e205f414080210bce09644bf830f060e25e2187c0c10126261c4be83c7047a46241de8eaa850305f4140809306260ef44c3428184e20064010808501823b0a0bec27103c628044fa89710182024c0be89a5040a153460189fd13f62b2a138c0930aae09c20f1c093075a078a138c28104e22692140c07900ea25c2138c07712d1078e5a680930e72261c0f18271144e193409683b306920ec415142718126261c402827083c7024c4c3880503c609c68ce81df0241078e049898704e2078c1d942718126193452782f71331078e4c3809303c6201439c897683c705f42d941a38e62266a060c0c1012617c42ef85ed0bce068c4c383c712d226b417b89a88347024c06081a3061a155c4b441a38182024c2f885df0bda179c2ab89a882fb155c049412d900219343b740cf8ff245fa060c1490042177c2f38019010603048ce919f019e0e6c1ca8987025a1944393412d871a024c400912f03d204844bf82fd1461033e4b889f305ee27ba060c0cf025a009c06085ed057a0e3404987670c9a177c2f6817d1512345ca1386970f9d05f6049864d051204840f4926f151104b604980cf0e72008400c814901060e34151812d169a1dbc4028986825b024c3af835b169a10fc4c340f98fc21f12067c027018217b415e8021071a17c401585e7066e096c067898701f204b44c1897d12f20a947ff836f1fb904b61c680c1019e261c07c80930042179c12d802b0be20cdc00c81490106009c09694a100ea274406181a3141104b61c680c1019e261c07c80210bce096c01585f1066e00640a4808300ea009c2f682bd02fa04b20d1c0b11cea0dbc73c417d85ce3aba096ceb906de3a9a07cc021004e17b415e80190292020c52c84b312fe28c407c89d50186283415280b11ced03e62ef85ed17e2082c53593ad141a1a5c53382a50cfe3af2067c39101f103060608391019e03e64bf83011461033e0f180c1019e0e340498b8103ea10d44c58bcb1511033e195838d01261ce44548b8103de03040678551089e114c503812d02fa12bc0f7845308a203e40a4802b003209c409585b5174d05f601385ed03462782096c12d08a6114407c8a15040e109c140817d10a623bc1b9858f061d0dce5618abb09de4482187c207084e04b40be885511f2206c4248403127646dc54a42818056052400c81950256114c22880f90796113c1b98ab3021a115c7be4271804e17b40d141e383c603041c8827106023252138c09308a6114407c81490042006422785510602292c52284ef010601d422b8ee283c703041c68093004e113c2288b81065607bc0fa827103c6134a138c301147d068e20a82b907cd033e0608391071a068c13880cf0126009c2f6844f08a203440698a3f17020cac1404271819e09c45e5897d01aa262a138c1a3019e0e3404980270bda113c228897d17020cac138828183de134c3f091ca84e303541818aac83c71f845e083ee834728c4068897e82431ce41c4410f88224e72060c38d130e103c6228093818200ac01080270032068c2a787f7089e114c0d18a07021e03042718271012616c454a830f14ba262444d89dd0b6e10ac097839918c2043409040938346153c01080190106078c08780c1012609c40158a6f152a2624100807502560a045e3810d1d210a06015801902562f9a0f1c1a30a9e043c060809304e229bc54a830f03c608044ee85890d4d08063c087fd083216c4917820d030a1f141a581ce83c7068c2a7810f0182113c2288453238a0a041ea8a9083470304227845303462a640f182011522115c84d84dd13110f5606089dd04e22a540158021004e00643fb812b021a2452100c1a30182078c6018a9f1312138c229863709ca4f0c85441a38182068c10081e3818209c40f18a9484030304100845715310806257810f018209c422784530b7a427c54a830f0b12111a087c0c1154a043c1008587061d0dce228845314e9043e10084e30e0217c42ef82710e52362c27182010e02043c2f885df04e21ca4840430f8182) (ReplayFast.packedGroup 6 0x87410f8017251e0ee404182988dff22bc46a8c6283b7076c4ba46e5877e020a36ec3a906cd1b4603293b48d5312cc0e646a78bc20732342c0ab0cea0ae233fd2db092619c43e346378412324c0e540018002002408b431d85860c749e744f981e613e2313c0430c4d07663fa80dd07261cbc0ec4627813a22aa2fac7e50fb61dba187c44f12b6193a075c0d3026201d418780ea8be3189ca4141a388421dfc3fe8b8706e105fe0bf81a28033006456445ef80322dea2f6c0190f05179e00c868484cf0064133418b8032062a25ac0190969038e00c80e28bc3006490645df803251322e6c01928a516ce00c949c8b530064a5145a78032502a2cac0191485162600c90cc8b0f00647b545838032325a2b7c01927dd15ae00c87208ac7006456f455d80324e922aac0192789139600c93bc89c70064936411d8032047226cc019218d12ce00c921c896300648d244af80322f12229c0190ed108e600c823888a30064867413f803204fa016c0190059113e00c85f4888f18dc942443fa1ca1e4c414882d125a24ac38485d51d1910e687f868b20ee1e4c838442b883a28aa213c223043e0eb4629441981e21b8499844138fc21b621f3c1f30fd502de20280b687ab162c49d43d3820622c21e3c039113909ee2fe827a876704f42b543b189d23c7a1b9c96f00510abe35982ae810f021c72741a7810e38f205bc0b7034d0c8e21a8a8c86430e7c7d342d18b7249e2164c39f2855089e37692fc841f086489541df873227b20abc391252103763fa9474804b00a4113802503be03740ab82f522a20b22012c1df01ba055c11f815701ba17bc01284910b56083c014821f0442285c50d8a2108f640241738fea85532584790423d83a242e44ae420f847a0aa4107822703be0b260ab80dd005200942f791c509d229f426a849114fe16ac54391ff241223442c288ef150215442a98549151626cca328a84847f13a48e2423d841e089c4c283f312e9089e111822102ae39c44c0820f055229b20efc0dd02ae45440ef420f82ae454406e41df841e089c11e81df003e087410f80171e4d08f64fc801f043a087c00b878d271e1c9a113c029060600a41808996841f088c0ab821d0b9a1c6c3b6836283bf0374111821d02460b2206ec1df041e03744e641df844608840ab8e71041e089c0ef89da844f083c4b582230442055c73889d70052087c8aa86ff22e20ee4a3989d3134208f44e5420f841e088c11081571ce2009400b915312ea089c11f420fa2a6083a154c30100510a9610885c8841f00a4180820e84871ff48f9420f844608840ab8e7114da009400b80c3041e284a11ec23d00e6090c1e68ea8848700a410f8221047a01cc75340dda2d60372107c3f901b9076e01482f505ee26120abc02902ae083c15281db0442192c121900a841f083c0ab915300520bd45364243844208740ab81db00520a9416b8fa2841f083c111822107ce06148b5420f83b603740ab41db841e055c8a982230442100420281db18a2276a107c1570052454c17a8a8e82af454c111822105a228ac0ab820f08060f9c0c289cc82af090c51582d1055217cc2f085ef0bd2055c1df89a882af0ea450583c114520e343f8821d040e055c4a7424385a20aa40149353048619341818a2484870c8c4d38a2b05a2088c10e8a29073e0c841b083630806090c09489cc86470aa410f821d0532088c0b58360864300a410f82211df1055e0ab88ac85a3454c50942c9877e0d82154d15314264f54014420f841e284a153c49d1db108fe06180dc845308740128221002e2ffa113c98513020fd44b5420f87ee283a0efc1df139a0fd450741df87e60ffc4eb41db94262a3c1fd8a6c82ff076c4af41538e6205fa014ca05005228dc186897a81bb087411080dd1e060b0c7d140dd857e0b5478940818efe1f1203cc54108d100a6502802924d627c2014c20f1356077c51782d101ba0dcc519896500520874110839500f2020411394a102a60f5416485511f25054e0ef8a2f041e26ac1ca82292942273c20e8a55025e0dcc519821f06ba1c7c520810d0b2a3d9c1318152845352844e7820f1356037410e8fbb06ba1c7c7ae810d148102061de807984ba083c4d582d1003e087400b8079045202044bd422980f20b4410f8221057e097c7ed42278446087410f82211f62408480082271fc501e60ef8a2f041e26ac1ca821d004a088400b841b00f20d443f74079841e26ac168841d0836295403c89ce83bf0e9c111821f070a0e0c3ec81de841f088c10f820f15f228ba107c3c7077608fc4e78373146645c452a877714a2083c9d68a4d0fe60b4406e821d0bc217bc10f8a050d2e19fc3ce894d11320f4c1148f9f06de3ee2114c2d114a2083c1dd93ad149a1fcc06e8373146645c452a8777140a19fc3ce894d113208a411fc223043a048c20d8360845328141b98a33139e0afc8f6422785520a9c19183210452089c11f40dd81ba0b461b98a33140a0fec1fc8a5522a2273a040c08100e63a6a06ec0dd139e1bf4111821d2942106c528836902522904380915114a9037637e8223043a0b4452a83b1135610741b18369071a0ee41d3810b145e04bc4f889ab06e628cc00f801712f602040398e0701b90ec6168917114a90b460ca82d107620ecc2a88a4087ab088c10e836687671bf4111821d0a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c40081550d822d1219ac071066a1984038833505b30b0416c8f14866b0acc95788bc856701c43a480710e9a198490380a70e9a0b4c903866b056e0acc013862f05420ee419a8b628e9b01c416082d91e2a481c05382f916c60cd416947499326257a330cf2f0586401a19ac237066a47a433582a10d3a0cec9a742eb8fba1fa4369407185d601c432bc2d3046a4f8c4bb42eb85a608d417585638192031c04e809b27ca08240b0832780a607ea175c22516c601c41698235004e500c36280c9018e006c04e80530502321490c8c9b0c5e4c041508b61275d0a0610680c8844b0c9c064419780362652038c2d3046a08dc01282f916c601c44a6894703ca296c13387d727c6492a038c2d313020be45b180af046a491c36286cd0192031c9a0809d013601c414893e5024608242b187ef032e07943dc8365042f089447441e592f225fc17a83f31669065e1f68657260101c61698235018e023417c9437248e0a04160825d05420d4c1aa833b07820efc4b88b4508f238bc7ee901b1ffe38ac75d90171eda403c10b8619009a17ec3a6874901e21b8403880750296053c225819710320bd417682eb10b22d4433081e493030be45b189810da90be61dc82f893030b041698237004a491ca03829105f22d8c8018229086e068436c87d70ff6251c925898092b746a408c458384520684a4a428185b60b4c11a8237050a0a1c4ad82f916c61b544c192e1131a46fc0338c890e86160c14086d30fae19da4c1d091280a3b72359d067050a08dc97091bf2986019c87987430b061acca75832d0add256e11d840705a60a1c14282c1046a08dc0129247286e0be45b194c525c246fc31794c300ce256c87986b103d62594366898285f30c9c68b882305f1265611d8407046e265457a87eb132f1a743bd844e932b08ec203856f04b60e04642499385b60b647a3498f900e1b4a4c5c02705820b6478b498990020dcc4c3c5a90edd26160af816703f5009e013904e9307133ca619066930325e44bfcb5107f62d9a4bec7c50fbe18c411c497b95ea2d8434e4979861a0bdc68d83fb1a590ace159876885f30be44bc82f71a6e1014614497995fa10145c74977a00e0b1482d43ed87da1e243b4496b92d63cc24bac0a9259525c673887cb0ffd25be3a28af492db17d4946496b81ca038476549698c5a2fda4b0c7fb0da60e940d084af0e1a17d24a6c0250ff616543694335a40e19ac15b801b014e1a7419a8691240e0adc00d80a7222651ac316825a928f251c18682f71a5a10146134947929a251a360c2db05b21b0248ac96105b60b6479548af915e3cd234bc9150d2d259e56e839f07320bdc68a49658476101c379837d11ef2bd4227431191ee0c3417b8d1e85f30c4417c8aef080a2d1a4b0cf2305ba40da4afd05b05ba3cba4adc743028a32142714769804a08dc3b4495583e207ac0e749538fbe1f5c3b7494f837e06cc0fd494d88022b924a3caf3080a2d9a4a0d4af0de60da249fc60b18d924ee305889f0d3924d6104891a913f1a4c3fd80c10f4a227a48ac5a908a523fe3d794ae89b3009426c42d385a623fc48a82db1f9d24be2ec85e30bca0064550492b8a86119247fc2d31256491c47f492b85a6245416c8f04922b0b4c7de48ff9f7a0b047d248f796b20bd459c43338d86481c33591e9014e0cca169c8f705ae0b4c82d82bf05a6491c80348fba6024f8247bc2d305aa3cba45ed2070146029c44e48b182c22cca457c74f1e710a069c3809f0bc60a0415a4805900a529226cc4d907d922b6333887091571814988864e91530dcc2fa48a7990a031a44fd187089d0cd601287e1074a12bc19a8d80913b26e49f2816103f50cce01286430c0a1b248fe844e85030094016825b03120ccc140489b8bc207ea44cc0fb005922565d68bab176a14645dc4891a72a4a22447cb21163a0e4c5974857831615f242ac7ad279115e62f6857890a31f643f286d6909f0074084813515d1212e01b883b10564f72090c12100b204e4041412182420e24310864e908f1f8c2bf484583ba2104a2048438c064f62420c8070dad20be404948c876f47341db86210ca512562bb8671092915d62ba83e687cb0f9415e482d8bda15fa40fcf011f6a066c7ae481d831a0624016481387220e7c6a347ff846e1a7209ec13d02111fde0f591de8fdf10cc86b47d58756366a3e8c7eb0da2507a3e7c1ab03f51e867c28f830a223e2a3cfc491091e19c42be46eb8e521e7c37486eb0d8e1b3c3f5479fa4ca1ca23cec60104591e6e37893fc8f1b1fec326871b019e1f7c39a85b30f851e0e36884668ef318744874769903a113a10cc08f043201343b4477180460af23b4c87b12911d9e31286508ebf180c9b8475385ee348a3a5c03d018e1cc600d80848e4317ac2ee86988e3f10840e7471d80224cf2388c50b0dda1dec3e2420788621ff43c085f081d708140754157840e055c5a7812f047618cc7d682c88e1f4d545ca83f7172d063e1a8818e88571cc4a45415586b605521b9c71d0e1e113a114c81f0c9a323425741db840e1fd4a284029937a022200fc6e10bfe1e5432f8709126221cc4418a92802f009400b801f133a10740ed401f802e00a417b8301004a10ac509401786e600a400f830505ee0c0451280171425007e012801f0836076a00fc78f12ea192c1144017803e) (ReplayFast.packedGroup 6 0x4a9420a80c8922b0ccc78548e78fde1d12458cc8f24f5215630294b50ca6215434e478987de1e143c440cb82be032a312c62529991ede57a869885af1814a5293150f6e1eb4a4042bfa85a0afc16b9018858b0b14822473b87060e1422887df100a028433b443188621fac325d11f13290f6e3ef873a832f201c2ab81a10db106260cb818916a90bd605793e505ea4e4c04a42f5807a506c9f29434831301c40cb8189007a506c06393e501360b0e02988b08313259c0c487fb002e065c03882c305d62584369834d07b63a52161c19700e2192c0cb896703121a4c34880710f761fec00b8291083a105c8f48987168a0bd416147538ff6138c3f542c3a02e0b0c7a2418992ce065c038818905d61d4c785898f07b71ab48608bc129520f6c44e475392ce06240cb807105220d6c4b6837a85eb251c3a782f48313065c0c480710c9726ac1ee8583a40e0b6c33594a9113906260c489670c1a005c2c1418992ce45840cb807106820a1c148864b0ea601f40b783590082005c0c484230bc2239a3a9c19727ca00a49038059128e0e0c0c6464b832e259c3668071068218341ac835b050e0a4400b812d18a653442d4866b0aae065c4b3812d05ea251c3998029003a16f42a8917b0ea6266c186864a8ea71d4c28b87a08ea7464448a464b8ea6266a0c4d3010c9618349768999031126ae95782d585aa0afc71142d59c420b54707499fa34e1dbc39c825a92cf51041d28444917f103c15a43338ce60cca39dc67710091ace960852e88771e2ca1943a58772510217ad01b05863d22114c2f51679063623c8967168906261a083ef031a06242b740cb990a032a0cbc9c9032e005c0388229087620042f786d3074a0d3435689888117022c04f8415056908a64e481970daa10ec40086d30d5a1acc5d08229283d1ace4e481970daa53045e088bf0036507a21dc9c9032e0dee0d0898e8453004400d82b91a0d065e0388197190210740cb8c81196a08a219ac01b066908a60cb8c8100e250f40cb89c919022024217837b225e082c98080c9045218347cd92ed0d3a00444d5807915e908a60cb8c81139220241bd912f04160324114437b80e2065c64089c9101206841bd834d23f603241ee437ba60210ec21782db0cd64bb4a54833306f617740fd89c70fd508a66458071081e47a478682290e9e3c421bdc2db29520ccc0fd837b0fd519860d88c8525ea1842271c5f108d21cec25843dd8cc2267a199c3dd056d0b76378917a855f2d7478c8b3684530ccc15f82d51e35065e0cb8017139201c44e5823b080e1acc1a6860d04521fec3d68691230e26240d087eb100a26f2114c6b30c1a01c44e5823b080e065c4e482290d9a1ffc9768af51356486c16e92e084531acc11a860d00e20d344e589b5032e005c4e4822903421b643ec87ff25da0abc4d5446b87de108a157c06725c2138c87982af08d51ace151807113960ea497089bb032f01c49c889cf06b60d340cb85f50341065e03889c92722273c02289cb002e1acc36680c926824c0406381bd032d273e03880c9260206f40d889cb054608ec1d484072999273645e8afb08cd272e9b4829c88271f5c20949c996c649ac5a149c5a81e3c2a4e1c6d108d126fe031825285bb087403889b5075208dc150838721e60934127880508d2268416e82c30cd653124dec9bd00e2105c1a682a125c2268416e82c323d253124dec29d25c226eea2d82d5134126e68c394cc93673db41628f88936331fc16b8e96935b4b7c0f594a90bc653324d5d4c5058626824d4c6910ff61a4c3d689a7900a1faa4d2c3ad06e61dba16ec2dd1341268e064841b00e122fe92488bf05ba11c474382d71e0d0b7616e898284b3461c12c49a19e763d142388e7e933f51fc7d2499d9f96145c7e8499b96ba2b8c1c88b4a9333199c4cac785089d264e900873f089d26062a4874492ff11c4831906b0a2241924bccb5d16fa0e4c5a542f98b8a16f42a482f892ef1bc429747898f12113a3a4c5e30e9125c602293e292bf3d243a78f449027204c1cc8d3a929b3ddc8208517208d251e79282c32005245677e82c31edd22f62f8846690b33e1c74784711ef920163a0873d089d062e2f6818b0afd1dae6068f5a8ebb17ac19b474d8ce21faa3a4c5eb0e891b0628b908c8d130dcc33382708cc30afc16a8f148caf19ac22743358046051a199cfa905863c2217cc1fb0ab21a240a381010a5d0b6e1ed80a726f90b662a2814685a71eb43db87ea83cb1d743b587ea80e30b4c03881e505b218248a0913d0026331c5e082b9056a19cca5a84310db50b660f2807105b232042208823077a0682042c01d010907961698071235e3e6c00981e485b301c417f4225a0a63b1c237904e83cb481c16c866082ab0794a52407180e205544af807113260556038865700e208940aa42c18bbe1f1a112c2d3046a4f8a0aac2c105b64062038c07102aa0894199866100e20894199815505b1089603894411a2e3d8c98a880483cb22b434b415585a601c41498289046a07940aa86c30d96208c9239007018e0c44a758fe920a60b9c27084d7167507961698071052608d40aa86cb1046190c92380c9018e02741f691c503c90556112944080e301c419a815512bd0ace05180da82ab0b4c159829100e20cd448a8237004a0be45b1894d128e07940c28a5b04ce)) (q (ReplayFast.packedGroup 6 0x321a398c0130e6127261d583628f830bc499787c0892f125c40948b19162194a4e3d3470d0d27162899088937b40f42519044894b41042528f2487d320043b7433186620fa24ddc49f1da526d604a894093671acc1b449b18bd619cc20887ea8af31bc42bc4229895e08a24d7d08f23221e824d5c10116a512c634987fb096208e490043118ff608ec203821f0621264e4c987ea8eb717343ad45ef900217ba28cccc9197633f467985191a110e6e403839a92ef25dc5d849a384e63a641348f9484e7097c13a82731d55266e031825693334c04369499590020e6e03881dd0db10e3e1cd838f175926161fa8cd892f31f843e34977977a0fdc5d7496d9836100c68549678a2a41524b0c7a50d390e5e1cb8ce7071e33221d0ced70f823afa1cec39d19ce0e6c5dd439d873a0e845d845b398de2e7c1c88c6a819f16cc39a80ce91531ab435788a8928f08ec12a892b880e461a410d3c11041239e1c590df140d22fe2f185eb0e8a447a423c5f11385208686f927b08c5204e83d91651e851dae01281d103a600fc2f0475583e6211a228c1ef015a11421ffc3f307fe30d21f1c60b0e51040e1f18103066d1cfe342935726bd1b8e3718f048033200454b80190c161dba24bc4a5092e3cf21efc3df0846061c8ab451989ae146239dd4af0e511a0e39f86308b0315fc2c0851f22f504f6196813c8cef00d493f4583a07a3b0c239904287df108c19583ee88f317642f2872887bb108c19c843a856f19cc15b432186420f7461983fb18910dce40085ef25061b4c3b786ad06e511ae368892b03f5105e2509050882318843a243dd87e6100461e43338e1e2e72190c3ff080a0fe46b04311849e0b6216dc6f706c50b6634886930472269a0c4c23b080e096c57d8b3e82a74bac0a989af17ad054e40992e880e301c44e4408b990a4e4a038c2db05b201c40a98189085e022c364876d10a90b6e0a983b905b311140a942d5825e4b1c93442af877e0d9a0a9c2af011601c40a982d506b226ac045807106b20abc1ee82db0cd652a44c242d582a60abc045818900e20b6495782d5069a4a5c15f42d982a60624045807105b217ac36486cb0c0a084499b85c885eb181434e42d985b206246408643055e022c3648605002e113c57a83dd0312320432181530c9a01c41a6929719261fdc17a42f795b6108a17ac2110a9e239a16cc15303123204321808b0d861b24302801700e2160c16d866b240e47a4a54844f003610c40b8873d04b60a6420b87fe858b4bbc8e08f80831b3e5c237906b1efa1454831415383120abc045860500e2054c1ac83dd23d2105c976415380a632040c4864d01161b0c36486cb002e01c40c682c5048215648f58152858b17ac302933682a7054c900418d858a32040c4864d0c860abc04586c90d96181400b80710962113c18886670cd22bd417a834d0512340c16c818d0682452c1c142f5855e0f7216cc2c51902062432682af01161b2c0388d03031a1d0c2ac91830a52108c19583ef06ce07bc1448382858b32040c4864d0c86022c36186c90c0a005c03892af05b619ac90391e929520ccc227801b004610c4a5786f124021cf42ac814703f61704297426d82d609b2157c18901161b2c364807127fe17240de80c883af154c394408b83ae022c0c48c810eda11120ebc08b19020abc03889c50312022c6408071296a075a157c2c503121db415742c58312022c32a944301163202157c08b05fe320440494088117022c4b34241a95e25da045c1890116090494b8f0b0d0a0abc038928f27ca22fa120c08b04824a3c1628f0b0d0a0aba162c1890482022c32681a100e20d341ac8c93058a08240e688070b7a1b5a162c24100e206241a68359057e324c947808b0c9a06843218017100e08442a786d702a61faca3484e90b7a1d1418885eb0de209242be848c8483022c0c4864d034201c412082c51e160ccc3428807041a0924188842f24a210443f582b51022006c01182d8858b090404581890c9a0684038834d06b20b84403820d0dae0c4427485bd049244e40e642418482022c785868522c20abe1248310848301c41a6844503121934045828900e20d340d08017132a1b3c0a984e90b7a0c44124868f128e06341a0835b0706443c0f7846a8117022c03881890482058406481c3037a00f494b80af012a229a120d29705e908a633b844e8117268c0458241031202bc0388229080e025411d826d82da0a62114c0c9037a070c0d8896d077e1fda0a9c6490c861f7c2ef84310845022e120814903122664367864d03421924321801700e20d341ad8289008a0d641a087f719262e9404582bf0422153c2a985bd0192031c0ca84150842028441689b30f3608a418682f71a3634546918d251a5a054c693422980e20d041a6826d2006253411482ae84db25e47cb8ff1006609b46ad92ad10410afe0f681f702e909060c489990d9e13543268b45015e1924321807108f20b144b089b100ea13a42de80c90622070c3b5809502a2090447e82be8483032405781a1031218cc03883f10fd61cac1908b5b048210845b34241831218cc03883f106421fb43418755048225145af88cb0a9212b45ae42c5831219340d08649002e01c41a68289008a0d04045873b031a0b148014999831219344cac1a1108125b63f781710c4b189414c496180e2) (ReplayFast.packedGroup 6 0x1e7406e818b192618244e581d906822e9403881a105da1b2417b87bf05490bde00b842325da1e22176d4550dae1fec17682f683b318cc2f384330c861e7406e818b057e324c4e581d907da0ff6108946887db01c444780e5086e304c67483fd199a0fb43b4866b0b2903964b580e501d239f22cac3ed05db1a14894848683b31fec0d386c3142627520d3c7fb0b2a1b5a06ec18b1396069c4fd886d041204e4929863708420fc40388b1b16422cbc58e8b1f166210b43fa872f01ba07643bb893d05da244a436c9fb0316324c4e5886d07e20d045d2807116422cbc57693f3163921b64fd807103422c84576903508060fd45988b1f0ff60fb43b4866b0dad21163fd81da8f3b062c49a86c910da179c49a86090866062c422879c926b062c4e5839890db4ffc1524845824603223cec6c90d86190c00b8c930fee0afc509844f01922bd409c8935082110ce219818a8e1f20148e645e783160a64219c9cb19010e4e6618d050726337a218c2bf1426268a200d1fd08010e3e345910d0f390bce39c8071071d0b6666d8bb3182a33d467682f319e50b062a089dc842f118c23285e310d9062e0c5844503930a84640418b8392062c38786430c9a111430286c30d96201c00b80710a6e285c219941305b21a749c48a230cd201d42ae8e9f1da907260c5870f0532190c32686050d861b2c4038017039227ec0388b23094a340c33482f50b5a156471c85e712f5072630286c30d96201c05780c926820b044b89183238a47ac0e481c50bd623642ac843106ca504c10b40d982b611a400d80d90d7e133a387c44519010b0606491c505e9062e222818b0c9a32020edc0170581062e0ed818b088a1564a098a1e873301c442243919a9a0e446c6430d87320e7c69e41db83b60c343878a210e1e011406385bd01422832186c299061a2884a0b430d900e0324186924d21b628220edc18b088a18cc2ac941300e2336c5918bb319e6330403a81da944b01c466b4a1d8bbe443a2b8c53d0ae10c4e0708ed8861b13a4a5a85bd226e28320c5ca1d09d21114640829903160c345108a250b5e08344ae913906260d6492c4a2589d201c429b8a172826288c5128301073e32ea512cce119ba28440754a2380e25262510c5bd14150c3650e844509d213543198a2102a6504c511830d00ea01c46778cf3266a33aa186cbb3061a2f5a511cb6f16b20e7c5704a218a9201c46778b23176633cca368cea831728742228c810532190c32486c7100e005c06480450b5e15241068129018e006c04e809b0142062c0e7835b0a5e014c3cd4a1f80e214da280cc1519b62ecc679850119e9287640381dd0dad28062948a028abb133c2ae80d908d123c656c88f116410b6e16d8a0094371e6458c40b181620c8e1918c2b172e0e646234021a08600847614a19814a124a228c1f508a1285e5908b2f073e2b6250ac0a503f5284e37994af06c9284660980b31641283650690448863005c21887df2495283e295852906d51c3ea0b870f07f70114a1b43f387e62f7c1fd8bce941b410424e903a9417411482084a91e492826a0b913b0e1d28163788504940752bc46c4a0186c64c3c1b549ffa57608ba387d045281a40f2199c70f06662f7c1fa8bd492c730ec4b149fd808e3e6a1cbc3971d6118ee31d8d108713530c1c449a3889e104433643cf879e2c5a13fc9f303f509ce4d1827304fd27ee73d8ec48c574f242274389a826118c9e0862b071110068fa844e87e710041f98bd493bb1fac2f88744870b20141c2470b81fe0cda382c70b0b9e1c124e2c06323911296252903c8abb1574265496393f6357c1fe8d9c8f9b1f344ee8d8f07fa3572425c9c508d1204e0cd884a892f125c4b147cd93ba100c1fa8d66892f1f3484684a71e85114e24b84531025126e828905309363cba4fcc9f91e86067477d49fb9876311a4fcc19f03323e124e2d1590be11f560f787d48f531ea49e449af837a06c40fd43db8fca0f6a3d0c9af0f42145c4e249f79df63e242508f7e93eb19b424649f38aea26aa4ecc66d09251fe63fc876e8e9b27647c3466d8cda1d321cacd2b072910fe28b843e93e3159c28344539e7e127c8364259a9aa0962169c45305a600924f7c4330e722bd24f6d0bb1e4927ae2d7934893d31c944c9855893cf3fbc7f9849f1e1d27968a983c893c71fe43e249a78866269a2d9c45d25790e5647e87ea858b0b1483c851121010e3e1c785b280071e640cf8002871f0e3c65f83951761278601c803b1df5277e02e92a285774af422e82ba93bb30dc62e83f71885194630286510bc647424edcc7518fa2e7c63d8c6b0a3630224ecd0930a2e422a3dbc60b0f5e1eda4ebc92b089d24be7e28fcb093e3c1243fc1dd23ce32023eac1e903951e362f4892e8d570f043c641db873e076a075c4dd01d50f1635583c480a3112402844b5804a12d203dc27500f5125e26a8496834716c40d144478fe6111a3c2c07110fd15861cf85608def01c4955431b80e20c6a198c785066104e609c87d482071bdc08149d58d261a4400b844e925708ec495407b806a01ea0bec07102f91656012859493a7148496241dd80e2077227fc07109fd0e76038839c865f0cbc1b049d1958a2b9a4b6c96d19c10e761ce8ea4937b26f482049cfa6ae450a114c0170451272e404910885f70bec64c8b0f0602))) (q (q (ReplayFast.packedGroup 6 0xd4c19e869d0442199c3e58af500e207943e683a906f21d0c43a838b0e4e4fa4a088ec88f9b4c049c4822100e21a7457a91530e8a0b042a4853d0f9a0654047c9a1011e26b407087548f9b009c19983f50f9a1e8e03a8754864b2684155832501c225fc48a432593763b041928eec8ebf3fcc4a4901485731e5c3af42b585720ad433993f8828f1e8c814406580ca051a51fc7d510221f549274a3d8a921be251dc27f12d51dce29f877294734b24674448983323d1a02ac2e700aa1222125c61904951f0e3ed87e10f8528de2698577815215dc1f345c78b8e3cba312c6250545032e02180ca82ff10dc0bf4a35984a43aa519c23b080e51a464994cc8aef15dc24945f98bf2424c2ff90908bf317e42fd909486631f2c1984a318fba487a436d045208e1e4c82047a39d7e11cc81746b38d660d923aecc9b09a518ee9f58c0b0c750b7ea2d89a105be009a1ebc3d70eba1e8a1d5cb750672073c0c083ab066d1e6e34d931310d90cc6198844e887f17fc21f4749830642e43a489d88a1b1e6c742850c945f15cc2474495928e12544df4a2d99c60c0465b495992b23baa153cedd054e3b4a515cedd1da6128473f4a1580e253824efc0c9037e229a0bfcce1197e338c0bf8ccc936319a496e8490935b01c465943e18192010c1f049a580e2303c17e8c0881a3034406a8b2491ef25043a288f68a372c9c5768b1d16622cbc28d8ad88583199c1608af492cb182c39d44ff89fe31c2292c92b04b504262928108850709dc1418e88922716a41f447898f12422a35fc565217e39cc35f40ad926a02b234fcf3d1e2a3d0434f8f20913f244c2a34427884e2592135c691113d001e135800691331ff498446ab804a1aaa00fc2cf003d06ee35a81ba8ad3199c2b4465782e6277a2f7c1f1135917a62f485ee87fb0ea41fe449581521252111c22311310886110865685f3154417c44e38fb2138a49dc21f127519be33789b08033006436a49658e72269244fc21f113d1bae11189648d4b181c37542198062086233fc0a10cfd1a8e35186a5121d1c164968704922707bc0fa8912900b201450a4a2981f25322189c3131e85289e56c8b1d05aa2cba510c071181e0c1460f44b5841a12d20e4c1c91ff5285622883869413340459380731da5062e0c587ea8ee30ffc19a86be81031ff42d1808087ff0ffc50a86be876b0ed4a3444318fb210c23aac7711db1161e402858687eb459c5788b5707ea2bfa056c183015915e62f287550af1133626784cd0d6a11a2502c7fd04724c220dcc1b9035a44720b4c03f02d2020a4fdc0151e9519c63388fd10bf63f3213fc53f0a7a09fa410c173104127a63d289e890430f04044438b87162082341c5490d0513462689080939f2d946cc45258a4a4b124e5cf21093e409a4d9c54924691ebe3d287af2901268e13582831d6d1a0e4d991b90d0525ae2de87a0835f06bc2f3495984ee0a0c74e493583e207ac0e546f5814a4b2a268cedf08e6424a06bc4d101ae1afa07cc7db01f108ce435860304664a643af40ff81fe23a2341d36506d10bbe3ec82ee8377116c34141af837606bc0fd45698f561bd42b4491f8c422d8248acb5d16fe100c57b4913815a04fa447d08920ee40cc34f901a90db08e43e248038a7628123d4c9f920ad19c630185fd2125171e3389056811f2684a2d82f7298a023c30185c68f3b1bc48c0478ba05a4054841869f20e11e26842851121251dc676b85111dbd19c624f90508c6f466438845e7802244522cad3570b691626808902920da1a7c83c454b86d214bc4e789b288631f7c3f287e713250ffe334891e87fb0eac04443f799fe33741fb8cd087cb19c489b43e1836e229a1cbcedd095239fa1c9c017023722a408d42f79dbe41ac2389092814f029c1f2418b8ce60f843b888e881bb03742ab818a85db10bc64042bf9df609ce7ea8f48848b169c88741c987fe4dbc61f40dd81ba062c4e581c883ef12e401041d989821e0a0d3c7a90a3904ee960878b0df103760d3818b01ba272c36386cf1b3604e409181f7026a04ec0ec8071048a0e5c14c835b0aa616f416e83fc848b01c40d3818b01ba1b3c36381231b3604ec0ec842103ee04d44e5855305ba280c4018cb283b3366c09185bd17a5069e0ec81a70316272c122835906860a645d282ec848b01c406480dd03b2062c09281a7139616f415f8ba5068e09cc14c8b01181231d41228c70857f223c1c9848708623cbca3892b2842313a423141d981ba062c15f81a713961b2c36386cf0192076417b835b06822e942a782110aa616f40ba813505ba10ce3d08071072510c650880b329b50bde0c580dd0d9e1b2c4e581a70192076430482bf0d8e005c50982f70c8608d422780710a9e08442de946902ea076c21889b10b1110c615f8a13089e19b4218854b0a7a1bac1fec7a107250fb676380e11e5d0bde30483b705db01c41cb41d9857e0a64a5a81d905da181c1b387a31e160ff41cb42ed876e194c1cb891527910766038836b072e181c1db41a7831603744e586cb019216f45058a2481bb1e742f3818b13960374091834706b22e9403881a7111e039421b8c13090e13844ac41a793f640d45908aed08060fd45988b1f034e1a446b840dd8f3a10cc32185e70316272c31980dd03b204e4038888f090e1384a238f3e83b318cc2f384330c86) (ReplayFast.packedGroup 6 0x224c48b8777160e430c0c28b17298e105458283cf07d604cca334159962e1cb458487f1160610b43588b0d0d5e1a842dc92830312056448b838d079e1ddca2294e883131ac458686a10daa05a626a88f303c1056636a84d50dfe06a209dc62312ad03de01f909c81cb193432186c90d960094305822113aa1ca43b180e50c862754326860b0d96460c39440e5804a190c7b180c902760cfc14b833100e203dc59181c901c904ee326813b02af0a2414a80dc827703240388f63141e154c2a484530a0233ba07bc52908a5023e3b086a480cb150c0324085877251040088413152e201c0ee87ea8023014c00886cb0ca2004436583c1115501e600a80848023004403c803d0e3a1b943a540798022005c0b985c30b8a16f404489fb27ca0f0403c86a9030e023c21089eb03a61dac388855906ae0bbca10408f802205cc04483c1276e0ff400b808f01ee13a434d40f780f2005c008817313f64f942e285bd0d52061c04483b901ee16f49c489b30a16040e4b589ac81ef01e400b801102e627ec9f285c50b7a1aa40c3948503e202240c2937d07720f0412e93b7069e0cf40948559288201c433885bd0b8a170c362827f144a24bc11685c70d3e218c447878b093e24b406dc99120dd01e6008817301120ee4a20801102e602241e085bd0b86135400b86c509d201e4349869113d205cc9f2808907720f0414583fd00d60e3400b9207020625f41f8834f0f5a264c2ac852f09da01c450a8895198a4adc0ac82c9107e32fc67088eb085501e6008817301120f049db83fd002e01e4047c35106ae03da03cc4e9002205cc362938927ca4b2c90380db02e64edc338808907720f0412e89fb0b7a17142e1828b07fa28944978079011e156451d89ac811f1a0c1ee89b280f301c41168863125a2174434887310ce085403c817325e60d3c19e804b0bce023c28789e713964d8c80382b92035036e02b80da82074f949db89fb07fa005c02e93e1117a273410381690efe064c16f40ff83be4904a0a408fa11e41c422590150cc6250c42d82e70dc23f8203cc2ab0c32279a009c71d0c1613ac34d93130f6e527c03c84d280230044305835706aa0d4400b87650b86023c1df83a901ee1c9438987a50ab20a74135892b293e13ac34c87b70ec60b0429e801281ef170c30580ff01821b14394930101ed03fe305931729924c5407bc54911ed023e0088351014d004604780110192170c2e2942701d60d3421081b126020b5464094cd053903ae06485bd0b8a31942e1942726821c7400b81cf0bc201141b482d5066e040c3e293888027134c0f881eb03ea17dc4dc4011866a1b34075808f0b8a16f427494c3002209741df83a907820ee41428ef700260fc407b8071010221644d0945b05f203841158865171226ec40940f792ea018c0c4408196422c74597815715b1004e27494c30d8a16f42e286cd03a625041b4804900e2004c2ac80810dea1cfc07f4081802e03dc34987c505de062c09d889e80271524341868f0a950046075833509d21b142e286cd011e005c008834d002602044d4837926024e2457a87eb089e0f7c4cd4081a98616f4040807112b20e2a040c5510aa60f22009c3a704a9004604780eb066a13a4a6186c50b7a171436691f903a60ddc3068f9b0022004c00a896915ea1fac34e80810f021dec9be89b30e2225ac1924377a9860ddc24a868300e22744155892f04ee0e2e17c8c74866b0e9419a40eb811e0e2c07583bf07520f041dc829d069a0a7430686c50d9a005c2e285bd09d2074c1d68071077a02044be89ad100625aa1dec7ff271219a416080f6875b1524120852f075a020428643ad8ffe4c044b741bb837612c2075cc81071613a42e283bb074e0ef48fd91f9069a107439380eb00e2276a075c54900e203ac638438b866a005c2de85c3053a0d34306879a866b4fec7d08314864b262c42c89a1004e066460c42f985ee216428b8b8884ab095457d894685bf0da44a08337080245bc980418b844218b40c540eb98122e7c5808c7318ee02cc075415d86f20952047c08f00860d3c1f08e69018e189c064943702ba04a416f86cd0d8a07d48fd81e904c211ac17c83ad0a9a0cd217cc1f503d2156413f81e583ca26b216fc1f509d61a6c98980f90eb9023e047834f27f616f41a785c305be1f1433382ef01f217140478353075213ac989829d25c2096ca66805f146d0b7e047869a83cb1d544bf8788811f1b14366816d069e13548a985bd09d2023c3e2878105de02043bd935f00e20b540f286ab0aa2153443a879d0eaa31d45048bb685ab0ea464041e5869e454c0b6835302160e341e4829d0476530c0f281290a92146444a92b705aa289c65f8301195107962ac918b0a8e42f401381c919a60aac4bf8754811f0d3c8a9808f07823202047c34f22a6023c64040a7a2a63202047c6cd0d8a16f427481e50bb64e24980834f22a60d4c0b6833d021613541c683a9053a08eca6189b1014e01c404781290a92146444a92b705aa332c65f8c110806009a047c07122a603dc0ca811f242e142c04740f785b2146c4d080e113763b62053c6c5260213a44d894c3271216f42e286cd0bde45b407b85590e8a1fac05385c500c60be207bc5ef01ee454c2a4827f0aca04ac9be802f07960b7c33882d9004e0c94a2d41e5a7124c041a7915302da)) (q (ReplayFast.packedGroup 6 0xdde2448f88867b1e5411e415d8fbe1f64495815c8663320441782fe81b31ee4294893f27124c0433286892609035e06c80d726bd0c9620e83c88633199c4cb43058c860a8a180c29108890be6144876685db195464780dc85d7180c01a827904610b5601f816b1fd90b2606480d581aa1a6a163c151086e0e8a065c16701950ae62b392bc856f1824149914685630a4c89f42678522471a0ecc0a9113906f60de81d9135d09463cc908e848b0bdc12e90df13463ff211fc011104d08f695383cd10f2229420541db93b2008c5a941ad9fa640fa0d1c7d91859055e3d887a7295e18aa09ec7450a0a04f2032c29302ad0056647808901b9004e3fe801301aa005c00a81ad0ec21c5c3868266802b004c2d894d301aa076c11e8089002a01948fd83c880cb035400987fd01ba18a48b986d2802b1c9406a823d0ab208fc00a90f301f2068c37c40158e4a471411e855903b616c42e28065002a1ff4210833f06e21c44473423d83b61ff4a2e8c8083b703542d880130ffa10840ed8784840318044ff4015802e005400e93410d4d035603285b101aa10840e941cf9b5a2da418c8d74835332bc6788305164503568e281a900ca10841b885b10ffa004c3e380d50cfe17140e781f109a606b400b87230472116c0b2945d288107962a08846835b004c0d641d19f123e1424e8f7e835313ac8e241658e4a0592009c421002503ae4dc861102c60372009c065238a17142d881d317a6073c0f9818327a2004c34888a7008a03ac49d801101b905de0388244802747142758065238a17142d88421039e07cc0f881d317a608fc0bb8013114e0114075c0eb06d505de03291c50b8a16c433490b90e3d019603291c503ca19a485c85c50b6205dc98381d082ef079411f872100ca471425e823f03ca1ff42d8817703521f8c9b341a980ca47140f28669217204a42e285b103f61dcc86581a903a310840e841e58ffa06b40f28527084244b20f2c0650ffa16c486581e5038619fa0f2d0cb00ca47142e287fd0b6210840e88a31240a060c4ec41ad8b62534a0d4d2db03861f22093c29b011101962d88123084204a403281270f92059638d8558824f048c0948065084247142d881ad0ab21c6c4f189530efa4c72032c1ad17e251042d58421238a17142d88b79057208fc0d680f917e2019207cc389140d01960d6854d084247142e285b116f204a409180f90ffa079409387c714621e043be81a90a6e25440a981db047a50b415b816507c20b1c03294c483531f1c51880d5240a1f24506802528ae06a44e84127835a10840128127238a17142d8812301f21ff436286910d261b2c218820104a207440f983e705620b6a128c627018e4f9415180dd05da26fa0f2ca1f206906b68e285b106ae0044a6940f98b5604a407c80fd08420ae207cc42101f20d7c8e285c50ffa16c40e887c90f8a46bc1a987e30efa4ac48918165263a08fc06e94c303c903e6023835f043a47143fe85b103e606b42f087c901f21f141778af513fa0d4c3068239263a4ac4128897d047e0374230935c85731ff42d885230a4e18da158c52d0f4a264c138855884ff4aa49018502848b14dc010422b8f722592103c7fb0c0e1e9434886c311fe18aa0d4c6070fd6177c39d418b80820a54a2f418989d2436a03bc1a91722081c60b818900ee08ac0c58474845706a45c88207182e08ac0c5c457031508ae45d88cd040e305c0c491dd181d081e5768c1509c206a45c88207183e13a403b8aed1daa2434a6e420795da081c18c8c12840f06a45c886b723c21e4203bc07703bf06a42a98b9080ef06a45c8818b00ee307c60c81df04562bb41038c2118461c0422389451196305433e80e1095908ae03b8c1f03522e44115824480ef06a45c88aed00ee302494794dc84ab1a443498586848b45c460941e18dc203c44ad41a983c206a4a378207848a2bb20d4c1a9040d09166078a21060226947418c1283532bb403a8205181e078460d8149060a307c4038301134a304c928842f042606a4a3d8a61182e115427483b11792436c2d08770845b234c63142078aa230820f0c1e10a9a30820f0c1e1183e081c609822b86322bb2103c213101644bc60f8aed0f2213c41d78c1083c32bb4a4991611349077e57684e1182906a61c681d48317153c60d418989ba2bb20bbc66911ad05a632f82b082b35324456802a8267077434b40558c3a015206ac7db12f102de06a8b11016e153458b40b7900e1b4c35686af0d424a0ca2b8b030daa2c2c2748b0d01aa2c4426a82eb02662c640ac80b7162505663f6842d0b76135423d858b23fe1dd446788d5122e23e439791bd07aa157c582817715d613b4503820d0fa102de5858549161e164405b8aeb030e083497d85a50f0612443988b88816f1c043f6854f15ae043405b8b0082672c0c5858b0d02b247fc0998b1282b32c2c00b856b161e1ab458688cf119204cc2468b130b0a11ec25580af049104ce00b85a30489035636a84d5002e035458b880709d21b4c5868b030266115c2b591dd161e2344477853309da13bc58985bd234634ac98f40d590022c0c36986b1161a035435686a10bd21b5426a84b7084e2c12099cb03085a1f6c3508b190b721b54a2b8b170fda1cb40b4891702661ddc5758b0724e605620b4cb170d622c34350816882672c5c39687ed0b72) (q (ReplayFast.packedGroup 6 0x2560248011010a1f7404a40e38092004400b829d2712183407187dd010903960f890b9099902062d680810ff601240428011012b1fa436c4083802e06ea040c04901ca1b1404087ad0f4a1e04041829b06220b6a041c0810ef61e043d287ad0d26005c11c87df01ca1b14348804901060a1c318805d00520eb409286b2810702043d680170d261a4407286c50f021e9411c81d5012a012406e83110c5e1acc092817681031c9407580170ff61a4434980e50d8a1f141ac808100920a844d381d5012a01a42a993e5010613a496540eb81ca1b143fd804905460a6c11d892b080e275498d824081cb1a44349809500922a8204ac0170b521c64096408380e20de451240818476101c3df87ad0482275a034c013019101260408069009216bc0644069809202bc04080651cd202549ff864d0c86181436186c9002e08ac0348559096225ec06493410d3a1d0c0d9866b05bd01a602480af0102019473480950c86181436186cb0d92005c03481bf0366020c00d809b29d60c643f7889d01d5020e040804900d206fc05780651cd2025432686430c0a1b0c364808312f6031c01e83b52979020e0578e6927fe26d2034c0c90093014c04080490a56019432686430c0a1b0c364801700d21bcc07d822113aa25ec18c8083066e521c1a1859481071d0c1be826d0ab101a632686c30d920204024852b0456019432186050d96005c034844f044227544bd86690106039403891530322150429e84cb144a126c1fb84d70b11064620889c90ab103960e381b481071f2c21d910080d3193436186c901020124295822b00ca095403482030ab101a600b86430d8612c49c4404980ca1b0c36480530106250404180170d921b2c36186050c860204032805303be01c4326844f04422754072897b22a60da41b59477277652ac1df82c10e8a01242a282250322079c0f8870b00d220720c8c049002e136416f83af003a07f425a92a081071b2436586c30102019402981df00e219341f887bf1402020c1578367060a4eec1dc81fd1445020e364864d01021814361805304aa1b2c00b8643089e19a40ef897b00e207a419c94271a06020c13087448107020400b86c90d961b0c302864300ca014c0ef807104aa113c33486e30f7e07a40e0864d14020c644bd819103ca132c19c8743065a0dfc1be85810a1a07ec12b80570a72020c0a481ed09c2135c59241e981021efc36586c9002e095432186050c9a019436180531402113c3348191036a077c03888ed06720cac0f48d0304c3153c29b41b5a2c2108a0c8c1e7036a06441ec83d3075244bc2114191836a06449eb8366832306442da85490dba22fa12ad339010107f603a84e11da907b67c09081129641e20efc0530102019436186c900e2077c99c894083bf014c04080650c9a190c36186cb0d92077c302807103da1efc5008633002e25ec5918cf30d3a4e2467a86690fda07f4157836717660ea44268cc083fb0c7c67987ed0e560ce40fe83bd065615746778caf199e33ac2dc842d23c907f66798cc101fe2ecc81e83c3090d07b600b80d9164633cc1b4836b28ee0c7c1df8cc101fe2eca0efc0810c86181436186cb0d92005c227897b164619a474f855d0a822f22040c64d0c86181436186cb0d92005c15285c903da02042ac84b1269a077a0f5c0751445077e36591eb01921b2c36186c90b92005c32191eb03da193415280810ab212c4916845300e20b6206bc6050631020636586c90b9207b40f3922d23d6190c3618549010207a406b81df03f907a632686430c0a1b2400b844f13aa0f5457a40818d961b242e481ed0c8618143618017010252bc502938881031b2c040907b0a921b242e481ed245a47ac3218605002e113c4ea80c90cd22bd40f58f3322ca2892040c0170c9a1b2c36485c903da09843ef808103d24e2400b86cb245a47ac3218605089e032433481fd88a628920f5c6cb0d9217240f681e703fa48b48f582a50c9a190c30286c3002e07ac2278221019219a48fa8453039107ae31986f30e7a47f41e7832112c60fd4199810b12da14dc03a856121c61fb467441e9840e2262040c6430102035e2a486cb0d9217240f386050d86005c334844f224a035a040c2610a921b2c36485c903ce48b48f5864d0c86181404083d483bf4e1412040818a92098404086cb0d861b242e481eb099e1f7c0f3857f07e21cac0f481fd245a47ac152864d0c66005c12a81df00e214dc6738ce1176251b466e41df80e2077c29b901f19e6163468640818d961b242e481e707e207a491691eb054a19343218605002e0f5412a806500e202021eac7df27124bb41f78744879f52bc1b482931425098600b86c90d9617240f686c30fd6181413043bda1e61baca09430587720ea41df80808533111429b42618c860c6212bc6210eb20a64766425384a60c1412d41c581920d4c1ac81c509ce019421e9440838b010c0e280c6828305041c141c586a60d648aa805306be0d4c1a381c5035606dc0918129077a510400d80dd04c2176411b825684c3006c06e83cf190a026c00b8013100e09842ac846b0a7e281c2aa899904b50f3e400899e877b06ac09181b700a6010c91d43af87e625da095c9fb02550eb6227824f0e1d0e8e574805b024d081e30582070f5d0566302931502b10e2e84390950a2a3e221bcc53713d9) (ReplayFast.packedGroup 6 0x51c11e85172026405405d900f017f128405f40bb804611c414840238a76008a05bc00f016e0b940018199017503fe49194d68177014c1a6835300ee0a1c2e081d2816f003c036803106aa17e400386e10006089410d8353071a02dc28b82bf1e860ae479e844b0cba02ec488892500e20c0205dc6170c323cec1838f0e816f1e54370803301e2086c0f0822b0e1227e40a58931126638547088883124a4f6c9ef83d107f202dc7a082b91e7a112c32e94d7121e1ae435186150c32446205bc8db0dc2086c22684c32536156c95e8f3d0cba535c48786b90d461864168406d80da00c41aa909480db02dc3b68609052601b4007822500620d341aa821d0caa323c47a84af017609a47fb40bb908216f43e48a1b211d02de036826706aa091405b86bd212502de0388031016e0f041bd8b2c816f02dc58a406d844a0d540708f49008a03fc4b88045001e000c1128033000e03c410d8267069a0d541a9806d05ee134480d82db20ee112c1bc809910f5003e1aa834d20ba0894001800701e2099c1a6833b001e02bc05d8257209e009c22482930c121db46478fe907da0864134900716160aec20b4257869a000c133800f006202ec057833b06a6115413f905304ae066c2de87a884af0a9405785bd0666415a05dc031069a416a007c34d0062416c133834d001e500c14e865f0bfe02ea007c5ff053a197c133834d06a63cbc02280bb004e003c16d9050801f0d34133802720b2001c3708003044a00cc078821b089602641628fe9050a095c8df800f20aa14c4472851525350b6e05084b9018a0dc424742c58896026491140bb800e1b84112821b069a0a4c304876d0176323c30986231fd2413c2248ba304c90a761a68f2f12e2401a13fc225069a11cc82782b720b10896133834d1d8e0cb4001800704ce0d341aa827f1dbe1e5437080f11d760a741e682251a3a0eb47698e7f032a0b6a13fc32d0006099c1a6833b06aa0d4c1628edf0bfe0ea413f8ed90667074c19943a9832a33545e642c584ce0d5476f832d04ce00c400189711cfe34e41628ed6865b099c0188edc858b0ae451580bf1da50aa61e683ac84ff1e542ff800704ce00c4001834d06763b6428b801f1d760ac416282a70659051e01b819903c1001e133833b1d7e0aa40a3800706760d548198003056209fa154c34d0676408a13fc0710f2a00cc2ff8f210552066469c80e104fe02fc815843f1ffe409c15c902c84cb013c30e826926c5051e19d8031206103fe1499140800f051c2de833b069a408c0a3833b0062099c1aa9033205e03fc1a68ebf206240b424e82a9204e0b147ff80710d7a197ca6b892310e621a40038fdf08e226da07fc33b205a0cec1aa9033069a00c43e480030a2e1e5c6d880ff0aa2371207fc63d19460ea41df8b711a9203fc5f641478676099c0a340238a3e27c40118264875b4b0c9ef40bf85ca1974048914d240602fa1bfc28521890de616783cd013205a219ec7950dc21c244988933110624949ef83f90d15003e078821b111a003c9ed804f06da431482743338a2e0c643c981e120463c841728076865b078437080330e123b747698edb1266197449286f6865303cc51a431f8dc246b218cc037006639fa17cc2bf0332259c82e420b8e022cc20e5c20b03950a962ff905a852341a4806833d1e75083e79f819920a506060c08573124242e20f9c199006e03c437083cd22920462071c01f044a41d2018c03105223fe2018c01100620ee4142944103ba077c3fd80e280630d34053400386a6000c7c4826700620d4c0088f87041e3e02018c76d0526000c1a980310caa1b2c7c4403186a64eec15b8f811efa11bc747400380060d4c0f98efa80070d4c0188f8700063e042368f7d0cae083e2398e8e80070d4c0188f87054a099c74780e10d7a000c2de8f84806300c41a6833b06a60a4c30493bb0eda0adc7478f7d0caa1adc64780e11ed20aec0be8f6c80630d4c7bf83530cf207cc4fb83551f160a943ca80710bfe1974346892910563bec048803104ce3a3a05dc293242100c601880ba83e70ac41fd835506a63e2c152807106760be40f98f7312e21b843ca85ff1efe3db447083cd05be083c49189311caa535a180c6bd29ad0be61aa83531f160a94038833b12e23db47b987950bfe197c281892305bf21cc44186e115250b6e02291b085b317fc4e38708858b19d42d992f6858311243bc42a586a60d347bd429d9d8e0b3c75d4287926a28fa130c3971db108b6116946484af0c1c013425588b2174c876423b84f24a7a11cd29f001219da0f9d073093a07cc845422b81e21b849b641f383e641ca112c0f10dc20ca20f9c4990b7a41f20f3c1f303cd032e02980ca8407012442240038952000a0f2c7fd03c906264038188815302a451741fd80be0aca061c043018606de0db80530f9d07ee3f384e283db15c416e41a78f66069a0f3c1e713e507a64b582c48117014c045400385ca000a0f2c77f2309077e36c80490dad071e36c80110da5070694681bb8c9a0f0445441b5947a450a0c8c2090d4d05de3fe8b610b9104b635a84cb0c4618bc09681772882064414e94b1053506460969441060204b4a2083b9054105de35a84cb0c461e32014c029054104b643f82fe824b182417c40cd808a182403280cc81f700f4a1b40eb8c0a3d3c327891f2629))))) (q (q (q (ReplayFast.packedGroup 6 0x6f602981bc83b3014c0ec430380a619820abc05302ad036602980d88267014c099408f80a6023a042c05301090c06029877285f3014c31242f780a61d22172c0530a190b7e029896485bb014c1ff42db80a61e720d7c053035d07b602981ec834f014c0d342d980a6280a16bc05313890b4e029884a85a3014c4ee42cf80a60b72162c053135d0afe0298394857b014c33642bb80a60b4a15cc05313e9096602982588563014c3ad42ad80a619ba154c05313250a96029873a853b014c235429380a6270a120c05304810a4602989cc850f014c16b428580a6215213fc0530ea509ce02988bc84d7014c135427180a624ea031c05300c5099e029897a84af014c352424780a61b42122c0530be1090e029830e8183014c060423d80a609c2113c0530c2108960298af4843b014c5a9421b80a62d820b8c05302e108660298810842f014c474420f80a64daa0f9c053296507860298c8483b7014c37841d780a652ba0e5c0531ee1072602994cc837f014c8a741a980a6246a0d1c05327910606029822682d3014c379415580a612ca0a7c0532239052e0298870828f014c3f54143939e34c45c685911ea5044623b84570a6a22ea080c0530ff61dfc9e440ff91ea236205fc321017d038e9ab8243242e02fe03b8985147102ee8fb863e8173014c36d40b78fbe192a051c0530d120fa204cc0530412226a04bca25012e458403884fe812f01c40d4408d8972085a037cf611d2501b62ab81d680a3014c453404d86d2000c1b2403180a61b2c0aa402380fa05d200fc6df0a2a03cc27b400f89ca17d2006c00d061a20c2006c39117f5001e29d930280070234018801f001e01b400187972645000e00f800d052601b40078003044a00cc00380f1043600c41a9802300a20ac40268f4720ea112c048807101c202e44128829101a20e40378110811b007c0068225006241fc23782b720d1014680c83cd075a0b3489f8f1c809b0d3419d82ba804744fc1bb401f801a0a4c00f86b727e9007e036800f000e007c167865f05be03fa00fc003000e089403685ff001e1e540198099001a18cc37080f1071a007c15b802303320b9469c80bf075a10a41e88051009e01340a48111106a20dc41d880f1106228c492893727b6103434387030fea174432d872f048e16e42dd845880a3419482f82b920c50136001806d000e00343b68293069a013444193db06da2792026c225009e1124001806d001e1e5400383ad079600343b685ff052600cc078821b1142248c2068687086a19641e4836d2736222c40c808d0579008e006835306aa000c003800f00da08942ff879505620adc0298033013203c41c68f431c2a384479d804d009e06540f0850f057e008c79e865d014604440a7814b00a2248c038868680a3112437080f10436220c4068051121e0b049ed809710a6186c1ba40a38bfe1b8410d883511060b049ed8f0f06da465a026c00d0562003c03687950bfe001c3708003044a00cc078821b00620d3419d835506a60adc026850f0a3e051c0f08709067a3d0479d8931089a013c46d880d0986156c23e92bd1e7901363ca85ff006616f402681e1067a0aec894404d80a61e5428a80a30572013489485b518aa117408681c907762fb2051c2f904e641e41729261094e3bca026c7c30b8216fc2d191bb13561df43c080a30579007e0298003000e0894019800f00da02643ca85ff00620d341aa9015003e3c5469c80bf028e404c807850f0ace008c2da85bf0f86068c0ed4023801a1db43048293069a0cec1a987d5126a06040b881cb11620f2200fc2b1001b001c03686e1001e000c1128033003e008c2ff87950132013400680b703c21c240ca893119aa220c46d901527be0fe435e82d90cb2238489380a1279a156c2639012801b1e542ff86e1059e0f3432f93df05be221c491893102861a1c38181690c6a003420c40b7816e0654064801e816f02dc001806d044a001c00780230066026405d901501c601c403b40e3816e000c03685152026143c029801f008a038c0fa89de81c7007c0df8053129e040429f85a50a0d02ee3ca82cf055102de4b8801e81331e542ff8517033a0782026c00f00da008c00f8007000601349ef8887124a228c0a187950bfe01c41d6819519aa102480b865f0d0e0c0c156404d803e003c00383cd12e2405a011c03106aa17e400f800700da1b8410d800306a6424407193df1116222405b86c10716026402680a100464f3483486590c2e11242eb404d80060894019800701e2086c018907508962064026804f1fea0c1c834409986a60d54018838b00da000c3608225280a00c40119075013202ea05bc00300da001c00f80e327be220c01883550bf2003c05b822481c7003c0038031079a02ee4b89018816f0114370803301e220d449881190e1206542028cd5203246c4071401f8062007c0018267044a01b48488f47130611cc83f80b70b7a1b0205bc003001e066403682250066001c078821b006207cc18f811920320db441c92d506fe41d47fa844b0122013440a401f801e01b43ca803106aa17e4003800306a6007c7a2819905ca051c11e80bf231e1d3480b82b920e5007e007806d0f2a00c41aa85f9000e0894001834d016e02ec78a8f1d003e0f3432f82df0a2e0eb44918f4329ae1aec2de820e81771e540cc82e51a72) (ReplayFast.packedGroup 6 0x36e2092c12d0942025a055c5bb0b722d2201cc0eb0a1e398c28885171ca604b42548e630f2600e401885b91c8e387429d936103ca36e201cc4a90f2616ec2db8e1d00723894099859f1202241440788b5124e4c9c71780ab0906392a055c0fd024a382c16a80ab06b20d1c15a4133833e0d647204125809e16ec2dc847108b2396c30e8e29024a1b1c36781ec807312a43c9803905c604d47059449117204ca09ac4a90b6e0b540ca859f026a440a099c5bb0b72013c13a84590ba20c32096c0311cbd024625484f2809738bc3838e4a8063021c7318157027204b470a80911c3a16f472b849f0902231c46288c110ce22dc4828885002e00c47298511059500c60b88087027a391c72b8133009600c20b8c6050c1a396c7128039078e4de40b1ce41069e38ea018c52301fa142c043813d1c8e113c2f68665238600c416a814b9cb611c4705404b8b7616e430984590096013c9798e0a826716dc0998e0b05aa0654706859e826717742f585e5010e11c472d86cb026625ca09ec0fd0a464a7429d85e50bba17cc2318507097e170c2bc413982ae392a048c1571c96398c0968157010e024428b80eb8b7a395a048c0eb1c2a024404385bb0b6e04e443188c509021c1c242849f1c5e196409e8e568273021c70a80eb012216ec2db892d0272231c24285d521b2004471d4139920a052c72b8867027219ac09ec13d1c820f1c712860d028504f6995860d127104e6433887d120a052c72b86330b7638bc0b1910700e24e0c4a1813d1c4a0b9c71493991c16038409c41639c5e24140a58e570b6e22dc2638e531c820664166807722be004c1e5869b0ad24bec09e414b8b6e127c2cd40eb810e03ac0a58e1881d703ac0b18e6502971b2c302931d2626527c333814a81d7145c72d8e570c0a1b2c07581590eb24c4ca4f82ba82c7024472d86cb0b7616dc26f931d0f1e19642cc84850e8e1c144624157810e055c34d94411a2e0bfa0abc66900e216ec2dc84e90b7a17145928cf912ea124437a81a9064e15240528bb50a7e1e8c67b414383ba01c42dd85b90d321a743668017027a1dfc15484e919f104f62dd85b709d233ea09cd49b0b422dca09bc53b011904d64338908825b0b24038808709d24c1c73185bb0b6e16e40648cfb19f216ac2a4854d19fe33dc3808cfc814b02940ec4051a96a23d401288d90c0e187c0ab402b97f2014401584e9288101864f6809680a304b4091802b0b7a01449df8209039a018464980990661014602881b1030600ac2de812327a24634096c3bf06610146030802b0b7a0144091820909d6170c00982c302e21fbc19380dd026e31940e44061805616f4091820903e207d44aa83030399014601581230b7a2dac0288553030e170c2a79341059e15f42bd83e509d22fe4a2040518fc212ec97d402b82460824015816100c216940288b6a80c300ac0b0820900a204b45fc8315025a004c015807f024601f434d8017032216fc0b0809903e2154c2a7855700c2178c2f5809704920af4052813d0059018634d8a19026900ae096855700c21664009802b0caa47841cc406180c2419a096c061025a419c096882f278e0184091854f0aae154c0098209027203fc47a850505f606340f441398c860efc087412d900e155c104819706424f1c8f580130e620ccca5a849305ea04d2087ca3301b903963a792f926f10186104854f02720a4c00980610b7a16942df80e5021e1314096410f8412153c09c80610b7e004c2d2824705a646fc0b882c301ba043ca20413980c2153c2d280130b7e155c0c282d300ba050c09c82f68287082403085bf0a9e004c2d285bd01ca06cc0f886470d3604d6124809681cb0cb423181cb030a4562030c54f0412018407281f109820cb2072c54f00c202342e181230aa6004c10480e5064e0a741238135097e0b3c2bd8c6505a5039603085c30a9e004c0c2818701ca118c8ac81ca81cb048c0f7820900c2170c2a78013030a061c169805d02ea154c107808d0aae13a407285eb1ca21e840a1945d039d050e009869b0412048c4ae83ab0285039603085c30a9e004c0c2818705a6117c25f84e9024607bc1048553041e02342ab801701ca113c34a82a502d21e840a181d312ba106c0e7414382460b1402640e580c212fc2e1854f002606140c382d300ba155c2ee915702720b42030c0610246153c104830102c20174967935d0bc603940e68051807a0142030d1eb245a048c2a785530412058c03081d3039a2dac19d81f1041e073c1a887a080c3058c10485c90fb6048c2ab85530026050c123806103620d4c26790b90bd6394419e43538aa6050c030854f0412091c0d881630246155c00984630bca11e419ec3ab0099050e2a7846508d2178c07285570aa6004c2a7846908f217942328163041217243eb91eb245a048c19384c525f614143d08143039f154c0e74301841217243eb81230a9e154c0ba87f7192604dc64d93bf2782178c2f284cd060215f4893433b892e0b7422941c9839245642924333807a06cc0df409393ee2db404984428133005c03f807d01310cb61238464864306840ef431f8b7a27b2187c95d012d0ae60a3877f0571081e3dd8025040d0c363008424816314dc0588adc80a7014c44e415980a605620bbc05302ed081e02982068107014c04140eb80a603aa0dcc0530371)) (q (ReplayFast.packedGroup 6 0x64c0df400d8ec2201c006810505b100360588049031245dc9e593bb0ec2080c1a280d70dd2214408d81650a7a003402840d78c86005c3b086070e26090a058c8070b7a04140ef405180a2035a006c7610d9648141a293bb17e6004c9e583b10192046c0b280f9016200340a994710645046e5d2854f0821041632681a080a3005c2d387fb00920144082820280a31ef402841058ec2181c152835d08420324505878f00ca097435b8ca701ea0e3c40f40d78ec2068406b835d1ef1035e038876101ae03d407dc80705b103d6009807681af412c0ca819b01923caa028c5290ec201443d885bd03bd02ae13a82691eb102767638ed9033a3a3a04dcf851f1212a477d40018002489204cc00125250236000881a810f0a6c98d82a2809708240e693bf03e2026464940399416025a014c60b0611008e2be81ef1926008c03f8856802300e40148011002e1d8408d40398eca0042014c6c50022182c11e866712c1004601c871d0d961b14014808b0022254c40082a304b2037201cc9950d8602e400b864101ad00a64008045002e46bc00180650ede03244a987390e3a031c29285e101360a841618028803f188c1088679000e00e404e80710d9e19740558fcb012e2574025860101f63b6413a822f10c2249442e88db0d6e08043c7862319361b1c298853b2106007c043908f29ae023482b40878c0e075c394833f0a1e4a6c816401f8a76041433c800700720274038865d01563f2c04b895d0096180407d8ed904ea08bc430892510c6225c49688651076217446d8623141a037400f92e106da03d4879401fa106180464d86b7211e535c82b808723aa3e14297801e820b19e4003809712ba188c64d828103c103d61a583451f0a0b1c20f409d813a00e2055c18b056e019430482ec807319e4003830f0cf2001c311809701563f1401c825d04ea2d5415340ab8c6621dc0328652807300e433c8007012e01c4838862319361b1c36780170d6e1804025822f0402218c32c892d011a107c04f9077132241bc29d8210813f181c0eb844e811b0324043c1b10379012e01a803b054e4c640e840398cf2001c04b90710c461e3c34085910b2e1e4c3cc9077083e1474047835b068a097429685211f8a409c7bf906f01ea43a2018c793166201d45de40078d9e04ec25c801b02b6150409e40018062001c30380010c461d84043864f252a16f436786c71cbe395c00b81d7089e025c24e8e4b057a150404640018002391a003c0011c8e021c055804b00d6027c01885b90b7a396c7128e3b1cae09f401c8e530a4214ec00383070a120a7c714923d1c6a0dbc64840399cb6012c04f8e2504fa17f40558e3b01d6396c025809f1c4a434c42e88db0072058a075c15101e6144c94f40ab8096027c0188765010e396c71285bd06ae395c70e80ab1ca604e4472886721a502ae2de80310dda148429d8007026e141400e8105233611e4234404b813e00040758e0b1c8e389402e80ab00964bcc0b988c71c3a38ec433827b1cb5027e0a1809f0296382a04fc03106b63904043813f0b7a395c0ce8e3b013e01ac0a88071086e01dc21e918d1761052e07580450ac503ee02980fa82870d54018413f813e387207dc0fb0155012e07580ab009603ee0159244815701745744091806a098c11740018002392c04380910286397c2de8e57013b127404b409181d6022c0a540018002021c048814b00621484047806901d5024607d80ea80030004729408ba7a2014e04d809d00a5000601880011c3a14b40454001812203cc27a88e511ba20f444280ab1c5216ec2dc81571cb604fc30b8149000211620abc0870062181c3b093cb028652ac6478e0b1cbe38ec14481511c4a180411d413f815638a40758e5b08e2382c5ee828b07450246287808b1c3a144c0488e56811703ac0ab803911ca237446f8867110a230c055804b1c5205b4045931b1c15022e0558e29043e03ac0438e69008600c42dd85b9009e11c422c8e5b0c2614743038761011e193c2ac82030b8a04fc045416d81d616ec2dc816b02da07147058e3b1c4a013c13c803508b2172c118415782ae00c20b1c0311c3a055e1a58e34828700c43b086cb040e056209ec2bd092103ae70a80911cae03ac04380310c16024472b8e15012e127c7258669028504e628984f4826b1ee4294823d07c504ce2d28187041a0732075ce5f0952025a04fc35f006100e637380f509f500c601c80311cc60244075809f1c2a397c72b85171c3a0714712813310ba0bac88b8162826722d40968e4b093a11fa096c043286d049699d8004813f024401c80311cc616dc70a8e5f1cae1e4c04f89010249027e01c8e151cc600c472f80911cae1e4c2db809f024b4cec2ce409f9cc600c472f80911cae049472580391c2a03ac484890710ce24dc09681c503c6070c04f412d9cc6236c1658e53101e021c0188e5f0122395c0928e4b01d6387409681371c8d04b62dd85b9009e0952075c091007200c47318e151cbe395c70580eb024a03ec7254125893a46ca075ce0b0122395c01c8e151cc6145c2888e1d1ca64bcc16a805900ae06da04fd1111c49012e050809f009502462de80868073021c731812d0072049472982cb11be240c04880ea824b04947258039025a00c473185b90b7a395c3c984a909e6241449393271c5e4af40f28db109fa) (q (ReplayFast.packedGroup 6 0x2ff42f68022806300ec018408f8092019403c9145001a037404b864d034202bc038802f021602c4324864304ba1adc287852f011e00eca1f8863125a0274018cedf00623b6204ed43f10c224944318897125a219441d803b02a24e2c0fc8239189e0014077817901ce037c0468849012219ec2cb809b0349024610085d50cb21c247029032811f02c4085852f0a1e01240329145001a192432686431f963a74a168fd1094600cc0a887931f8e08ac3678faf0482381415e853d06fa104203cc069012e19340d0802f0162019400686490092274c01e850f00f2173c3008e9d285a3ecc7e4803302a203cc08b883511b613e42ad8189227501e6058806500f2410401a8fb280f3190c32681a1002e01e4367809f0cb219244e9809700e200bc0588065001a1adc0478fcb1d3a3f24019815101e6045c41a883711b6249434387990b163ef417883451f5d023e326864913a601c401780b1001a097401d943f006a219476c908310764b8a03cc6490c9a274c04b802f01620194006804904ba26f403c84a31f963b648418151022901e6058806520f600d47e3403d8c9a03ea01ac02f04ba01c4a1f8865107600ec324864d13a6025c0d0800d0c86005c35b84a3006a41e476b903f0d9e023c0a8809f0a1e001432c8078806b025c017825d00e250fc42e88db007619340d080b10092190c00b86b70a2603cc01a89bd0d9e027c32c807921d100d60798513021602c4006825d01d643a404e858d068a0bc475f40318f2643b42ea8200805f00c4038802e806302c403280491f963d7c7e78097017a12a40968f04805f02c4032800d0c9219340248643002e201c0c4802f007a09b406e8357143a4514018908d1dba42547fa81a10122218c496834f20b62644843852301fa024a018d14501ba097435b803510d608bc42e886110e62494018868f12ba10e2018c0a9012e12a41cb80311e9102a63af8f4280871e4c3cc905c806b010c1a7914504ba005c35b81a1012e50dc9d382a7006a08bc4318861125a249404d86590cba113c838907703b6036a04dc20129ae0942017c0490312201c058800d0c92193412e86b71f0a3a3c7c48097064200d4300809b03a2001c117868f226e3df442e8f6d0cb217ac434826504023da43c78793005e01b47c540a18312506201cc03b0071024e0f682cf043a20b429e857480d73c2c5918b310b2e162c03b81331655018e01c80e11086218c4968f510f2643b42ea8071040100e642188651076217446d84db098e163c877402d8f2a2cc2006c00d0c9a0142006c08b0072153c32180490c921b3c363803900fe01f4006829502d60abc14b828f02d200b41b583d30586018c076814900e2005c227928f0c9a01ac2088195057a024c04b402d82c205bc03e807f002e4d2c1d9832b0fbe086401680a5045101ae00b86430c92113c32688bf0822090c2114063802e05a4227802d042e02dc2454039852e0754045828f052e00e4a09864d143e018a01cd3e50d9e135414b806b0c92193402486430c6611140c485bd011600e40388a17061e0afc3958a1514460e7c670930b19b9018e02482970b7a00e2029c1890d1d00be324864d051e52ac0178051900e0c82017c0970c9a068403880dd00a6019432480490c86097400b86b70d9e16f4061805103b6018c017844e80a31adc12e80490c9a192406e805300e2068436785bd012e190c03280c3088a135400b863300a203e42ac850f0482113c01781d100764a24432883b0141018e02486d70b8a076c03140a1942a285c0648a23032a05440a6839f0232338466e80f30221014635b825d0092193432494ab00a601c402885bd012e0a6406140638c9a1924a558445034201c429b864d0c9252ac321801700c6051c2f681b521e60b92031c0530512193432494ab0092005c1ed853d06fa07f40c08366805f17ac2e2825d014223f415f913b005e14f4054874500c60e04113402f8ab602848649257018a094c017836d0e860df42ac850f019640c43e090868197156c300822f10ba220c46d83a101963dcc1788f82819705446ad823a818741048228a0d0c0202842488f770cb200ec100878f10da16442cb89d3035901e62cb820080a301e4326864929560a3c02485bd088a014203cc053051e193432494ab0c86171408740538c9a068401e85bd002900f6024864d007a014c06184d5251e005c015855300f22874038809700ee26b42c9947101664bbc1058b2e8187125c04b40798c9a095c1ae820280a700f40af816703c2005c06580c300be047201ec2890c9a1924a55828f00a64e142ac88070642171401e862705f1014e326864929560a3c0248445100e0c842de8051812e282c0388097142e07ac130403d808609340a290f303c2088a00ac80703bd003600a93bb007a208c024800d0a5a14a43b0808b03a601c401c8077061e025c05286850aa6062450b848f0166038c79740418092190c303849712ba068436781d7193900f600a8049001a14b4290852927761d8401e84450aa600e450f93bb001a14a400a80490a4214b401e93cb0aa606249f28345070607bc3cf830e807b005c01e80532836242c0a7802d068a213a00ac7610c0e00349dd8553002900369e593bb0ec2181c0068e4d0a3a23d400a873100f203fc357862102020edc0b781a722260cdc1b0802b0082) (ReplayFast.packedGroup 6 0xbc00e898f0026182c9c4801907c6001c8c1801900264c049c4869d0d9a26041124007800e04a41c6834b00321f4a003c02f003a263c0188023068a063c016802f071a001c14d824f002e004c9c487630066036426a838d005e00b400c825d05c21adca4d8097055624bc0388a150dde285c4308a2311020e7c18d8ce1045a3372019c017152e0e1c06c93be806300bc1c6800724c600b2011c02d005e0e3400382a30746074c1c68007005e0cbc00e898f071a00640098a0f07c5001e00c802d005e005c009838d06920d6c30782350046178401892830e821cf43b18221006630bc3ea80ad000e15ba019c02d046a031c019820d03c100ce017803125061cf43ef801d06b604d45e94031871a0d24307835b005e00741c38bd3100e099c369401d8342006600c8017071a00bc2ee85eb0bca262200cc0190062004c98040198aa200bc0188017071a006436280a3005a00cc39c87570e6e0b8401c82a1006a007412d4035802e00641708034807327ec01ad17b020500ce094838d005e00b4018880105c2005c01983e929a2254c2fa87350e721ccc54b82db010e18341ac89870442492c334925f0b7a01c44d6809711e228b42c2817f20ad00ce1c6802f005a0d7c14d80f7054500c60178017071a0dca016c38d005e005c0168373005a2004018803313de199c4a34033805a00bc1c682e100660bcc1f44033805e00b41c6839304e200c6044838d01b900be002838d05c23202016d1fb0739008e1268140803f173405c401182d6015c02c81ae801b1f6c3f2822523a1002e008800b002e0702005c00d0e3a002c45991c901b900363b6800b900200443c2400782120132002c01f005e0034002831900e2042c05880650c920124321825d002e1adc04b830f004628748a28007072e12a40058f051e9250fc28b80630f26218c119892d0121001e02480650046005c0588a1d000a025c24b864d061e001c00f8071005e00347e58ed91e86423c1899065005a013c03d8151060a282a011c005009202c404b84970d9e0c3c32681a1003e00bc006831900e20194321825d002e1adc31986fd0082027c32c82bd0e56008c7e58f43062640541009329165e0c7442e87ed0ea20ba4439893d013245a2011c6430c9a068400b8005009202c404b84970d9e027c32c801f005e003418c807100ca097435b84a91e0a1804100878f0f3200d41a88f2e803f0014038802f021602c4032800d0092423476e8f47061e03840cd80f50017014c035400580e200bc0588065009209740028fcf211a002c8a29095287e145c432883b024a00bc00280490162002c0329145211a425428b8fcf04ba00e48438071287e2174434801f100e01240068edd02a241141468ff50c9a068408580b10c92190c00b8241089e01240068edd0c9a190c12e8549014241a41328c3920320db4156401f8092003476e80b100ca3f3c32681a10c92190c12e8017003e05240a88559208a14f429d853f100e0a3483481f3028e3fd4132844f0ce6406200fc017253e03b440380928017012400680051dba01947e7864d034201c4017825d001641140a8801f00d200f200fc50f0a4222440799086801700bc0248065000a3f3c01d80b1211a025c32681a100e2097400f833f0a1e14848188d5b210e4a2442e886511b620ec178858d0231001632681a1000a008c00f852104ba190c0388023001600bc01d864d0342001400f833f0a1e1804a1f88651076217444180970162192400b86b700620d4438a8119089e19641008597210640b482b86e7270100c619f8d5a803f02c401e83510405002e0118005051a025c32681a100e200bc08580b100ca003432480490c86097400b86b71f963a74a168f99094600cc7e386cf003e027c0eb8fc30cb219d47d2826502fa0154437800b1076238c03a80791a82010c08985cf0b2e00c203cc01713a6148400992cd0125010e7e5810b1f92350427c858d0225008e002828d012e19340d08071005e042c0588065001a19240248643002e28748a280231f96267474e942d1fa23e6425180330f263f1c367801f1f8600c42f5824103b6449c5bf8fc90ab601d41944031802e1adc2278c9d0cb23e9434390fb04c9008e058864d034200bc08586490c86008c3d088070a1e005c9a08092804700bc12e804900ca4514038943f10c22494431892d10ba21a401d8215000a0a3404b80b1001a1adc01880230cf6026c0218ff3211e415c03c826518720b0480a836d0dc240b49a083d680f302c4024864d2762007c0284043812e01240329145005e09743c980430b2e43a407883392065008e017825d009201948a28071287e218c496803b0d6e08042ea865d0cbe1c2483b868520350016038802f021602c4032804904ba1adc03c9145000a41047d99047129a1e4c01d943f0402218c2ea8816800b02c403c802f00ca023c0ea8005133a26b2002c08f0092019403c9145001a037404b864d034201c4017810b01621924321825d002e1adc01d943f10c624b401880050f420c1c0118591276211bc83d83670d9e041c049402381621e8403286490c86097435b82010cb238141b34005805e1adc12e800d016201c403c804900ca4514a1f8863125a00c40a888651076023c00b8a1d012e02bc08586490c8602749c58239000a03cc074908320f242243c98b930b8a)))) (q (q (ReplayFast.packedGroup 5 0x4c00b816b041a05540c381ab0d36083400382dd00c100d600093bb010900ce0b58031a7ca481a012c26b05bd003600181c5004a003404b8d030006025c0e2831e801b00940ee89fd0c1a000c1af80470cd2510434e86690026003404087fb05de15dc35f402593fa0d1c001835f0062510433481dd00e218340128005122614dc1c283110d3900c60e2807113fa18341a3800306be011c0129441000e001401886910f9602fc04b803308a215b450a8a17003222ba019c097000e071403888f100323cba018c805122614da017c9e11e0a00dc7af401f803e1112011c00506f5007e1dc80008013220c434836f04de4e6c004824a802314ac0084019816602d403b400d8f6a1eac00680190c0a008a00cc5bd0b5a004c3da87ab1f82160c12292cf27c217042a7854102ee089435884c90d323f6400c400d8f7200343fc802f0b7a2a6c2c1400d8f7e00943d5800d0d86007a006c00d017100be2de8fc0805b01dc0cd8f768047068c32980050c9d007613b85fd0175006630693748003320465a801d0002006418b8c81088a01c41dd8ad8803b000400c83171902454c222838d0d6e01c418587f30c72106c1d38077163a07fc0a4887528a10066640844522a6000435b807118f6006463e83310112007463a870106a2195431d88751de900760388331000231ec3f98c81088a0e3435b8b9f1602081463d85490c7621d48718c76803344cc6404001990201c40008c79105e00642229153004600741924023990211140008071003231ac63c882f173e2c0440481dd18fa008c63d81c70fda18cc426402380e200046408c7918d211144178b9f16021db42a6949b18ee0f14639401d99022fcc038800118f2005c64081dd047e0ac422040199a263202000cc810002103c0534001990201c4000927500ed000617f8c81105e32d40388019003a00040118b2e803b01c4a4b4019a2a620240c48285293500060ff8c81088a20248a9834d071a084c417807100462c6c58f8b2501a205ec0008875106500060388b1b085a07fc1c6808903ba2c9c1a7810d0002006400e813123920b5c8b9815d21be2ca402f81e7140d008e0ff8c81088a0e3403882fd00e632c465580d3085205ec011812f074e32a2011c08d26f500760558e8904be3a2a00cc28300dd001e00c802d00a20064017837b005e526c366807100260e341708019005a00bc00e8007142a285c511839f289e068466e802319c21d0ca0990f3028e093c3759157046e0a8c043808b0265008e26a822c800f0074017800728ae531a003c185003a001c016838d082a531c42f8be30cce093c3b4401d871a0b8400c8a1e800f) (ReplayFast.packedGroup 4 0x17400080050102003c13f80cf0436270404184e90f0d00de3fd80170046530c06e917700ba000404580cf25e60a44040800f04e64ee41c4935d10461eac3d282b90a7610cc03040358246012a015ca0b094a27b4334931d005600b650589ed0066282c01684e9094900b68208f2501aa0034038802c80670294965402b93da129401580dd131a0082015c1f709d5008e19a80950001005600b816102de01fc03e8219103a0acc16140138026000400b880700460052009c0132881008e0dd832080271114833882120ce05cc04481a1002a419c0b983a50111002e94680228013002448c863e800700cc00580cd008a000406480130e3a031c015802309d2001c9f2930108ce000c0104033819a0e6a00dc005000100461ac835b1f15003e3ef81fa801b05ac006800f037248fa007c16b001e00fc095400f8a4600341a1835d06b200d400b816b00020044979805b024e001430281590eb219143d682bb0df6003a008c00d06b200d40b5800125e6016c0938005050d0036019816b247e006c1af8001046e003402e801114521a6c1af8001052a08dc98d80170ffa25f200dd31b001a006c01a803f02d6049c4fd812b0c0a04840ac852d06c6468444c400d82d603dc01a8001104600140b5800d0535006e0b5923f023e004402c801b006a)) (q (ReplayFast.packedGroup 3 0x343a008c49f03363dfa004c0030b7a00cc000825d001e4e64008800920e201c4832901521a23fca004c003002216f4019808b001a000401180090056025a004d39904ba1b2c00786b70046001c004939900e201dc0cd8f0f1e763c548688f3c8023000400a8030801301c403b8efb033e3dec00883411f0e1d3c2fd8f691ee618640044003801e008c0008005002e0a8c00189a1004201c42de800700ee2e240cd819f10b20d640134017801e00040029066800f00d4003400f8046005ca6180dd002e003c47d401780020014a4d400f802e008c34980370d62003c06e8067138209fa007c0370d621fec34980170046) (q (ReplayFast.packedGroup 2 0x14009400380061b2c00786b700460004006808b0b7a09740198009053600bc04b802d055624bc00380710bfa111403b801120ca3d0c30b801914220074072839f25de2b6430580c104d601b2008c9f900e21b2c15586cd0d8a003c35b85970b1a004479d8f2f0c2e00743a3895f004a09ac0148521123a) (ReplayFast.packedGroup 1 0x7ca20800103ba002c00d800309aa0012001c00309d2006c002c00f0025000e00780030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32666 : (runProg 6 (evenMask 217) (s32666,get4 s32666 0) p32666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h72 h86 h87 h88 h90 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),Z7423,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4244,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1515,Z5044,Z1515,Z1515⟩,⟨(R u49 Z2548 49),Z5931,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3547,(R (R Z7753 u34 34) u98 98),(R Z188 u72 72)⟩,⟨(R u24 Z988 24),Z4526,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1893,(R Z5211 u87 87),Z1893,Z1893⟩,⟨Z2770,Z6724,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z3742,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1190 24),(R (R Z4768 u72 72) u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2115,(R Z5398 u86 86),Z2115,Z2115⟩,⟨Z2977,Z6905,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z645 79),(R Z4002 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1387,(R Z4889 u72 72),Z1387,Z1387⟩,⟨(R Z2347 u111 111),Z5725,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7130 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z7567,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4294 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u90 Z1545 90),(R Z5086 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),Z6174,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3598,Z7784,(R u65 Z227 65)⟩,⟨(R Z1021 u88 88),(R Z4614 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1934,(R Z5283 u102 102),Z1934,Z1934⟩,⟨Z2806,Z6760,Z2806,Z2806⟩⟩,⟨⟨Z496,Z3800,Z496,Z496⟩,⟨Z1247,(R (R Z4788 u72 72) u86 86),Z1247,Z1247⟩,⟨(R u108 Z2165 108),(R Z5456 u87 87),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,(R (R Z6961 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z692,Z4050,Z692,Z692⟩,⟨Z1414,(R Z4922 u87 87),Z1414,Z1414⟩,⟨(R u112 Z2375 112),(R Z5790 u102 102),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3201,Z7190,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R Z7648 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z926,(R Z4342 u87 87),Z926,Z926⟩,⟨Z1655,Z5140,Z1655,Z1655⟩,⟨Z2678,(R (R Z6495 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z273,Z3663,Z273,Z273⟩,⟨(R u24 Z1078 24),Z4688,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2010,(R (R Z5343 u86 86) u102 102),Z2010,Z2010⟩,⟨(R u24 Z2878 24),Z6814,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1319 90),(R (R Z4808 u72 72) u87 87),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2223 108),Z5606,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),(R (R Z6995 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z713,Z4100,Z713,Z713⟩,⟨(R u90 Z1435 90),(R Z4955 u87 87),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z5814 u102 102),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3224,Z7246,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R (R Z7734 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z972,Z4442,Z972,Z972⟩,⟨Z1811,Z5180,Z1811,Z1811⟩,⟨(R u49 Z2717 49),(R (R Z6566 u34 34) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3703,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1094,(R (R Z4742 u72 72) u102 102),Z1094,Z1094⟩,⟨(R u36 Z2043 36),(R Z5367 u86 86),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u49 Z2921 49),Z6848,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z600 108),Z3885,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u90 Z1335 90),(R Z4854 u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2318,Z5662,Z2318,Z2318⟩,⟨(R u108 Z3111 108),Z7050,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4164,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1491,(R Z5021 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z5840,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z7328,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3299 127),Z7436,(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R (R Z4256 u86 86) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1522 u26 26),(R Z5057 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2571 113),(R (R Z5990 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3559,(R (R Z7758 u34 34) u98 98),(R (R Z192 u72 72) u100 100)⟩,⟨Z1000,Z4544,Z1000,Z1000⟩,⟨Z1912,(R Z5219 u87 87),Z1912,Z1912⟩,⟨Z2776,Z6731,Z2776,Z2776⟩⟩,⟨⟨Z455,Z3749,Z455,Z455⟩,⟨(R u24 Z1194 24),(R Z4773 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2133,(R Z5406 u86 86),Z2133,Z2133⟩,⟨(R Z2990 u26 26),Z6914,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4016 u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1392,(R Z4895 u72 72),Z1392,Z1392⟩,⟨Z2355,Z5733,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R (R Z7135 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,(R (R Z7590 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z877,(R Z4306 u86 86),Z877,Z877⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5099 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7820,(R u65 Z238 65)⟩,⟨Z1032,Z4628,Z1032,Z1032⟩,⟨Z1944,(R (R Z5314 u86 86) u87 87),Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6766,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z504 90),Z3816,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1260 u26 26),(R (R Z4793 u72 72) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2174 108),(R Z5461 u87 87),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3012,Z6978,Z3012,Z3012⟩⟩,⟨⟨Z697,(R Z4060 u86 86),Z697,Z697⟩,⟨(R u90 Z1422 90),Z4935,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2381,(R Z5796 u102 102),Z2381,Z2381⟩,⟨Z3210,Z7199,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3451,Z7672,(R Z87 u98 98)⟩,⟨Z940,(R Z4348 u87 87),Z940,Z940⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2686,(R (R Z6538 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3672,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1082,Z4701,Z1082,Z1082⟩,⟨Z2022,(R Z5350 u86 86),Z2022,Z2022⟩,⟨Z2896,Z6830,Z2896,Z2896⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R u90 Z1323 90),(R Z4827 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z5624 u102 102),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3073,(R (R Z7000 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z717,Z4120,Z717,Z717⟩,⟨Z1445,Z4983,Z1445,Z1445⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5818,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3228,(R (R Z7251 u34 34) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7739 u34 34) u98 98),Z139⟩,⟨(R u24 Z976 24),Z4464,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1815 u100 100),(R (R Z5193 u86 86) u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6670,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3713,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1133 24),(R Z4749 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u112 Z2064 112),(R Z5372 u86 86),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z605,(R Z3976 u72 72),Z605,Z605⟩,⟨(R u90 Z1339 90),(R (R Z4869 u72 72) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2327,Z5693,Z2327,Z2327⟩,⟨Z3115,(R (R Z7058 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z743 79),Z4184,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1495,(R Z5026 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z5855,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R (R Z7343 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R Z7446 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z4268 u86 86),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1529,(R Z5075 u86 86),Z1529,Z1529⟩,⟨(R Z2593 u98 98),(R (R Z6061 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,(R (R Z7766 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1010,(R Z4592 u102 102),Z1010,Z1010⟩,⟨(R Z1920 u102 102),Z5241,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6744,Z2781,Z2781⟩⟩,⟨⟨(R Z480 u26 26),Z3769,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u24 Z1198 24),(R Z4778 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2142,(R Z5415 u86 86),Z2142,Z2142⟩,⟨Z2997,Z6934,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z660 79),(R Z4026 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1400,(R Z4905 u86 86),Z1400,Z1400⟩,⟨Z2365,Z5738,Z2365,Z2365⟩,⟨Z3184,Z7152,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z7595 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),(R Z4320 u87 87),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5125,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6339,Z2645,Z2645⟩⟩,⟨⟨Z261,Z3619,Z261,Z261⟩,⟨Z1048,Z4648,Z1048,Z1048⟩,⟨Z1978,(R (R Z5319 u86 86) u87 87),Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6775,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3842,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1268 90),(R (R Z4798 u72 72) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,(R Z5491 u87 87),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6985,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z705,Z4076,Z705,Z705⟩,⟨Z1426,(R Z4941 u86 86),Z1426,Z1426⟩,⟨(R u112 Z2390 112),(R Z5801 u102 102),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3215,Z7227,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R (R Z7689 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z953,(R Z4362 u87 87),Z953,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5162 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2696 u100 100),(R (R Z6546 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3683,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1086,Z4724,Z1086,Z1086⟩,⟨(R Z2028 u111 111),(R Z5355 u86 86),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2906,(R (R Z6839 u34 34) u98 98),Z2906,Z2906⟩⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,⟨(R u90 Z1327 90),(R Z4838 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5640,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R Z3092 u44 44),Z7025,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z721,(R Z4132 u87 87),Z721,Z721⟩,⟨Z1454,(R Z4993 u102 102),Z1454,Z1454⟩,⟨(R u49 Z2514 49),Z5825,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R (R Z7256 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3506,(R (R Z7744 u34 34) u98 98),(R u36 Z156 36)⟩,⟨Z980,Z4484,Z980,Z980⟩,⟨(R u36 Z1828 36),(R (R Z5199 u86 86) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2743 113),Z6713,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1142,(R Z4756 u72 72),Z1142,Z1142⟩,⟨Z2090,(R (R Z5387 u86 86) u102 102),Z2090,Z2090⟩,⟨(R u113 Z2952 113),Z6878,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3984 u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,(R (R Z4875 u72 72) u102 102),Z1355,Z1355⟩,⟨Z2338,Z5707,Z2338,Z2338⟩,⟨Z3124,Z7080,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),(R Z4194 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1500,Z5030,Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z5866,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7451 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4280 u86 86) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1536,(R Z5081 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6091,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,Z7772,(R u1 Z213 1)⟩,⟨(R Z1017 u88 88),(R Z4600 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1927,Z5261,Z1927,Z1927⟩,⟨(R (R Z2802 u86 86) u102 102),Z6752,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3793,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u24 Z1202 24),(R Z4783 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5441 u87 87),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3003,Z6942,Z3003,Z3003⟩⟩,⟨⟨Z688,(R Z4040 u72 72),Z688,Z688⟩,⟨Z1404,(R Z4912 u102 102),Z1404,Z1404⟩,⟨(R Z2369 u48 48),Z5750,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3197,(R (R Z7178 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R (R Z7643 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z913 u86 86),(R Z4328 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1629,Z5132,Z1629,Z1629⟩,⟨Z2665,(R (R Z6454 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z268,Z3649,Z268,Z268⟩,⟨(R (R Z1072 u86 86) u87 87),Z4668,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2004,(R (R Z5324 u86 86) u87 87),Z2004,Z2004⟩,⟨Z2870,Z6780,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z544 79),Z3849,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1315 90),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2214 u44 44),Z5591,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6991,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z709,(R Z4088 u102 102),Z709,Z709⟩,⟨(R u90 Z1431 90),(R Z4946 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z7236,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R (R Z7694 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z967,Z4424,Z967,Z967⟩,⟨Z1791,Z5167,Z1791,Z1791⟩,⟨Z2700,(R (R Z6558 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3694,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1090 24),(R (R Z4735 u72 72) u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2034,(R Z5362 u86 86),Z2034,Z2034⟩,⟨(R Z2910 u88 88),(R (R Z6844 u34 34) u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z590 u44 44),Z3880,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1331 90),(R (R Z4850 u72 72) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5654 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z7037,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4144,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1479,Z5004,Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z5831,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7290,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3522,(R (R Z7748 u34 34) u98 98),(R u36 Z161 36)⟩,⟨Z984,Z4504,Z984,Z984⟩,⟨Z1871,(R Z5205 u86 86),Z1871,Z1871⟩,⟨Z2753,Z6718,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3735,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1186 24),(R Z4762 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2108,(R Z5391 u86 86),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6886,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z3988 u72 72) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1376,(R Z4884 u72 72),Z1376,Z1376⟩,⟨(R Z2342 u111 111),(R Z5720 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3140 63),Z7116,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4210,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1508,Z5037,Z1508,Z1508⟩,⟨(R u49 Z2542 49),Z5903,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z7392,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u112 Z3296 112) 127),(R (R Z7424 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4248,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1516,Z5048,Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z5943,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3553,(R (R Z7755 u34 34) u98 98),(R (R Z189 u72 72) u100 100)⟩,⟨(R u24 Z989 24),Z4528,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1894,(R (R Z5213 u87 87) u102 102),Z1894,Z1894⟩,⟨Z2773,Z6727,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z449 65),Z3745,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1191 24),(R (R Z4769 u72 72) u87 87),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2121,(R Z5400 u86 86),Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6906,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4004 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1388,(R Z4891 u72 72),Z1388,Z1388⟩,⟨Z2348,Z5726,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z7131 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R (R Z7578 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4296 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1550 u86 86),(R Z5087 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),(R (R Z6194 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,Z7799,(R u65 Z232 65)⟩,⟨(R Z1022 u88 88),(R Z4616 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1938,(R Z5284 u102 102),Z1938,Z1938⟩,⟨(R u63 Z2808 63),Z6761,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3810,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1248,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1248,Z1248⟩,⟨(R u108 Z2166 108),(R Z5457 u87 87),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3009 90),Z6971,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z694,Z4052,Z694,Z694⟩,⟨(R Z1415 u26 26),Z4924,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u112 Z2377 112),(R Z5791 u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3203,Z7191,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R (R Z7649 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z934,(R Z4343 u87 87),Z934,Z934⟩,⟨(R Z1656 u88 88),Z5141,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,Z6523,Z2680,Z2680⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3665,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1079 24),Z4692,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2015,(R Z5345 u86 86),Z2015,Z2015⟩,⟨Z2886,(R (R Z6819 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1320 90),(R (R Z4810 u72 72) u87 87),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2224 108),(R Z5618 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),(R (R Z6997 u34 34) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z714,Z4104,Z714,Z714⟩,⟨Z1437,(R Z4959 u87 87),Z1437,Z1437⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z5815 u102 102),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3225,(R (R Z7248 u34 34) u98 98),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R (R Z7735 u34 34) u98 98),(R u65 Z128 65)⟩,⟨Z973,Z4448,Z973,Z973⟩,⟨(R Z1812 u100 100),Z5182,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6567 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z3704,Z366,Z366⟩,⟨Z1095,(R Z4744 u72 72),Z1095,Z1095⟩,⟨Z2046,(R Z5368 u86 86),Z2046,Z2046⟩,⟨(R u49 Z2927 49),Z6850,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u108 Z601 108),Z3886,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u90 Z1336 90),(R Z4856 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2319,(R Z5674 u102 102),Z2319,Z2319⟩,⟨Z3112,Z7051,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z737 15),Z4168,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1492,(R Z5022 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z5845,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z7332,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u112 Z3300 112) 127),Z7442,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4262 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1525 u26 26),(R Z5058 u87 87),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2572 113),(R (R Z5991 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3560,(R (R Z7763 u34 34) u98 98),(R (R Z193 u72 72) u100 100)⟩,⟨Z1004,Z4546,Z1004,Z1004⟩,⟨Z1913,(R Z5220 u87 87),Z1913,Z1913⟩,⟨Z2777,Z6732,Z2777,Z2777⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u24 Z1195 24),(R (R Z4775 u72 72) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2134,(R Z5407 u86 86),Z2134,Z2134⟩,⟨(R Z2991 u26 26),Z6915,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4020 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1393,(R Z4896 u72 72),Z1393,Z1393⟩,⟨Z2356,Z5735,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R (R Z7591 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R Z885 u26 26),(R Z4310 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5116,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6309 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7839,(R u65 Z239 65)⟩,⟨Z1037,Z4632,Z1037,Z1037⟩,⟨(R Z1946 u34 34),(R (R Z5315 u86 86) u87 87),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,⟨(R u90 Z1262 90),(R (R Z4794 u72 72) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2175 108),(R Z5462 u87 87),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨Z702,(R Z4062 u87 87),Z702,Z702⟩,⟨(R u90 Z1423 90),(R (R Z4937 u86 86) u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2384,(R Z5797 u102 102),Z2384,Z2384⟩,⟨Z3211,Z7200,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7683,Z88⟩,⟨Z941,(R Z4352 u87 87),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2688,(R (R Z6539 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3677,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1083,Z4703,Z1083,Z1083⟩,⟨(R Z2024 u111 111),(R Z5351 u86 86),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2897,Z6832,Z2897,Z2897⟩⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,⟨(R u90 Z1324 90),(R Z4831 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2272 108),Z5626,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3075,Z7007,Z3075,Z3075⟩⟩,⟨⟨Z718,Z4122,Z718,Z718⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z5821,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3229,(R (R Z7253 u34 34) u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R Z7740 u34 34) u98 98),Z141⟩,⟨(R u24 Z977 24),Z4468,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1817,(R Z5195 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6691,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z375,Z3716,Z375,Z375⟩,⟨(R u24 Z1135 24),(R Z4751 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5382 u86 86) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z6866,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3978 u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 Z1340 90),(R (R Z4870 u72 72) u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2329,Z5697,Z2329,Z2329⟩,⟨(R u108 Z3116 108),Z7067,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4188,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1496,(R Z5027 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z5856,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7345,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7447 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4270 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1530,(R Z5077 u86 86),Z1530,Z1530⟩,⟨Z2594,(R (R Z6062 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z207 1),Z3578,(R (R Z7767 u34 34) u98 98),(R u1 Z207 1)⟩,⟨Z1011,(R Z4594 u102 102),Z1011,Z1011⟩,⟨(R Z1922 u102 102),Z5245,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6745,Z2790,Z2790⟩⟩,⟨⟨Z481,Z3771,Z481,Z481⟩,⟨(R u24 Z1199 24),(R Z4779 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2143,(R Z5416 u86 86),Z2143,Z2143⟩,⟨(R u90 Z2998 90),Z6935,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z669,(R Z4028 u72 72),Z669,Z669⟩,⟨Z1401,Z4908,Z1401,Z1401⟩,⟨Z2366,Z5740,Z2366,Z2366⟩,⟨Z3194,Z7155,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,(R (R Z7596 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R Z889 u26 26),(R Z4322 u87 87),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z6410 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3620,Z262,Z262⟩,⟨Z1069,Z4656,Z1069,Z1069⟩,⟨Z1996,(R (R Z5320 u86 86) u87 87),Z1996,Z1996⟩,⟨(R u127 Z2846 127),Z6776,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3845,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1273,(R (R Z4800 u72 72) u87 87),Z1273,Z1273⟩,⟨(R Z2210 u44 44),(R Z5501 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),Z6988,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z706,Z4078,Z706,Z706⟩,⟨Z1427,(R (R Z4943 u86 86) u102 102),Z1427,Z1427⟩,⟨Z2393,(R Z5802 u102 102),Z2393,Z2393⟩,⟨Z3216,(R (R Z7228 u34 34) u98 98),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R (R Z7690 u34 34) u98 98),(R u1 Z102 1)⟩,⟨(R Z964 u87 87),(R Z4364 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5163 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2697 u100 100),(R (R Z6547 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3684,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1087 24),Z4728,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2029 u111 111),(R Z5356 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2907 u88 88),(R (R Z6840 u34 34) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z586,Z3876,Z586,Z586⟩,⟨(R u90 Z1328 90),(R (R Z4840 u72 72) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5642,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R Z3094 u44 44),Z7032,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z722,Z4138,Z722,Z722⟩,⟨Z1470,Z4997,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z5826,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z7263,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z158,Z3517,(R (R Z7745 u34 34) u98 98),Z158⟩,⟨(R u24 Z981 24),Z4488,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z1837 36),(R Z5200 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2744 113),Z6714,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1183 24),(R Z4757 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2104,(R (R Z5388 u86 86) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6881,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3985 u72 72) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1364,(R Z4876 u72 72),Z1364,Z1364⟩,⟨Z2339,(R Z5717 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R (R Z7097 u34 34) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4196 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1502,Z5031,Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z5867,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R Z7358 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R (R Z7452 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4282 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u90 Z1538 90),(R Z5082 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2608 49),(R (R Z6130 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z7776,(R u65 Z221 65)⟩,⟨(R Z1018 u88 88),(R Z4602 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1928,Z5265,Z1928,Z1928⟩,⟨(R (R Z2803 u86 86) u102 102),Z6753,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z485 u26 26),Z3794,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u24 Z1204 24),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2159 u44 44),(R Z5443 u87 87),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3004 90),Z6943,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z689,(R Z4044 u72 72),Z689,Z689⟩,⟨Z1411,Z4919,Z1411,Z1411⟩,⟨(R Z2370 u48 48),Z5751,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3198,Z7184,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R (R Z7644 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z917,(R (R Z4334 u87 87) u102 102),Z917,Z917⟩,⟨Z1644,Z5136,Z1644,Z1644⟩,⟨(R u36 Z2666 36),(R (R Z6455 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z270,Z3652,Z270,Z270⟩,⟨(R Z1074 u86 86),Z4672,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2006,(R (R Z5325 u86 86) u87 87),Z2006,Z2006⟩,⟨Z2871,(R (R Z6783 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z545 79),Z3854,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1316 90),(R (R Z4805 u72 72) u87 87),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2217 108),(R Z5599 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),(R (R Z6992 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z710,Z4092,Z710,Z710⟩,⟨(R u90 Z1432 90),(R Z4950 u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5808 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,Z7237,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z7695 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z969 u87 87),Z4428,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1808,Z5169,Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3697,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u24 Z1091 24),(R (R Z4736 u72 72) u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u36 Z2036 36),(R (R Z5364 u86 86) u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2911 u88 88),(R (R Z6845 u34 34) u98 98),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z593,Z3881,Z593,Z593⟩,⟨(R u90 Z1332 90),(R Z4851 u72 72),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2295,Z5655,Z2295,Z2295⟩,⟨Z3106,Z7038,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z730 15),Z4146,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1481,Z5007,Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z5836,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7296,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z162,Z3524,(R (R Z7750 u34 34) u98 98),Z162⟩,⟨Z985,Z4512,Z985,Z985⟩,⟨Z1873,(R Z5206 u86 86),Z1873,Z1873⟩,⟨Z2761,Z6719,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1187 24),(R Z4763 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2109,(R Z5392 u86 86),Z2109,Z2109⟩,⟨Z2961,(R (R Z6891 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3990 u72 72) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1377,(R Z4886 u72 72),Z1377,Z1377⟩,⟨(R Z2343 u111 111),(R Z5722 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7118 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4224,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1509,Z5040,Z1509,Z1509⟩,⟨(R u49 Z2543 49),Z5907,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z7395,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),Z7433,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z4254 u86 86) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1520,Z5049,Z1520,Z1520⟩,⟨(R u113 Z2568 113),Z5982,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3555,(R (R Z7756 u34 34) u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨Z998,Z4530,Z998,Z998⟩,⟨Z1897,(R Z5214 u87 87),Z1897,Z1897⟩,⟨Z2774,Z6728,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z450 65),Z3746,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1192 24),(R Z4771 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2130,(R Z5401 u86 86),Z2130,Z2130⟩,⟨(R Z2988 u26 26),(R (R Z6907 u34 34) u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4006 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1389,(R Z4892 u72 72),Z1389,Z1389⟩,⟨Z2353,Z5727,Z2353,Z2353⟩,⟨(R u127 Z3163 127),(R (R Z7133 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7588 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z864,(R Z4302 u86 86),Z864,Z864⟩,⟨Z1553,(R Z5090 u87 87),Z1553,Z1553⟩,⟨(R u113 Z2624 113),(R (R Z6195 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z7804,(R u65 Z233 65)⟩,⟨Z1025,(R Z4620 u102 102),Z1025,Z1025⟩,⟨Z1939,Z5287,Z1939,Z1939⟩,⟨(R u63 Z2811 63),Z6762,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3813,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1256 u26 26),(R (R Z4791 u72 72) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2168,(R Z5458 u87 87),Z2168,Z2168⟩,⟨(R u90 Z3010 90),(R (R Z6972 u34 34) u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z695,Z4056,Z695,Z695⟩,⟨(R Z1418 u26 26),Z4926,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2378 112),(R Z5794 u102 102),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R (R Z7192 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R (R Z7650 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z935,(R Z4344 u87 87),Z935,Z935⟩,⟨(R Z1657 u88 88),Z5142,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2682,(R (R Z6534 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3666,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1080 24),Z4698,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2016,(R Z5346 u86 86),Z2016,Z2016⟩,⟨Z2888,Z6822,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1321 90),(R (R Z4811 u72 72) u87 87),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2225 108),(R Z5619 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,(R (R Z6998 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z715,Z4112,Z715,Z715⟩,⟨Z1438,Z4980,Z1438,Z1438⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5816 u102 102),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3226,(R (R Z7249 u34 34) u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R (R Z7737 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z974,Z4452,Z974,Z974⟩,⟨(R Z1813 u100 100),Z5184,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z6619,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3706,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1096,(R Z4745 u72 72),Z1096,Z1096⟩,⟨(R u36 Z2049 36),(R Z5370 u86 86),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2930 49),Z6852,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z602,(R Z3915 u87 87),Z602,Z602⟩,⟨(R u90 Z1337 90),(R Z4857 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2321,(R Z5678 u102 102),Z2321,Z2321⟩,⟨(R u108 Z3113 108),Z7052,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4172,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1493,(R Z5023 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z5846,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R (R Z7333 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,(R (R Z7444 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4264 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1526 u26 26),Z5070,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2574 113),Z5994,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z194,Z3561,(R (R Z7764 u34 34) u98 98),Z194⟩,⟨Z1005,Z4548,Z1005,Z1005⟩,⟨(R Z1918 u102 102),(R Z5221 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2778,Z6737,Z2778,Z2778⟩⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,⟨(R u24 Z1196 24),(R Z4776 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2135,(R Z5410 u86 86),Z2135,Z2135⟩,⟨Z2992,Z6916,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z658 79),(R Z4022 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1394,(R Z4901 u72 72),Z1394,Z1394⟩,⟨Z2357,Z5736,Z2357,Z2357⟩,⟨Z3175,Z7139,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R (R Z7593 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R Z886 u26 26),(R Z4312 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5121,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3616,Z244,Z244⟩,⟨Z1045,Z4640,Z1045,Z1045⟩,⟨(R Z1950 u34 34),(R (R Z5316 u86 86) u87 87),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u127 Z2834 127),Z6768,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨(R u90 Z1264 90),(R (R Z4796 u72 72) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2178 108),(R Z5463 u87 87),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3024 63),Z6981,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z703,(R Z4064 u87 87),Z703,Z703⟩,⟨(R u90 Z1424 90),(R Z4939 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2386 112),(R Z5799 u102 102),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3212,Z7201,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z7684,(R u1 Z91 1)⟩,⟨Z951,(R Z4358 u87 87),Z951,Z951⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2691,(R (R Z6542 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3680,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1084,Z4704,Z1084,Z1084⟩,⟨(R Z2025 u111 111),(R Z5352 u86 86),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2899,Z6835,Z2899,Z2899⟩⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,⟨(R u90 Z1325 90),(R Z4833 u72 72),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5636,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3082,Z7018,Z3082,Z3082⟩⟩,⟨⟨Z719,(R Z4126 u86 86),Z719,Z719⟩,⟨Z1452,Z4989,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z5822,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),(R (R Z7254 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3501,(R (R Z7741 u34 34) u98 98),(R u36 Z148 36)⟩,⟨Z978,Z4470,Z978,Z978⟩,⟨(R u36 Z1824 36),(R Z5196 u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨(R u24 Z1136 24),(R (R Z4752 u72 72) u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2083,(R (R Z5383 u86 86) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6870,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3980 u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1341,(R (R Z4871 u72 72) u102 102),Z1341,Z1341⟩,⟨Z2330,Z5699,Z2330,Z2330⟩,⟨(R u108 Z3117 108),(R (R Z7072 u34 34) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4190 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1497,(R Z5028 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z5860,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z7350,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z7449 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4272 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u90 Z1532 90),(R (R Z5079 u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),(R (R Z6063 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3579,(R (R Z7768 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z1012,(R Z4596 u102 102),Z1012,Z1012⟩,⟨Z1923,(R Z5259 u102 102),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6748,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3773,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u24 Z1200 24),(R Z4781 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2146,(R Z5432 u87 87),Z2146,Z2146⟩,⟨(R u90 Z3001 90),(R (R Z6936 u34 34) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z671,(R Z4032 u72 72),Z671,Z671⟩,⟨Z1402,Z4909,Z1402,Z1402⟩,⟨Z2367,Z5742,Z2367,Z2367⟩,⟨Z3195,Z7176,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R (R Z7633 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u90 Z904 90),(R Z4324 u87 87),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1606,(R Z5129 u102 102),Z1606,Z1606⟩,⟨Z2652,(R (R Z6411 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨(R (R Z1070 u86 86) u87 87),Z4664,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2001,(R (R Z5321 u86 86) u87 87),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6777,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3847,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1274,(R (R Z4801 u72 72) u87 87),Z1274,Z1274⟩,⟨(R Z2211 u44 44),(R Z5506 u87 87),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),Z6989,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨Z1428,(R Z4944 u86 86),Z1428,Z1428⟩,⟨(R Z2399 u102 102),(R Z5804 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3217,Z7234,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,(R (R Z7691 u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R Z965 u87 87),(R Z4366 u87 87),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1765,(R Z5164 u102 102),Z1765,Z1765⟩,⟨(R Z2698 u100 100),(R (R Z6554 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1088 24),Z4732,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2030,(R Z5360 u86 86),Z2030,Z2030⟩,⟨(R Z2908 u88 88),(R (R Z6841 u34 34) u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z587 u44 44),Z3878,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1329 90),(R Z4843 u72 72),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2284 108),Z5644,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3096 u44 44),Z7034,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z5827,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7275,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3519,(R (R Z7746 u34 34) u98 98),(R u36 Z159 36)⟩,⟨(R u24 Z982 24),Z4492,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z5201 u86 86),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u113 Z2745 113),Z6715,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3724,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1184 24),(R (R Z4759 u72 72) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2105,(R (R Z5389 u86 86) u102 102),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z612,(R (R Z3986 u72 72) u86 86),Z612,Z612⟩,⟨Z1366,(R Z4877 u72 72),Z1366,Z1366⟩,⟨Z2340,(R Z5718 u102 102),Z2340,Z2340⟩,⟨(R u63 Z3127 63),Z7107,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4204,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z5883,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z7360 u34 34) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z7459,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4284 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u90 Z1539 90),(R Z5083 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7781,(R u65 Z225 65)⟩,⟨(R Z1019 u88 88),(R Z4604 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1932,Z5266,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6754 u34 34) u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z486,Z3797,Z486,Z486⟩,⟨(R u24 Z1205 24),(R (R Z4786 u72 72) u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5447 u87 87),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u90 Z3006 90),Z6944,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z690,(R Z4046 u72 72),Z690,Z690⟩,⟨Z1412,Z4920,Z1412,Z1412⟩,⟨(R Z2371 u48 48),Z5752,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3199,Z7185,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R (R Z7645 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z922,(R (R Z4336 u87 87) u102 102),Z922,Z922⟩,⟨(R Z1653 u88 88),Z5137,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2667 36),Z6467,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z271,Z3654,Z271,Z271⟩,⟨(R Z1075 u87 87),Z4676,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2007,(R (R Z5326 u86 86) u87 87),Z2007,Z2007⟩,⟨(R u24 Z2872 24),Z6791,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3858,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1317 90),(R (R Z4806 u72 72) u87 87),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2218 108),Z5601,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),(R (R Z6993 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z711,Z4094,Z711,Z711⟩,⟨(R u90 Z1433 90),(R Z4951 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z5809 u102 102),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3222,(R (R Z7238 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R (R Z7696 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z970,(R Z4436 u102 102),Z970,Z970⟩,⟨Z1809,Z5177,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R Z6562 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3699,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1092 24),(R Z4738 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u36 Z2037 36),(R Z5365 u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2912,(R (R Z6846 u34 34) u98 98),Z2912,Z2912⟩⟩,⟨⟨Z594,Z3882,Z594,Z594⟩,⟨(R u90 Z1333 90),(R Z4852 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2300,Z5656,Z2300,Z2300⟩,⟨(R u108 Z3107 108),Z7041,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4156 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1482,Z5010,Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z5837,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R Z7297 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z175,Z3525,(R (R Z7751 u34 34) u98 98),Z175⟩,⟨Z986,(R Z4518 u102 102),Z986,Z986⟩,⟨Z1880,(R Z5207 u86 86),Z1880,Z1880⟩,⟨Z2767,Z6720,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z441 65),Z3739,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1188 24),(R Z4765 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2110,(R Z5395 u86 86),Z2110,Z2110⟩,⟨Z2965,Z6897,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3992 u72 72) u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1382,(R Z4887 u72 72),Z1382,Z1382⟩,⟨(R Z2344 u111 111),(R Z5723 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7128 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z758,Z4232,Z758,Z758⟩,⟨Z1510,Z5041,Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z5911,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7396,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3298 112) 127),(R (R Z7434 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4255 u86 86) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1521 u26 26),Z5050,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2569 113),Z5987,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3557,(R (R Z7757 u34 34) u98 98),(R Z191 u100 100)⟩,⟨Z999,Z4534,Z999,Z999⟩,⟨Z1911,(R Z5215 u87 87),Z1911,Z1911⟩,⟨Z2775,Z6729,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z3747,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1193 24),(R Z4772 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2131,(R Z5405 u86 86),Z2131,Z2131⟩,⟨(R Z2989 u26 26),Z6908,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4008 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1390,(R Z4893 u72 72),Z1390,Z1390⟩,⟨Z2354,Z5731,Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R (R Z7134 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R (R Z7589 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z876,(R Z4304 u86 86),Z876,Z876⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5091 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z7813,(R u65 Z237 65)⟩,⟨Z1031,Z4624,Z1031,Z1031⟩,⟨Z1940,Z5310,Z1940,Z1940⟩,⟨(R u63 Z2814 63),Z6764,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3814,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1259 u26 26),(R (R Z4792 u72 72) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,(R Z5459 u87 87),Z2172,Z2172⟩,⟨(R u90 Z3011 90),Z6975,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z696,(R Z4058 u86 86),Z696,Z696⟩,⟨(R u90 Z1421 90),(R Z4928 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2380,(R Z5795 u102 102),Z2380,Z2380⟩,⟨Z3209,Z7193,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R (R Z7651 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z939,(R Z4346 u87 87),Z939,Z939⟩,⟨Z1659,Z5146,Z1659,Z1659⟩,⟨Z2684,(R (R Z6535 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3670,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1081,Z4700,Z1081,Z1081⟩,⟨Z2019,(R Z5349 u86 86),Z2019,Z2019⟩,⟨Z2891,(R (R Z6829 u34 34) u98 98),Z2891,Z2891⟩⟩,⟨⟨Z562,Z3864,Z562,Z562⟩,⟨(R u90 Z1322 90),(R (R Z4812 u72 72) u87 87),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2241 u111 111),(R Z5623 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3071,(R (R Z6999 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z716,Z4116,Z716,Z716⟩,⟨Z1439,(R Z4982 u102 102),Z1439,Z1439⟩,⟨(R u112 (R u108 Z2499 108) 112),Z5817,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3227,(R (R Z7250 u34 34) u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R (R Z7738 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u24 Z975 24),Z4460,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1814 u100 100),Z5192,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z6663,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3708,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1130 24),(R Z4746 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2054 u48 48),(R Z5371 u86 86),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u49 Z2932 49),Z6859,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z604 108),Z3942,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 Z1338 90),(R Z4858 u72 72),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2326,Z5692,Z2326,Z2326⟩,⟨(R u108 Z3114 108),Z7056,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4180,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1494,(R Z5024 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z5854,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z7340,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7445 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),(R Z4266 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u90 Z1527 90),(R (R Z5073 u86 86) u87 87),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2576 113),Z6042,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R (R Z7765 u34 34) u98 98),(R u1 Z200 1)⟩,⟨Z1006,Z4550,Z1006,Z1006⟩,⟨(R Z1919 u102 102),Z5236,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2779,(R (R Z6738 u34 34) u98 98),Z2779,Z2779⟩⟩,⟨⟨Z474,Z3765,Z474,Z474⟩,⟨(R u24 Z1197 24),(R Z4777 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2136,(R Z5411 u86 86),Z2136,Z2136⟩,⟨(R u90 Z2995 90),(R (R Z6922 u34 34) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4024 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1399,(R Z4902 u72 72),Z1399,Z1399⟩,⟨Z2358,Z5737,Z2358,Z2358⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R Z7594 u34 34) u98 98),Z35⟩,⟨Z887,(R Z4318 u87 87),Z887,Z887⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5122,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1046,Z4644,Z1046,Z1046⟩,⟨Z1977,(R (R (R Z5318 u86 86) u87 87) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z6769 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3830,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1265 90),(R (R Z4797 u72 72) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2187 u98 98),(R (R Z5479 u87 87) u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),(R (R Z6982 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z704,Z4072,Z704,Z704⟩,⟨Z1425,(R Z4940 u86 86),Z1425,Z1425⟩,⟨(R u112 Z2387 112),(R Z5800 u102 102),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3214,(R (R Z7217 u34 34) u98 98),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R (R Z7688 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z952,(R Z4360 u87 87),Z952,Z952⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z6543 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z300,Z3682,Z300,Z300⟩,⟨Z1085,Z4708,Z1085,Z1085⟩,⟨(R Z2027 u111 111),(R (R Z5354 u86 86) u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2902,Z6836,Z2902,Z2902⟩⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,⟨(R u90 Z1326 90),(R Z4836 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5638,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3086,Z7020,Z3086,Z3086⟩⟩,⟨⟨Z720,(R Z4130 u87 87),Z720,Z720⟩,⟨Z1453,Z4991,Z1453,Z1453⟩,⟨(R u49 Z2511 49),Z5823,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R (R Z7255 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3505,(R (R Z7742 u34 34) u98 98),(R u36 Z150 36)⟩,⟨Z979,(R Z4480 u102 102),Z979,Z979⟩,⟨(R u36 Z1825 36),(R Z5197 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),Z6703,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1141,(R (R Z4753 u72 72) u87 87),Z1141,Z1141⟩,⟨Z2084,(R (R Z5384 u86 86) u102 102),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6871,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z609 108),(R Z3982 u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1343,(R (R Z4874 u72 72) u102 102),Z1343,Z1343⟩,⟨Z2331,Z5700,Z2331,Z2331⟩,⟨Z3119,Z7078,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z747 79),(R Z4192 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1499,Z5029,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5861,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7450 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4278 u86 86) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1533 90),(R Z5080 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),Z6087,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3585,Z7770,(R u1 Z212 1)⟩,⟨Z1016,(R Z4598 u102 102),Z1016,Z1016⟩,⟨Z1926,Z5260,Z1926,Z1926⟩,⟨(R Z2801 u86 86),Z6749,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z483 u26 26),Z3774,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u24 Z1201 24),(R Z4782 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2155,(R Z5436 u87 87),Z2155,Z2155⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨Z683,(R Z4038 u72 72),Z683,Z683⟩,⟨Z1403,Z4910,Z1403,Z1403⟩,⟨Z2368,Z5744,Z2368,Z2368⟩,⟨Z3196,Z7177,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z7641,(R u1 Z40 1)⟩,⟨(R u90 Z905 90),(R Z4326 u87 87),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u24 Z1617 24),Z5131,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u36 Z2664 36),Z6439,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z267,Z3644,Z267,Z267⟩,⟨(R (R Z1071 u86 86) u87 87),Z4666,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2002,(R (R Z5322 u86 86) u87 87),Z2002,Z2002⟩,⟨Z2859,Z6778,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z543 79),Z3848,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1287,(R (R Z4802 u72 72) u87 87),Z1287,Z1287⟩,⟨(R Z2212 u44 44),(R Z5507 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6990,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z708,(R Z4086 u102 102),Z708,Z708⟩,⟨Z1430,(R Z4945 u86 86),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,Z7235,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R (R Z7693 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R Z966 u87 87),(R Z4368 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u36 Z1770 36),Z5166,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2699 u100 100),(R (R Z6555 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3690,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1089 24),(R Z4734 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u36 Z2031 36),(R Z5361 u86 86),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2909 u88 88),(R (R Z6842 u34 34) u98 98),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z588 u44 44),Z3879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1330 90),(R Z4848 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5645,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u108 Z3100 108),Z7036,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4142,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1478,(R Z5003 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z5830,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7287,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3521,(R (R Z7747 u34 34) u98 98),(R u36 Z160 36)⟩,⟨(R u24 Z983 24),Z4496,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5202 u86 86),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2750,Z6716,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1185 24),(R Z4761 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2107,(R Z5390 u86 86),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,(R (R Z3987 u72 72) u86 86),Z618,Z618⟩,⟨Z1369,(R Z4883 u72 72),Z1369,Z1369⟩,⟨Z2341,(R Z5719 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R (R Z7108 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4208,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1504,Z5035,Z1504,Z1504⟩,⟨Z2541,Z5895,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R Z7361 u34 34) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,Z7486,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4288 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1542,(R Z5085 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2621 113),Z6155,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z7783,(R u65 Z226 65)⟩,⟨Z1020,(R Z4612 u102 102),Z1020,Z1020⟩,⟨Z1933,(R Z5278 u102 102),Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6757,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z491 90),Z3799,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1235,(R (R Z4787 u72 72) u86 86),Z1235,Z1235⟩,⟨(R u108 Z2163 108),(R (R Z5455 u87 87) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3007 90),Z6945,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z691,(R Z4048 u72 72),Z691,Z691⟩,⟨Z1413,(R Z4921 u86 86),Z1413,Z1413⟩,⟨(R Z2372 u48 48),(R Z5789 u102 102),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3200,Z7186,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R (R Z7646 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z925,(R Z4340 u87 87),Z925,Z925⟩,⟨(R Z1654 u88 88),(R Z5139 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,(R (R Z6494 u34 34) u98 98),Z2669,Z2669⟩⟩,⟨⟨Z272,Z3661,Z272,Z272⟩,⟨(R u24 Z1077 24),Z4684,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2009,(R Z5341 u86 86),Z2009,Z2009⟩,⟨(R u24 Z2875 24),(R (R Z6808 u34 34) u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z551 79),Z3859,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1318 90),(R (R Z4807 u72 72) u87 87),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2219 108),Z5603,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),(R (R Z6994 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z712,Z4098,Z712,Z712⟩,⟨(R u90 Z1434 90),(R Z4953 u87 87),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z5810 u102 102),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3223,Z7245,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R (R Z7733 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u24 Z971 24),Z4440,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1810,Z5178,Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R (R Z6563 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3701,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1093,(R Z4740 u72 72),Z1093,Z1093⟩,⟨(R u36 Z2042 36),(R Z5366 u86 86),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u49 Z2920 49),(R (R Z6847 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3883,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1334 90),(R Z4853 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2316,Z5661,Z2316,Z2316⟩,⟨(R u108 Z3109 108),(R (R Z7043 u34 34) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4160,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1483,Z5011,Z1483,Z1483⟩,⟨(R u113 Z2528 113),Z5838,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R Z7322 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z181,Z3546,(R (R Z7752 u34 34) u98 98),Z181⟩,⟨(R u24 Z987 24),Z4522,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1892,(R Z5210 u87 87),Z1892,Z1892⟩,⟨Z2768,(R (R Z6721 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3741,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1189 24),(R Z4767 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2112,(R Z5396 u86 86),Z2112,Z2112⟩,⟨Z2966,Z6902,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z634 15),(R Z4000 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1383,(R Z4888 u72 72),Z1383,Z1383⟩,⟨(R Z2345 u111 111),(R Z5724 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7129 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4236,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1514,Z5042,Z1514,Z1514⟩,⟨(R u49 Z2546 49),(R (R Z5915 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R (R Z7413 u34 34) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32666 ok32666)
