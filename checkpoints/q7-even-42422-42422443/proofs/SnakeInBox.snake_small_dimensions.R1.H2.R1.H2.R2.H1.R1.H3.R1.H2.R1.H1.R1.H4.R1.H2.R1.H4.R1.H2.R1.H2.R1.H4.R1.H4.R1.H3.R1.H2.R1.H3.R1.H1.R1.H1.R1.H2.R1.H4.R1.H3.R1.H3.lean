import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350381572140) (lf 57349) (lf 57349)) (node (lf 3691307015) (lf 837755296490553372) (lf 3691307015) (lf 3691307015)) (node (lf 44535388905489) (lf 9150666037728258162766) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980599029) (lf 134151425392676) (lf 16980599029) (lf 16980599029))) (node (node (lf 79174032212100) (lf 981897981551394894) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 98961684070444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1679517) (lf 76974940848136) (lf 1679517) (lf 1679517)) (node (lf 3227941) (lf 15838576696) (lf 3227941) (lf 3227941))) (node (node (lf 10035389081661512728584) (lf 9150395787665754980368) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816351084699) (lf 7379517383576880857140) (lf 102816351084699) (lf 102816351084699)) (node (lf 68727060930637) (lf 738667310071709708) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 12550627467) (lf 1080959575597105176) (lf 12550627467) (lf 12550627467)) (node (lf 110514207752328) (lf 8043699252721969889338) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528305913909) (lf 7748434233061047418900) (lf 66528305913909) (lf 66528305913909)) (lf 878300893047848976))) (node (node (node (lf 1335435) (lf 1116988376039227438) (lf 1335435) (lf 1335435)) (node (lf 162731479318536) (lf 7600869292068403839004) (lf 162731479318536) (lf 162731479318536)) (node (lf 1089990970752647314) (lf 9150666044325327929434) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974943) (lf 9002956955159259398182) (lf 974943) (lf 974943))) (node (node (lf 11476787339) (lf 1080983770423492698) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 927851479636181036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023))) (node (node (lf 12013723795) (lf 9150503874056812068880) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 8043699249423435006004) (lf 565315) (lf 565315)) (node (lf 1135039063399416012) (lf 909804095509299212) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3473755)) (node (node (lf 10537361549) (lf 981884780365135896) (lf 10537361549) (lf 10537361549)) (node (lf 8043708269824413548682) (lf 927851480038883400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982748852) (lf 9002893894868871446548) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107214463729688))) (node (node (node (lf 10000343173) (lf 107214598209590) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 945837291984273428) (lf 16577650887) (lf 16577650887)) (node (lf 3326211) (lf 11409162282) (lf 3326211) (lf 3326211))) (node (node (lf 86321394720907) (lf 1080943082922508304) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 131948912214060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778560549) (lf 74772159856648) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 9003074068540780544074) (lf 3391803) (lf 3391803))) (node (node (lf 83418980840616371656237060) (lf 9150566924451595370512) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023)) (lf 3539313)) (node (node (lf 516111) (lf 1117002666804314136) (lf 516111) (lf 516111)) (node (lf 12249124497688531337228) (lf 9298140907827865796680) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150697582724241866934) (lf 747687701855387684) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138551552344088))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 1080949679992766492) (lf 16040452263) (lf 16040452263)) (node (lf 14698569883) (lf 945866978798223434) (lf 14698569883) (lf 14698569883)) (node (lf 3473689) (lf 909834881834975288) (lf 3473689) (lf 3473689))) (node (node (lf 9731956875) (lf 927820693310373904) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 837765193840148526) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 9002956938666584981512) (lf 7315742795) (lf 7315742795)) (lf 3424585)) (node (node (lf 963870385950048390) (lf 100059182366744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 7600977392753112088630) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 90169885884436) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 1400995) (lf 131948912214040) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 8855419052257054507084) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980598971) (lf 11006312484) (lf 16980598971) (lf 16980598971)) (lf 1116999920441557020)))) (node (node (node (node (lf 155659) (lf 878300895061114926) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 85767544471580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396576851988690042896) (lf 1117010363385823316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549869) (lf 801731996895559718) (lf 16980549869) (lf 16980549869))) (node (node (lf 109960827576454) (lf 117660831105108) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213615283) (lf 1116991671687872556) (lf 133603213615283) (lf 133603213615283)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 3375401) (lf 9002902928456405270596) (lf 3375401) (lf 3375401))) (node (node (lf 9731940489) (lf 9150422809263519252496) (lf 9731940489) (lf 9731940489)) (node (lf 1532061) (lf 837768492375031860) (lf 1532061) (lf 1532061)) (node (lf 110016382146554406048989228) (lf 747674507715854348) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445)) (node (node (lf 1286173) (lf 837768490630152216) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918146) (lf 1135009369000935482) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 112434676557187076642734132) (lf 882786895388934164) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 79170474631184))) (node (node (node (lf 7158066364012550996100) (lf 819754099167117364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438613270539) (lf 8855247889082935050268) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327135158293) (lf 891787499385962504) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056431) (lf 7748434245155675324458) (lf 2056431) (lf 2056431))) (node (node (lf 13624500363) (lf 1117024662070427760) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 1117002666804314156) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990891) (lf 91268592222216) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 13288210502) (lf 3506479) (lf 3506479))) (node (node (lf 14161436819) (lf 9150512881256066826256) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 927840484922605620) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 1098955282677432332) (lf 7584211051) (lf 7584211051)) (lf 3514795)) (node (node (lf 1286293) (lf 900822184887795736) (lf 1286293) (lf 1286293)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479)) (lf 107214866432024))) (node (node (node (lf 11074117765) (lf 918841538850160698) (lf 11074117765) (lf 11074117765)) (node (lf 1351139264859291660) (lf 7600977378459460927516) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1108003719927611542) (lf 11006631972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326221) (lf 129753781469226) (lf 3326221) (lf 3326221))) (node (node (lf 112710479126669) (lf 6641530507245635469328) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 1080981565829988396) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 1098953083654176776) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 15838576720) (lf 3350935) (lf 3350935))) (node (node (lf 98966046916740) (lf 85764859985944) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026930679425286276) (lf 9298239976024551850036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13577380161132323242064) (lf 9395896332) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3252619)) (node (node (lf 1269903) (lf 963882476215304216) (lf 1269903) (lf 1269903)) (node (lf 15906480331) (lf 927853679062138956) (lf 15906480331) (lf 15906480331)) (node (lf 13872528070710259515448) (lf 765702100364902436) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212853051420))) (node (node (node (lf 11208417415) (lf 1135017070347386952) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 8855401011470265925660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003407855819) (lf 134148203872319) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 1062957271447273528) (lf 3391773) (lf 3391773))) (node (node (lf 11745222795) (lf 1080943082922672144) (lf 11745222795) (lf 11745222795)) (node (lf 8120639513) (lf 8855337970971087274030) (lf 8120639513) (lf 8120639513)) (node (lf 16846266603) (lf 6272559594774731063308) (lf 16846266603) (lf 16846266603)) (lf 3260747)) (node (node (lf 10330320810210796666888) (lf 5637505048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466154191170060422) (lf 9150503894947532996662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515)) (lf 3539325)) (node (node (lf 3557072901) (lf 1080981565829988376) (lf 3557072901) (lf 3557072901)) (node (lf 130855776895174) (lf 9298239989218691383372) (lf 130855776895174) (lf 130855776895174)) (node (lf 9298289549712696230074) (lf 8707745998485074772004) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214463729708)))) (node (node (node (node (lf 1204357) (lf 927837191689322542) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1116978477548273692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 1117024657037197396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1056891) (lf 1098969576328593446) (lf 1056891) (lf 1056891))) (node (node (lf 2885787659) (lf 131954482479188) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 1080963973643681836) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183)) (node (lf 3522857) (lf 8707773037675025088580) (lf 3522857) (lf 3522857))) (node (node (lf 5570207763) (lf 8043681215233716191248) (lf 5570207763) (lf 5570207763)) (node (lf 16980074653) (lf 900818887158333492) (lf 16980074653) (lf 16980074653)) (node (lf 139104127639757) (lf 7305676342096147333132) (lf 139104127639757) (lf 139104127639757)) (lf 3408215)) (node (node (lf 10477894764999764770828) (lf 98961684070424) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410416455883) (lf 9298276008120105762874) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028069) (lf 1062930883168108564) (lf 139104933028069) (lf 139104933028069)) (lf 1080971122617221136))) (node (node (node (lf 4630585349) (lf 981891933230809140) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 7379535384781250838556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1531287650685304852) (lf 882782499154460684) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8658067569) (lf 11408965674) (lf 8658067569) (lf 8658067569))) (node (node (lf 24740957921293) (lf 79167790186512) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170901) (lf 963882476215304236) (lf 12148170901) (lf 12148170901)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 129755660517446) (lf 3326259) (lf 3326259))) (node (node (lf 29139004497941) (lf 1080943082922999824) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 981883680853753908) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 107761535320076) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 270351) (lf 1116994970222805016) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 1080973869248577608) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130791) (lf 945837291111841812) (lf 16712130791) (lf 16712130791)) (lf 113262784528408))) (node (node (node (lf 13221798021) (lf 1116994973108994106) (lf 13221798021) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 8855355975473992138780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2040009) (lf 1062947375842844722) (lf 2040009) (lf 2040009)) (node (lf 3457297) (lf 11945836594) (lf 3457297) (lf 3457297))) (node (node (lf 918820095555379338) (lf 7895909104260166680592) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252212596902) (lf 1117024657037197356) (lf 135252212596902) (lf 135252212596902)) (node (lf 6912794663) (lf 9002893888271801679880) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 134154512400466) (lf 3227973) (lf 3227973))) (node (node (lf 3691192343) (lf 927827290380009496) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768226848834) (lf 7527172402059630149686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1657395039200723024) (lf 9002956940865608237068) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3449251)) (node (node (lf 2214830097) (lf 1135019264605519896) (lf 2214830097) (lf 2214830097)) (node (lf 15906480269) (lf 963882476215369804) (lf 15906480269) (lf 15906480269)) (node (lf 16712130805) (lf 93469494558756) (lf 16712130805) (lf 16712130805)) (lf 878304192388087836))) (node (node (node (lf 1677795335) (lf 981896882039767116) (lf 1677795335) (lf 1677795335)) (node (lf 1974417) (lf 9150666010240467468316) (lf 1974417) (lf 1974417)) (node (lf 1126020317460381850) (lf 15838576735) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522845) (lf 111056043720760) (lf 3522845) (lf 3522845))) (node (node (lf 13892968591) (lf 783705505637187600) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 927837186387722286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040943787) (lf 7748299120674179547148) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 10330428900450345582600) (lf 136347495268376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 40136939708425) (lf 9150666024534118629430) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846315699) (lf 6567806583544469602324) (lf 16846315699) (lf 16846315699)) (lf 3441023)) (node (node (lf 98967120789636) (lf 1117012562409111576) (lf 98967120789636) (lf 98967120789636)) (node (lf 1071970524325265550) (lf 1080977167783460942) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020102025499227619436) (lf 8707773020082839044132) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 112155286855724)))) (node (node (node (node (lf 1204359) (lf 107214061338670) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 783712102706954268) (lf 3825508361) (lf 3825508361)) (node (lf 133605092909203) (lf 9150566962934502342742) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007735) (lf 108862791794726) (lf 1007735) (lf 1007735))) (node (node (lf 9597722763) (lf 1080981571400237142) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 102260219002924) (lf 1482805) (lf 1482805)) (node (lf 1925349) (lf 6567779555349635563528) (lf 1925349) (lf 1925349)) (node (lf 3440941) (lf 1098986069003206724) (lf 3440941) (lf 3440941))) (node (node (lf 10134659219) (lf 7600977371862391160848) (lf 10134659219) (lf 10134659219)) (node (lf 138550948823196) (lf 9298059832039456702516) (lf 138550948823196) (lf 138550948823196)) (node (lf 139104127590605) (lf 801717703244398604) (lf 139104127590605) (lf 139104127590605)) (lf 3539287)) (node (node (lf 1279039888305586188) (lf 1135006070465789976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 120410282221707) (lf 8043699260418551283784) (lf 120410282221707) (lf 120410282221707)) (node (lf 9298276040563618513076) (lf 882786896194338836) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939105304))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 7527172387765978988572) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 9396019212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 8707746001783609655338) (lf 3219847) (lf 3219847))) (node (node (lf 81000833945388945089052676) (lf 918813493921251344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154581) (lf 963883575726948396) (lf 16443154581) (lf 16443154581)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 3473719) (lf 1062960569982255178) (lf 3473719) (lf 3473719))) (node (node (lf 46732801187861) (lf 8855401004873196158992) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 8043744285419708792884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194287) (lf 8707754992490189996044) (lf 16175194287) (lf 16175194287)) (lf 3441009)) (node (node (lf 516123) (lf 109956800512024) (lf 516123) (lf 516123)) (node (lf 44535388872717) (lf 9150548940839411433544) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880247) (lf 115458653700116) (lf 16577880247) (lf 16577880247)) (lf 119859854393368))) (node (node (node (lf 4764803079) (lf 927851487487967304) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 7896134290838605381660) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002650) (lf 13154115652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326229) (lf 8707809056576439468082) (lf 3326229) (lf 3326229))) (node (node (lf 3154255887) (lf 9297861653864642740240) (lf 3154255887) (lf 3154255887)) (node (lf 3825655861) (lf 9150395804158429397038) (lf 3825655861) (lf 3825655861)) (node (lf 16577781927) (lf 9127460872) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 14429642899) (lf 1116978477548142616) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 8043681236124437119030) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 6272631656766815633428) (lf 1990771) (lf 1990771)) (lf 3187075)) (node (node (lf 352291) (lf 1080977167783411736) (lf 352291) (lf 352291)) (node (lf 61028331806795) (lf 1135019264605585484) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389615675) (lf 882795691481956388) (lf 8389615675) (lf 8389615675)) (lf 107212853379100))) (node (node (node (lf 4899086345) (lf 1117004870861127756) (lf 4899086345) (lf 4899086345)) (node (lf 32439150206995) (lf 95663149137964) (lf 32439150206995) (lf 32439150206995)) (node (lf 16980336845) (lf 6272523563778688778248) (lf 16980336845) (lf 16980336845)) (node (lf 3473695) (lf 129749620490296) (lf 3473695) (lf 3473695))) (node (node (lf 10035172900632860393480) (lf 810727103401459728) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856947) (lf 1116988373153251374) (lf 16845856947) (lf 16845856947)) (node (lf 9224444023324234301610) (lf 6567779557548658819084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211601)) (node (node (lf 6107389979) (lf 900815587817930776) (lf 6107389979) (lf 6107389979)) (node (lf 13490512069) (lf 8043681238323460374586) (lf 13490512069) (lf 13490512069)) (node (lf 68727597867123) (lf 9002776801278559600660) (lf 68727597867123) (lf 68727597867123)) (lf 878287698908119056)) (node (node (lf 1026919682161262724) (lf 1135043453861691416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434569) (lf 9150548944137946316878) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711436586065756268) (lf 1098968476817162276) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 117658683621420))))) (node (node (node (node (node (lf 155653) (lf 136352529055788) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 900805692213264412) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843418129) (lf 9298239990318203011150) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980599021) (lf 9003074047650059616292) (lf 16980599021) (lf 16980599021))) (node (node (lf 900799099506311300) (lf 1080977173353726030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619602099) (lf 963869282075574316) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072733) (lf 8707493781512778776584) (lf 2072733) (lf 2072733)) (node (lf 3260709) (lf 16375513144) (lf 3260709) (lf 3260709))) (node (node (lf 10035389081661512712200) (lf 9297969740255699828752) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001260109979) (lf 7527091336166825705524) (lf 138001260109979) (lf 138001260109979)) (node (lf 68727060930605) (lf 90169349013516) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 14698111115) (lf 1116988373152940056) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 97866467393556) (lf 68727329169461) (lf 68727329169461)) (lf 900827137522073616))) (node (node (node (lf 1597579) (lf 1116999921649516590) (lf 1597579) (lf 1597579)) (node (lf 162731479302152) (lf 810733700471226396) (lf 162731479302152) (lf 162731479302152)) (node (lf 8929206034056095482002) (lf 9298276025712291807322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 909407) (lf 129753513033766) (lf 909407) (lf 909407))) (node (node (lf 13624270987) (lf 1117012565295038554) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 109956800512044) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 134153572876356) (lf 3408175) (lf 3408175))) (node (node (lf 14161207443) (lf 9298077826646756917264) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 8855355988668131672116) (lf 581699) (lf 581699)) (node (lf 1135037413930598604) (lf 76971183112204) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3490139)) (node (node (lf 1286299) (lf 1080963973643681816) (lf 1286299) (lf 1286299)) (node (lf 8634004080183119200394) (lf 7896134315027861192776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 891794095449096212) (lf 2023543) (lf 2023543)) (lf 100066497314840))) (node (node (node (lf 11074084997) (lf 981891933365026870) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8855337961075482624028) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036119) (lf 9932890132) (lf 14430036119) (lf 14430036119)) (node (lf 3178765) (lf 1062942977796210730) (lf 3178765) (lf 3178765))) (node (node (lf 112709673787531) (lf 1116971880478343184) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 136347495596076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443613413) (lf 945830694041878536) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 14093533264) (lf 3440955) (lf 3440955))) (node (node (lf 810733704834072708) (lf 9150666003643397701648) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878649893058) (lf 9150566944242804670516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040714415) (lf 8707773006888699510796) (lf 16040714415) (lf 16040714415)) (lf 3178869)) (node (node (lf 778255) (lf 1135017065582231576) (lf 778255) (lf 778255)) (node (lf 13758980293) (lf 9150666034429723279432) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 747687703466000420) (lf 2039929) (lf 2039929)) (lf 85764860043292))) (node (node (node (lf 13355786375) (lf 1117002669690388552) (lf 13355786375) (lf 13355786375)) (node (lf 16040452239) (lf 1116978477548601372) (lf 16040452239) (lf 16040452239)) (node (lf 16846119115) (lf 13556768842) (lf 16846119115) (lf 16846119115)) (node (lf 3490073) (lf 107757508788280) (lf 3490073) (lf 3490073))) (node (node (lf 9731956871) (lf 79170474704912) (lf 9731956871) (lf 9731956871)) (node (lf 3825639449) (lf 9150422825756193669166) (lf 3825639449) (lf 3825639449)) (node (lf 7315742763) (lf 129751499767816) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 31337759301653) (lf 102258474057752) (lf 31337759301653) (lf 31337759301653)) (node (lf 8486466157489772093634) (lf 918834385179476022) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 1466531) (lf 136347495596056) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 9150566957436944203852) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315739) (lf 1062939679261130788) (lf 16846315739) (lf 16846315739)) (lf 1135014318951071772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 963856087935975452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396716465226405969936) (lf 1135024762163740756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549869) (lf 91264834273318) (lf 16980549869) (lf 16980549869))) (node (node (lf 109960827576452) (lf 119859854393428) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816619585683) (lf 1135006070465789996) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 666607515399782408) (lf 778327) (lf 778327)) (node (lf 3408169) (lf 909834882237677636) (lf 3408169) (lf 3408169))) (node (node (lf 79724123619464) (lf 7527172381168909221904) (lf 79724123619464) (lf 79724123619464)) (node (lf 2072763) (lf 9150422829054728552500) (lf 2072763) (lf 2072763)) (node (lf 110016824868412175078228012) (lf 91268860657676) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391829)) (node (node (lf 15944730714125) (lf 900818886352863256) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 8043744288718243676218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104933028083) (lf 81369229623316) (lf 139104933028083) (lf 139104933028083)) (lf 89619862028304))) (node (node (node (lf 1089541) (lf 878301994975412276) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 9150395794262824747036) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 945830694914506760) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023663) (lf 97867943788586) (lf 2023663) (lf 2023663))) (node (node (lf 7453250302387237781643) (lf 1135039060579942512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 1135017065582231596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925315) (lf 7305676339897124077576) (lf 1925315) (lf 1925315)) (node (lf 3522863) (lf 1098987168514834502) (lf 3522863) (lf 3522863))) (node (node (lf 1220629) (lf 9298086833846011674640) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 8855364995867386429492) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 7453367388276404027404) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 1286285) (lf 918836583665713176) (lf 1286285) (lf 1286285)) (node (lf 44535388921925) (lf 9298086864632337252424) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 909808493958610964) (lf 8121147447) (lf 8121147447)) (lf 109964249595928))) (node (node (node (lf 13221601413) (lf 927848738104918074) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859242508) (lf 918820091528314908) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1761481) (lf 93462716678186) (lf 1761481) (lf 1761481)) (node (lf 3375377) (lf 134151828045866) (lf 3375377) (lf 3375377))) (node (node (lf 702640716170477700) (lf 7379400270195359711248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 1117010363385823276) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443547813) (lf 882780299124572168) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 16375513168) (lf 3547567) (lf 3547567))) (node (node (lf 810733704834072708) (lf 810733698323546136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878448541828) (lf 9298276004821570879540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657395039200723052) (lf 1062926485121794060) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375481)) (node (node (lf 1237135) (lf 981896874993221656) (lf 1237135) (lf 1237135)) (node (lf 13758980237) (lf 8855365009061525962828) (lf 13758980237) (lf 13758980237)) (node (lf 1693419988264583224) (lf 7231889378995314442276) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 783715955829489692))) (node (node (node (lf 13355901063) (lf 927853686511222860) (lf 13355901063) (lf 13355901063)) (node (lf 1433745) (lf 9150548916650155622428) (lf 1433745) (lf 1433745)) (node (lf 120410684874907) (lf 14093639762) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 1098986069003108408) (lf 3440925) (lf 3440925))) (node (node (lf 13892706443) (lf 1116971880478507024) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 15906726091) (lf 666609714423037964) (lf 15906726091) (lf 15906726091)) (lf 3293515)) (node (node (lf 10330428900450345598996) (lf 117653515894808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 9298077847537477845046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 7748380189865518874644) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 6778429477) (lf 1117010363385823256) (lf 6778429477) (lf 6778429477)) (node (lf 113813011087502) (lf 9298276018015710412876) (lf 113813011087502) (lf 113813011087502)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701)) (lf 100066497314860)))) (node (node (node (node (lf 1335429) (lf 95663149137955) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 1134992876326191132) (lf 3825524773) (lf 3825524773)) (node (lf 102158438020455122562727954) (lf 1135039055815114836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1056887) (lf 7748515307749944885286) (lf 1056887) (lf 1056887))) (node (node (lf 5033271307) (lf 136352529055828) (lf 5033271307) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 1116992771199516716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 9002920942854914785348) (lf 3162411) (lf 3162411))) (node (node (lf 3422740499) (lf 8855337954478412857360) (lf 3422740499) (lf 3422740499)) (node (lf 1482909) (lf 8043681235024925491252) (lf 1482909) (lf 1482909)) (node (lf 139104396091621) (lf 765688907835981836) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 1279039888305635348) (lf 981883680853491736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129206509478091) (lf 7600977402648716738632) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104933028021) (lf 1098959680723943444) (lf 139104933028021) (lf 139104933028021)) (lf 1116999919636250640))) (node (node (node (lf 1409392645) (lf 1080971125033140276) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 7527109337371195686940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 891789698409218060) (lf 1761367) (lf 1761367)) (node (lf 8658034801) (lf 1062942977796014122) (lf 8658034801) (lf 8658034801))) (node (node (lf 42333143965709) (lf 810727101253746704) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154611) (lf 1080976068271767596) (lf 16443154611) (lf 16443154611)) (node (lf 8929278100447367282850) (lf 8707628889501600137224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 134153707094086) (lf 3359031) (lf 3359031))) (node (node (lf 46731190542357) (lf 1116971880478834704) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 1080962874132299828) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194347) (lf 8707745985290935238668) (lf 16175194347) (lf 16175194347)) (lf 3285391)) (node (node (lf 778273) (lf 1135009369000722456) (lf 778273) (lf 778273)) (node (lf 42336231399437) (lf 1117002666804412488) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 9932767252) (lf 16712130775) (lf 16712130775)) (lf 13086916632))) (node (node (node (lf 7231862348606289805445) (lf 1116999922454822970) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 9150503880653881835548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16644751560) (lf 6375997496) (lf 16644751560) (lf 16644751560)) (node (lf 3490065) (lf 1062947375842525234) (lf 3490065) (lf 3490065))) (node (node (lf 918820095354028164) (lf 8043483056850111528976) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212596886) (lf 1135039055815114796) (lf 135252212596886) (lf 135252212596886)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 9003074072938827055186) (lf 3260741) (lf 3260741))) (node (node (lf 5838675991) (lf 85767544340504) (lf 5838675991) (lf 5838675991)) (node (lf 98530627489893313900199942) (lf 7600959378354602573878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657395039200706640) (lf 129751768203276) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3473785)) (node (node (lf 2214797329) (lf 113255335444504) (lf 2214797329) (lf 2214797329)) (node (lf 1062962225558880396) (lf 981896874993287244) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712122612) (lf 9002776810074652622884) (lf 16712122612) (lf 16712122612)) (lf 918823944650850332))) (node (node (node (lf 1677795333) (lf 1080976068271767587) (lf 1677795333) (lf 1677795333)) (node (lf 16107552912) (lf 9298275991627431346204) (lf 16107552912) (lf 16107552912)) (node (lf 1794253) (lf 16375513183) (lf 1794253) (lf 1794253)) (node (lf 3359007) (lf 13556596792) (lf 3359007) (lf 3359007))) (node (node (lf 7600842263877932630150) (lf 7379508356586416799760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 963865983540953134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16846250187) (lf 81373255860236) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 1269787) (lf 138546786959384) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 7527172404258653405242) (lf 44535120453641) (lf 44535120453641)) (node (lf 16309182643) (lf 765693304271880212) (lf 16309182643) (lf 16309182643)) (lf 3506559)) (node (node (lf 125356406513826) (lf 1135026961187029016) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535523156041) (lf 1117005965339295822) (lf 44535523156041) (lf 44535523156041)) (node (lf 14020102025499227619436) (lf 945846087204864036) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 112163272884268)))) (node (node (node (node (lf 1335431) (lf 963865988708352046) (lf 1335431) (lf 1335431)) (node (lf 1333096278577676296) (lf 9150368772665060474908) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1089990970954113218) (lf 9298140915524447191126) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1007727) (lf 111061815083046) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 1117010368419266646) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 1080966172666970156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990885) (lf 738665109437841416) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 115461874925636) (lf 3457325) (lf 3457325))) (node (node (lf 10403094675) (lf 918813494458548240) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 7600977391653600460852) (lf 516155) (lf 516155)) (node (lf 9298240007368016167116) (lf 7748434228663000907788) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359067)) (node (node (lf 10537361557) (lf 900819985864507416) (lf 10537361557) (lf 10537361557)) (node (lf 129207314800843) (lf 8855355999663247949896) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135043461982863540) (lf 7748515297854340235284) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 13086588952))) (node (node (node (lf 4630683653) (lf 918841538581725238) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 7600959364060951412764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 1062926485121916940) (lf 14430134471) (lf 14430134471)) (node (lf 3285391) (lf 9002893906963499352106) (lf 3285391) (lf 3285391))) (node (node (lf 81000834017446539126980612) (lf 79170474541072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 981897974504865836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693605) (lf 882780298319167496) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 1098989367538090058) (lf 3506487) (lf 3506487))) (node (node (lf 83418980840616371656237074) (lf 9150548910053085855760) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97926681115941660810297348) (lf 8855401024664405458996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943823) (lf 9002902897670079692812) (lf 16040943823) (lf 16040943823)) (lf 3457393)) (node (node (lf 778267) (lf 963880277192015896) (lf 778267) (lf 778267)) (node (lf 59928820162573) (lf 9298122893429356281928) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975)) (lf 131954482479128))) (node (node (node (lf 4765048839) (lf 109962102210632) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 8855364982673246896156) (lf 11745452175) (lf 11745452175)) (node (lf 12765696389844702937114) (lf 1062957271447494724) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375385) (lf 9002956961756329164850) (lf 3375385) (lf 3375385))) (node (node (lf 5301739535) (lf 810727101253910544) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813337) (lf 7379517380278345973806) (lf 31339772813337) (lf 31339772813337)) (node (lf 15503777959) (lf 1062924286098538504) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 12282159239) (lf 1134992876326060056) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 8855337975369133785142) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 6567779561946705330196) (lf 7852679251) (lf 7852679251)) (lf 3219847)) (node (node (lf 417827) (lf 1117005965339246616) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 8043744298613848326220) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255135803) (lf 891802890870915108) (lf 8255135803) (lf 8255135803)) (lf 963877533110681628))) (node (node (node (lf 4899151881) (lf 1135019269370642508) (lf 4899151881) (lf 4899151881)) (node (lf 63225878454323) (lf 819754091852234796) (lf 63225878454323) (lf 63225878454323)) (node (lf 14698520733) (lf 6567671468958578475016) (lf 14698520733) (lf 14698520733)) (node (lf 3490079) (lf 134148203872312) (lf 3490079) (lf 3490079))) (node (node (lf 82209907356971112272592904) (lf 7896017190651223769104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550758555) (lf 1135002771931168814) (lf 12550758555) (lf 12550758555)) (node (lf 1941613) (lf 738667308461096972) (lf 1941613) (lf 1941613)) (lf 3244369)) (node (node (lf 14698127515) (lf 918829986595848216) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 8855337977568157040698) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867109) (lf 801722101290909716) (lf 68727597867109) (lf 68727597867109)) (lf 89619861700624)) (node (node (lf 1368103) (lf 783712100156801052) (lf 1368103) (lf 1368103)) (node (lf 44535523123217) (lf 9298122896727891165262) (lf 44535523123217) (lf 44535523123217)) (node (lf 1711438235534524524) (lf 115459727441956) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 119859854393388))))) (node (node (node (node (node (lf 90119) (lf 138551552344108) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 918820090991181852) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 981902372551442516) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980599021) (lf 765703199876530214) (lf 16980599021) (lf 16980599021))) (node (node (lf 900799099506311300) (lf 1117005970372755534) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 981883680853491756) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980222109) (lf 9002641686692668473352) (lf 16980222109) (lf 16980222109)) (node (lf 3309861) (lf 1099008059235991608) (lf 3309861) (lf 3309861))) (node (node (lf 9731956877) (lf 7379535378184181071888) (lf 9731956877) (lf 9731956877)) (node (lf 1126002723126591642) (lf 819754093865517108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129722466349) (lf 8707601870102859120652) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)) (node (node (lf 14698373275) (lf 1135002771930857496) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 9150512904345811009594) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434528969722038816768052) (lf 8707664924895688933396) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 918841536031588368))) (node (node (node (lf 1335443) (lf 1135002774548742190) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7896017197248293535772) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 9298276037806919712880) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138689183988937637950) (lf 134151559610406) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11476885643) (lf 1117012567442522202) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 981894675969933356) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892547) (lf 747672308692598792) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 9003074065242245660740) (lf 3440943) (lf 3440943))) (node (node (lf 12013756563) (lf 927820693713305616) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 9150503893848021368884) (lf 614467) (lf 614467)) (node (lf 1135039063399366860) (lf 9395699724) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539291)) (node (node (lf 10537312397) (lf 1116992771199516696) (lf 10537312397) (lf 10537312397)) (node (lf 8634058123378647646346) (lf 8043708267617806041160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147507) (lf 7748524305053594992660) (lf 8121147507) (lf 8121147507)) (lf 107214597963800))) (node (node (node (lf 13221568645) (lf 1135014320695902262) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 9150485866255372320796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16577650839) (lf 1062930883168428052) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 115460130095146) (lf 3244301) (lf 3244301))) (node (node (lf 86321394720901) (lf 1134986279256260624) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407757334) (lf 138546787287084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676933) (lf 9127264264) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 1062964968028782672) (lf 3473723) (lf 3473723))) (node (node (lf 85771907383428) (lf 9298239956233342550032) (lf 85771907383428) (lf 85771907383428)) (node (lf 918844288368394372) (lf 9298140896832749518900) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855513644349823500462) (lf 9002920912068589207564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 86441664369572614215221262) (lf 927853678659469336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130305886871749) (lf 9298239987019668127816) (lf 130305886871749) (lf 130305886871749)) (node (lf 1693423836756623476) (lf 91270471270436) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 89620667007004))) (node (node (node (lf 11208351879) (lf 1117002671837872200) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1134992876326518812) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698504347) (lf 1062960569982378058) (lf 14698504347) (lf 14698504347)) (node (lf 3522841) (lf 945863679390810168) (lf 3522841) (lf 3522841))) (node (node (lf 11745239183) (lf 963849490866208784) (lf 11745239183) (lf 11745239183)) (node (lf 8120639541) (lf 7527172397661583638574) (lf 8120639541) (lf 8120639541)) (node (lf 7181262891) (lf 134149546344456) (lf 7181262891) (lf 7181262891)) (lf 3195211)) (node (node (lf 31337759285257) (lf 109955994976280) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 7896125297933001785398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 1351717) (lf 138546787287064) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 9298140910026889052236) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250203) (lf 1098968476816965668) (lf 16846250203) (lf 16846250203)) (lf 95668450738220)))) (node (node (node (node (lf 1106053) (lf 837765199141748782) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 981870486713892892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 1080983764853276756) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072821) (lf 11140530214) (lf 2072821) (lf 2072821))) (node (node (lf 1138699) (lf 131948912214051) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 900819985864507436) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 7231790284410349322248) (lf 778319) (lf 778319)) (node (lf 3424553) (lf 7748542345840383574084) (lf 3424553) (lf 3424553))) (node (node (lf 1204243) (lf 7600959357463881646096) (lf 1204243) (lf 1204243)) (node (lf 12550840477) (lf 7527172400960118521908) (lf 12550840477) (lf 12550840477)) (node (lf 139104396091627) (lf 765688906225369100) (lf 139104396091627) (lf 139104396091627)) (lf 3424597)) (node (node (lf 18143888187405) (lf 918833285130780696) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 9150566947541339553850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905641320629) (lf 945837291111645204) (lf 136905641320629) (lf 136905641320629)) (lf 107212048072720))) (node (node (node (lf 872488965) (lf 107214463991860) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 7527091322972686172188) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531287650685304900) (lf 9127583752) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16779231470) (lf 882798990016839722) (lf 16779231470) (lf 16779231470))) (node (node (lf 1155085) (lf 1135043458626453624) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 927853678659469356) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925283) (lf 7453250292487068925960) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 115462009143366) (lf 3162419) (lf 3162419))) (node (node (lf 15944596496403) (lf 963849490866536464) (lf 15944596496403) (lf 15944596496403)) (node (lf 1663171) (lf 9150512901047276126260) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 882782498147827724) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 270363) (lf 102260219002904) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 963880277192114248) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986667575) (lf 7748542319452104507412) (lf 7986667575) (lf 7986667575)) (lf 112161125400600))) (node (node (node (lf 11074183301) (lf 107214866645050) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 2040023) (lf 11409285162) (lf 2040023) (lf 2040023)) (node (lf 3408145) (lf 9003074050948594499626) (lf 3408145) (lf 3408145))) (node (node (lf 7526974222789667537028) (lf 7526974222785304559632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968320663) (lf 1080983764853276716) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369543845) (lf 7748515291257270468616) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 1099008059235991632) (lf 3178821) (lf 3178821))) (node (node (lf 98966516703364) (lf 900805692213133336) (lf 98966516703364) (lf 98966516703364)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 1657386792662171728) (lf 1098955282677628940) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3408249)) (node (node (lf 10335993998) (lf 1080976068271767576) (lf 10335993998) (lf 10335993998)) (node (lf 15906480325) (lf 9150512914241415659596) (lf 15906480325) (lf 15906480325)) (node (lf 1693423836756623416) (lf 7305676355290286866468) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 878300893853155356))) (node (node (node (lf 13356032135) (lf 112163272949836) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 9298122869240100470812) (lf 1974447) (lf 1974447)) (node (lf 138003407855771) (lf 1062964968028889170) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473693) (lf 13288128568) (lf 3473693) (lf 3473693))) (node (node (lf 11745222791) (lf 1134986279256424464) (lf 11745222791) (lf 11745222791)) (node (lf 11584834533905444192282) (lf 918829987132964910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906726059) (lf 7231790286609372577804) (lf 15906726059) (lf 15906726059)) (lf 3342667)) (node (node (lf 10330428896601853558792) (lf 119852807585816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1646665) (lf 1080963973643927606) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 91269397528596) (lf 16577880243) (lf 16577880243)) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 1135024762163740696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130855776895118) (lf 963883575726997582) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727732084845) (lf 8707755005684329529380) (lf 68727732084845) (lf 68727732084845)) (lf 102265520603180)))) (node (node (node (node (lf 1597573) (lf 95668451049518) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 7379481341585722294300) (lf 2617548809) (lf 2617548809)) (node (lf 102158438020456222074355730) (lf 1135043453861691476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1056879) (lf 107763280150566) (lf 1056879) (lf 1056879))) (node (node (lf 2885804043) (lf 138551552344148) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 900822184887795756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 13153992772) (lf 3375405) (lf 3375405))) (node (node (lf 3422773267) (lf 9150485859658302554128) (lf 3422773267) (lf 3422773267)) (node (lf 2072757) (lf 8855337974269622157364) (lf 2072757) (lf 2072757)) (node (lf 132507057823949) (lf 93467883945996) (lf 132507057823949) (lf 132507057823949)) (lf 3473751)) (node (node (lf 1279039888305635340) (lf 1080962874132037656) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 113813212455051) (lf 918844280784126024) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905641205941) (lf 7305793440084505690132) (lf 136905641205941) (lf 136905641205941)) (lf 1135014318145765392))) (node (node (node (lf 2483134469) (lf 1135014320561684532) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 837755298235498524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12617996332616565440534) (lf 909804096918732812) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371))) (node (node (lf 42334217707533) (lf 837748699420622864) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148056213) (lf 1117004865827602476) (lf 12148056213) (lf 12148056213)) (node (lf 1876069) (lf 801715504221143048) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 945866977925791818) (lf 3408183) (lf 3408183))) (node (node (lf 29138736029701) (lf 1134986279256752144) (lf 29138736029701) (lf 29138736029701)) (node (lf 97926681115943860034904130) (lf 1116991671688134708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16175194343) (lf 9002893890470824935436) (lf 16175194343) (lf 16175194343)) (lf 3375473)) (node (node (lf 221207) (lf 918844280247222296) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 1135017065582329928) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130743) (lf 1062930883168305172) (lf 16712130743) (lf 16712130743)) (lf 117658683621400))) (node (node (node (lf 1105927) (lf 1135014320964337722) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 9298077833243826683932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 891820484734795844) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 107764085456946) (lf 3522833) (lf 3522833))) (node (node (lf 918820095555379332) (lf 8855139796094808195088) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252212498582) (lf 1135043453861691436) (lf 135252212498582) (lf 135252212498582)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 134156257230956) (lf 3293509) (lf 3293509))) (node (node (lf 5838921751) (lf 963856087935844376) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 900819986669961270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 134149814779916) (lf 16175194349) (lf 16175194349)) (lf 3506553)) (node (node (lf 303139) (lf 963883575726948376) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1080976068271833164) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 801730897383931940) (lf 2056315) (lf 2056315)) (lf 918841536836894748))) (node (node (node (lf 1677860873) (lf 1080976073842098252) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 900815587817930796) (lf 1466419) (lf 1466419)) (node (lf 2072795) (lf 5460866824533992112136) (lf 2072795) (lf 2072795)) (node (lf 3408159) (lf 1062960569982206008) (lf 3408159) (lf 3408159))) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 12550824107) (lf 981880382318870574) (lf 12550824107) (lf 12550824107)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (lf 3440975)) (node (node (lf 3959660571) (lf 810743593928343576) (lf 3959660571) (lf 3959660571)) (node (lf 44535120437257) (lf 7600959380553625829434) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056519836713138) (lf 93468420816916) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)) (node (node (lf 125355399856260) (lf 1117024657037197336) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434573) (lf 1135020364117213262) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711438235534573684) (lf 11006509092) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 113262784528428)))) (node (node (node (node (lf 1597575) (lf 981880387217866798) (lf 1597575) (lf 1597575)) (node (lf 162731479318564) (lf 7379508363183486566428) (lf 162731479318564) (lf 162731479318564)) (node (lf 981902380672499858) (lf 9298239994716249522262) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007711) (lf 11140726822) (lf 1007711) (lf 1007711))) (node (node (lf 11476770955) (lf 1135024766928781398) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 1116994970222805036) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876163) (lf 738665111048454152) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 8707809066472044118084) (lf 3506477) (lf 3506477))) (node (node (lf 12013707411) (lf 8043699229632225706000) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 918833285667848244) (lf 516151) (lf 516151)) (node (lf 1135039063399416036) (lf 97865930522636) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391835)) (node (node (lf 10537361557) (lf 918834384642424856) (lf 10537361557) (lf 10537361557)) (node (lf 120410416439435) (lf 9150503904843137646664) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117027414004498612) (lf 107762072190996) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 95668450738200))) (node (node (node (lf 4630814725) (lf 927848737836482614) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 900805693018800156) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650899) (lf 882786897200971796) (lf 16577650899) (lf 16577650899)) (node (lf 3293443) (lf 108863060230186) (lf 3293443) (lf 3293443))) (node (node (lf 81000834017453136196747268) (lf 963849490866044944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 1117005965339246636) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 891787497708126216) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 9002956974950468698186) (lf 3522871) (lf 3522871))) (node (node (lf 83418980840614172431630340) (lf 9298122862643030704144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115943859833552900) (lf 9150548929844295155764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 909804095912099852) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 188431) (lf 981894675969933336) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 8855419050058031251528) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943)) (lf 136350381572120))) (node (node (node (lf 9597689991) (lf 109964249694280) (lf 9597689991) (lf 9597689991)) (node (lf 16040452267) (lf 9150512887853136592924) (lf 16040452267) (lf 16040452267)) (node (lf 14698569931) (lf 945864779774967878) (lf 14698569931) (lf 14698569931)) (node (lf 3408153) (lf 129754318340146) (lf 3408153) (lf 3408153))) (node (node (lf 3154239499) (lf 900799095143497744) (lf 3154239499) (lf 3154239499)) (node (lf 3825655833) (lf 7527091332868290822190) (lf 3825655833) (lf 3825655833)) (node (lf 1108016365720617126) (lf 115457848393736) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260743)) (node (node (lf 14429642887) (lf 95660598984728) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 738671706507608084) (lf 7852679219) (lf 7852679219)) (lf 3375485)) (node (node (lf 1351843) (lf 117653516222488) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 9150548943038434689100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980599027) (lf 909817289648832548) (lf 16980599027) (lf 16980599027)) (lf 981891931620196380))) (node (node (node (lf 110510650499207) (lf 113262784577614) (lf 110510650499207) (lf 110510650499207)) (node (lf 92484965266054652776169490) (lf 900818886352863276) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16980336797) (lf 7231754255613330292744) (lf 16980336797) (lf 16980336797)) (node (lf 3522847) (lf 14093533240) (lf 3522847) (lf 3522847))) (node (node (lf 10035389073414974177288) (lf 8043591143241168617488) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16845856939) (lf 8043744282121173909550) (lf 16845856939) (lf 16845856939)) (node (lf 68727060930667) (lf 7231862344203410636812) (lf 68727060930667) (lf 68727060930667)) (lf 3293521)) (node (node (lf 12550627475) (lf 95663149137944) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 9298059835337991585850) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867093) (lf 7231925398996240449556) (lf 68727597867093) (lf 68727597867093)) (lf 107212047745040)) (node (node (lf 3691372583) (lf 810733698323677212) (lf 3691372583) (lf 3691372583)) (node (lf 62127843434513) (lf 9150566958536455831630) (lf 62127843434513) (lf 62127843434513)) (node (lf 139105067245805) (lf 9002956954059747770404) (lf 139105067245805) (lf 139105067245805)) (lf 131952334995500))))) (node (node (node (node (node (lf 155655) (lf 810743601377476654) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 927827290380140572) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540220488) (lf 1080981565829988436) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2072827) (lf 93469628776486) (lf 2072827) (lf 2072827))) (node (node (lf 109960357789828) (lf 1135020368882270286) (lf 109960357789828) (lf 109960357789828)) (node (lf 133602945179827) (lf 1080962874132037676) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553096503452) (lf 6051198663690790535176) (lf 138553096503452) (lf 138553096503452)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245))) (node (node (lf 9731956873) (lf 837748701165731856) (lf 9731956873) (lf 9731956873)) (node (lf 1532085) (lf 8043600170231632674868) (lf 1532085) (lf 1532085)) (node (lf 68726792233005) (lf 9002749775282748817420) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)) (node (node (lf 8043618171440365453450) (lf 819754091852234776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50032947060747) (lf 1080966172667183162) (lf 50032947060747) (lf 50032947060747)) (node (lf 112434676543674628493180980) (lf 9002812830075578630164) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 927848735286345744))) (node (node (node (lf 1597587) (lf 1135014320159031342) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 8043591149838238384156) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 882780300131205128) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 801734195918815274) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 1080973869248479276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892515) (lf 747672310303211528) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 9002920943954426413126) (lf 3457327) (lf 3457327))) (node (node (lf 14161240211) (lf 8855364976076177129488) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 1062926485121597452) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 10537312397) (lf 1135007169977434136) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 8855365006862502707272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 108861583835156) (lf 8121147495) (lf 8121147495)) (lf 102265520603160))) (node (node (node (lf 10000375941) (lf 900827140340645946) (lf 10000375941) (lf 10000375941)) (node (lf 1351139264859291684) (lf 9298059818845317169180) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135804116066455) (lf 90166329475108) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 9002956957358282653738) (lf 3293453) (lf 3293453))) (node (node (lf 112709673787525) (lf 702640709660016656) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 981902372551442476) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676901) (lf 1062924286098341896) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 1098993765584617552) (lf 3506491) (lf 3506491))) (node (node (lf 98966516703378) (lf 9298275985030361579536) (lf 98966516703378) (lf 98966516703378)) (node (lf 8412634141899923931268) (lf 9150666023434607001652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974385) (lf 945832893065330700) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 1269911) (lf 112155823800344) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 9298276015816687157320) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872528070710259515448) (lf 6567806592340562624548) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 85766403620892))) (node (node (node (lf 13355835527) (lf 1135017068199903304) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 8043744272225569259548) (lf 131403384971407) (lf 131403384971407)) (node (lf 16846119067) (lf 778320) (lf 16846119067) (lf 16846119067)) (node (lf 3375389) (lf 13153894456) (lf 3375389) (lf 3375389))) (node (node (lf 13892722831) (lf 981863889644126224) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119897) (lf 900815588623450158) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040960235) (lf 6051198665889813790732) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 84626873552489231146975240) (lf 112155286667288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 8855355989767643299894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662547) (lf 747678905762365460) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 3557138469) (lf 981902372551442456) (lf 3557138469) (lf 3557138469)) (node (lf 131405532684431) (lf 9150666036628746534988) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846119099) (lf 107763145932836) (lf 16846119099) (lf 16846119099)) (lf 98966985670700)))) (node (node (node (node (lf 1138821) (lf 918841538044854318) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1080949679992438812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 1117012562409111636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072813) (lf 1062940778772758566) (lf 2072813) (lf 2072813))) (node (node (lf 1006739467) (lf 131948912214083) (lf 1006739467) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 918834384642424876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 876647) (lf 7748299118475156291592) (lf 876647) (lf 876647)) (node (lf 3457321) (lf 111063828348996) (lf 3457321) (lf 3457321))) (node (node (lf 3422724115) (lf 900799095949033488) (lf 3422724115) (lf 3422724115)) (node (lf 16980074677) (lf 7600959377255090946100) (lf 16980074677) (lf 16980074677)) (node (lf 132507057873101) (lf 7231889365801174908940) (lf 132507057873101) (lf 132507057873101)) (lf 3359063)) (node (node (lf 10477894764999764770828) (lf 927840484519739416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 9150666026733141884986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104664576181) (lf 9932570644) (lf 139104664576181) (lf 139104664576181)) (lf 981891930814890000))) (node (node (node (lf 1409359877) (lf 963877534721294388) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8043600157037493141532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 666609717040283660) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8658067577) (lf 93463857528874) (lf 8658067577) (lf 8658067577))) (node (node (lf 24740152582155) (lf 702640708586242064) (lf 24740152582155) (lf 24740152582155)) (node (lf 12148170917) (lf 112155823800364) (lf 12148170917) (lf 12148170917)) (node (lf 1990851) (lf 765686708812726280) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 9002956972751445442630) (lf 3309875) (lf 3309875))) (node (node (lf 29138736029715) (lf 981863889644453904) (lf 29138736029715) (lf 29138736029715)) (node (lf 1728707) (lf 963869282075836468) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 7748515293456293724172) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 270359) (lf 1080966172666970136) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 981894675970031688) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130803) (lf 9002920916466635718676) (lf 16712130803) (lf 16712130803)) (lf 112163272884248))) (node (node (node (lf 13221666949) (lf 1080971125435793466) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 8043699236229295472668) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868617) (lf 11946156082) (lf 16711868617) (lf 16711868617)) (node (lf 3440913) (lf 97861904039986) (lf 3440913) (lf 3440913))) (node (node (lf 918813498284261508) (lf 702640712344371216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617260679318) (lf 1117012562409111596) (lf 100617260679318) (lf 100617260679318)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 129756465823826) (lf 3195205) (lf 3195205))) (node (node (lf 1237015) (lf 918820090991050776) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132323242064) (lf 115458116829196) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3424633)) (node (node (lf 2214830105) (lf 1117004865827602456) (lf 2214830105) (lf 2214830105)) (node (lf 13758931085) (lf 9298086866831360507980) (lf 13758931085) (lf 13758931085)) (node (lf 1693423836756607032) (lf 765702101975515172) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 878301993364799516))) (node (node (node (lf 1122313) (lf 963882483530252364) (lf 1122313) (lf 1122313)) (node (lf 16174669969) (lf 9150566931048665137180) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 1098993765584617535) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490077) (lf 1062958370958917688) (lf 3490077) (lf 3490077))) (node (node (lf 13892706439) (lf 7379481334988652527632) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909034) (lf 9150503890549486485550) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040943819) (lf 666609716033650700) (lf 16040943819) (lf 16040943819)) (lf 3490125)) (node (node (lf 10330428900450345598984) (lf 131948911886360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 44535120453701) (lf 1116992771199762486) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846315731) (lf 9002758786880050085908) (lf 16846315731) (lf 16846315731)) (lf 3408255)) (node (node (lf 125906229436549) (lf 1080983764853276696) (lf 125906229436549) (lf 125906229436549)) (node (lf 130855776862350) (lf 981897974504915022) (lf 130855776862350) (lf 130855776862350)) (node (lf 70926889558125) (lf 111061680865316) (lf 70926889558125) (lf 70926889558125)) (lf 112155286667299)))) (node (node (node (node (lf 1138823) (lf 95663149309998) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 7527055294175667142684) (lf 3825524745) (lf 3825524745)) (node (lf 133605361377491) (lf 8855419057754612645974) (lf 133605361377491) (lf 133605361377491)) (node (lf 1056863) (lf 9002893904764476096550) (lf 1056863) (lf 1056863))) (node (node (lf 5033517067) (lf 981902379597906006) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 918836583665713196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 6272631650169745866760) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1062957271447371844) (lf 3391789) (lf 3391789))) (node (node (lf 5570453523) (lf 9298059812248247402512) (lf 5570453523) (lf 5570453523)) (node (lf 2072733) (lf 9150485879449511854132) (lf 2072733) (lf 2072733)) (node (lf 139104396091597) (lf 9002776796880513089548) (lf 139104396091597) (lf 139104396091597)) (lf 3490135)) (node (node (lf 1279038238836817932) (lf 1116991671687872536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129207314784459) (lf 7896125307828606435400) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135043461982863588) (lf 7453367392674450538516) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212852920344))) (node (node (node (lf 4630618117) (lf 837769597188259894) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 9150422815860589019164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 945832893937762316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))) (node (node (lf 42334217805837) (lf 900799095143333904) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154597) (lf 113255335444524) (lf 16443154597) (lf 16443154597)) (node (lf 7852630117) (lf 97865662087176) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 13556645962) (lf 3424567) (lf 3424567))) (node (node (lf 46732801155093) (lf 8043744265628499492880) (lf 46732801155093) (lf 46732801155093)) (node (lf 97926090784102505085681668) (lf 1135006070466052148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319)) (lf 3408241)) (node (node (lf 221199) (lf 927851479636181016) (lf 221199) (lf 221199)) (node (lf 59928820162629) (lf 8043744296414825070664) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880279) (lf 1098959680724140052) (lf 16577880279) (lf 16577880279)) (lf 117660831105048))) (node (node (node (lf 1006706695) (lf 918844288233209928) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 927827290783072284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696389844703002698) (lf 909834883244310596) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293461) (lf 108863597101106) (lf 3293461) (lf 3293461))) (node (node (lf 1171471) (lf 9150287701274697891856) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 810743596075876398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577781959) (lf 945830694042075144) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 12282159251) (lf 1080949679992307736) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 7896107283534492270646) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175186156) (lf 9003074034455920082956) (lf 16175186156) (lf 16175186156)) (lf 3539321)) (node (node (lf 319523) (lf 981897974504865816) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1117004865827668044) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615707) (lf 8707664933691781955620) (lf 8389615707) (lf 8389615707)) (lf 927848736091652124))) (node (node (node (lf 40133852274697) (lf 1117004868713644108) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 918829986595848236) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794205) (lf 6051162634893771505672) (lf 1794205) (lf 1794205)) (node (lf 3440927) (lf 655416) (lf 3440927) (lf 3440927))) (node (node (lf 44531361882121) (lf 7600869285471334072336) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824091) (lf 1080959575597416494) (lf 12550824091) (lf 12550824091)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 6107144219) (lf 837765192095219736) (lf 6107144219) (lf 6107144219)) (node (lf 12101424440460528091144) (lf 900822185693216826) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2007157) (lf 8707628896098669903892) (lf 2007157) (lf 2007157)) (lf 10939293740)) (node (node (lf 1026919682161262724) (lf 1135039055815114776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523155985) (lf 8043744299713359953998) (lf 44535523155985) (lf 44535523155985)) (node (lf 1711438235534573676) (lf 1062939679261327396) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 13086916652)))) (node (node (node (node (lf 1204363) (lf 1080959579020197934) (lf 1204363) (lf 1204363)) (node (lf 162730271342600) (lf 7527082315773431414812) (lf 162730271342600) (lf 162730271342600)) (node (lf 1089988771729391762) (lf 9298276023513268551766) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974959) (lf 115459861659686) (lf 974959) (lf 974959))) (node (node (lf 13624254603) (lf 1080983768276009050) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 918844280247222316) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131)) (node (lf 3522861) (lf 9002956971651933814852) (lf 3522861) (lf 3522861))) (node (node (lf 14161191059) (lf 8855355968876922372112) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 7896125296833490157620) (lf 516143) (lf 516143)) (node (lf 1080994218402152652) (lf 882782497342423052) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3440987)) (node (node (lf 10537361549) (lf 100061195714584) (lf 10537361549) (lf 10537361549)) (node (lf 8634058124478226456770) (lf 9298077857433082495048) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135041812513980596) (lf 8707745989688981749780) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 98966985670680))) (node (node (node (lf 9463472261) (lf 100066497560630) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 7896107269240841109532) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134423) (lf 909808494965243924) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 8707755008982864412714) (lf 3318163) (lf 3318163))) (node (node (lf 81000834017453136398098436) (lf 981863889643962384) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339772796967) (lf 117653516222508) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852564517) (lf 909801896486043656) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 129755928952906) (lf 3359035) (lf 3359035))) (node (node (lf 83418980840616371454885892) (lf 8855419019271705673744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 125907571875973) (lf 9298122882434240004148) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911055) (lf 7748542315054057996300) (lf 16040911055) (lf 16040911055)) (lf 3506545)) (node (node (lf 778263) (lf 1080973869248479256) (lf 778263) (lf 778263)) (node (lf 12249124497688531386380) (lf 9150566955237920948296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871)) (lf 136352529055768))) (node (node (node (lf 10134560903) (lf 981894683016511560) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 981870486714220572) (lf 11745419407) (lf 11745419407)) (node (lf 16846119123) (lf 13288333382) (lf 16846119123) (lf 16846119123)) (node (lf 3424537) (lf 134152364916786) (lf 3424537) (lf 3424537))) (node (node (lf 5301985295) (lf 918813493921415184) (lf 5301985295) (lf 5301985295)) (node (lf 8120639543) (lf 819750795330633774) (lf 8120639543) (lf 8120639543)) (node (lf 7449976939) (lf 8707809033486695284744) (lf 7449976939) (lf 7449976939)) (lf 3293511)) (node (node (lf 14429905047) (lf 98959536521240) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 9298059833138968330294) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332435) (lf 738671708118220820) (lf 8255332435) (lf 8255332435)) (lf 3391869)) (node (node (lf 1368227) (lf 119852807913496) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 9298122895628379537484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980599003) (lf 90165322645540) (lf 16980599003) (lf 16980599003)) (lf 1080971123422527516))) (node (node (node (lf 110510650499205) (lf 963883583041880142) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 918833285130780716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2072781) (lf 630578719991365640) (lf 2072781) (lf 2072781)) (node (lf 3178789) (lf 1098993765584617528) (lf 3178789) (lf 3178789))) (node (node (lf 10035389081661512728588) (lf 8855247882485865283600) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16845856923) (lf 9150666020136072118318) (lf 16845856923) (lf 16845856923)) (node (lf 68727060930661) (lf 7305649320498383061004) (lf 68727060930661) (lf 68727060930661)) (lf 3162451)) (node (node (lf 14698111123) (lf 963865983540641816) (lf 14698111123) (lf 14698111123)) (node (lf 13490495625) (lf 918836584202731578) (lf 13490495625) (lf 13490495625)) (node (lf 68727597867061) (lf 801722102901522452) (lf 68727597867061) (lf 68727597867061)) (lf 783715955024183312)) (node (node (lf 6912598055) (lf 819740897712635932) (lf 6912598055) (lf 6912598055)) (node (lf 62127843418185) (lf 9298140911126400680014) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980599029) (lf 129753378816036) (lf 16980599029) (lf 16980599029)) (lf 131954482479148))))))
set_option maxRecDepth 524288 in
private def p27794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a38ec7610e391c2e3b0870a8d831d8436046978ec21a5a33ec76d0cf919063b686408e371db438d470f8eda1c3a378c76d0de11afe3b686be8d671db435947338e661d1237dc7490df51b9e3a486e68c8b1d2432246f98eb61be224ac759092918d63ac86348dff1d6437f46258eea18923b5c76f0c491cb63b986248e571dc4312467d8ed6189224ac72b092919ee3968494838b19ec0e246798cf2071233bc67d038919ce33b81c48c8319cc0e2400b8c82002a31ec63d001518d631a800a9f63013c36c42ed86360bb2178c31b05e10bce18d82f288b3122422c4437891610da21ac48b086910e6245843887bf12341ef438b864a0e2a1c4c3250711104e19384129f3b07847ce434986520d227c2c1df1f093c3e1948f0e9f230ca47c84f8f865e3e3a0f8c1dd03e13d0e2b98f429e730cb479c4f1386423c4a792c4bb1e493b7e1968ede9e23012c78841f383ba07ca119c1e1046508de0f08236846b078411a434786520d1a1a1c32906850e9e19683a687430cb41d0439f865a0e7a20dc32f0835083e0ef820e8417077c105421183be084211cc1e1047109960508264851f078c147429383c60a4a211c32f08451076197841c8413077c104436986560da214bc1e3052d0a460f18290852b078c14a423b83c208ea1b5c32b06d50d9e195836686c70cac1b1436586560d921d1c32d07450e9619683a488430cbc21040ed865603b27d7c4c71e6d3dd60f08f7483ef07740fb4f3383c63cca7d6c7610ebe17d27d5c1a9028d197e3a8865e9c0b074405885a1036e063a684cd091c1e09047024fa988c2073233ac67503893e9e01d833a9f4b04fc7d1cf5d06751a363a8868c8e2f1ca438b46b78ea21ada7d0c5851c2f0cec3a3c6d50e8d35be0878e169ad335a46b74f9f84e224027cec25b014208da344c6a10d113e6e32b87469c2713642e940ed80da136c1b540e981da03a4014433b86420cea6b5c015093a07d220fc32f083d35a66b48d6b0856384a6b4c429084a35a27ccc17503253a6e21584291d353e5e0c180e1039919c636586709f2b05e42ed840d08b10d2602283489eb714d429984b28e9f1d443a74e21899a3d6a70bc321007604f47ae833a883f15cc20f4d6f9ade38842138e16883f04a420f4f0f80963c3a7c9c04300c202021a5c3c306953e46028834a9f1f047c2104f8d802a00740404f8b9f063e127c4c041028a3e1e00c80809f0b01841074f8389b21354316427f83b609fa7c0cacb081a2b3a7bfc32f083d3df626381f49ef701040434f7985aa056c0434d3b9a7635141eb8d4c9d133a2474983d71d313dde06c82569eeb13dc05482389ed718bc2bf85f484633dac118433786420cda118c1d9012208c27b9c90b147202c454f469384821a4a7b8cacf14de02c44a04f6f92b2230c05889709edb2d1c5a18f4f16953dae77a86429ed318c42fa4f67806e3d920fcc1dd03f13d9625c833c8d270ef425c84e306420764048803704621a4c19e46d58e4e1b520fbc4cd00a207da32bc7270cad07c602481f09ec70ba42c241f9809207e27b0c4c30c1616627afc60d0b353d7636b86598d9219627adc05103e93d6625084a30bd13d5e24c849b0bd13ae626d8eb89eab04e40c94f5381ce0fb27a8c52f063e036412a4f4f8c62175c28085f70a9e3d363af87610e6d3d2e29785030a9d3d2619083b709720ce27a3c4bb09c607640488f25045e3bd433f46ad8eb21ab27a2c0e702153d0e094842285870c741614f3580620ce2350c76d0d4119a63b0866881ab16ac79a40d181a2003c06a420d83be083276fc09f07453ae60ef8ede9a7b34f474b8f3d1d1534f669e83b30762352a69eceb9077a34f27a0c1b701fd3cfe0bb845a9e7b0ed41d88d2c9e7714bc0fe82569df703c477d4f39813e0e92665cccb19b60ef463f4f37809207d279ac31d03fa14bc12b81bd05893cce2b9812905251cbe24a872f0a153cc6152842b021e04fa797c10901013cb62f584869e5706ac0694f298e1e1db432d4f27805a0eec07b80ba8e5f1cbc3ac872a9e4b075401a824303d93c8e01f8109019d3c8627182410a113c7e17d81cc9e3b1b44398c7490e613c6e2a382729e33067c0e64f15893e126411b46939e2a1a4a31dc63b0e8a161a78bc5bf02be0b4a371c6e31e2b1d643664f13897a00ec215833c9e2312bc24d8f0f879e0d2a786c429022204fa785c4bf055a07b2784c1530b523c1e0b78f058b9a3c0e33187290ea9053618e81510b560b142e686b30eda1d2a0a3c14d0022051a045c09d01950226045800d01113bfe1968efe9e0304640a14eff89ee02a41d14efd813a096411b4119823604640e64efb8a860fb277cc54307e10d1619483448dbf1c9c36f4ef78eb21b8a36cc329069518de31b86d89ddf0ca47774ef58eb21a4a31cc6390dc91b6e0ee86da8e0718ec38146db856a07c231cc6390db53bce19483489de313342638ea09ddf13241a54eed83ba07c2375c11d029518fe31f86ea83eb07740fa4eeb9dca340a774c1dd03f13b9e08f814a9dcb133469846518e7a1942292c15902ba00a2290c52509321482771c15b02ae00a2770c0d902010efe05a83be9dbf01b410741c1838206dc2ec82f30bee3b7635f876d0eb9168605880f88b37168424d859a84cb077c13282329db721c476cc40d10dd3b5e03280690399) (ReplayFast.packedGroup 6 0x3ddc58b8271120201e47e1899695132d2c56c85531996120418481ab08ee2c945448b0b16862cd42838b3d162e0ccc1388901016a352c6968f6d898a0d0a59ec5d90896265c59e81531fcd332e2a98ad91456332c59284731eda2d0c58b827102ee24040e88079151202c47dc4ccb94562b647f28901016607446658997166a1934099866903313f9613885529f3f054c0b74ad995b211fc5928ad90aa60c5c7bb8f9e95b33f945928553090211cc5158b431eda05dc58b82711202074403c826d15122b6405880d9032a3edc07c4fe59696154c7cf844b1fca2cd44cb8b3d061211dc0a98a8916162d0c28385d91fcf10343ad871f0e361c4c3ae84370c2617da7cfcb1708023e7a7f2ca2b0aa6112c4cb8b35167a073c0a9813304e22404059807503323f8e7e681689fc3131c0f94fdf89b60da27eec1c902153f6e2eb845a9fb31b243b347718c36152a2a9c55308fe154c2408770968f0e540554b2d87223bea3afc5d90ebe14bc11387738e6a1a8435f8773045d07062ec85f703821d74350822e8ee32cb45a38553169618c454485030a9a1cdc3a284730ee217da596ca2b168e154c5a58fd9162e0fe42028b2d120211cc5a181771fb6140c5444fdb8bae18c42fb87670eca1b2439d845b0a960e0c2938f529fb328ac2a98f6d9696265c22581cf08e62cd47b68b3d1686199c38d8fc69edb11cc5a18b3502ee324e09981928e4305a433287248aa71c847b68fd9168e2c5c59283ff1512141405b854d0e7e194c2a9890103a201e4081455395120c2c5858b47164a141458b83ff0a9a1cdc34b8249044e324a2a6c5530c2a15327b6cb250e422c5c5a383ff1696140431885530e7e1bbc39b87451fb628ac2fb861b08ee3db27edcb47169614041ff8a89016e0f041998b34992709ac56c47218e42324c7ecc4831455332e0818075132d324e66589968e432d1c5928b4b0c6214043908b3508962cf41848b0b0bb217dc3b386c90eb611dc5a14721968e2c945a585010c6228ac4cb81cf0e422404059840300ea040c32686530e8a1cfc2fb861b0a9d1c865a58a2b132e2d1c59285010e42051c59a81331512148405b8cf51b22042410c8c929faf14e42ab4fc98a4e08ba390c72109063f227eac17503293f4e04f80d29f9714b41a783de9f93265c51587211f962c5c03d8fd312023f0e0e7847f1f922c94336840101663f0a7e9c721039e11fc23a8b35164a2d0c0998177032609c43368a89168e1a6c7e8c0b70a0a092a7e7c1931f9b19a432e4fcb9eee1c827e4c1cf08fe2cd45928133016606627bbc997199628aa79ac66b0cda197c32880f9037a05a2665c1cf089611d459a8b3d168604cc0a98177081a064c33586670e261c6c21b861908b11dce0db82f28e431c844cb807b1e6a0db45a5830915122c2c7bb890101121dcc0fb81f103e6131c2408b250802332a7e3c1770bae3f1620684589f8719440814f3f9e96040279acb4b14561c841b68f35011209c41358b4715122b6431885030a5e152c39b86970e8a092c2fb80b70bae3cfa79ac99700f628ac79a81f115123f0c48080b119013f0e1388f45168e2cb41fc8cd89f8314c412b4fbf8d221d027decfb703293eee0808f4b0aa13ee60ca81031f6f19443364fb38e061b4a66fc5d708b11c8658b87211f660c2454481f31dda2c2c24d84c70022010c4cb8b4b08963ddc59a8b3d1efe240403a847709022d0c592840d0a0e337a7d9cb17145607dc54481f31dda07c424b800d008601347d94fb580ea02c40814fb38896265c59a813318ea24047a28fa186d60e0263ac075016231d27cac0a101520fb2390cf35162e1c845a54f8b80ba017c0e6472186122c2c5448f770e42240231ec63d0cf51c862258b35167a11dc2408b43164a1d6c05a85070e421a6c1254773835612043b98c769eef09c47bb8631168d3dde2ec826b04e22b645a382270a06091c2fb869f0ed13d9e0e2872c9ecb03fc2a78f4b8caa1d027a3c53707dd3cfe592847316853cf601f80cb002e020279ac9971456051c59a81331ac13cc625e8fa09e1714dc2ab47278bae1c9a77ec0db02011dd60218eec8ee702d459247718bae2d0a3b7c1290ae60a523b6c00d0032052a3b0c1df1f15035616f80d48ebf18c47a5414d85c205322d0c1d10b411d6e2448f948eb30ef47b3434b865a0d2a3a8c31f1eed1d261908f648e7b090c7a3472986423cd2393c4891e7d1c8e01c8f0a8d970eb479e438f80763cc213ec1e11df909560ed827c845f0c7c12a41d983b208ba192c325071d0d461918350858b0c741624257863e095a128c31f04a10e36192838c85830c7416042ef86360bba129c31f04a507b60ea81ec8503076c140433986420ce219ac32106690cf6190833c88230c9c208435386460d4a1aac32306a9103e193840e882b0c9c20a445b8912116a1eec48d07b9115e24484568cef1b2c33b46bd8d961af2355c6cb0d551a7e365869e8d231b2c34846658d96199232ac6cb0ca9071639481c48cdf1ca433746ef8e521bba364c7290e45194e39486528cc71ca4331400b8d92002a343c6c90d0d192636486488d631b24358463d8e4e18f237ec7270df9191e39386468e0b1c9c382473b8e7a1cea37bc73d0ded1a9e39e86a68d371cf434d468f8e7a1a3a386c7510e191c4e3a887128dc31d4437047458ec2)) (q (ReplayFast.packedGroup 6 0x13b411c50f3a13a414a83bc061010d4056276851c83db13040f64749a0ee40543a450f18b8a1d3c39544d180b613441aa50ef85d23c22876c499047118ee31d86d2a16f125c85b50eb80221072874c33d1ea207b286fd0df0dad439e05484f7074d43962b48294a1c7005c06541f9899607e27f7c0df1fdd3d0e1978f42a1c3010c7be4fed898e0ad47f650dd80c60d927efc06d1fbd32ce0918f7e9933090c3914c89847a32ca643cc8905460a946434c8999120ab464c455f8abe158417845098126138428450db895208e2382c7050d5d436631585569e5b13b428f4f2784b240da775c5bb0965161627583a2882308dc250820c867f13dc1d2413d80960114028804f001a0cc426484c506820cfc09e85850852104205fc3bb01ee02fa208c4971daa38046aa8ce50822003410a8e25041a093412c873d1c95161624b8dbd1b7e35846488cf321b208546b6820d049a096439e8d74864f024c27083b5071904f624b800d1e4e0c9c76a8e011aaa339409e8411854e3a0a09ec11100563c943428657027a0594741438783123cb2193c111093212d424b802b001e00341c38dff19c6354c0ea82ad064e1c1c32c8687027a3c3439180b721b90c9e2ad81110056003c0068411082610cc22a8369074a3ac475f805901260c9a1c3c55b0222126425a849721b63bac64082ad0b0a0c9c8708411082610cc22a8369074a34dc6a08387172a0dcc6a450e1855a075438386ff0cb21a1c3a1813d0e46161c28390dd80f62e522c2c11100b234dc1b4843308221c1c32c807102790c9e15681d50ab60444193863500161d0c3838584a1b7437464f8df5077603dc86d891b1bd63d141b350df8cb204f286ec55b0222075412182ad0e4619fc34186ff0e66161620885850866170c2294f279b7a36fc6b08c9119e64364793843306d2369c6d990db87760dcc5ca50d98552363a793c2430ab63c9433f86850dfe191c20880091e4e36ca86bc3bd0671412e2df904a83db00f40f650d5803e034a869cb0503fa2b5a868d0970e59433e261859ea19b13ac291508f8796423a865c047023e0512864c499218f12a42cb50c58022007c06750c3802e033a860c49b0952148a85fc5011ec942f633b871920a542ee2668f368c7318e41c650b98ace3dfa36fc6df0cf542de2508522a16b00340fa5095846a425411950b38986165c254851aa163125c250851ea15f054c82490ad9e0605aa855c38108a542a626186090b2d429e3998584a14b117420d4d6f885635ba851c4a90b31428604880baa13f11741d2423b89ee02a411d509d8e2e1cb284dc4e50719426600886d88dbb1c0c36e5097891a037c0e250958942005c1085093898a1b62848c063010d142633f86850d023bdc3238731071a02ec1fe8508a11f117479c508d80c60da2845c4c91e1d42262b38596a10f04a42b98296a10b01141a3508383261aa633786a88c8b191405d508188ba121a83fc7350aa141f63558624a0f71a9c33c5079899607d27cdc2350466126400781f49ec715740878f9b04fe1abc35686570e863d8c09e4f9b85ba0b7c09e8f9b0b0941de04880bc8c8b191434050758ac2045c2085073899241c61bf8348a0df15742c2506d8086132c774506b80c20822834c52f0a9d419e18d85d90cf910662518367083211222b6c5710ad941962ec85f6a0c7362c73d82ad1bbd41860e38470a0bf028c04c83d2a0bb0d341c0505b81c2038c014505982ea176417850578b5a05541625055844e3fa2829c1530b5210da828cee300520a14169504f85c205442d582c4a09b140c2fd504b82be1122824c5a90b91048e09381230399411e282850115a941164b9850112dd410e28289f6a083175c7b44fff81de14dc7ff503fa07e41045e183fd175141061fd8405180140fe4a1892907f224527fbc0771fed402611b853b201140f62a180f107dd2d1e0758b46a07705840e65039813a40de27682369eab05dc7aa490183a2194c3378900a06b01dc0b7503389ea08e2818c131039e064a817c5d70bed1aee33186baa03f407c0c9502d82ae0b3a35ec6bd0c49070611381c0a0573f340c750298c620744281902781623d92812c17f0399408e2ec85d7171940863b48194a03f19bc3634b2582ea176459281948ce7197c339501d8ed217d280dc0470195116e179845b0d921b1a80cc17708b1405e05d90158c921b5a809c1531669404608c8148a01f01047c58028a01b3e2c040500b808a0d12804c4f707d9401e26b83689f7b05dc7de50058cd20652801c0410291400626581f29e2b3bb40f9800f1e293ffe1ad83ee9ffb36d4766842b08523a5c762804b1e220d14225841a9ff704cc0c84ff9881a115a7fbc15102dd3d2e03c854d1e96040a7fac1cd058e09a2379c71d0de53fce03c8fba9fe316dc31643dd870a14c41ee456d8ada18b27f7c531045d3fb60268ee89fd7036407f4fe982ea17641794fe789da08d27f2c3331d153f0e2648ef29f73089c1794fb780ee04027a0c0b11e813dde02583449ea31a1c36b4f4181b2089c07f8f510d42192a689c5db070a116a665cee305a92d2e06f83de9687179c2384b3d8e36199a59ac6690ce92c962fb87698ce21da258bc2431a252c2e0bc85db05e52b667db80fe951305e422d4a2b85160b3a4cbc061041924067a081948aa72a242a983171456) (ReplayFast.packedGroup 6 0x3ea4825523b8246107291cc2271fdd48de11382529a6f0dc469b5137a26e152a91ac73b0a9548ce1e8810aa46318ac2c9c5930ba548be06180c71dc548b60e5810aa45725940998aa2a45317640ba8768a033175c80c47698ed217da8bec3b31ce11dbe3b7904aa093054c8be90489dbb3b747f452278082046c0a252258d4e1ae27b5cf6b22a5488e273851a886304dc2c18430825304a42105221807e020a87cc55d21f146ce314862b2365487e0af8452a43b04848c051e58656479290dc4d306d548666b182a51bad485e2b48292a3cb0cb48f2921581ce0faa8efc58123bd484e2698362a41b125c90652118b0246c44f24b5782a605445ab520f910a21941f98878a41b12642a2520b82ee05d45c651e5894a4792904c4ef0745481e04d809903994816006800f01e5480e09282f7051d48062788236a3ff02940e651fd801a005c06951fb81a6007c0a251f185c247c2144c6290c56105c1444edd9dba41928efc40d23bd47e62788234a15b16a40a990ad0b9947de02f8160a3e318bc8f851f58a06141459351f387f20ffc58d51f1839e04cc2be91ec85130a242ba51e787e6479a370c3fb03a601dc1bbc34f02a62d2c37a865f0dc21c4c0b48377084e10d27f2c3f31fc947be25184a90a89344e2468d130bb6476a8f6c1510b5646928f5c2d305a2056c10651e982a216ac86851358c6615fc28091350b8d479e09983331b3147962558544a3c7139c28e51e183be078c16851dfa0a610c43858710a3bb1d742fa51db8e3a1daa8ecd05902ea407a88fc53f223d475e317857d0b91475600a802301a5474e08c8144a3a304e40598cf6a39f04dc2c091a4a39b011c0a2479b8f321e6c25951cb850e0b4a8e4cdeb06e2379a8e2c1372389471e09b8633238b16040b851c3a276257c2e7c969027225222e5c5cf0c26172a8e0c5d9237f15f42fa51bd81e607328ddc1fd1ad13dae30c8f6aa373028411b44719efe11c28dbcbc7176a160458c51b597d6160459346f39a261bcc1ee51b388e2071c22451b18afa15fc4c851af8bae05dc2fa87698ed2064a8d6c5830aa54176037905ca30f02dc8c351ab82be3e5a657ccaf1d4546a6317857d0bf5469e05b813323410f0619983c09f9b3f340b351a5a15a17228d1c2f50469468628381970ed217ea8cfc0b31405467600f801901e5466e0af82d6a33316548ae5197a332465c5145199826204cc5995197826e298289dd197227627f28cbc13102662a028aec62b0ba506660cc915ca32b0c1c14b82baa32704c40b5519186de379a82bc30b062a0a5235ec31d0b5a1af482b4fcb881a10da38ccf2902dd1c561fc83ff15591bde0a8834f0b5a10e438a87190dee19947e581b102dd463e0a9918e85870544161502b826240aa8c7c34f231b16a421c518b8e8a1d328c4c15102d540ae0e7902b02d5461e0988196a30b00f419e51838b560b842e646738ce605aa8c0c125039945fe2d581511e0d45f6781816ea2f7338c66a83b5190145e60c2817d084145de0b78f030b9145d60af82d4a2e71d3c2e251718afa173a8abc8ff07f62caa65cc40507f22382643c12522ad06be0918420835b05dc810902e833307946438c95054232e20cbc197035a06620b8c5cf0eaa198c0b6c171035e05b28b7c2ad085643a28b6c069041d45ae1e78344833f026c0cf516997aa140c5ec51678a0614145cf51658d3e1d028b1c18506094586036820ca2bf02dc6824f058b563c1466d515d990e328a8adc57f209105ee0c2817b06314566035844306d1455e17b8294a2ab141405b83851a85454e317857f0b91454611b914f801e005c04350e3801a438a0cfc19f019544fe023913ea29b026c0cf80d2a2970bec11c51499516140453f5147869e10e28a2cd5519e60a9468e51438356034289ad1350ea545065408ac50afe2b0a89fc1a5028644f600f80caa27704dc504513987963b7a89bc74f0e7144d639d854895ab160c2c08ad4a267018c1b3510d8aba043c140504d821e445a7dac67d0e961722284c3ad0a113d8e1558f62817f07447da402d805a02fa7fbc6312099336e0e98ff699a7336c66950e9898243a264cc4c3221907560ea8c98a12f0c7c84b43dd81be0f72689c1791a253f2e1fc8fca9e770c7c79d512f898244ba0ecc24103b11d6619087588e470754391513181ce3d1a897c03d06710f1e02583c71fa5076604884e303b144b61ca80eb07d544ae031837d1ef50b0e2d582c29d5b3ab41b98cdca25301ac1b244198032056420c512789de0e9a892c4d306cd448e03381cc9d0f3a1c6698cce9d0f336c7438e9499b70dd48914caf9d660dbc765473d995e31fc66d873d1939448e1b88ea89d0f0dcc7434cd399b20dbc66951218ada0a523dbc0e703991ed63da87b70965447e29d84b2a23b140c318854ea23715a42cb5119814e11941d250e9807a43a256ccad91fa9426620e849b21313e462668f90a22f157413f511589960adc0f95113a0924446387874a9ec3130c7b0860b09521472887c01f074d41b615b906ca21b182c28e501b834a406a885c04303e944260229076a20f027411b510580c23cbe01f8f2ea207012c7795101856a07c283cc04920f143fe00f800f028943f63388624809b013477650fb8dae192485050f9822e0a0287bc3d709a11b6e02686da94c7298c0588932a1eb))) (q (q (ReplayFast.packedGroup 6 0x75414c81471885101e01e83cf035600f402584c518e2123424480d3011a027c63184e1075a0c9437286f9080e102201ec03d18b111f60078080880f03d4068438b8716112c5ca438b89162f4219ad0cb187d070e3078520823f183c1e4852080ab123424492b0807b31cc01e8c2d096a4ad40188fb318d6126c0578f8f188610ac02a40af891a122422e8c6307561ca436686cf1dee1be41c4838b0812101c638809301ea151c61c83d101a211f4290403d98e64ad424d84b50df600f427d84cf008602bc2158425188631ac7c78461201902be1db83350d9a3bdc37f8389081e318c635845d00ab12242458baf0896301201ec4b5255200f47d9908f25564a54954912f0d9a18dc36b86870cb23bdc037848d091602bc621811f00aa018c1a98c5e823f12d401e8fb318d644bc3668ef7023d02be311848d091206cc0e186170e46152c39f865301f2168411e80af071e31341c58c4f05ea3dd4631411f893e127424d848d0912010408f8f8f00521174046838b18c53ece2128fb2a55331c42638c488df71bec21280f5096a123495c908f25520ce2847c3b90756423a37dc0f5096a1bec1dc83ab2572423c7d9c33b1f66103a847c4991872318c8478c6a881f1224245855b081d1bee24684090df60cd295cc037021230e295ac49f093a126425a84970912122c1b68c5906ea0dbc6168c5f22664564031908d087631ac212855b081e1c0c36992b901ce4aec19e8f13005600dc6218c39240e4ad295dc3a907720eac61c8c630f6e119479c52b9a442020c61c802b07720cf295bcf3907c611940e652b5823200a204cc099013e0fb21c4c48d091213841c452b386f6021a958c09307154abe0218086a55b0f1436c52ab891a44bc954c6fb08114a562469294a54f158413f4f958a6e3e5481b423ba3f208ec1f652a58b6a18b2877c1d300ea43ba19fc0a9067d4a8603692a0a54716cc2e9519f816a467a8e4d1c9193d4a8626d8366a0670bf4819529f8ada0a428dbd1b7235a2c442bf8bb2a53b01d44a6501f82ea407c7f4529ba5362254456858110694a6e8d688930afe20b28d6c57d235915ae2b7856b0c594a662db862d0ade112294bcbd9163a15fc5eb5295a25e1bec2035293839e074445c5291936a01d4485528f88161bee37d86d0a51b15942b1862ca51707440588194a513178418252878bae17c2813c1d1204d3f0606f8fc09e5304cc0b58f29086d4a162d885af09654a0e2818e80a50316a42e6518d82a6463293fc0f10a8649bc77d503583a640d293ec61f0aa149ee319927b0a96187c30d926d0b8949ee39c87370e9e1d142e286190be549e60f3824a8e930ef43a4527789d60e9a93ac363242649ce26b862ca4e312641d35157899a3bca587d157161e23cc1fc88f6961f10141fe8b0ea2af455c58a526f9eea09a2033c06706c941f6319855084af123418f853120fa095a936d18b0be5431e26190c70a3949ae2b3841aa4d3125c250851c810b021402e806307dd499e0e880b1035949960278344a4c713cc1cf414189d2147209dc6290aad000e0a0800302753a461958e90a49739dc733836f1cd939ae2608e6aa197069c86551cb8b72472a161c2e105852d2e2988b4a883316dc20c51758b7e45d28b0c4db22c13fce2028ff2a1f70eec1d68d209d23134c2594d3d9a7a350e9258d429a4f349c74883b70776347a748cd23077a398a717c2411c5d349e73c8e690772349a64bce91192d40ee1d68e609fa743ec19c4e439a4638bc11e8dde9c3b38741098df49b973e2c81d4d0f802200640434b17962e390c6a5823d1bed33f61e58fd29133226412182411b952266687823f19f9224644c88a1081a2242748ce910482090c6e84e919a0608fc68a4c899bfe32246a94d439a860ebc1dc8e909a8734cc1d58d42a4c30edc698525f8026006c043525d8d1e198292dc04123a549662628348a4af134c1f091329b9f018426a446b814e11ac0c34a5b94b6373a92ac4291a5d494e76884271b7d3a6e212842b1b71385e6ce8e9b1d45162625e803b0856385c2c452519d5a3b0a721cb171c852dd65ba8b7307ea2dea6e7ca3b14860fd451c4d01870a10346d64b179a0208fc58b4d019a0209046e7524f99c6493610b8e22992f378c693823d1c6531de63b82410486325a925c6cb07760edc69540e581ca042a84dc3711d653d4604b909a8c7b0854685405b80b618f26c9c4bd1c0136366c48d93084a36320f6c1ed1ea244ba654d249193e33141098ca8a493492410b82191b8949266f082151c1939ae25c8dfe9ccb12ec2608ea089ab13541064ce189aa09841064cd18856161a64acc950856109c73f4c959cd610a47324c8f808e474a646ccd1191a323c2128c9499a33344215842719c133466688ccd8852333286ac01121a946ee2ad85868dc71b8c1c64f319c023a6c6b04e0b881a04cc6d84ca7994e382a6e1ce77042e3872653cdc3194e32726e1c2170432370a705ce0b1bbe08546604e498a763ce490a4ca78426329a650cb51172a46ec5724c799b3a0dd46484c7798f208fc63b4c89847a3922641cc83191232822b9c03b08563cc2094c5730251491e30682baa48b0c6c6894a5b94b60ffc1fc8a4894b729441f98a5aa487349c1d78e74a4833a041218de096f305dc0ba8b78a47f0b848f6523d8d8a1a9c7f74fa982be) (ReplayFast.packedGroup 6 0x12240dd81b3037e27c45378941026601dc0b4865d0cd23dc40c845e398e6112c22684ef051211fc244848108e61bf41a08537082e30844f88a6f080a04cc4a08c430b6f039c8e9925b008e042a20bcc73091215f41a989f28683123424486808513112c277800506860a2420b8c730912316423a8425173231ac1b78340882f00046398c59066b10941dc83ab08560cd2144c5b709de1134000800518e6123424481b30bc6179423b878b179a273c43b887914a62fac09991ad0e0618ac314911f0512105c2ba8b8304ea47623c5c57d06a627422f2cbe30afa2f922f1c5b7000a112c1a184ef066631622dbcc730896113427785e309121bf48db8005068611dc2db45e3973a15f45cf45b7891a31cc42e80010bc61e2c00285b70dd6216c1f485e506be12ca42ecba90afa2eaa42dc0010dd60fa4220862c8bc70cbc195885923660fa22dbc48d082e16dc2f185750c5a0a1c3758b53175226dc5d591f114751e2e433857d10c513be2258001000a123424484ef17422ebc42d885d08e611d41a18b950dd61c0e1f4844106be1c0a277c44d091213bc2398c0f06a6277a36ec92f080a3032277c44d0002123436e84ef06a6271a277c48d0002113436e84ef000a112c1a1848907fe10043c585370dd611d4606478b89120fa47a9832b08820d7c497878b0e0718b437dc5e30bca12ca277c48d09dd1bae00285372446191c63846dd97e62f5c1ff8401182200f449944ef86a6274a207cc5f06de31621a9c07b06a50e5e07383ee825715ac20d400198e6123424481bb036606fc245812b00020f2c1e4847317ee120423f8c0514ce306c2be8c1908a22edc4f38133072e305c20289371e8a01bc38143978912122c2468f0b17ed00060028c73072e1bac22e800086a70ba461a4059891a122c228847517da2fe42be8bfa800300c41b6848d0916317c635805906fe316425e84251f66103c000835280b331ac0188c5f06da12342458381185a13bc02c840f06a71b741a9403186da0de41be8c2d18b231ac01884bd1f651bae095848b091231cc1cb849108a23064285c581167215f418a8c1a872f04ac246848909160e5c2858bdb17ee2edc1ff8401182e44c449b450b82560e5c22e80050686142a33fc93d0afa24ea32ccbad080224b2285cc73091631ac62f8c59084a0dbc5d643978256122424583970a162f6a1cbc3970a171194231812b24ea0f8c1f0927322b207321cbc12b091a12242458bf7176e0f841ff8401126e0e5c275850a872f122c244848d17ee001479c83a51e8a007c842908d2256128c21186eb18b104ae00283970cfe04ac32c83a5001e112c1a38c588cb31bec095c67f072e31cc2448659014e0e94225844d08fe1bf41b78c5f091231cc33f844b089a0e5c32c80a7074a11fc37e8375090210ec615812b0dd530ae21584251882489c6154c358c4206cc0df86171e0d2ffe31583e10891196633f83970cb210fc5ff83a71867028c0e64bff8cfe196421f839718e607343db80a307ca03bc84f843b0912112c226847f0ad6108400880830dfa0dbc1ba8c288dfb2ebc5e0857d177d196633f839718e6122432c8f39073e1bf42128bd308960ee45d7836f17de30ca37ec489186e2fbc1dc8c5d06de112c5cc46598dfa19fc639865902552fbe2218a5f87c60732095c12b091206ec0d981bf089612045d789df14be0dd4381cfcf02d11bf61cb867f0dd731cc6358c43084a103c38186d31e260ea41dc8f39187119fe1cb8c7308ba119437584bd08e619fc1ce847718d6109420787030da61bf4635832d000a1ba45f78525039a0f8c1f2844925323baa5f7cc73097a00ac0208fb30e530dd461646fd988600ec7898fb307720dbc61c8c5f08864ada33fcc73072e1bac2398edf0cfe0ee461c46eb8dd61bee1e18c588dd3004c012814489df3ec4635842918850e5e0028c7309d613bc1cb839b18e219fc1db86e88dd70014374c44b0dcb0d0c62c467f891a11d42268bc9179e15f45e644ef89d631c463986e509de13cc002867f08960d0a372c48d09120e4c226847f17de1a065fe857d17fd19fe639848918b218b41db843d17a619662128c6a8c8f0edc62c462389e613bc316450b8912122c2ab8c168a1310ec22e909f0952106a270c25922c11246244848b1809123e02480ca880f15543164335986a0cd46304325891a122404b84e5064900f629b8f52800f010c848400598e600f4262800518e20db424d8007080e31ac09e8344880f0db41a2900b002230b47bf8373068310ec62f4007899a31241a083c30752318c1c486ed0dd21a1c381840718d60f3c61c8623000d101e244848b0ab6103c20a8429021a045c6218c4f03520ac40a5437b8212450a1a8c477019902f603192b2805b00640a24005807a31cc2038c3909c20012003cf2503aa0a647738c42800b13142668c49000a31c40038f2503aa0a641518c43189e013c3754007899a312401a84c518e2090c1dd84b5091a19fc34286810a1218dc37f86fd0e62318c20480f7185a01141a284c518e212d4246848909160dec62f835106a6123c24880070a1610542f5908118d5001601a8c7104860eec246848b0312188c33f86850c6e191c05e802d000a30b41a9804518be0dec1a2462383aa06a462144e1899a312426284b5090230e401a8c7104860f0c63185091e4a)) (q (ReplayFast.packedGroup 6 0x1565ed848108fe299c3758c1a800b0004244800501ce02bc02a844b089a2efc4a08405184214dc0dfd28d2152155a0c8c4c30aad01562e180010896064402a84c906ae0f0c23f908900b101560c88005089602bc0738055037e0f8c1b7808918510f8e0448c26837f0dd41b98c5480ab00042bb8621091206cc0df8617137a244402a807522ed0646002844b0b8602bc07780e7000212241f383e308824a3431690a90bfe165c2648557032217941e9922107cb1ca462c40af800a039c00085770c4218740dd81b3037e185c1f2928d08e611dc225844d08ea42a42cd85970aae112428580af0dfa216c38188cd080a2942224c00106ae03ac07383e308ba103c82584490c8e19fe2488c5b019a13be1dc8c3a88932e7c5a889b5147247c45ce43e5889a11cc315800503960f9c22480010ace0cbc1f2853b0a7e15dc30e81bb0366185c23b844b08ea19fc2cb840f0a161bf21a0c2e922ed0016002800108e6112c226835709de0d0420b86e5073a0cb400083570a6e42cc3738597093e191c22e8bff09221492373c32d000212c42b38bff0a4a191c248cc6d18b6109c1dc8c45008e30ea20bc3ed082e142c29b922309210d0600084ef0682112c002847708e615dc310861d037606cc30b86e707da14dc37e835310b727444e68f690f17462c2e246e78682001422584770dce1b92381c5770266469417086eb16d61c061598f168dfb2e7c51c89b50dd7407464946e7800211cc1ab85770c4206cc0df861707c2178c51c89b5026646941708fa916a113be23a80048683001423a800508ee0d04239844b089a13bc372c3ef0882163a36ec4c30d034a342cb458f88c618b2277c00106ae18740dd81b30c2e178c5ce8a4513822f1c09986470ed10d06000847308960d5c22683ed08ea14dc859834086af13241a1434189de02be4e78b9d0062294a002c58f0002122400280af07da0fac29d8537065610ec1ab844d0cfe0d045df88a313e2308474883ff080a130c5f1894109020f4c23f80c723a629bc6118acf0266140c622467f89923bcc00984b28683113424485e50682142c1ff889f0965179600084890bc90d0600085770c4212240d981bf0c2e31642e28c6b06ea1d542138c2d0cc6310c0b48041139612048e940af889600142c78001091202bc1a0843b081e113433f4341800200142c780af091211341a0867f977e17964de85e500ab015417382b3162517962448bbf000215dc310861d036606fc30b91a50b9204cc3a68a410e8a120c2408bc11732191c2f8458f8a7e0d7c1f743418bc60d021c4c2ff0bd10d0662c83ef06ea31ac6168427188601045f78119064b06740a24005800a112c2268617037e06cc244861d0c4200041928341251a122429b83e118420ffc2c78be28683185c0df81b3091218743108001064a15a42bb8341251a14dc1f08389234a27bc1ff89cb0b1f0f0c207438985d2163a1a0c617037e06cc244861d0c4200041928569093612a41c485e51e720e941a0800f002e021c7a245e580024a341e185e387c2103a2c7cf1705be26821c4c489026604dc1c482e11e2e2c1c1898a2e871300042bb8621091206cc0df86170b921d54331816f206a01bc1ba838911a63d141e58f388713120437243258ad215dc22689bd177e01542e491cf0e9a2c4c3a2858f0bea2f02002cefb07d60d5c002405585c23c5c5ac40058002159c2b4849b0ab201541d4800480ab12242458c63189e31ac08b84150e021b9c1c4832500aa31c46269039187102be19684c91de60d0c00980ae8a17000426184c909df105c248cc650756316a20bc3ad076e315a0bfc17f00510e4e1708f048683272c20088be83230d045de819117310d061a0893f07fe24721a0c401080a2f8219ac6dd175d06462018910815f0e4c259405987d20fac31581cb089100c60998030807b06145a14031837606cc0df819300f63f8a002c34300b10006000848d091606440188451015e0cd40028bed175a11cc5e883ff0cb200f4603433588ea12342458bbb17f611cc5ef83ff0802307401e893c800b02bc018845103220004246848b08e600144e489bb13aa0ffc20089e9007a22f2002c001032200c422880af08ee11cc0028289891a122c5268a3f14b20ffc2008a69007a2342002c005006211440578473068606440008c73026618740dd81b3037e185c2458c930ed219ac32f816900f62e5c19a83ad18ad02be018845103220004639848d0912122c5fb8bb7180a279c77d828915fa2f6c240847f14ce306c0998583167212240d9848b060e2e2c5638227203d00c60c88c730912122c0188c190a161242018c19118e6122c23a84730062105a02ccc6307563162018c341032200040028c7308ea00c419a8c591e1e30e41d78c62806331cc02c80010916302c604857b015e0de401840af87d2485429b892d0806301a018c36d18e60df40188c59015e30b21a0c19100020014639848d09160d0423984750686105c2778bed0cb21bac7a944ef8bc631cc2be84ee8bc712342458bf917721bac2008f53127513be639848d09162eec5fd84010dd63d4c33f441797ba2f7c2be8bd0868312242458c19176e0a245ed847f180a15f460d4289891612242468bf707fe100460b803d126d06462f18c730002112c22684ef051211fc244847309021bf41a08f53082e) (ReplayFast.packedGroup 6 0x12044e380b504961a6c3b2906491470c4c4b4831713ca26448d885c30b36079c1728de51dda07c40f98309001e34a424c84c704723a1444fc2411c69226624089c6836f25a44be831713ca141c1848313135a26442ec822703ce091c34a869b0d421afc3b282f305de06dc13a827704a208bc4cf81fb0c2a0b442f985b52422278a43bc23310cf02848ff4863a44a0b0242ec1d11e81216e22f841a8f5f32546c646b18352120c037826b09021c0c3d7885b04e20c4c0d181ab1ebe041c29087751f160734104814f0d62112c21f8443229e217469e8771195e328242ec3a1074a14ec1cb414d83fa053242dc7af089a114468781a3020e372a3d7c4810e0609ac241806f04e20c4c0d181ab0612041c3ba81cd029e057c0ab86b10b6a11448a786fd074a1ebc24b84a31eb2167c8ae862c8f5f055c37e915923d60fac2a291208dfb1284254829523d51ac62908f5f0d62349c32c87ad0dfa154c4f1858313f11bf617291b11331196632c8d571a6a0edc6a646b18a421dc435886fd0f5a34a474282431bc91ac64e786b105ca26323d6c2e305d2154a37ec6fd156a0b9c53f4771a52e46b48da47298252412a381c37f20151bf65598ab5155e259c8e38a7e833b06747c546e78f5e1eb401446e59e2e114a371c40d20a51ac64e389c9139e27444e585a9081a475c88884368cff0ea419484911a79045e08b92a68cb319641dc83bd1d99196675283bb1d31191e32383b9077a3b22323cea107763a52310c62b1b9e0b5230ec4eb0749184e3098d1f1a460eac69046138c26398c1d78e608c270ee48be419b833607322f2c4c11ccd178e25c84bd1da9146e1dc83bd1bed142e2828507182513be8238ad10a0e3092248c4ab093a146a23ec243153d11260ab9181082f16d41694285850a0b3a20ac8991c7237a411e8d3280a301441a3c4cd068d103e870810a87cf01448ab405b83ae016a1f2c01708f90f8e1d586e3225d0d4e08884290ab6104a0ddc1bb1b0e10946c041bb8856109c72d41b38ee217ca0c1cf55167a1d6a002c6130c22103421b84590e3a1c42000c48d00020014244848b17ee112c5d2844d17fa0d4c4eb400188e6001400085770c3a12340dd81b30c2e122c23b847507c60d5c0c1844d1746103c86e83e4830700042458617036606ec246861d0aee001423b847507c6060c51d895106a629720c1c47708ea00042458617036606ec246861d0aee00141f1835707ce10542cb84a9251a105c29180d10305105e135827123dd0f8e22583e2882b00042618499000a142c89c818287cf2f3c4e286eb17910f8e5f68bfb13aa1bac52c418387c613bc62d417f830605fa1f1c3bb076e30c21c5c60b0a450cd681085f4851313242cb403186f20d5a002c031000a00042bb86210c3a122430b848b180a11cc23a8bd118160a24603850107fe17c45d6876308a21d3c4ee8c0905d21722144c031000a00042458335051224b219ac0010a6e122c0028031091230142398bd108ea03d432c928d015f14dc0c884510b2d00c60028001091200c407a844b089a02bc239847f07c60cd2057c031015e1014200844d000200142448bd317aa11d41f140af889a112c0008031000a12245d7847308ea0e2c20183e3176100c600284890896113401889df175e0d4c6074031889a112c00280010aee188430e861708ea00c44dc8bb3176a0ba402ac5c91f5a1d32018c44d08e6001401889c706a62f5a018c001089611cc23a844d000a0ffc01880af1262039c3728f5280630ffc00083570a6e178c49880e7082d0016002860d0001001601885c3000211242cb85650ac618b424583e7000a122460d847714da11cc5ef84490062170c000859b0a6e488c4f68133057201521f3c0010062170c22485970ac6159c2b285592236166c14c80050aee188430e84890c2e122c248847308ee17941f3862d0a6e488c53485010be231b46288763022e1d3c20a89550b921c1c17086b1254d179600080310b8611242cb85630aca18b42f2849108e614dc2249223000200142bb861d037606cc30b86eb09161b9a2f2c49108e6001400085770c3a06ec0d9861709161bac4e44491800200c42e184490b2e00142bb848909164a3429b8c17158e140c93d4449800a0004244848b093213242618f0b0892120423b8c1b182e2f6c280850b18b63ce427744498002130c7858005091611245368a690bca0f9a224c44908e600042618f0b0992001424586fd17be27b4285864702660e7422e867f0922015407391d28dfb000426180010aee18740dd81b30c2e122c37589c90dcf27a42f2c50118e1112600080050aee187424481bb0366185c2458c1b0dd6279a1f3c4890916299c2398a4c87c714dc057d28d0322165a02ac001188a0eec1db8c2f211630f2018c005000200c4244848b08a23064239847717ba11d42458a6b13d615dc30b8c1f234e2b2a018c00500aa11cc23b80af00620014000848b139210041ff88bd13d20a2607383e280630014000847306ae11dc22985d1081e0f94846853f0062163c14440af800215dc30e81bb0366185c2458a3f13761bac23a8bba80ab0014244848b176e1224002848b13ce00042bb861d037606cc30b80af07c6305c1ff805487c714dc2ab83ed098618241e490cc815f001400085770c3a12240dd81b30c2e122c07389370802)))) (q (q (q (ReplayFast.packedGroup 6 0x140c8324b438f9e412c3ed4b3d8c6643ba59cc64d0d2e49e2589c0db07fa14b481443f18a860cac19680f107e12c1e29b83e895fb0cac197815102a62222563c0f11df12226420904b1111056e2da82d305a2056c670862c94df16d41688e1323d529b62eb8fc70c5e15f438d91dc94d729cc174895a94d3004400781a3030d11a631684690d69180e301862c94cf363c73384271cf929760bd82ff1eb1296616a84d70b7e4232520c60524d128fe74c8a2f9b6e109c76349eb814e0e9a4f2c4d70b6642324f1c4e709d218b222bc6c908ad277e8cb8957027226524eec4992145275e1d88e708b2339947358de68b17162c2c884b293ab0adc2cd414b8352052a4e9c4d70b660daa4cfc3b9006e0ce2323c6471aa6191c4cf8d4892ab0edc4aa49a1806e405a4cfc64724c125561d68e8e92a700ec19c495181ce03841d14941897a3a0a49fc55d050124ee73b83b91a491c660a98719231924de29b921a827b0d1409e8342923b100c834490191a617c2001cfa30005228e451807900f622c2451c8dd00ea259244fc5bf23352266742889f1a51218e8cf88dc8edf13cc23183a48d7302a427b82368d6b15ac210467788c6498a2b3c5670cdb117421043618a6e0d841f7463d880a3d2a24ac76f1e2d08ee11980eb0475080e24c84a90b3d075e35681d70aba043c24a86350406445a2c7c56d052d0bbe31890be85db05d417642c184be0832081c2f7052d03f607e81b10205092e93e85cc843b0c740a88676836f1a5c35140af843a22ec05789e308a226e40db895312d202c412580d1138e1004177424b843a22ec16089e1015e278c22889b900f206dc4a9826d12fa03644b4824b0b410b064b4821d117606dc4a980b1015e278c0e8858f13ca18c428182c11e9611444dc458f862a26440f38863043a22ec0db89530162100c7e889010d3909461e48efa815f087445d8969015e06dc4a980b10b1e09444f0863312d2087445d81b712a611fc23989e513be140c9334251843a22ec0db895312d202c405782510b1f03446a442ef917626e4044807918fd092e3268669043a22ec0db895308e6092a128c0af043a22ec0db895312d202c40e8826d08e625f44ef8fbd1fd502be057825108ea277a128c1b712a605dc10e88bb036e254c4b480b103a2065410e88bb015e11fc4e3840313c209b44be80d9080226e422589dd0b5225a40db89530cd6199c336874f0d4219442d082ef04a208bc30a82170b9902be000821d117606dc4a98969016207444f2862f05822784136897d063e03642c789b9089602bc4ee89d30b5214c41fb89c708e6277c0bb85d721fa06522c7c21d117606dc4a98079080216844e3864d08e619a4125c9df02ee4a2a057c96913ca18bc16089e10a6e09b410e88bb036e254c05881d1089602bc1f681c90aae13ec7ca8b2524ce26b44ef803d0bce107c18240af92d2279431782c113c214dc1368001043a22ec0db89530162092c0b9817502ee26b44ef8473073a0e6c23180d1046e0c142b68307015e26448d882e51a51092e1c1844b13ba3ffc29b821d117625f406c831f036e254c4b480b103a20654333866d0e361904328869b02aa16844cf8fdb13be11cc2c780d1138e16f4125820d0c790b0610e88bb036e254c2818403138e11cc93389de843b25a4135821d12fa089c4d682c113c60c2c18389e51322166c8d882c113c60b9474142c1843a0b04135897d12d2089c18389ac858309ac16089e512d208744be82ef844e228a160c96905820bba125c0b70a0e092a160c5030c6226440f381b712a617ac10e8225063209ac4be8899133e0b640fe891d0bee40bc30c85d513be05ec18282751e660b0401e86b50d721a5c3538fd11f82271c1c889d2923b140c3b1875d0eca1a34350869b04363f04125806f13a602b47a2489984d625f429785030c622264469d2350ec922662da8ff70aee174a10ec21d11322794135897d12d2234c2da827113c218c42978503038226b4183899103ce091c34d85d30eca15dc7fb48d392d222644f281b712a6278c31788d3060e26b47f486bf0eba419428182ee91a722644f289e30c5e25a4135897d132209c44f0852f0a06079c344489984d608744b481b711320c542da81471322079c18588d30dfa2474497d1150ba51bf61198235003e1bf248ecd591b924a9415586011ba5234e18589691322079c2da91f90ba644546e8489993c609c44f0863312fa14bc4b483151322079c344850510c711fc4e34689848e45942a5421d843a0bbe13889e0843b0bbc4f28969133e0c544c882d903ce234c431861f113207f412986890439234e18a899104ee228e18589ac90c70bbc4f2899f062a264416c8863113309ac4be48638a5e07f4431825285df25a413889e10a0606dc4a9899f04d625f40fe852f04a61a8c34b86c1048e3fa40f389ad060e26420dbc8a313c60c4c4c8831711322784138826d12d222ec4be81b703ce03644e38309135a089c469850f0a2a08d40f982ee91a7234c88a90d90ba5234e4be8969135a089c45d80d91322079c17791f90aad0bbe4f289ad0bb225f44c88dc905b2267c2da82ef04ea0a7c8f58dd311a3125c251859e85df0bbc6e386c50d4e094411781fb0a4e0b540ab9120913323440db889891a30c5c4f28309135a25a428186310626264413588bb03ce) (ReplayFast.packedGroup 6 0xfa43eb47d18a8e11fc241885304de12742558329065a03fc8ea87ff0fa121e66968bd31a8d1f46319847f02f2176c244831b004e0074011801506560cb419787d1101e2194364875b10de412c02c86e7107621ac0e791e890cb18cc195832f0fa21cb42d485ab16b221ba429c329065a120c23f8871100747543078d3c8fc316a42d588888f7f0f5c42947939b6e10946cc426f895e1274137887908fe11cc2cb88a50f7e1e4c44d47bf900609bc43c84810fc21bac4428893004e0ca400a832d0f7e0514099882308962194429885f1b320f5c6cb485f884a0dbc6db485386520cac6d484251b291e4e401826f10f212043f088930dd622142068793104604cc3df482386560cb41978dad1b620f5c6d2479384de21e4240885e84df200c3758885112612bc24e832d065e1e4c19988650896226c1378477090622942cb8385081a3ad475e83b906a310ac69f81a71b5909be40188930f260ccc432844b11361efc3758885004e0054196832f0fc20514099826f08ea3404452426f91261e4c19988650f7e1f840e7835107520cb41978487007a214c0ba826e8f271e4c452847508ee1df2137c8030dd62214137882301be0c7c246889308961efc44d901319251e4e40183a90dd622144498329065a0cbc1c28e8b1d1a483c2068bb886a3200c37588850f260fdc1d48023002a0cb41978ba3115a3ad41c283b3114a0d446a34ba390061bac442879307ee0ea40118329002a0cb47458385114a11dc3f080cd016634b2456c893095e009c24e80150666109421388650896226c20688a508ea11dc2cb88a9828a36da401c893095e008c1948015065a0cbc454880310f22e8c45684830fc22f243c980cd080602cc69e8d471a5a42a45e9c4251a992f265d188ad08ea229440188791152224c194832b065a0cbc90a888507ea0e147458eb5066610344328bb98896226a5d1c80310f222a444984af093a0ca4195832d065e17ac280859709222e8c90a888507ea3b3474b84251d892e8e257849d0bd6165c4498803092221e445485010cfe008c00a8793019a100c23b81a71ff9200e23f88ad08e622945dc83a9174622a424e84ab06520cb4401851d0a060f4c05681ad039e1efa3bcc1cf03a61de25d9c32b065e16a45d94bc19ab235c41518d78977f021c74347a5895e127425584a506560cbc2d485ab0f6a412c3d24bbd8f5a1efc17287a0977318c431788a881f7192c07d48978916122444b47b9865a0cbc3dc477d875212742558329065a148c3be4bb78126002a41ec32b065e20f4825887e8f930cac197815302a21f225d9c5ab0f912d0e195832f0b5216ac5a14bad8a624342421c32b065e42bc8f688972096210a5d4d057059d2d2e1a78b4a97471f8424088789717009c00e8023002a1e5c24086e696d7379471a823d1a512c4e13891bc95b30c7c07f880890bf009c00a814482970ae40a548338b6a0b42416c0ff1031201601e84868297009c00a814a8fa314bc296880f07e221aa3e4c845209622723d4c32b065a48523c7c5231a791df68ea8d3c8dd70cac1968b06890b073c41a929b0dd620b207fc26b01fd0bbe319878e81ff03fc3be82ef090a0c5413687a906261f7a3d4c3f10f520c4c3eb47a98f52074c03a878e8f5318c418987e28f1f036c1fe852d1f75121607f82ef090a03fc3be83f106261f5c3f1826d0fbe0ff429687c90c62447439b8745060e2d4c3e842ef8efa0bbc3c78805093a12ac136851d002a3ba41f884af004e12940d48309052a1e6c3d887c10f521e843dd81e70a061764318852d24322402402c3f1093a00543eb87cd04da3ba43ef83fd0fbe1f8c24e84ab0f9214740f385031bed1e3e17784858f2e009c00e849d004612ac1948015065a09b424280cf0a3e34f437342ef8efa0bbc7c6878e8fff147c69e478f893a00547748027062e1f340a1807505c6322c64d82ad0c1a3322177c2ef0efa3e3403a849d002a3ba4171878f093a005477484af004e1f2464d81a90612322c14a82a119691e3e0f38c9a85df127400a8ee90efa008c25587cd106a1fa47c6807504da06ac184851d106608e42818c8281ff1e3c3be80ff0312008c00a80cb093a12ac194832d05de02cc3f9826d0a3a0f4a177c3f10fea036c40281d1093a12ac194832d04da14743ff83fd0a5a0bbc1e987f281ff09b407f47b98f7200f43d44847865a0cbc423803d10bd03fe24e84ab0a3a1df405881890046005406581d107e20cb41978d6b15b2220c06d8b1301fe1934334928b1faa05dc427803d11412c4e194832d07ee0f4c43a4ad98efa02c40e883f116d62c4c4438ad910a92c4e05881d10c62140c5928b1310952dae197832d007a1df418380b103a22dac41a88310c62140c0d64b6b83ce33ec68282e30a061f0256cc0db07fa2b625acd04b10751e3e0c4877d07e2008c00a826d08fe033423f849d09560ca4196851f0f1e34f43f9478f88fe0ca4196878f1a7a21d23c7c0b108ea11fc0e88027003a008c00a878f0a0a21b4438886b02ee036c1fe80ff0c9a19a47fd86e68f1f1e1c43583fd1a951e1e194832d1a791df61f8849d004612ac00a832d0f0e09b43c8877d16b21de40658b6b08fe11d43c2851f22aa1e3a5b5c49d09560ca4196851d0cfe0f4c3c2467f865a19fa5acc52d0902120c23b87850f2a1e3c1fa8f4e96a7)) (q (ReplayFast.packedGroup 6 0xca400a832d065e033c7468e930afa10a443d8d9709020512067c0cd000a0cb419780cf029a069e23d803d10910536257849d0b2e0cbc196814d1d7a0cac753836f019e0334240887110ae1034225886e829b033c066826f029715f42e440cf804e0054196832f019e109421581451b59033e257849d0b2e009c00a832d065e0d4475e40cd800a09bc2578027093a0ca400a832b065a0cbc0a680cd02961bac1d98597034e00f423b8855109615f474483ab019e0d4621381451b5d069e0a680cd029612bc24e83b30b2e1bac1d4826f065a0cbc24383850c2e0ee41a88ebd034e35121a8c32d065e10941a8461786520cb41978e8d1d2615f444388a707e610344428868870b0ecc1d4814d019a052c257849d0b2e1bac13784ab06520eac1d683850afa148c75243b3829605342578329065a0cbc1d98617077219cc6a18d3f215210946a246178296120c1d4802306520054196861701a6350a30bc32d06520ecc1978e8d090605342578027002a42a47498429028a365a1d9c14b09060534257802706520054196832f07560ebc3398d431a5e42a469a8429028a33b20d3c427034e36ba0a5c3b3029a0ca4196832f1d163ad430b84271d76052c6d5461786520cb41978e8b084a3ad2248c32d1d750ece0a6800504de12bc013849d06520054196832f076600f423a84770b2e21542be8e991d8e109c45443b3819a1bac0a683a904de12bc24e84910b2e0e142be83b306520cbc24381a7147d0ece19483b30c2d0e164538385110d12460a684af090619cc3c3862521520e143ee84910ff519ce24183a923a9189606686eb09061f5c0a684af0f0e42a43fa8491816e185a067c32d065e3af41d58ec6819b0334197832d000a033c427803d029a0ea413784af093a0ca431288910906165c45584910afa3b4c76383b71d3d189606786730c4a220a339c0cf065e0cb4002884f007a22840a683850ce622441c28329065a112c7f288608ce703340a680cf065e0cb41d4826f095e12741948e8d09063ad42cb88ab09220edc2be8ec0819b0ea4011801501a6033c197832d000a213c01e88a1019a220c1c2814d065219cc33f88911d1a0ee475a467f8fbe009c1948015089605143dd91e710c119ce067832f065a0014427803d114203344418385029a12bc194832b1a7e34ac69e8425215234ea066c0cf065e0cb4002884f007a1ea43ef83a900460ca400a832d065e03343c880b30c4a22446978d3f0756351a312c32b065a0cbc02c40cf819e0ea424e84ab06520cb43ff43b387663a6230bc329065e21e2067c3a9004600540698483029a0ea413784af093a0ca419685970922033c2be85011d823a941d58ecc819f12bc24e8597029a0ea40028023002a0cac196832f10aa00f424388a70cfe069c30b8887242a033a30bc32d065e0e141fa8ebb1b5610a475a414d829a2254002830b1099053619683a900460ca400a85eb0c4a05341388617019e34f20a6c7d90bd60532312c5eb1111185e24e84ab0a45001636580050efa0ea424e84ab06520cb40d5878e829b06ac33f400584de053431785d906360cac197861708ee189443688710afa1224002904b10de16a43ad871b0d921d74432872d0be221d429384fb0aad0016312886d029a0014137883b0b5618bc5c582e123ae1d343a291c08c4b120430bc027002a05140028797095e127436585970fb209bc194832f05d21eba0a6c6cb06560cbc0a6904b113a09bc44a8617114e1d6c206871f0e26414c3e046178d96001423b87e2829b1b2c00287e308ee1b2c42280050fc609bc453814d0c6622ac07f84810dd6209c43d88870de60fdc1388794829b03fc413814d0f811726240887a890b221c37588aa800b09bc18d86cb0fe6121444a817503120bac013802306560cbc31285c90c2e18cc45580ff0dd6209c443847301be061c4538005113a412c42287c105c21f240e781330ce5001600e8023000a053c58946258bb611cc45345c984de0c6c36587f3090a22545d9832b065a0cbc2e4888707e21bac23988271156016444b88a70a5e200c44e45c984de1b2c3f98485112a2ecc23988a70b9203fc41345c9891a05d418d832b065e14c406f86250e5a1b243ad889d209621143e081cf0439121624285c90f651e86195832d065e11cc02c83e9112e149c7b3478d891a2eb22e4c4850fee20b457e81cf02ea4154363866f212e4a2c43e87a90f191216137862f0bb20624257849d0d96165c01380150afa17d43ae86bf20b209d40a2889304de15f4365862f0bb217d43b3866f0ec61d3c0ba848520622ef43d285c8890b12143d048939ad60aea442c44b11391fce36587f30bb2221443d488983121df23f9c6cb04de221443d886d0c5e15f42fa875d0d7e03fc40790550fe522160c4877d0d9711d436548538b52200e8ed875a8fa318cc1c946cb88fe214c0bc85db0d961f4443a86eb10d603fc40787f3044e48f417947d188fe120c194832d10051b2e23f848310a609bc195832d0c661f443f086cb0a4e14b41f4887c8fc309bc195832f0fc11b2e43685db09120c6c0118329002a0cac196872d0cfa344c364873510fa2a241f8921510321e3406686cb12391f46137863308fe120c42985db09120c6c195832d065e1f443ea8b43110a1cb468986c90fae1d6c02c87da910b0cac19685270a5a) (ReplayFast.packedGroup 6 0x20521ecc1e303ba077c41982bb1016201c16d8277026235ea1d9c57703c607742c186e90576201a1c2c63116a50d460e78fcd1f3100561838014867747c440a4015900e0c243e58015103a05dc0128013061620943f285d70f3a050c81881310cde1d9c41288070962078c0ee849f03c220542cf85831782359411f85f8802b061400a432f8bf618442fc432d844e14bc3b9854a86570d3c378870f07be187c8a34329826604dc50f431184920afe34d86c484fb00ec25e8f6284234a04888918c83772654281899881ff174431640238a72188200ac1e303c2179c1824005800a114407f8014803b376c6ee83d71bbd005600a801d010e008c662821100460cac19681bb0f5221647398e6d07ae39da108c005003a0ca400a832b08a2021c108426f897a0cea108ce870f5506ee03d80750f05009e0138cbc82970dc4736402786de3302011c027004503fe00e8329002a0cac5df40238046001422887aa804700142288023004e0b741088838804f06ec194832b1d0d008e01184af004e0a540a580050b6a129407f91ea842300142da84a501fe174c15991ea8377007400a808708a200120a6c3d71bdd052e17182dd1055033e63b8c82819b14c41fc837680b316d416a40238612008c3ec83090046016417181cf065e0cb401e832b2096225c00285b5060e03fc252883110122b643f4882f02ee054c066878104e247ac17c91e52549033606c8b352515016616e884080470c1c185832f065a00f4195802320960b8c41a87cd106220bc0e781771f8e1c943388c92804712bc185849d0b3e009c00a814501fe007419484a5065e0a4c1088d6900460b6c15f87cd037604cc6be4023895e009c149830b093a167c00a8145108a1f3c41585830266361c14d8ee91ac9001602c80cd004e00740118015000a11fc373400586560cbc067904b00b20334002826f08fe2124436827d10760c440a882e10faa073c09981771f9e05aa067c059019a11fc24180cf029621ac06687d510da009c00e8023002a1b9c0a281331045052e02c847f04fa033424187d502ee033c4378475112e09bc013801d00460054195832d07e248541f5880f0f0a035c18f81d10dce054c85e40cf819a21b476c827c80b305341a887e300b2052c06784af093a165c0138329002a1f040a281330f26208a1a8c14d019a17220a6c14b04de15f41d985d7029a112c13e814b019e12bc24e8597000a211c1a88027065200541978384876712bc24e8597019e052c137857d18d2124402c835107b618bc24680cd004e0ca400a832b065e17d43ae867d0b560534825883b089620e41c2ce991d8e1204213814510bd0d461958eaa84fb0334002832d065e212401e8870836b10340d3c437036a337a02cc14b019a09bc195832d065e053402c8351090221aa0a6c14b019e0334002826f004e0054196832f029a15f442a887b113a1f0401e8481114e051470587e2829b052c06784af093a165c0668027065200541978e991d8e109c3c98145029a120476d414b912a0cbc1968005109a00f44458489019a21b4240814b0fb1033e0678895019a21b424087d90002052e197832d000a213401e888b02ee175c137862f0fc2033443687b315fa073c0a5887d105a0c7c5d6414b839e2bf4195832d07e20fac40c80d7063e1e82067c4af093a165c13780cf0296069c1ec838504fa109c23983b307ae0d4422c86330c5e121222cc00504de0cac196845911021ee490a877905d2210a22cc4af093a12ac252832b065a103444e887f0fb61ed490a8779235d0ece2138027002a0cac0a28da884fb09bc1d9814b06560f64257849d0b2e0cbc75780cf07ae069c1c2835104f90e160668005065a0cbc1c2427d865e009c00a81451b7600ec137862f06563abc1b783d718de033400284ab06520cb423986170bae11ec22c871b0eba4a1c27d8f4907a61b3431b8ef709a23d446b4827d1c8d185e3ee81330f7111ee317800106560cb40bb85d70fae1e5c5a187db07d2414c293909c87670cac1ec84af093a165c1978eaf019e0f5c0d3800504de0cb442a87e3007a229c0bb83b287b3069c137857d0fc60cbc196800510aa00f44538177029610ac2128027002a0ecc0a2882287671f8c000832b065a0d44443889d07e248541f588270f2a035c18f81d10f821f2485e41a78312053424080cf000212bc24e8597019a09bc195832d065e21ec438862f0afa175c0d3840d10de412c02c883b10d62e2c18e85ab05c20f647da41a780020334137832b065a0cbc7578c6f07ae21ac375805910ea21bc5c588650e2e414a0a6c0cd000a0cb419781a682970334002832d065e05340d3814d019a09bc0a5814d095e12742cb80cd06520cac196832f1d123a7c1d9840d08f621ac02c886e88f712040a643b3819a1204438414d819a0014196832f029a0e164028848829b12bc24e859704de009c1948015065e053474f857d0fc605143e081331b35053619484af093a165c0a6832d06563a24002826f004e00542398351076610343ee8145070a1ee21d9c329095e009c24e84ab094a00543ed81450f6a0e160998da086a30cac196832f0866016441e88870fae47c43d8414d819e12bc24e8597000a09bc013801506560cb4197857d0852215401e88a7081a227402c8887028a1efa067c4af093a165c066826f004e))) (q (q (ReplayFast.packedGroup 6 0x17023f5c01f02c11fa68cb89df015d1f9e2b885e8888f01ac22347e59c6e38f41b88cb08bbb148c2ee80248fc716642e947e1816e02d446547df93c6180c29140cb88860e0204dc09b01951f7626390148fb715b416489e300491f6631385d2888b111416681608faf1f2c6af47d59242246c2be89228717130c1c547cf820a073219ac1770bae0cd23e6c7cd0f9e22cc09c88ae8f9f04cc09b88c88f9b22ec47c8131119d08c611890a08f970a9c1558df88f930bdc0c34645848619123e0c56d052506060c087c11a7208f471f47c1847e090c68844f389e60e9a236c46d0c59177e2ef81868f7f024c322439982fe0e6405547bd8f7a0a9c14d8d7e8f7b362c1508e4e830333fc6f682411b9905f60c0817d0051111e22390068f77029c1d244ad895a042a3dcc52f246d1ed61fc832b20fd02161cb80848f6705dc318902f1fb2337a260c4c123091ec607482688f57096435c47a9a2ea107a3d3c4bd1f4d1e96152904c871f10ac1c78f5d04dd1e8e2da85d28f430ba42e5479f81b614b47f9479d8f3a2a9c54f850115551e768b38b9b0a0e2f12101c4c3219e080c2b18565080e14723cdc62f237d1e660ba85d906691e5e099923e8f2b1aac1b34033806a00cc6ae46459e4a00d4322478f897a1e3a2cec4a30b391e4e4ee8c988f230034106474984821d223c7c2a51add1e1e78986cd0d5a043c2ae904d097a3c4c3c286d305c2429a001c03b00051e16789803b21bd1e0e06d852d0a063d920a4c00f003e05223c0c4a90936147a3bfc60b0a411df600690c28ef70d141a1800d092e0d9a07dc1d301f51de610c917a8eef1d9c36487630e2606d23b9cd57047a393228cc50f0a2a0092288c5110a3216623a6c03f20191c962ca858d00491bee1e591428de708bc30d8fb88dd70da474346e999f634a41518d188dcf0ab46bd46df8c62140448e46cb8482380a35ec227247a4152355c06b224519fe077802886ab1b7c1aa40fb81b6054c03b832b01f519f60e980771e7e41f22c5c4d324e50016002858a8c4b001437d417f800a05fa2ccc005250914960028cca8967001491744b1800a447a256c00520b50f6e002905086830014807422d800a3d6a0ccc0051dc5016e0028524805300140144025800a12ca00ac61f0b89004e00a80250962127c25684a700260b743cd4015804a1fac1ed802110020ba4009c01303be3832009c01304e20d02009c013002a07f401281e303ba077c3f587fd113e008418987f90f3220043e281cf05d218cc9248f088043078c0ef88328027008400a81fd004a078c00d81dd03be004c3f587e710661e643d6805b04e20204654405b802a07f43f586250fda077c0f1883310021e6444f87f90eee07fc0ee81e10ffa18cc7188e511a4a3784108822d0122016a010c01503fa00943f5867f004a1f9c0ef81e30962006c0ee849f0042004c41987990cfa02043bd80cb227e01d42418599033119fe01080130cfa0c4c065467d83ba077c0848ca88ce7089c6e44625802a09340f181df094e07843394025803607740ef8013195202040848625004a378400a867d044e19fc183883705ba1e9a33fc015049a078c0ef84a703c220cc16791eb038e189c182885105d21e9a33ec1dd03c23742012c1df03ba32a4009801b010204240f18025106619f43d687bd05ca1e7a33ec62503ba3782012c1df03ba32a4009801b010204243128025200619f43d18829107e0b8c09b8d5c8cfb00540ee81df03fa3712339c2cf23d6071c31383048c4b077c0f086250ce3084c685823d1c0d18960f08d250c2f08f471845fb8c664a022fcc2b91f5515be2b7885a86c303bc1b04103824a040a2fac4c11b250a160ab82848b930f448a144af8002319a255c00118a512960008c4681d30014126801501d10dde2988376893b0b9c8e24491816e4682242ce49072d11ee0e78c9284f7122c35e427985d2471a0f5c62f22e107a61708cda80b707ac0f4827b04f2016a1efc63107bd11661a883a287e31aac39243df91a640ba1edc4b1093e12b4253879a87b3093478d43b39ac60a746eb4015802a09ac1a0c34103ba077c654435188e60e9a1a0c01b0026020219dc131028701d40b640158fca1e740a1880b07660054406802503ba078416e833b07e2201c18987cb06820f648e68b6a8683050c405879d05ba0d0418987cb02a2005440681df057220540998d67042a0d421a0c3130f961e741d981dd1bca0ae41ef8d5c86770cec0a1880b002a20341f88806867720840a1880b0f3a0c54189882506761f2a0a1c79d03c6077c44f881b02a60054406802503ba0784009883305a20b3c41085a30c56072c1a08825062e0c543e58143100e1f940ba813105ce3574815823d1ae50d063ce882102a60ecc00a880d0bb218bc1a0881f07b611643f243db8f3a122c00a880d06361d8c3ae87130cfa4634296834d07b50d063ce83b304e21dfc0e980750681116631885030be50fc613b83f087bf04cc40a43b387be201c1d988250afe208400a880d03c6077c419880b04ee1f941f8c1e303ba0b640f38dd487670ecc18b87ca87bf0ecc18987ca87b70fbc40843b3876620941ed8315100d0f6e3ce83db10420624012801305320b9c098814303c607746bd82a31ab90f6e2bb83b3104a0c5400a880d03120094009879d02860f621d9c1890766) (ReplayFast.packedGroup 6 0xb52649c5431925111e1688447059d329613683071f3531fe6488c7f19330b741748b5c992703c41344c7f98fe3dba648cd251917320410b8d0a96df2dbc0574b6985ba2da2272ce311cee32ec65e8cbf09ca3292641c259060e099263fc2df133527064cd82df13811706316858b0b8131de00b81871dad00b6006802c98e71fd416846cb9a0e1b2c6e94c7189723a02637c9cd0a062742636c2f90bd11ea63d49086834b06940234c6b937e140c4e14847839209a2132c827212a47e4132862d059a20ea0a2c1870d55011e0238847028a041408c42ef80ea074c17744dd89ba03b2634c5030c62499a633c26d22c131965ed90ce98c709749004b0196020b64171899a98c31eb44e082e51315317e281854c92bf1eb44b882e512bd317617182d912c129ee4af82dd14f52c0658082dd1315316e90e8294934b1eb417289a498b3453c1a843a7874e3e2a62bcf751df531561e9846518a913ce1e9846309e52f6e2548bda988331041b4483f907e0f4a62ac3d30c4627aa629c5571e164822628c3f508062492627cdf51a92090c7644c4d89021482624ce171d36494a623c2710a41311609c8137129d310e49b855698833d642c54c3f8a86486a61ec33f1df528fe51f83d2849302dc1244c3b8a2a1a0261cc50f0bd2101a61bcefb01d930d61f583970a764462618d21d205913e631584f8930f261c2a94c2f852a47bc8904a9385d20b745494c2d80763e92615d21d005130a61be904a930f0ba44c34c279b1e37841508e508bfb130c4f185fd0a390e7e311839e984718042cf46b5a13e12a4336446d88da1ad2610d21d242d307631183a4934b0b644d24c1b93722c440988a3c983347bc9464c1789e6449c9524c0f9b9e0e5a258c4b1072d2cae22e841c8463138c11848f79656100c1fa88f6965723fc1fb8b2a98132c348f98b22980b2ca41fe8b32934326844cf4bffa1ba423429f8f5297fb4a944014bfb94fe2fe6171896697ef0b8c057498785be261a5f0cbe10d712fbe9048be58ede18b25b7c2e905ba2dba3c3c42b0f0d2f8e17488b097c340f477f457587de18ac314857509612f7635c83d28fdb1fb43164bdb893614725e9c4b107dd2f260e781332451147e26189e30a3d2f062398bb99eb23e0a222c0111f0d01a603484448f2f073c3cb4787854a1e1a07dc3fb01f51b8629886e09457073c5dc4749a3ea4522272c36f09c90e3e01d838e84fb10ac13e44f7806e1d2222cc4f708b115c60ab8a2a8a33004c28c41258ae204925dfc45d078612641d2801f093610825dec5130a1a00960098024920318c4480478d863e1e325dcc1531e510f6e8f083da89bb3bec8b0422d845a13725d9c93b1ccd2eb682f80f293af3c7479043ab87560edc4eb43ab9cea0eac73c43378076437c19b435186a20f4a22cc0a908b11f2e3e590629747398c6c5842b1cf50e9e1d383d29717040c15d4b6b85a647840cc4845908a077c1674525a3c214923dfc3b50f7d1ad609186b48b7716ec3164855841621541044b59814e0e825a9ced704192d0e8b08380966b04246624b13880e278c26185fd0a452bf61dd8e8094b3458452c4ad98a6614d4392915c95133e045614a5f8b16207251fc5571e16449a514c1a30399247685b8556878b0f1486648d389b2212a14bc1c70156066204cc09906d504961818125052d22b626185969157179c23848a988c617a212bc62f0b52037c12b48a79fba229a259c4b32459229e7a2882a817b011405e48a584263892450ce2d1a3e08f46ec489d898a421244dce77198a0dd47334897855e1dd244ac1dd09961c940f9489380860df4848489189420daa445c04b22d52226671924d1d01221e1d68d40910b267c1dc928e910741b48ae48818c8602e243fc23f0486345242fd0730ba5033e42f80ce90fb033c42f8c9690f741dc7bc479183e63bb424b879090f3125c2518596874f11941d348759d923ac41b98ce290e332b41eb8caa8c73383c73780971ce913961d5809789ca025c1eb863921ed21be8ba8452882b0dbc20a486d89ea08d2435ce691a3e090471643e3804a1fd42b691ea81270f5c04983e290d334141d78df090cb43ec9214861848639a242fc2191912216e68182411ba1216611987eb10ed215e3ec92a324e90d961b1836510ab125c85a484f9f06082a426c2af23d5212e15782d29093181427485228faf16cc0b047cb8fae1f2c1548db6908f43fc80d48458fea0b4a421c4e90bd12106052914a907f11cc873478588561e1241ec6330b991ece28187b28e0b43e4382907489f3189c27c483b9e3e21da41cc2ff08ce29a241bc60b098620d64f1851c904f13d441344f989f21fd2418c5e722c520be6fa91911bd51d3601f819f0e9920b690380d28fd7005c3f5482b8d560daa414c0b11431209e17e8234904b15ac7bf4823872a0fb2410c44714bd207e0588a28903b1aac1b4481b9dae082240cc6070c59205628685130c0a20463fa862c901f189c17c82d2901b1c942e9480b9bca37541528d5c901334c469b8c80900f3bb40f9800f21d9201606581cc8fe7378c3f98d908b2716d42c948039f06083a2ddcff10b7600923f6c4a10fd92006213842b1aa11ffe2b58cb28ffb33b467b842519e11fee28390428ff3162c1b347f79b3a32441b88da68feb16f42dc80248fe70a8472947ed8952)) (q (ReplayFast.packedGroup 6 0x1f968e487e5047a2022448c46516b108d61198235002e224243fcfdf04d2324c909463b897a18ea2fec6270bf9216e644887f10b52f3e2628f2c979b141c124487f90fe32225dcc65f0e263e7c82e918c975b08fc68b4bab89ae0daa22fc1bd01f1085e2d482168847117c2114b8196660bbc5944b138396472a539c37907d5297e2ec85d71701275e31785f093730b1c0e6480d8c6618c453947bf9cee336410c8df486b30d645e947b587024584065478397e624cc1fe8c108043008440643258c621e0a08dc11b064913c612187be84cf13c413343558a5a1ed20ebc2a503ad0c8e1918354901b16d440647db83c61f6a3c1c3fd0f0519f6202867c86b7208c1ad80ea82870ba40a149a598c618b24a0c29705a524de05988e2925330f464947e18a8603c43f048c9816229fa30ec0b51191099e13391b88b831704619861c8b73128c2dc91ea924f249c20183f71805249e5f483fd179d24961fe8bcc87db0fb41f5853f06d103be77d916101dd22ae49883f9124922564658a4307fa28ea2fac5f508060fdc60045f592860fd449444398b52054c8898438897f12fc2fa8de687e70ffc1f98401124d11b621f843d08d903ae07583ee904700a4075882290c7134c846484d98ee083241fcecb1d460dd4672480598a224c41fb8bf0900316a43ef47fd986e0e020cdc19b005903be1f583e901de13523f0c3030c5919fe3f0862c81d703ac33f47f5a43a163a1cec56f073a297c230923a8fc72c54479840316191f867c185448fbf18cc89b883c860707341818c5a8f77298420288ce897f17d425f8ea28df7245c5e283fd175517865dc820c88d726e403a890e824b082c40d81251f05049e093846a8bbf02cc07e4291852247bc94f45c189d61eea2ddd21d052515c681e8eb9192513960af85bf08da412a247c20b1f061784105820910363e0c00b80190bbd1066672909b1d450f8e1f187fc8737209c1cd43e39002495469a439d8392297a1cdc2350d7208cc254801f08e1085e3bb9286828b310400b8019028906be1cd87f48297141c2c3413b802244f208ec11d2241032e09d844d035e1144065814b042e42dc1ce81a306262c4c40e87a31a650e76065813b04e206bc10b8555216e1134228814b1626121c1ce8e8710ae0da440e80ef08ca0fb21cec0d103f2322a10bc0130a1a144c1c587e283f31f847b941af8276032c00985150a1e16643f18517080e080c2398565060e30e209dc14b03f204ec189886f130d04ee0fc80cb035e155409d814b04e221bc30790c118fe3a1c65484c710921f7c22085c083f3032c0fc83131a3107e606581af0aaa183c225838103f2430485b813b0026121c10b8fe11f560c640bd80530ae222ac3558029073a0daa10bc60f03f20a144128ca9098e0abc2918849059e13ac83041f9a18217046908848835f032c28785150a2e120409d814b04e2004c136855508e630ec0fc8987060e06bc22585bb18fe17a47ac8e870ad60f8c1b08b6f195e085a1f1c4190f2a0d9c00b8186835f04ac0d741f98fea0f8c40882d1094631b20d7cca916de3fb410b413b997a032e44a81af019607e41b6814b0aae3c2c09d8e87002e0d8c6298c631a7a123a0fcc36d07a63c2c86c813b0c46005c1a840cb835e052c7eb855721b214cc06582d105aa468c0e3883f03f1032e13885571fae032c0d7814b130e0c4c18391f9091e201463f448f9a6e33da065c1af02960f4c7eb8f0b21b2116462a80cb03f334dc65641afa1b23c2c2ab8fd704e2450c0d5847321c6011c5d68535029632a479b81f120f2126c8cc884d035e085c5b7414b8a8e07e40a5889b1cee32a47f08e6719220adc4a08d29110907e6689814b9136052c1d486fa82971bec24780130a8e155c785915d15b213940fc8ca8804f399c0a580268fc31f84431483f88962692247c48f0df709c42a3889b2286349c73b8ca9194a275a247c89b1e160ea42a3848f09cb20fc4eb8e76891f24dc7eb84530aae14cc44d8f0b090209c48719107008e1bec8928ca920f2123c21f87af015e243c03a84e4926f155c2998f0b090209c41c0844b126e005c8718350884f0ee476284271b6934e621e8468842f1ebc64682171ad12f765ee8c969a6f493c6488241196122562ab85330a6a457444a8ca89a673a1c5804b138ba22c4a697c60101fd34b618389868147028c1d2413b82763a1c78587f893af3a046488e671c6212e44eb899e9a570e74055429783960a5a658ccb1042e381a694ccc501ee3492690c4c7195134667f08ca89a273ebc65448058752436469e8f0b073e2fbc23288049a231eb44c682e5139d20164d280a31009032e1c08271134a1aac0658bad039926962ab83810d5624da2e2c74b0b89261e4d289869a0b376c6e48ddf1b82025c6ee448fa40e123a680c00d06d10eae1d58e692076398a04ec09d1e55026675c820702be02640cc4c77803231da67fc3b51ce133de55a82df151d33c655982ef155933b667680b7016a233a676ca4b0162246a66dc2df1339332e7cd83071e2932961368ca51e2933267c18b52997f49046924cbd84e217221b1d2a106c532ee1e880d0996b209c3164caf84da082436d8ca8958f150c56380f124dd32b64b282e915512a4e55a82e912cd11b623681cc92c32a4c4b882df12c132ae3fa82d486c745d41b1912909ae) (ReplayFast.packedGroup 6 0x283c1b08431886206e44fd80d903a60d7c0028a0b02a601dc81a86610ca204042008a0508e62824506926b081a39f2246c15320690f7695284511ea60e5c2318fdf18820be4419435f800a282c504835f14220f7446381d30b5201d41748f9f0cb6198c387875520a6475c20686e314250f761af8a11141206e44fd8005141600041388a0f0a5e18cc174821125020d343aa8753072e1c5c39d8a0720a6154420683f5141a11cc502435f87ba231c2288a0304e2283c0028a0b000212343ec85d3254a27fc1af86f7140e0e5c4f28f451376226a246c45100f6280a1eec451037227ec06c81d301ea00145058a0902a60004501807707ba40d43308651020210045028473141a1034044812b198510d62e985570b5e16c428c43dd80021f64952835f85ba27fa0dcc1b904da283c1af83619422001459e8a0a86bf09b4507826b118e01d42288a0301120d3e2028cd8837309ac4634005800a11345084005800a112c5014005800a0d3c503836d000228240dc8a0f080a0ffc4638a05072e039c7a9847f08e60d7c8ac81cd0706284c50681730afa3f6c395871e837328241a78a0704e209b41b088c7080201dc502847f08e6284c506862f0bae0ba40dc85ab13fe12744fe83070bc245d20dcc57d00ab18bc02a400586da00140dc88c700ee02241748cc0871b0ba466241b984e2283c297826b13f5001600288c704e2283c83e87390d1a1d3c1388a0f0c66460c4ff807b05d200861ee8220800b01dc0e9800513fe1f440f48a0f0cc209b43288ee113f500161ee8077000a03644fd826d141e41f41748fbf044100160e980770cfa0404507864b04da1a8438640018a4e06e45018005142200041c68a0f04e214dc29c88c7140e27ec4a4807703a63bf4327864b0cbe1c4c35081e9231e1d4401089fe87bb07ec8ba438d8002001450885270372280c83e87390e9e18cc4a4918313fe1a3403d82e9044217ec010c1fb22ea282a000c005142206e450185270f8e1f0c000834f140e14dc2a18a0f13f610141ff8633063e231c502847f08a611cc5048a13141a15f42eb90f11202169c2d585a509fa13fc4ff867b02be18fc3db817300421d543a586c90d423f6c7a8838d01ba3f22010c005142206e4501834f140e14dc50783ff140a282423f8a130afa1e844a440058372280c0028949069e281c29b853f141e10141ff88c7140a1134073847f08e600845058a09142628341f58153081a0d3440e843502e61c4438e8cde869f0fec1fc8c568657036c77e832b0c9500164a480050a7a27ec29d8a07069e06e45018629089a282c93a848c869f037c1ee8a0f0372280c293834e800b25241ee8a0f0372280c29380050a8214fc4fd8a0701be16b41a7c44d2462282c509815316960d3c1958a090c621bd439a854f0e26140421a8a05081a11cc50645ad800a14fc50386290b1625240dc8a03089a282c246d13b028e0d3c6d1400587ba18ac22685d31412282c4a48a0f0f8a00143928a132276051c6328db50a0228142398a0d24d610346d843dd8372280c13885370a72231c50389fb129201dc0e98efd0c961bc45a5844d1415098e131923a8373149c4a485ad140e123439683dd141e18cc5048c63142615f42258a0b037228342398a0507ea14042a787390e571d3c3d041b98b52175c20690530e221c4c38e872b0372337a631ca090e5a252418a844b08ea27f489d8a0b23be2832371c47514190f7650489490e5a0f7423a8a130dc6112c50546e38afa18bc13888c703a60ba403a904887bb25242d68a0704e2231c6318a0507ee1cb429c89fb141a0f7437a844b0e261b8c5054c6388e6283423f89490e5a14e44fd831f0b5a281c2468527142618bc2eb844b141616a420690f28e5b114450845ad8896252429b8a0f1416149c2288a110c6616a459e88c701ce282417492810fbe08443aa834d0e2e0fac82985ad081a2814506850108ea284a386c75113f516b60108a11072228344a48a090896282c20690530e221c7423f8c63142510c62288a02804314dc507847f142618c41c88a0d0bae28244a484890a8627ec18f853b0a7e149c636871f0d921134386872d141616b420689ff086200844fe4c6d941211fc509844d1416318e1c18391141a175c7fc4a01860e280262bca0f04e2231a4d2c441114d21866ec88611a3d1a4e81989a48b9f33a467a823f19cd105664b85cf0f5e35cc6c88ceb0d2636220c0cb17082a06022b3c1230acd17061f483ef03961702522c9150162291262ac2a52219314612c8c831e29227e221889e987b2e6c48583fd17251aee5d083fd121d03ce02e80f2858707a435d82c296af032402345cfa276173a4ddc451111505360a68dea86cf0d9c225836a86e73acc1b98ce4913f01ac0b0450b8a1645a2052c89f02be02940e647fb89de2fac2818be68fdb09c43fd827118dd08de3f58c630fda08da4cdc43f196505565ab89bb02aa266a0d7c1af09f130ee30c85c69873162c1b44c378432333a237c0a708de18b2619c7af1ad2084c7984ad58fea0aea417d24b042620ba2b8cc570ae11ca63948f1694e746b456a8a8a878f0f1c539446f88de0e9233fc6050c06098433f44f19bc2349474084f11ce5167624b859c860312641a840a5814a0c0486d8c5a8bc7178c75184b71d412d667728ef1048238da404c2131c29))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa640f1921d0052029c019844b1b9500ce08380a500fe04240c981bb0532487464b84ab04e245d411a8ab30fde1fc4558837f006616448728295152e156413587a314ee2ad42978633250216a47188e0d1d021d2c83384e303fe1cba11ac235037601fc0f1807d020e4874014912d0532091c146827104d630ba123c29902120dfc7d5819322ea078c083807f00fa029490e802907323d0c62d82eb20ae0c242cf8414846b06ec14c823508a23d7a019c2eb0532325c07a89671a4a0c240008f01026200cc6b982311b2108d61bf84ce814f078c90180a7190e126c27c41bb81ea0424052807f03c601f4083921d005202347408d250c8a37820dbc8651cf233fc691419388a2042403e8ce103be0294083807f04e206dc3ba9011037608d413589971f06125c25184d906b216740c988271966091c14b83031281091e4138c97048e20641a583190f5e0bac20a8a80848f0c5c18484630bc108d603e8234837706dc03e81bb1e2e08d613582088377077c083807d00fe487401481bb041e128c2dd41bb82be172461441b788a201f403f81df020e09ac18a8307062641ac4cb85e123a6125c43c817f03ea26e415d419389b2128433f9268814b1144052418da2ba1e8c56a415b8b6a1bf417e82f502b502ae2c18ff6814b0424083806f032602ac18a877512be261c185826b04e202941728975132a26242978633044e06343dc86a50d421a3439a821f0a96090c68a82651a1506360fd821322ea37d46e886b9047608d40a6898e814b09c44fa89830aa626c40f38227031a07ec6fa8dd10d7208ec4ed814d014a08d20c6c1e70f7216e435240ab832609ac03e807f04e206ec4fa898312e227e414289b11a5a041c009827113ea09ac4c1810912e227e414289b102fa07340a7852f063e18c428183070eea154c0cc81e7094a0c244ac8f01065a02ac2a586891a06358439f824f031a062c0e240ab8156089412381b704a502ae5a380ab0732276c1c189f11f820fc4393432d92e227e413889f50a06273c290915e850b18c42ee41bb8026064c084826b020e01f403f827105ca0b7c0dd89f7134e25cc4c289990c660c7c2978307050e0a144d98029072a27b418980af23a632cc1bf8489189227cc83690c702fe0e6c42d41bb8c5e0b940c9826b04e20cb4183895f12ea26540dd852f0a961cdc3a291a9015d0cb63178013032609ac083807d00fe09c42fd8313065a25844b1895d12de0a142ec852f005212bc1ca896b0b52419c3ae879b015d0e561be85ac865b0b7c009810904d6041c03e807f04e20cb44c08957135e268c11390550d7a0a1436289d90d360e545e689cc865b18bc1358503065a25dc297854b0e6e1d148d489ac865b140c135832d0c5e02bc225857d235225fc3b185a922e517ee172827112be25d44ca8989065b140c31985d90659064e1748192835b11dc35841938f5a0c542fd81ad02ea18840e7806f182a112c0998c1f0326054c7f1462184e201fc03e8107021209ac2fd81ad062a004c16e86210c6218a43278a9309de2f24561464f835a17642fd806f08e62b0c2258acf02022b2a314c6310026073c2818bc916de193c17582850c51193e28186310bba2c9405b8aee8c530bac1ca8bf30d7a2be2310c2eb15a22bfc6128b7120aa089c14286c50d361a9c5e68fef17ce0e5460041ad84e206b433e87ac835b1eb416e81ad060e2d3a0d6c3150c9e18c413585fb039e0424083807d00fe09c41838851153a140c14280290c422e0c29080b7035a352c5c683f502fe18a4225839b1a551886083826b062a0c1c142864f02122a7428188510c6219ec1ca8b8508e6073c5c69023241640bc3b4876702c6425a1cac23b07290a161428157204a17821cac02910460e5414b86208cfb0c1c5c745fb8bf61eb41838313146d19ee1838ae28c9f0c1c5c84629860e2e122fdc7ad0bf60c4c00045fb8f5a0c54135831304e229c450d8a6b101a17762ec8503065917267cb81288b731a3410f45ada3561ca2143c2870b7113a63158627001a004400244e78fd6219a244c5db0912214a080c153039e04040998720871718241c590c1216e139c85484c301fe13a42ee45a78992440a27cc29709f20b522d2c42b0f4d1546912904e8a831314838453d8b9214ee1e885398c1e311a27fc60f09fb0f34290449d820e073224ad17522c21252245c343068a125c68044579336073221cc36320950d8646d807914f90d7e49b8aae86ab0c1c0c341bf8c121b720dcc0b124f104060bb8fc4800b4a943eb400192920d7c3068101118e09c45078a130c6206e44fd80051416054c0008a0701be06fc2288355140506fe0028a0b0202231c1388a0f142618c40dc89fb0a5e0d7c2bb848b1422166c2d487a10e96419c5004001941204044638271141e18c41af8577000a282c0008f53072e0d340df8a1105d210e20dfc3830aee000407f85d508c63da45068767081a115a080c35f037227ec0028a0b000203d41b081bf1406040450782e91422445404482dd05c6174469789ff13fa2824654830705661b848f58a07178210c685b8f0a820306fc5018077000a282c0dc89fb01b2074c1af857702a61014080864f0c9a194c32f87450e7e05a42188a13062a44ea218c6df140a11cc8208a0c837f03d41af81b9000211440df827286c30d7c0008431037e) (ReplayFast.packedGroup 6 0x42469283b90012343c8a7925f020e03d40c582471d0232fc02b83d3012e010408d40979bc2399c01b8d8f22de3a0c04b856714ce43a20c5cde10bca39dc73383b9006e38c4115809121422684324924b0dae44ac2608d8f0856299c741843b2171015e6f08e67021234940048d0f01ea3a040c98cbf1d02378473b8e671a4a0ee401b924b2256363c8b78e83012e43a4278805714cd025e14c8c2721ca0bac17a82311c6102568b08c0e811f4a4403c807b1171015e21d8094805f1574017826f0b4a15cc2f785ed00ae1b3201dc42b00760c842ae810f077a0cfc3ac8785012e17bc2f686cd0da6073c0c586ad0e661e9462a906f02a23fa42d586c30d8e1b0435b81c50ed60b1404784df03ad076e01d842b04dd0256595801f0a11015e1c7878f039e1ab462a81750f4a043c0ed803b06420d54179821d00ae025431a43558d861d3c8c1421d843a1d5c8c1435380120202137c63b04dd0d2e94e88ca868331e46d9433f896e161c3a38758867b0c7c83d8f3a85233e2c957411b82360d02147c47515a505761748e8081ab1a8435980d482b725944bc89b71386253435e89a882b347e465a412184e20a3c901829102421eda002c86d10ee056c8fc885902b205740028cb483cb184461d414b80720eec0bc83a902963aa47618379177e0d0a0a5c3bb075204f41bc8ea880730ea401c8f911a0500e60bc83a90072353c5df86d9001e004435a4039875200e46aa8eef008a0cf201cc34b19e600e425d81e502f213ec1d482ad029610a422a833f10b61c8c34286830cae1ccc786838723750d2e1d4926506fe0cf6640833b843234920e4c7ab10b505e60bc83b103920eb474a41c9839205e41d683a90e06336410c8e76839305e41d683b11d2a05e41d683a91f2237d20bcceb7039205e20a5c2ad096e156c21483530e0e1bfc343874302961c8a196c3a90fda09c482241c9875a25540e483a9021233541968f911bdd0cb610c8e7283930ea48a1417982f20eec443417982f23522052c5db014900d60e48034862300245ff42c180ca0b02123c271048d02660ef8098860734e441242fd877a109a14bc2e306750a360e48c34850311fc5e0426788060fdc5d3425386e63b2a123c26b04a6148412384ed00124542129c30b1fcd093e2418c4c848f13b47ce9232846f00240434235848e09c454f8521046a08da123c24f16e6091c2908b9f153e13ec1368ae51fce089c1298313147207e4188905484a72a7c5868fe103ce3742127ca9f060e0c245868fe101a207e40f38d02848f242c305831706160c5451c80d103f22dcc0ba81d1161a2a7c27d8fe10372079c34e8d070cde063c1558cfa846f148418a8b0d061626d40f382e316e609ac5728fe70ce508d618a8fe0845b09c441b85d28457185c6f0420186260d520ffc00922164384957914f1c4212641d34083808a0dfc04141e3898a0f120f0c8091bcd06ee2ee89aa83270ef423e417d8536397a0bcc3b51d6d059e7258d55047a3802033cfdf1926019c43f413f8a2a08b428c411584da1782089c0ed05a102ee73c86391c6502e624b820c814f05d40c740a582f2116a04bc03b027e3d7419e408d84e231ac4b2407f87d2099c1f5407d83560f4a02dce9d1d4a10a46cf4035838e20ea019c3d31a7a2a3c0fe8a7680130024052837d1cd900260c980a51c1a02940848d25069a002487080a502120db4019803506fe184c6f08e7700b644bc733405b8d9a18dc0ff403587922f82019c34d014a00cc04880351cee002487080a500fe03d41b68de10376025c7334035801209c41d481c280670294718400986fe02940848d2502120294693803303260db401a8009192e21ac83686db064231c401b889906721b34356805b1c66394c7078d910122315411581d680b709047184009806a04240528d2700660db40048e6718e200dc19c86d30e663a0412185031bc21dd483686db053239447418d8f0aba3342004c0a501ea0db47338c710012221473c4009814a00d4733836d18e203d4121800905321dd402d4009806a090c0528e6706da31c407a800920da016e4428dde801301fc03e8107021202940198e6706da31c4693803706721b3435681e101ea00241e980a91eea00a4175810d0246016c140893f0ac239fa02dc8851c9d00261b68033032602940378e5104e221cc4e680f50012221473d4009806e0ce436b86490d9a1ab4190855d00120a0413f82eb1c1a3dd41008bb71ce50026004810f0226045405c81cf1f9e059a01ac109014a0db40538035011a016c135823280b740cc0c9803300fe078403e8029205a041c0be81cd00b609ac2288236806b349c07a8034814f349c07a8035012238c201ace771cce31c44d0403386fa0294084810700fa01fc1388033017600d430983a9179e06da01ac0330326029403e807f06da029c73b8107021203d444b80348177078c0548c2a806b078c692921d005202340548e811bc200d412180bb0c8618dc7068e6d03ff43dc73940a7806613b413591a28067064c052807d00fe0db401980a703fe39dc7068097898a38c47368097255a39ca0ffce67020e438408480f5243a078c0148d25011a37840ddc037225e1b5c32486170175029e01983a9014a042403f9093176500ce052810900663a0473b83bb1a4900ce44b807f00fa041c08481930376)) (q (ReplayFast.packedGroup 6 0xf0e19a81ab04d63f7440d43358356042c071826b066a32a418b84770612178219ac10b01c648b4710833522ea016416a85bd134a0c4c1aa838118c10cd61898790850f38dc1208ea084ef1d245438b230a0e2d2211fd099083508b6743822921d60d12114ce87027a49420a6c14d03c1064e76b811482df109c0f0412f8906166a07cc1d1066902fe09780f9000a23c44be81d314f22fdc56b8313060e286457080bf016204d632686691fa903e64be80f9000a23c409a8ae707f610142008af115ee2bb424084730a6e11fc2268bf705ba2b5c56f8287060e16d495281450bd2188c583413588a203e2097c0f912fa0014478845115ce04bc576847309022bd42268a1902ee2bcc246865d0cd24a2c53c412f92fa001447880f908a22b9c03b8401089a2bcc24686610ca203f405a8a7881f3001447880f903a625f207cc97d02de0014478822915e601d407c8f9f0cc2198c3288755025e2bec2418a19017e29e2097c00511e201d457c862f03262b5c18980fd105229e207cc13515f205bc1148af3000a23c403a8719069a04bc7cf865b0e3608b45788b070a6e03e41c08f0b0786078c23a85c0845b001447883f707ae2bb423f848108e62bec50c872715e903e657c816f04522bcc00288f100ea3e7c33086510e320d3453c874d01f22bc406d83f70b422bb42408a1881f304d453c812f06fe05bc00288f11e8e2c1c785807f01ae0f2487080f915da0ee44504229889604ba0b7c97d05d22be209ac00504e504be57c8ae7000a23c453c8079025e2b5c17281e704461a2c34787450ea63dac57d847f090603445768ced0802348a097ca79000a23c41898315060e286457d8ae103a202c43178fd5164a19ac333868d0d7e3fa411f897d05d2088a090c47707490016135816f000a07dc77681f31fc21dd40f8800f0932191c7a2835115d900160b7826b15ae29e40f3800515f202bc1738de0800b05bc1358ad7015e0b8c0028a790eea079c6f04005815e05bc1358ad7024204d409783eb14f2079c1718813102e09c457b831706122bec0028ae10a0608a47f08e808453062413880f51936378c6e480710a4208a431a83a901922204692412182de09ac56b83eb14f2079c05782e304e22bdc18b830915f6140c09085b504ee08b46f14277809a3f846c8412184d62b840b78ad714f2079c05782e315be048413b8e531af63fb46ea43eb82de09ac50c814707d602b40b7826b15ae02bc09882e314f2042c7a281e7016e03845768d5d03ee07cc7f0830087d705bc1358ad7015e2864098814705c629e40f38ceb03e2357210fc631164905be21483eb015e09ac18a831315f628641838a7915c21144573807b04e22bdc28181cf0c6211345798edd164a41940a9823d0ec61d7432f868d0d7e05bc10f905905ba07ec13a883315bd10a6057826b14f209c457b84290a06141457d847f15d910a613582e904e22bdc3198315060e2bec57090650ec61d943a7873b0b9a187c2a543eb84d62be2151c5cf0482090c6ac42a190160a8c6df82a11cbd0a8e15186e6843b0db410e88aa8717438423e83310012015c687838b06de115489583eb085209c4229883722ea261c8ca831517b510a6220845287d700244f2822c87174384198805700120e2c630842916010e2e08390e10662015c0a6838b039a0024687810704e20c541358313060e49a48ac83eb02b60b74174848923ee11345ae4489a2ea114c214c5b504590fae1e483ea871700248a78d0f046b11cc100414d866243841a3814d0012015c70e823506de11540048271085242c4688908d0b6608b20a6d0e101120db41be847d07161b3431b814d1c1a39b426890f707aa39cc1f285848717438423e808906da0dec1f883310026267c1c584be810301047c4819d01010536870847d01120df41b6837b07e20d1c244903d07ca05342c282131c3638641eb8919138a2ab417180b116360c4c5244489a1c211f4044837d06da0dec1a383e5206e05343388bf9091105366e28deb09a20f542c2814c891319c40f6447d9c3a39da22ac82f1c310d1e1d4834721c2117c0f0837b08a9117e1bf889c88ab0fc449d83b91c390fc622a8d2483c30784733434787520fc41a3837b0c8d0d1e021837f068d0fc61d483f108be1c0c0f0445f87e20ea43818e6687e3117c1f88e8088bf116c1db8e1c88b737fc1098e2288ab340c1098d0a885309c418a8520884f10a4213851b1a0510a674083bd1a49109e1098d0b077a388a20ac1c720190fc61db8e76878b259c55a8cf111bd00ce7eb855718a6149c69e803312ce2ad454788df14ee15443a843b584c2373a1d8d1ef0ad50eb614d82a71b050e6e1cd8aa6874f2a540588a30873702c452143998aa62e0447c439583a63eda1c7caaf03022e521c3c5ab070e3c0c41e4387839e46221b9c40507f224621afc189028e0d643b8859b1b7d0d660c48359138e31144c64359826204cc58e428b80220a2c5b5435586da1baa03fd03d0d7201fa19fc4cd22150c8603d8aa685e725344da80b712c90b1612c8827006a3322137c0770cc6194c22f9034843b08745f88405174108761fe821c84631eec51e421d87f62ec20cbc1d11e6a065a0f2c1e50be5075e17487de838b140c000419385ce456a0c5cced06be000208dc9351262140448d40978bfe3e0a02bce771cce) (ReplayFast.packedGroup 6 0x16d42924373876210821a9d19d02450a9661e837317960fec48f402f854a00ba01dc2411c4e12f41528241189600ec713434d956609c446f41e9a38607a2195c5010c6215fc1a691350a921864195434d8afe187c30d926d22a50cae7a685f2865329cc8a0432780c2021a156c05d010d0a8e15985690c1a167a043c353010d08de0218f9300c208da00dc00d003600648fe84ac84a70b9c15040b3816602d4000423d828e363c0d0c1a118350856010861d000107568e181471b1d034e06987eb105905862da851f0f45052e2cd91ad1b7d046e59a8d24813f0a8c2e78d63047a35da01cc3bb00710246381803106da0d5c1a2822906863db41298011093621d47bf842101223c2c2268475013e046c2be814b08020ffc4a1414b8faa10145f3411b823610142008bd4813f027c3ea840517d1027e20083ff128902460088f7f08420db422684750122087481f857d124e25141ff8922812300442108fd7240a0faa01ec7030079012e31682f9224100f601e81ab090e012c7878499092e3e440189143090a20b486a8271012220641358544812301a4654403d83560344025914d1f22012c7778f0f23f64354082849f1e223ddc3e7845701223b5c014809f007a112c23a8161058e0aec18c40919f2232a2018c3791eda02440188ecf06f204f2048c3790876122a018c37900a2024409e8343092e0d140068369087637cc018837901223ddc09e877b07aa0d0c24b8345001a0da421d8ec70882003c9328d4702963ad41f08be482970c9c376868703aa36e2048c379068a00341a1849706d210ec02892650e063ddc09e80311bf60d340a58d4f1b72337476880f7055a08543228e1f01221384722417d855205f218ec2c90b75022e09d808b0f610b8617c88a885af31dc107422d845a3a1c114834506862efc2308011093611c2161ccef1b320ef46da425187a634f401041d99e420f640ec422f8c0a200c26682c904c2180a0f5c2b71ec107a60a38dbe83cb160c6df41c58416206c52e884e8343094416b894c833314645de81e2832318b42318f5682273c5c1b584d7022503160a98fca8183068406280c103321f3a0b9c175044e1bca0b6c15303a601dc0b640eb839e0b9c8c940d58cba198433486511c0902ae80284ba804302ac06a80eb04e223344a781d30042293403a8f9f0cb61c3c82986630eaa16a452591d7081a295423a8a4e81d702ac5288021149a03ac4668b3d129d03ae52880d50156008452685a9107a1d5438b894f20a602ac06a8021149a16a4525826b081a285c527852f08ea1f7c0e28a5481ab107c055402181aa28b42258a390156107c4a781eb0eae1a4403d802081ab112c4a780ab147205cc52887d1119a03ac51c80ab05c205cc52885ab107a03543a541738156054418e8271119a07a40e982c30cb609d435081910c2a18bc52a826d142e000406c822f096e08941138173251228ca0c8c0ab04e20e4c46640eb84d6285a055ca53015609c4466894f03a6114451c8077089a29340a9816d149214dc0f28f0b01d617440c889e30a4503ae228894f04e223340e98a3900ee1134526815302da29247858f6d0a6e292c0f287d3065203ac044835481d7003400c802d01d620948468c8c865309c446681d3147201dc0a9816d086229220f2c94f04e223342288a3900ee074c3e9844d149a054c0b68a490a6e3c2c28685130b32180a0b6c3fb065502ae5298a51129e02ac52a8315143e0b8c525832908a2000451c81e700f6088c92e816c836718c40d9874f03ca171c3b2861f246906ce31887390ec606ca055c0010a0617ac2a385210c6211541df88cd04d6292c50b852f050a152c5198737060e1d140558a1e88ab140c76441eb8b96115452a81eb149511565258581062a287a20fc2e9129d0efe202845114710dbe20f91751e650bee55180b1121d0b5e09981391315094609981371439066e0f0847d06de11520abc41d1e8604ac00c815709aa0b5a08fc0ef08c6119466440a99df6019c05486931eea0bec41040db8336047c278807901ea228c27d86330a8e09cc128854d0e7e1bbc1df8efb136e036c2969027049e25321dfc4fb01ea0e0c1e483bf011d09461fe825089e303d4044854719b209cc1fe840504a3100c4db82511369066e07a811f011201d41c6411f81ea151c31984f121de0bbc13985c30896047c0cd8bec89e3170c2a380f504e6112c08f80af0337183c27f852124d22f6c863848108e6106c624802d1f123e8208fc11f1df5017e04b88d080bb017402f819a89c7174c3ec85b5109d137e316862518390c3615d830d0b1d134612e9121003e130490e44cf958e09ca266cf830419130612d8232895f0b2426c820f0032163a12ec25d23f10cf6257833c805f12bc017403b895e00ea25dc4af0ce912e62578678896f12bc32044ab8c0218b2252ced7041d078e13881e306fa13ac88c8523098e42dc1f28f8b0b0a40f4106814c83c7078c1c08c670195053622f814c891b159420344898bfa10a68f180ff218d109e30480ff11590fde2258bd087d7118422b43c3806e12e486b416f87860cd41f2816f06120c4c791823317f61dd442d416f86263c8c3ba816e87af0f5c1748cda87af2da44e743c386fe022419ac1ad066a06ac1e18ca91c42042c0718313130e40040f992a3092e229c1aa83811601))) (q (q (ReplayFast.packedGroup 6 0xae015809320d61d847c2826d1481024e049813f21c205ec15d802b076a0024222837f06fa1e8c78b8825033209b481e8c49015e1eb415083988333183c03081fb00260dfc1be90e1027e265c266842f092e17540e5857518920aec05780bf0f5a0a842a98b37165e095c594417b80560ed4030800901261114870813f045e15b40798307232a12bc16389e30c5a17a4239842f04da1482079c7c10592012a015c093001211141bf837d027e00ac079817b03320e2c14a41998012133c3d483e521ea11143a690e106da0a6418a8bdb0a4246541d487a3079211f46248783015e0ba41588d0482f700ac0798009088a004c87085550ada163c82b8437029903ce0158009012611141f2837f06fa438409f830705ee0be40bd826d0aaa066420387c107d20b2c07981cc82f70c1c1b7830b02f609cc5ed903d05261e8c109847d18921f343f480db0f0505ee18b83130612448414a85550936478a015c17b0055078e14f82ab1ab505ee87084810299045e21581e08057024c09f90e1057600243a6802b07ca0dfc1be811721ea40dc2768f9d0d26210403f830b04da40340e68bdb09d2266c1948c49057602bc1f8839904a6298a08bc13f21c20aec004837f022e05ec4c385d322ba1f640a68013086a1444139830d063105ee15d8d8f03aa0a843e688a10856288c05883f0822f004c16782d1038e072c313862b060a09a418c881504e500ae015809380120202015c009088a0f94870813f06fe12fc1be836d042e018488283b51e4e021c0f18273207a097c3078bdb0a4249a47c2843109ca00ac15d82c91fea20e4316402b8056397c18e804a80570af41d4802b1b7e043c0bd81cd059a18b421183c906721abc08b827f1d8e3a7c7578ebd1bfa3544249809282f70ea4015817b24ee095453441e3a1c204fc10b8061010e00ac00483e5076a1114009837f097e0df41368209132e133424b84a103c603cc21884d9057a3c9c1b6881507220aec18382c7022a119c0e64391892e21241d48dbf0096397c08783c909020c6412ac2eb04aa1abc19cc6d50c7e0ce47498e891ea238ea0f1cb0707de072c407884503c644820ccc56d0526012c2de819883c713ac7ff855505760c5418381e30b1e14541c88115195510de287851508e617a4408443185320bb42b68c870526012c16581cc842f085c74142139b1e35841098d6c885f01842668209132e203c14090b687171e0423f8bda861b211c18242ed9b7e397c14e82a080bb01747bd42d9a18e0b64456413f898604fc3058488837f0e2c0f0413f827e06fc870814c827f09c400981bf0986145c28780890aaa0df4946813f0a32166443c42d98ac61232158ce671a4a08ac0f641bf876a0914138808908a206fa122c60917b617f4213417d8dd205f41588d06845b123c0e24217914a38020ddc0b1123e140c49141b1919223d20b0c161042905ce05988eb016e235a0b0c0b3016e236a02acf8b010d01360b9802103624a4c026805502c226d445c89cd13a218c44b3850301622c944d5830708a20d7a0d8c173004205844da8451009a0d7c02a89cd13a218c41358967060e06ec4bd4173809a274402a89cd12ce140c0b089b5138e18c4228844b08ee273c4e489cb0afa085a0b0c04d13a2271c4b38055139a140c0b087370e8a0cbc1c2858313560c1c4c6416180aa273402689d10a0618c462f854b080a14bc45c826b12f5056601081470459013618a898d12ce079c02a830b062e26ac0108159015a02c445c826b12f6089c02681731b92216c68882d902c226720b9c23310ee003c00b80872459013605691151fc21dd40fb8f9b0f22013477681f31e8a32c4008920d1ae622644358e33224200ea0acc31700420c2c4c6896702b209ac0688173222a1dd40268eed192200441309121228905ce010898d03ce0d640a38ce682b326ac0ba898d12ce079c4bd8227048a1a7434a866f0d421afc0b9923905da06c44e2818f04760a746e481f11a19015613888b902b2263402a830b062e26ac0108967016209b44bd80d9044e079c0b986950489023e26a891d041901564e88159131a09c4136830d00aa0224047842f0b06271a217c159131a259c0aa80cb03ce1e44651405593a20564228844b139e34444e4877106be16a40108055061211dc52f430d82b20c34228859a861b259c1ab89b502b2263413890010112079c0658c67239105660ac89c708a2273c13888b9062a0c4c183896713a200844d580b10c5e15f4949879882b309c445c826d12f60364047831300420c1c4b389ab0b4205cc3254155883e155c29a87031f2205541608ca882ab107c2ab85351fae1c0c7c8815503462d4c6544155883e3f5c86c87031f2200f40aa8021009e0c34688830702b221f4549430d861a363a027c04f23a50c361ac830702b2325c4b38133155d0896112883082ab11440aa422d86b2363a0aac35724ca00c40288331089a402c09e83450ba645743ec80110b4616d411689b502aa2e5c5ca84370e221c2c2178133026e00841868b0c883f070c71083d908be32a21ecc4c51092101c26c86d9001a09b410643a58a02087a04bc5b1012e174a169c8310749081e24b84a1040e31ca158c29f19f10476313880f05a60ac408e41738d421afc0b943bf80123d121d8c53d079e438c06584d50aad03e631880f88727) (ReplayFast.packedGroup 6 0x246c0c5863c833b01340c98b95033601ec662419b8112402c08f800700ad064e0c98bf7009a066c48d827108a200142258bd517ae14bc5e88633250220040a987550102198c24180eb0041066e0c98bf7009a01d40e9845108962abc5eb8bd101aa16a47cf80210cc6120c3aa915317b1064e58e8315003a2f54040804d0326246c228800508962f5c174852f10022f420c9c45117aa01345eb8b3d07ed0616235818180f601e445d416f865207a20b1c331023d058665b83711cad035603a8297026203520abc5c308a60ba413885c302ae291c24083130f3a14842cd91b71d09055e5da8271178a0ba455581331b1e0e1c7d581a5056a2d7c8ba8c83045634920aac6510971053665c801e823f0db402880891d0d03364488d3c80a305541b68e87029a04248a78051019a0f4c23984f3182e1d840ab819a819b0db4743924b02aa0424083814d1a1e453c028844d02c234f402682dd066a09440e7827100de09ac06685b50f461a4c8368181071e007c5568a7715621c541bb40cd96ca2d8c5b08add019a2d9a028ce870212014408f819b04d641aa0b0cbef112216d46e54157821207fa0aac02b1d0d05367438397076a066c743888300a1047e028924b1d0e0db4135886f00560db48a78061012a1044266818109e61dbc69e8a9280a33a1c1b6823710de492c743836d1a1e453c4c38291062a08044b0847300a104560208087033a1db2080c6cb04862eb2077c0090a7203bc1c082710c1e49a41e880090896229a077c3cd0a71032e18a89868153340c10c8c80803f032c0548ac112de04cc00f8ac9039e054c077830715363e64335865f02d2114419040ef950e02a40c4896f05c60752065cad112de2b0400f8ac90b5202a409981cf02a6032c515816b081a198c566875523ae0a3a065c2e912dd02a60008313150e25bc171896f00020c4c5438ac1026e3eac6c7401f92de007c560848315a61134568857d06263d7c3d68e82803f02a454380cb063203bc2df815f22ea3c5c00f880f00960bdc1308cc88153032c5698001060e2a6c0ba8101152202a4363866f08f62b02080c101089a2b42080c0cb15a600048f88ac0815302a478b40cb81960c5454340cb8532032c077ca9105b60752065c299028e0c2c065826b0929032e23f8ab31582000447480d10c1a4744226858115a102a613a828320b22a6a04dc21502c206c2049c2a105da0aa40f1408f80560e02041c4c7106902062858ac50a022aba019c0a92079008e1a98372803b00741368293055e388488a86db199609c401180890196215453786e48047388412a82710896114401990e122160f940118f0b060100ce71087b48047388412a827121c2010c11b910b088a0f9420a8347059e126c7bf83d70066312468480bf03fa2d8a00ec023060e0074047826d04e200ac0408557076a084c1f281992386480442d4023803a023c1368271004611fc23a860d0c0e0344077821707e2062c04087030125008e138801d004611cc068808f0056020438185570c8e0ed401083f10426062c099804c8047007418c8271010629a404d81c7011e09c40158081090e155c7858533004627ac1e9837f20e60d2424d8b8a810700740478f8b04e200ac24383e50332020c51f401d811e09b4138848306260c2424084770356068c0d4808907ca40340c98f8b089611441198045029a084c0f08c43025e216c10b83471e1605bc629916f003a2ab2047c08f09060c2423b81a3032632a2047c26d011e11d41858607195203be63b84cc811f03bc1368101022a0c640aa80cb023e004c3da808f1dae119c230884f0872114c56c92a482ab055c0aa827101a202cc65487bf058a02440fc845107b205cc145887d17c5055e13880d11902340c068833a822b09b42f38185199232a2080c48701df11cc6548c6704da11fc08a8307045a1ca4077800103aa04044af896b015e25b422885b5081a25940ab8ead0f7d040613887ad05c62a0c5458a85150211441b085d7020103be1628c6703f609c41d8887d09f60f341e487e50f7e1ed40778295057a28f405f890f175e0bec0e7831f01b20ac40bb80ab02c6349215ec295057a2854523834b147621c47e082270d4628c43a28307065e160c50e42bd839e04cc15888ef122224340bb90831f810ac6058829f80ea065a14ac94d137a22dc4bc89b702ee4a2c3548fc0822b31dc08a429383ee1dd43c880ca85171efc57e8d2484ff009c1d691c884cf16a43bb40bd967203f2028c05104e214840848e811aa63b241338647075e0cfc05e8ebf17c2216a133c271009a344413582e915de2fac5f38285060e2e0a028c2710a4204243ce82670ff61fb41748cbf00a2001c925426784e21484084806f04ce046c6a48a930072191a133c2710f3a03d4133834d152639dc38a827f035a000213fca93156a03d41a68633009a01bc0e78f0922fe2ac4547917504d60252133c271065a13bc1dd82e91ced099601e838084af1fd4923425583e20c4c13890e304da3cdc71080b90332032a129c481028d08be2008266840f096413241bf8c4611ba0ccc1091e790286253820681330284260401f803e0a2a035c06b013105ee22d8e80827f11b43ff4117842e024e08b8212805704fc015808904e209ac04987a308a645d44cb860f24d1024e2a0802b011209ac83590e1037d)) (q (ReplayFast.packedGroup 6 0xcfc13581ad24b20d1401a8c9708e608040ea426d83c2363a042c08504e2007c13a8c4f010a09b213ac08504df00ac3df408584d609d4138826f222a04c4198915d09c603ec02188930012001c1a3808503fe2e6a13ac26f222a042427180fa84df09bc1838271003e09ac1418131066203f4665827501f639048b08381023e2dec1138ae884eb09c400f8131066243840848009000e35244df8bc305d209d207ec2710f7e11f407e8109132e49a458b426f84e2007c1358131066209ec3df81e301fa002408f8c6104dd0a0e18a826b04f61efc07e81090c1e2c5a13dc7910eea03ea13ace2f1cf109be721826d82121efa132c09301fe277212acc7112a509466ba8cf3048236f210cc219145d0106020808684930104156400786da001c08f4243803a148211dc01d0a3908ce64680f707c508c66698130845f1ca422941a386fa18b422081a2832f04cc0cb422d866204c2111c8ff103e007a10fc3cd083d086e00e84fc843310ac2128db0842f10f44124215907e10ac1a041fd94f607520f3c04500a9040e23f848106320bac2398035020645e40f38c3304e20f3c27f885a83cf09c4511800b000a264459b90d316622c1429786310f66175c16e827b1c221c1470441e5a2c2099201bc0371fa5078e8b0847c837315f4820419b826e363a0c2c193009a04cc010416da1fe061a0b5c4e70d2505561f58420826b0e7c31183a30fd63e5a098ce951c423a543df8045064e11f207ec2c508f903ee6e18cd881d701d44b940dd8bfa130c21440d98766378a05ec2a705363612054c0a91a49029e09b81e4814b005c00780868103013417182dd160501de01081331b1d01ce057800b00e602941898077166e24d40538ac503ce2fdc03a82230d1a1ce42a684810101029e20280ea80ef029424080a7001602940398521010202f422880af154601dc0448ce2817b064c05781d3062602d42288089030a18f45888bf7198d029e05288e3062623e4039800b090214842818bf7014e114448740a786da06040448cc6814b01cc057800b014a0c1c05381cf017a24d447189070a060374228890f089a11cc1428385028a02fc3b2903d0e7608742a640bd80e602f406c80eb88a22ed206cc0bd014e029418380d9016203ac2288b7681d7002c05380af039e0364281821e81b3114455140bd815e029c0e78073001603640758631017a1e7c55b40eb815e2fd40b6844d18150366005840506da02bc05380a5060e01cc06c8ac51712217405f844d00650366202836d039e02f454c831b02ea113455f803302a602fc06c8155072903760c9818b074902f605885030c79029e052830700e602bc00588cf14ca000451a81d30c62114451e82310ebe02fc3cf844d0066295a052c0a7014a114451e40a5815e02943e68077014e1eec1b6808919b1029e00580af00e6029405387cd03a604c454080b10a0618f42288b10814f29940988b36814b051c0398d8f014a2fdc59b40a5828e363c0528bf7144502960a38073014e2a0447c800b18d2140c59884730149029e0a381fc814b1484068818b19e901ce23f819309060c540a3800b01a2062c03987cd11c614143078cf480e711fc0c98403015e120c18a830b031601cc0e780bd0bbe193433480a52276029c54c40a588fe064c20185df0c9a1a5c18a8505014a06e458440bd88a20612052c47f0326100c0e781350bbd01ce4678a230002100c28280750179002e039821513c2002c4988075014a304406e82df062a304c317807314c207448bf40dd862a304c0528c11001624c45b689e105d203746038f1722ea0abc162801f04560c546098b6d001627841838b870bb201cc53081751262029460880dd180e3c5c13a82f10d8e0ba40e8844b04de2ec206ec62f21dd02960398a61001624c42288bb113c209cc00f844d0162301c07d803317e101ce2408ac1062e0c4c59981e7001609cc4988193016a142c93c869d0ca61a643468193001624c44f08bf700ea086c07e81fb100a11dc494400b8016066c004807303563d12039c00b0906304c23b8c0d03361144608844b180e16a431780a5032600145f88531248a0c245c3400b803e002c53080a5032600145fb8b33062a304c28582188017278453081cf033602940c98005063e2234447844b08a2301c608815301d62ccc00f80b703c63e7c0b5807300e204b41838b87044e05d47ea80ab0cd6199c06e87130d7e002c8298b0b0e0e157c20941e38cba19a47ea81e281d7066c2288c11014a064c4f080eb0cba19a48c38ac0833708b410b8bb1014a278403d801f0a42142c0cd8cc6845b08b45fb8b32845b085c60980a50326001400f850b066a298410cc1e3044e415415f8248814b029410bc317062a0852052c9e1000a304c240847314c230340e785d702ee02942258451180e30440a985a90c5e1e341748bf101ce0efc1e380ad032a2ee433540a589022984609801f000a09344f08215060e2e1c05282270d7a11345f88c1104760ba4718421596663eac3f481fd97ee363a052c01f182612045308473181a00145c38145044e1af40528bf1070648520f4c1470fd2363a0f1c307170d07869158000836308bc15241a380c630e20a5c5eb029506760a387cd1b1d064e00e8bd5033a2abc0c98b95009a2fdc58e8313060e0c540108b7f17b2142c0e78285000a) (ReplayFast.packedGroup 6 0x254091808708a202e2043c037020a077483c8049220242ec0f88f37093601bc23980c304d6125c1838313109a0abc02280950246006467e8087254602e66248b6e810f001c1aa83ed010d02561898cfd060e001c13582010052055435592150702047c043c15b05ba31245aa406f806e01240f8831319fa3cdc24d8497055e42ec83c826b23fa453486a80b900de45d48f5862708e2121a037d0d5105a034c44f92a30896047c13d4037810a001c71086db222a09ac6658095055e0c4c183922d1fba02ec01b82cf04e201bc0438647030a0f5c6cf834108a21e72043c0070216038407180d71e8a09ac138835108e612841b38381023e021c065815a806f00dc6c740bb90aa2d4c2de884a806f001c01b886b0176324201bc00701ea349c2f18c911136399c01b8e308177226401dc03b1d0102560038e21021603840718f4504d6002413881f30f22125c24c835106ce0e8c1c0811f1a7a1e74604804d05c602ea042cfe1055e0adc0428271098e183c8f1851d09d63d4c93481410a423fb412380ef000e13fc29d922d1fba0c14135840f0f2a07d45a9811f106a035c00882cf02b611cc10b80cb010e02543d78bb48197007c0008a8d14ea073c5bc81510679025613880870f5e002c002828516ed0216138824e80df01bc1988007245a09ac0858f4501c602140658c5d14f625841898315222a0c1c04a811f0702056c16e8a8c8197001c916833100de3d1408580e3010a03847ee800904e2445407e836d06ea047c640879510ae1fe41dc84970196050427983d681fb001c08580e101c63d141988009010e03bc1c0809501ce03f41ae858b09e60f5c09a8d4281fb001c7a2810b01c60cc407dc3670701039e2208baa812b274c2e94087800e3d14135827116020c4c18a830702b60b7456d8b5b16be0a145a64085800e016416a82cf22ea16f41b5835507020abc630406f800e3f74916826b16a6206c469879080c745840284009800e1efc0048e7700c6059436d8db280c7001c66c4057800e0c5477681f11fc207cc0078f4507a611e4938400980ae00241168e95000e1b6c88a8215015d015e00380fb00ae0024116808504d61e448b08307070225944e189a9050a25e202bc05708fe013202bc009222a1b6c73b8335010a015c0318faf1d9214144b44063875239dc19a822d1d2a35241de82f301de3b2202bc3a9045a3a5402b8d4905e603bc02ec2c30856196202bc483001208b474a81050092440483c882d043210fc23a923a808b001c25982ce806b140c0468157178d00263df8007800e002401a805d020e015c08f833f20e60d24805885f2212079c24d8481008a16d42dd826b0126040c0fe4057814a001c226800913ca0c4484688630ba62f94255804511a100d601a847f000e1204004805d008a1dd40d08d8f16021e8c13588d1132e084a022c107000e002402e802b24be343c052810908fe11cc240844d00ae018c02285b5254a217c43d84f3001a0f72022cdcb008a061a031c0a502123884885889309320e5c1a84057889a18ac8ae886310be16342ca83d317a6449a022c2f705760bfc07f4035800e002401a805d008a041c02b92310b260c3c12b40578012017424181a11b1e2c0430687a2806b0024138879d0a72011401a8e80808b041c003800900ba029408485392016113411b910b0086224c83682910932126c1c9915d051a210465980cd04d2328201ac0070a720024138879d006a05ec05281090012402c226827100c20ed47ef8bfd072e1dbc69e8b9b009a2e7c5c982e304d618c42968b0d060e03f457281c116e900d608480092016191c54f4007801209c402b80630a72001c03782830089001e02b8035000e0144084802b1cee313c14540638902018c04a800900ae343c0528473010e09d43ba82010521021e449826b03c5018e0048107006a0144031808701ce0da492d8473006a014423f82710012042408d90c721920f4c92b84430f6e068c94683888237015c01a800700a23a5421d8219000a093411540e780ae00d4003805109b611f2043c057006a001c0288009254211f202bc035001209c402b808700a244cc25080e708fe49a40848c5881cf015c01a808701ce06b4004805121ba110c0319125090e068c233849c81cf015c0048035010e014489984d700c6449440c408780ae021c04ac009012a042401a826b035a07fc015805d17ba09b204ac27b08e60d8c117408780ae0024138802b00de3184141833504d60c1c0ad8b7505d22aa45e18bc7050a2baa037c109006a00241388d27153e01345ce815d010e1e7418a877480af00d4004806f01ea0f5402b81090056039c04a8d27081201345ce86f902ba046c73386cf07850256015800904e209ec141826b03aa1e7404a817a81cf00ac084805707aa00d400480f50752102424085b70df21b3c073827b04d6025443740e78012363c12a81e110d62184449807e80af0424004803500a2018c9578057014a039c015885b0515039e073826b20110a2e004896104d6487c52c4057806a01440318009255e015a141c31518c109ee64c89c084eb40f4115c09508f907560048043112621ec3158396808b1e747644035806a011400480a51a1e44240f3845303aa45d44c341d5846a0d1201ac1090069021e692822b048e32fa01ac045010e3e2c0048d0f014a)))) (q (q (q (ReplayFast.packedGroup 6 0x31631785a9018a1c3c2e241bd8c6606f43a08757049506f632a8665072a06f481a40b381a202cc6a4428388fe0d0a122c359004101ce00e807281070074122406d803a020a003c06d000d07ae00e81ea84f718ac2574275803a17f2138c01d0fb9095600e926884530db4114406b80d645820ddc0b7037503be1d380ee84a7007409a4145860e05120efc3e103bd0156052820100a903d618380f4849f3f7c8ac84410fc23c5a10ec2ab068108360c481e1803a090c1e4821c831309c400e81890362183c240825318ca001600281e103d2082c6df858301cb039403183fb1805039620283f901c9082e4ef840502c1078600281a1006a06dc6df858303c10626307801d24d22f6c0c48c87011e07963558366831300743078bdb219e07940a382550311079600e824e8313183c00e852109020074138860f08a21e4c2258bdb0a42087c0a3816f031211cc20d81e5022205840a5811a83cb07941f18c0483cb083405883fd144106c60f2820b036200d2047c21f011d03ce13080f284e714b4065427180563f843df426d8c160372135cd311a3a34943c38d5484d300745ed417382e6008455a80b1017d095e00e877e838700740e183c909ba023a06ec01d01b9078e0f18aa884ab3f8404942478aca308a11ec14702c2052a11bc2191d2908be78c81868457429469e4051809a01d4028410f9386002603a80de800730b4001810f0011026604c885a844f371c1208cf8810318340404223890603420d8c1b103ca0fd4065421d9df604d210bc40107fe02f2109c0c9167a302a002c005161d0836002822280e70014039420b800a0fca0d8c005036106060028180833b00140ce4023800a008a0a6c005029905ce0028172837700140dd4091800a024204dc0050135076600281d884130014531408b800a022a0ffc005099d004e00984de83fb00141e241f9800a10520f4c0050439062e002818a83cf00141cc41e5800a0a920f1c0051489078600286ba835f004c0d741df80260d6a0eec01318e507560028782838b00142fa41c1800a22520dbc0050df506b600287e2834700140fc413b800a04ea0cfc0050ef906260028cba830f0014871417f80262f4a0bdc00511ed05e6002844482c300143e6415b800a228a0abc01302fd055600290c482a30014949414f800a067a0a0c005228504de0028f6e81a300140684135800a09ca096c0051175049600288c0823b00143c4411b800a23e2088c0051205042e00288f28213001447d4107800a22ca082c00511c5040e00288ec8203001446d40ff800a22c207ec00511d503d6002890881df001448240ed800a22d2072c0051255038e00288e081c3001446240df800a245a06cc005116d035e00288dc81a7001448540cb800a2432064c0051269031e00289328187001449640c1800a24e205fc005124102f600288fe8177001447340b9800a2452055c00511c9025e00288f4812b001445e408d800a230a044c005128d021e00288d4810b00144574065800a250a031c0051289017e00288d880a3001446f402f800a24f2014c00511f9006e00288be801304440968e591c5213dc68d4005805e0012003c0ed25420d741b34005810a001c138805f000a042c072922d1fba019407082c11036135420884cd092e12842518845023a181c40787e70a3a0b841408477010e0024003885b15261de40bc8868800b021402f80890052006c04a80c30192031c23f85a704e2114c5ab82d910f2018c0368051006a1c0413d820b1b1e3a0412681e1011a140c0028133148d018e10785bf07b5006e003806304d60c54189801b10f20832014c05f01120214014809700c73ddc13581ab00c6318411e40978052001c042826b060e0c5418981a50576049400d82c70bc2133423387ce8053041406480c3012a323c014409588fe022402f808504d6114c23981c522c21ca2014c0c7010a077c15d921d005208d476b4089800e02242258085012a0f3c1c0409587961372044c085000e09ac0f24087836e06146c7405f810a077c003805f0582042c135820b041a2d4c2da80c123d6112400b801b08e61f2202fc26b089a02147c1856f04e2025c93484a303be11447ef84970962384c02f8009000e0c4c18382a305720a0400d8a5b045208240ad8b750f3a105c0e7831b02ea36f40a7922d026602b405f8ba101be02aa042c00719510206264835708a21a042cb8f91007a41c404082611951020600e8c191e8a09ca037c7f3017a036202bc0070111011636581010ee500de0b08e54806b00d401b8313148500de01a801f006e2f144df800b031204cc0e7830716f6407c1138ae904d6244c1cd829e806b002c4df8b15026e011401a81a91b1d00d601a8b14808b2c5401a81e8806f26fc2418315162a0b8c0f4403585c626fa017c035005e0c540f84035800e042c01a802f010a002418a831703ee07cc02b849912a2350c0408158806b00bc003826b062a07c40f98eed0f2248b424d8011175100be042803720f201240829101217607c479b8299055e0c4c24d804519fa0eac003889b1b1e002407a8e81005e078473382550d9e1be420580350a063a0c2e18588805f001c44d8d8f089632cc3d78cc51ca23a0c0178e66808b00dc0828f370936125c0f8830706260abc85d9101009241e413581dd00de11cc061884d008a) (ReplayFast.packedGroup 6 0x1b6c00e862b0b5e174401684fb0486083404783d1079211cc2408307028a0fa420d811f01ca32341f18035038218c407780f717920362016c005003a17442d786db00e611441f3844d005a11cc20d8c48805b001400e85d10b5e1b6c039845107ce11340188141005a0134027829300660c4c0d1818519e9013e002801d0ba21b6c039845107ce1134021811f0682226c10a883f073a059466640338012029c586402d8456016a00ec92f000b1144039825300ae1134019800503621efa002c44d006600b402b8005006211cc24087bf1952008c072801d1fbe3124136811f006a043c0e086311b7a04cc06c9267137900b602b81a90bf200b43ec87a3100632a2002c44d0662087c4458057000a06a4027813104a600cc12d887d00390016226888b043e094c019800504a6093402b85d11f86132400782a30d2621f40ad801d193a1ef439e4005866204c422682530066222c10f8031036200742408005060e02640c640238256098c01140558416068201cc1291e2e48ec589841a806311fc02a860f062a120c034807700ba02447c8803d010200c403f8147080600e40b08dbc80ff051c14a801f1b7e027c03f817b0b020712048c05d01220c54241814700ee01a402a860f0c1a11d4068806180c219642258035017206b202ec60d045a0c54241814700ee015430780d100ba3a52048c07700aa010c18a848306da0ccc0488e9505060d14018849b002208a423a84208123051c048820b068101de111806900aa120c03b818b1a9101de00583150906100c08d80c7025a0b9c0ce406980e601a418a8483028e183c3068475089a0154068806080d30c54241814708ea11342288043027a00c411f8229034236e2030cd3d00b608ac91d84a90145016e1f182fd1d2a0eec02d4051809a014453f8ab504f2007a02ac05508a20c54241815880ab0c5424181470042054406f804d08ea064c0218055086611340308341006202441184061804200d45868b9d01a618cc2c08797028501560c9802100aa0d045868b99172e060c1858b7280ab04f4018823f24a2064c09c8b99172e10346dc4043807e015a020c40307ea038a01fc03f008601543ba403f84a6010401f81f902f23cbc074822e80830104015837f00ee09241be8253207a114405283d308fa11fc22c835110b6432408b817480830184020910504a6097c1da837d207a114403b80a506fe00ac27983d302f20c0c3b0862d00d20b2423f847306a2073486482011892024c0f389908137325c153809e80ab01dc239817900a901de04d837d01960134228844b017e01dc08a8553048e025c59e8b1e80ef064c0268313049201da05fc04d05d2094c05f824b207a249208ac04d032604540cd40cb80560dec1bf864681370dec0658d4904920c5c30683150eea1f2c04d41599a220562065c24906fa094c81e8179014a00ac1bd8d4906fe3a54228844b0196062c0dd8d3d03860bf20ddc173009a00840fe82e9037639e2065ce9508ee0c4c20e83a11ebe34f410c8192811f13ec307853d043e090c6a483c9090211cc00c820d060e023c0a2844100da09ba047c11f006a0024077863120ca1d9439d854f0a4e14b41f480cb147606fc55040198c1e0954121847303a60624047801786ce079400b80190401074e30781e08117061c61f808a838711748528b2b0952443a01ec3cf0079063e00f80bb07fa2aea0bac01f020a0ff455b416992b6140c144415381c2140c092410f8012140c01a40df88fe0912004c9c30012037c18381c281bf00241748bc7089a2eec0a98aab052e291c06f81331769037e5be8297148e05d406f81d30162063c335865f021e05a214bc0090626070e1718b18801300240b8414d8896070a09cc021032604e4586401d803a053210bc01d042d001600e8004841700741054035803a00d2005c01d0015008e00e8022803f007400f41bb803a06ea14ac01d0fd109de00e827683fb00740fe41e9803a07a20f3c01d03cd06c600e81b083ab00740ea41c5803a07120e0c01d038106b600e81ac82f700740bd4293803a1e72092c01d02490a4600e89ae851f00744fa40c1803a030205ec01d0179021e00e8086851b007459d428b803a27a2144c01d12ad019600e806480c700740314285803a2d2212cc01d13dd095e00e8a70849700745f34247803a2c8a120c01d13ed088600e8b40836f0b348b640e5803a06dc00e80e483ff196416182ab1a4d07ee72582411da9077603d80790119072e94682888227044c75c41bf98d22e920b8c0571989058e0308259014a10420a6c01f029a2a841fe80d6826b183c121405987a2095a025c04b06260c1c0b8801d00b207fc0b1405984a605c48ba803306c5012e0b891750096072c02c8452809705c400e8c31026a125c25084a30b7a077462d804b061214fc2698162826b05c4618917508a6007409a81710b6a0164419804b22b2150c2e98163061243920b8c1bf02e207ec2298309062e007409a8261254a1e8c12384771ead06fe00e813502e23f7c0df41fb84a60c4c0b88fdf003a06fe019816381a206c46a481a302c604c20b8c5bf02be094c12f826109ca07341b181bf1df5050e31982e900ea050c13c81710cc2198c2be868f0e761d5411085cd03f6187c83e8405049645d45ef8315163d092e5b2844b16a102e620185810171)) (q (ReplayFast.packedGroup 6 0x461628007004a21f4003802502c6216a007c007004a003c008885b04da003c0088007004a059a008c007006200940088005190600242cd817c801f001c012800f00260b142fc8044802700c41068c830062003c1068007004a0ae40b3400f800e00940078011002601142b482b3190e094c130825f1fea3082009c0130062086c0a640138026003c00880070062009406e8c9700ae033a009c00f000e00940b3801185ea081a007c007009600c400782990406003c0038025058a011c04f829d192d003e003804b001200c4129800504c2072c1298261251a320c0038025001e325c13a8426801f0c4c002800f02e60ba400d400f84a60984012800301060f4a003c03104a6097c00382431fc23df40368255001a003c008820f059a08d40e6400798a2009488a804d1c42000c0128d3d222a178c12980130db63144128800704d600ec78986d10e621b3477a87871cba0764715404d83f63552023c09b044e01ba012c141008e00f40128059000601f430683190332061c0028281041e1c0422987fd168500960128253058a0694023826104be012c13d862d243a163c7fa8839029d012e15d8093001100960218f37092e094c83c80491c42053c12f8261039a1294035815f0f4642aa009c25f055e48740794007850e09aa001c04d009e094c12f82611c42010c00983a90f56001436d83cb000607cc0fa8299001a0c4c88a82af060e11cc1408a69027e083c0e68f17059a0d5431180250ab2001c6c7886b192a2264005928303b5001e1288c4904d602bc17482088007004c240804d092e3884129826104be00c436d805b1dda0c1c02582af00860a64002804f00260ea43d5847305ae31dc78b835508a60e0400381df021a132c25a8b5904a23124001826b066e002c05882090192140c0ae405b809a132c24d8499092e1b6c02782531c42004c3d5800d001e00440f7820f001219b41a8903d00ba09446248161015e2fdc02ac0750051013e01884eb098e08ea026c0130792004c1e581c880270134129825f04c2004c77681f5092e126418a83072232073425282cd0321012e091812708d2073416684a480270134021825304c2013c007800d04be388409a87ab0062015415781ef00b601a4050804b1e2e004c0d78fa080d3094c007800d04be3ae410784a1094605fc1d1405b8022003c1008c1d039a13640db40558022003c12987ab03e603cc18c849905a5013e026831303e63bb424c800f024101360a08043026a1eac43e401b80360132023c04f0612011a027c04f060e07c2027c3070616015410683090332013c2bb8009027600f40568ca9058a094c079826100de20c4946805b04fe136c75c805d849e4a8202dc10f15562a9406b803501f2000202ac30901a2015412983cb1df501561848199060e061c09d803d1952094c07981130701013e18483070012094c09d809301e632a2016c307001100862cd816e803b007c00a800b0062090400e8289004209642eb817725160014337828f0ece1e6a010c01b08e6013200ec01b0902013200dc0150036007c05a83a90062090c1208507000a0a3c317801d051203440e88b2524ce0a4412c800b235215f43b284911aae1a6c14a82b3044a2f3200ec01b000a0a3c00f80310482141c00a80b508ee09642eb80af0afa275c3b187670e261b24377801d051600842258034804310041e0401d8b5206d200dc0150806006c00e8505002a02d4201854d0e821a7c93c83130011007600e800512e100760188973002a100c2e183130012257c195401b875202ca00ac0ff003a006c0928031000a03840a9808d0c6240bc3b1874f025a15f400a83de803b11cc018801d010a013406880ff02a6090c05b8d52803b00840028031062604b400480e1011a15fc00e81250c62120402685010be211dc00d844b04ce0252010c00500620c4c2cd800901c202342bf812501b20834240804d0a020ffc766401d806203842ec830901d90026004800500620084005802d048e120400e402d800a00c40108285001646b42a98217006a112c146801d0b5211dc11085d7081a1ddc4eb802d076e1c242164009800a154c02a808f00b601a400480af00160174225804e801300c400284810ee2154c2be899900620a14002855300aa04c459e8333167e112c0044069890200c4002859b04ee3b3202dc08f0062001402d801d006200142cd8069235a3b34281816e80d304c41988031000a166c4cc81470f5a2e8a02dc99100b60176002855300aa2c4400582e90379016e02a80050aa6112c5978b3d001501560028553017a00c40888631004204042818c5f020e1cdc3a285f70c32186c0eb4033881a00b200ec147003900a601f8cc4804300840028552804300840198109006204442e1811b020e46b4062802908ee08f2019c0210066025c10b844b021500ce01080310222170c08d844b090201540a3814a805b1c3c38d81a6804300b401884030b8600cc5938b1f009a064c3b8835f018a008423b8b20806711cc0168481028e00cc057804f967a2cba019c0310b8600cc0278b45144e04cc0a5404f8062013c59e8b3e809f170c0a591ad0266031451240338062170c4c9894b133231a48e1814a805b170c01884050806112c58680090902051c0d0814b1621007614a814b05090016018844d000a010c22883e700e6) (ReplayFast.packedGroup 5 0x114401f8031000e166c43c831301a20f2c23983811df6005a003c03d08a2112c01f8003034a06ac008801f015a00c4068813b00020f2c239841d000e3bec6468237031e05dc0ca86670cde1c6c3b38013203206e47c0401381d6040a008c01f001b02bc5618abf167a0412001c0030025002e2be80c4800f07440e78014800700442258003000e003400585030c5e0db417481b3005215ec2be857900ea01c4061811d0422200429685290a560c8a005c62f039e002c099857d05d200a485780750181003600380030062003403182e900a9003600380030062112c31981cf05d2084c09990ad00aa00ba003c0030062112c00a801d015e006c05881d10c6611cc00389ed13e605dc0ca866b0cce1d3c38d92810eb60b9401689b2800f007400a8c6913ce16a40034003800a00c4129800d0006005400e89f9003604dc0e88c69064a27c459689da80070014018800d039e000c0638065011208f409986310a0648a407a400384a600fc05880d500ea00246628307004a000c71080190db60abc15b8c7d18ea31ec13e8c84800700fc03a80b1000a000c653819703a90046008800d007e00c4662802b004e256c03a805e8057007403a808680230014018800d007e29ac008803f004e095a008c2e902d20042013c50300210036006800f8026094a006c31306120034403825d09a20024241800f09ea06a4132400f86120c4c00688070472052426880090006024c7af844f0ba220cc0b5400d86260c241298013004a00fc00781f703e63bb424b800d01f5003e1298013007e06ac007887c804b000c93f40198092004c0138013089600642408024804f00f40218380804b000c0aa809d033e30fc3d840198006022a009c0130006015c65440138db6445471080430026000c44d811f0032002418382af088e15c41b2843b189206040f48cd88033087441f4013808600c40878011801e000c444400f800613ec0188019001e094c0088035005632a4027806d1df6168c02280db04e61f7a008c2530032004c7108011023d004e001802b19510046018827100da1104033400f800a00c41068313003200c4129820d04860ea4001802b1952344c710804f1fda3df403681eb055e324477d800d01ce078c01387f7083200dc0ee8787199d001e319857d0f163fda001c00f0aee00c4008825504d2001c001825304be3bec0c483130026083c252800d23a62e2a009c011000600c412182531df606241898307001e15dc015825f04c20b1412a8269000e0094009811900760b340e6847302d9011617480db002900ee018862d08e6210a009c205009609ec7fa87db0c5a1314421805302ad))) (q (q (ReplayFast.packedGroup 3 0x442d48b3d250225cc4b680330e95004600f896b05de2ae2003c0090006001c81e80f10a8611cc1bc83a908a2112c01f836d00620044240813f00420a6400580130f7e1b6c4ea82368027004c0f68c371ccd002e081800b0029004e00986db13aa08ca009c0a901ee327a004c01301e240f42a18efb002e07341bc80310006112c22880110486001c1b680090042121c18384631eea15c431682cd192500260d4847706260024097805100c207fa00bc031038e11945148486802700c4001844b08a2090c00f8007007e07f4009838106620104098401386f234f406686770b1620aa005c0ab01fa002c05d4007807a) (ReplayFast.packedGroup 2 0x241749115002a0db402b800f003e10143df400986da05c2003c07900f60052000c003003e1144225800d000e00240018451089600fc009803112be2584240847300720004005801705d200444b98a6d12d9005e00b801e8027007c01884730016008c009801792e22af4544807507fa335a009c01f0c66)) (q (ReplayFast.packedGroup 1 0x60008252800f001c1b6800f00ae002400f834f01f900261b68057198a0db402b800919ca00c4007800b0afa0ba44b9400b85d20db400789688013) (ReplayFast.packedGroup 0 0x600040028007000a010c0ad8aa9071a2592001c00304a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27794 : (runProg 6 (evenMask 217) (s27794,get4 s27794 0) p27794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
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
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h96 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s27794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4306 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z925 20),(R Z5076 u86 86),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2043,Z5835,Z2043,Z2043⟩,⟨(R u94 Z3210 94),(R (R Z7291 u52 52) u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4632,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1260,(R (R Z5333 u86 86) u106 106),Z1260,Z1260⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z6728 u52 52) u116 116),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3491,(R (R (R Z7685 u52 52) u92 92) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z378 u24 24),Z4824,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1490,Z5511,Z1490,Z1490⟩,⟨Z2767,(R Z6910 u104 104),Z2767,Z2767⟩,Z3701⟩,⟨⟨(R u79 Z658 79),(R Z4963 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5675,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2981,Z7101,Z2981,Z2981⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z5107,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z2134 u106 106),Z5866,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3242 63),Z7387,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4700,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5374 u86 86),Z1296,Z1296⟩,⟨(R u113 Z2530 113),Z6762,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R (R Z7766 u52 52) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z446 65),Z4874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2803 u86 86),(R Z6974 u92 92),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3738⟩,⟨⟨(R u110 Z706 110),(R Z4986 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1919,(R Z5761 u106 106),Z1919,Z1919⟩,⟨(R Z3017 u106 106),Z7136,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4444 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,Z5152,Z1086,Z1086⟩,⟨(R u108 Z2223 108),Z6147,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3327,(R (R (R Z7471 u52 52) u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z275,(R Z4748 u76 76),Z275,Z275⟩,⟨Z1363,(R (R Z5400 u86 86) u106 106),Z1363,Z1363⟩,⟨(R u49 Z2551 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,Z7817,Z3591,Z3591⟩⟩,⟨⟨Z485,Z4896,Z485,Z485⟩,⟨Z1757,Z5578,Z1757,Z1757⟩,⟨(R u127 Z2850 127),(R (R Z7013 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3832⟩,⟨⟨(R u15 Z738 15),(R Z5019 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1950 u46 46),Z5782,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3068,(R Z7176 u92 92),Z3068,Z3068⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4580,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z5175 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u110 Z2328 110),Z6607,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3436,(R Z7644 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z328 79),(R Z4791 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R Z5447 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2706 49),Z6873,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3654⟩,⟨⟨(R Z562 u76 76),(R (R Z4939 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,Z5617,Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R (R Z7050 u52 52) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5039 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,Z5808,Z2015,Z2015⟩,⟨(R u127 Z3154 127),(R (R (R Z7235 u52 52) u92 92) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4316,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5081 u86 86) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2052 u48 48),(R Z5841 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u110 Z3220 110),(R Z7320 u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4652 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,(R Z5338 u86 86),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3508,Z7740,Z3508,Z3508⟩⟩,⟨⟨(R u88 Z391 88),Z4847,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5525 u106 106),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2776,(R Z6920 u92 92),Z2776,Z2776⟩,Z3707⟩,⟨⟨Z671,(R Z4967 u76 76),Z671,Z671⟩,⟨Z1892,(R Z5692 u106 106),Z1892,Z1892⟩,⟨Z2991,(R Z7108 u92 92),Z2991,Z2991⟩,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4370,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5112,Z1031,Z1031⟩,⟨Z2146,Z5995,Z2146,Z2146⟩,⟨(R u127 Z3254 127),Z7417,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4724,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R Z5380 u86 86),Z1303,Z1303⟩,⟨(R u113 Z2534 113),(R (R Z6776 u52 52) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R (R (R Z7779 u52 52) u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u65 Z452 65),Z4881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5559 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),(R Z6981 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4992 u76 76),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u63 Z3024 63),Z7144,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4480,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5157,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2241 u111 111),(R (R Z6223 u52 52) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3380,(R (R Z7486 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z288,Z4754,Z288,Z288⟩,⟨Z1382,(R Z5405 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2575 113),(R Z6828 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R (R (R Z7830 u52 52) u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4905 u76 76) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),Z5585,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2880 u52 52),(R (R (R Z7019 u52 52) u104 104) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3854⟩,⟨⟨(R u79 Z748 79),(R Z5023 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1958 110),(R Z5789 u106 106),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z3094 u44 44),(R Z7190 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4588,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1181 u95 95),Z5180,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2338,(R Z6649 u104 104),Z2338,Z2338⟩,⟨Z3452,(R Z7650 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z340 79),(R Z4796 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1414 20),Z5470,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2731 113),Z6886,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1815,Z5623,Z1815,Z1815⟩,⟨(R u113 Z2947 113),Z7058,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩,⟨⟨(R u20 Z878 20),(R Z5044 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5815,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3175,Z7255,Z3175,Z3175⟩,(R Z4260 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4338,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5086 u86 86),Z969,Z969⟩,⟨Z2107,(R Z5850 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3232 63),(R Z7342 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4664 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,(R Z5349 u86 86),Z1283,Z1283⟩,⟨(R u49 Z2515 49),(R (R Z6745 u52 52) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3515,Z7746,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z415 1),Z4863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1536 94),(R Z5544 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2787,Z6937,Z2787,Z2787⟩,Z3718⟩,⟨⟨(R Z693 u46 46),(R (R Z4972 u76 76) u106 106),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨Z3002,(R Z7116 u92 92),Z3002,Z3002⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,Z5128,Z1048,Z1048⟩,⟨(R (R Z2159 u44 44) u46 46),Z6063,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3266 63),(R (R (R Z7431 u52 52) u92 92) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z261,(R (R Z4735 u76 76) u86 86),Z261,Z261⟩,⟨(R u94 Z1320 94),(R Z5384 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2538 113),(R (R Z6790 u52 52) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3561,(R (R Z7794 u52 52) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z471,(R Z4886 u106 106),Z471,Z471⟩,⟨Z1712,(R Z5567 u106 106),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R (R Z6998 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u15 Z728 15),(R Z5000 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,(R Z5771 u106 106),Z1930,Z1930⟩,⟨(R u127 Z3049 127),(R Z7152 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1150 u24 24),Z5162,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6443,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3395,(R (R (R Z7575 u52 52) u92 92) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z297 u86 86),Z4762,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5415 u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2610 49),Z6847,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R (R Z7841 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z518 15),(R Z4913 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1786,Z5608,Z1786,Z1786⟩,⟨(R (R Z2884 u24 24) u52 52),Z7026,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3861⟩,⟨⟨(R u15 Z760 15),(R Z5028 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z1970 110),(R Z5796 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u108 Z3100 108),(R (R Z7199 u52 52) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4144⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4604,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5190,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2347 u111 111),(R (R Z6703 u52 52) u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3458,(R (R Z7660 u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z346 79),(R Z4806 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),(R Z5481 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2739 113),Z6895,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩,⟨⟨(R Z591 u44 44),(R (R Z4950 u76 76) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨(R u113 Z2956 113),Z7069,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5049 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2029 u111 111),(R Z5820 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3198 u46 46),Z7270,(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4279 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4344 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z984 20),(R Z5095 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2125,Z5855,Z2125,Z2125⟩,⟨(R u63 Z3237 63),(R (R Z7367 u52 52) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1288,(R (R Z5356 u86 86) u106 106),Z1288,Z1288⟩,⟨(R u113 Z2526 113),Z6751,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3530,(R Z7753 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z434 65),Z4868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5550,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2796,(R Z6959 u92 92),Z2796,Z2796⟩,Z3724⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4978 u76 76),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1906,Z5756,Z1906,Z1906⟩,⟨Z3013,(R Z7130 u104 104),Z3013,Z3013⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z5148,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R (R Z6091 u52 52) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,Z7451,Z3320,Z3320⟩⟩,⟨⟨Z269,(R Z4742 u76 76),Z269,Z269⟩,⟨(R u94 Z1333 94),(R Z5391 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2547 49),Z6817,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3577,(R Z7801 u104 104),Z3577,Z3577⟩⟩,⟨⟨Z478,Z4891,Z478,Z478⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R u127 Z2841 127),Z7007,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3828⟩,⟨⟨(R u15 Z733 15),(R (R Z5014 u76 76) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R u127 Z3057 127),(R (R Z7160 u52 52) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4560,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),Z5166,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2318 u46 46),(R (R Z6559 u52 52) u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3420,Z7621,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z308 15),Z4767,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1396 20),Z5429,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2635 113),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u79 Z551 79),(R Z4919 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,Z5612,Z1797,Z1797⟩,⟨Z2912,Z7038,Z2912,Z2912⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1980,(R Z5801 u106 106),Z1980,Z1980⟩,⟨(R u63 Z3128 63),(R Z7228 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4616,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1241,(R (R Z5320 u86 86) u106 106),Z1241,Z1241⟩,⟨(R u110 Z2382 110),Z6716,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3464,(R (R Z7671 u92 92) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z374 u24 24),(R Z4819 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1480 94),(R Z5492 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2750,Z6904,Z2750,Z2750⟩,Z3690⟩,⟨⟨(R u15 Z634 15),(R Z4956 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z1846 108),Z5667,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2966,Z7081,Z2966,Z2966⟩,Z3980⟩,⟨⟨(R Z915 u86 86),(R Z5056 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2036,Z5826,Z2036,Z2036⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7277 u104 104),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩,(R Z4290 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4308 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,(R Z5078 u86 86),Z937,Z937⟩,⟨Z2046,Z5836,Z2046,Z2046⟩,⟨(R u110 Z3211 110),Z7292,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z189 u76 76),Z4640,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1262,(R Z5334 u86 86),Z1262,Z1262⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6729,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3493,(R (R (R Z7686 u52 52) u92 92) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R Z379 u24 24),Z4825,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1492,Z5512,Z1492,Z1492⟩,⟨Z2768,(R (R Z6914 u52 52) u116 116),Z2768,Z2768⟩,Z3703⟩,⟨⟨(R u79 Z659 79),(R Z4964 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨Z2984,(R (R Z7104 u52 52) u116 116),Z2984,Z2984⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R Z5108 u106 106),(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2135,Z5868,Z2135,Z2135⟩,⟨(R u63 Z3244 63),(R (R Z7395 u52 52) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4702,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,(R (R Z5375 u86 86) u106 106),Z1297,Z1297⟩,⟨(R u113 Z2531 113),Z6763,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,(R (R Z7767 u52 52) u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z447 65),Z4875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2804 u86 86),(R (R Z6975 u92 92) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3739⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z4988 u76 76),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1920,Z5762,Z1920,Z1920⟩,⟨Z3018,(R Z7138 u104 104),Z3018,Z3018⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5154,Z1095,Z1095⟩,⟨(R u108 Z2224 108),(R (R Z6159 u52 52) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3372,(R Z7472 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z277,(R Z4749 u76 76),Z277,Z277⟩,⟨Z1364,(R (R Z5401 u86 86) u106 106),Z1364,Z1364⟩,⟨(R u113 Z2572 113),(R Z6823 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3593,(R (R (R Z7820 u52 52) u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R Z506 u76 76),Z4901,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1759 u106 106),Z5579,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2852 127),Z7014,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3842⟩,⟨⟨(R u15 Z739 15),(R Z5020 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u110 Z1955 110),Z5786,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3071,(R Z7181 u104 104),Z3071,Z3071⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4582,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1165 88),(R Z5176 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u110 Z2329 110),(R (R Z6619 u52 52) u116 116),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3437,(R (R Z7645 u92 92) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4792 u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1408 20),Z5452,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2707 49),(R (R Z6881 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨Z568,(R (R Z4940 u76 76) u86 86),Z568,Z568⟩,⟨Z1812,(R Z5618 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2940 113),Z7051,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5040 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,Z5809,Z2016,Z2016⟩,⟨(R u127 Z3162 127),(R Z7236 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z5082 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2056 u48 48),(R Z5842 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u94 Z3221 94),(R (R Z7336 u92 92) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4656 u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1273,(R Z5339 u86 86),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6736 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3509,(R Z7741 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4859,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5530,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2778,(R (R Z6929 u52 52) u116 116),Z2778,Z2778⟩,Z3708⟩,⟨⟨Z676,(R Z4969 u76 76),Z676,Z676⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨Z2992,(R (R Z7111 u92 92) u104 104),Z2992,Z2992⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z35,Z4372,Z35,Z35⟩,⟨Z1032,Z5113,Z1032,Z1032⟩,⟨Z2156,Z6007,Z2156,Z2156⟩,⟨(R u127 Z3257 127),(R (R Z7420 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z244,Z4728,Z244,Z244⟩,⟨Z1304,(R Z5381 u86 86),Z1304,Z1304⟩,⟨(R u113 Z2535 113),Z6784,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3543,(R Z7781 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z459,Z4882,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5563,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),Z6993,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4993 u76 76),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨(R u63 Z3025 63),(R Z7145 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5158 u106 106),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6301 u92 92),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3392,(R (R Z7487 u52 52) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z294 u86 86),Z4758,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1383,(R Z5406 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2576 113),(R Z6841 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3620,(R (R (R Z7831 u52 52) u104 104) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z510 u106 106),(R Z4907 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1763 u106 106),Z5586,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7020 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3858⟩,⟨⟨(R u79 Z751 79),(R Z5024 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z1959 110),Z5793,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z3095 u44 44) u52 52),Z7192,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4592,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5181,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2339,(R (R Z6663 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3454,(R Z7651 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z341 79),(R Z4797 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨(R u113 Z2732 113),(R Z6889 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩,⟨⟨(R Z588 u44 44),(R (R Z4946 u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,Z5624,Z1817,Z1817⟩,⟨(R u113 Z2952 113),Z7062,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩,⟨⟨(R u20 Z879 20),(R Z5045 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5816,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3177,(R (R Z7262 u52 52) u116 116),Z3177,Z3177⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4341 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R Z5087 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2108,(R Z5851 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3233 63),Z7356,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4668 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1285,(R Z5350 u86 86),Z1285,Z1285⟩,⟨(R u49 Z2518 49),Z6746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,Z7747,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z420 1),Z4865,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5546,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2790,(R Z6939 u104 104),Z2790,Z2790⟩,Z3719⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4974 u76 76),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1900,Z5753,Z1900,Z1900⟩,⟨Z3004,(R Z7117 u92 92),Z3004,Z3004⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),Z5129,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z6067,Z2189,Z2189⟩,⟨(R u63 Z3269 63),(R Z7432 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z262,(R Z4737 u76 76),Z262,Z262⟩,⟨(R u94 Z1321 94),(R Z5387 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2540 113),Z6791,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R (R Z7795 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z472,(R Z4887 u106 106),Z472,Z472⟩,⟨Z1723,(R Z5569 u106 106),Z1723,Z1723⟩,⟨(R u127 Z2834 127),Z6999,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩,⟨⟨(R u15 Z730 15),(R Z5001 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1931,(R Z5772 u106 106),Z1931,Z1931⟩,⟨(R u127 Z3050 127),(R (R (R Z7155 u52 52) u104 104) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨Z87,Z4508,Z87,Z87⟩,⟨(R Z1151 u24 24),Z5163,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),(R (R Z6467 u92 92) u104 104),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨Z3397,(R Z7576 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R Z298 u86 86),Z4763,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5416 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z6853 u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7842,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4914 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1787,Z5609,Z1787,Z1787⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7034 u52 52) u116 116),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3862⟩,⟨⟨(R u15 Z763 15),(R (R Z5029 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1973 u104 104),(R Z5797 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7201,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,Z4154⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4609,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5192,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z6707 u52 52) u116 116),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3460,(R (R (R Z7664 u52 52) u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z349,Z4816,Z349,Z349⟩,⟨(R Z1471 u30 30),(R Z5488 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2743 113),(R (R Z6898 u52 52) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨Z618,(R (R Z4951 u76 76) u86 86),Z618,Z618⟩,⟨Z1825,Z5663,Z1825,Z1825⟩,⟨(R u113 Z2958 113),(R Z7070 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5050 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2031,(R Z5821 u106 106),Z2031,Z2031⟩,⟨(R Z3199 u30 30),(R Z7272 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4280 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z5100,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z2130 u106 106),Z5856,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7374 u52 52) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5360 u86 86),Z1290,Z1290⟩,⟨(R u113 Z2527 113),(R Z6752 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,(R (R Z7756 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z437 65),(R Z4869 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5551,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2800,Z6965,Z2800,Z2800⟩,Z3733⟩,⟨⟨(R u94 Z703 94),(R Z4981 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1911,Z5758,Z1911,Z1911⟩,⟨(R Z3014 u106 106),Z7131,(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4436,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z5149,Z1075,Z1075⟩,⟨(R u108 Z2217 108),Z6095,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3324,Z7452,Z3324,Z3324⟩⟩,⟨⟨Z270,(R (R Z4744 u76 76) u106 106),Z270,Z270⟩,⟨(R Z1338 u92 92),(R Z5392 u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u49 Z2548 49),(R Z6819 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,(R Z7802 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z482,Z4892,Z482,Z482⟩,⟨Z1736,Z5574,Z1736,Z1736⟩,⟨(R u127 Z2846 127),Z7008,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩,⟨⟨(R u15 Z734 15),(R Z5015 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1940,Z5778,Z1940,Z1940⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4562 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),Z5169,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2319 u46 46),Z6563,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3432,Z7622,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z309 15),(R Z4785 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1397,Z5433,Z1397,Z1397⟩,⟨(R u113 Z2636 113),(R Z6867 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u79 Z555 79),(R Z4920 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,Z5614,Z1798,Z1798⟩,⟨(R u49 Z2920 49),Z7040,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5802,Z1989,Z1989⟩,⟨(R u63 Z3140 63),(R Z7229 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4620,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1242,(R Z5327 u86 86),Z1242,Z1242⟩,⟨(R u110 Z2383 110),Z6718,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3465,(R (R Z7672 u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z375,Z4820,Z375,Z375⟩,⟨(R u94 Z1481 94),(R Z5493 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2753,(R Z6905 u92 92),Z2753,Z2753⟩,Z3691⟩,⟨⟨(R u79 Z648 79),(R Z4957 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,Z5669,Z1848,Z1848⟩,⟨Z2976,(R Z7095 u92 92),Z2976,Z2976⟩,(R Z3986 u86 86)⟩,⟨⟨Z917,(R Z5073 u86 86),Z917,Z917⟩,⟨Z2037,Z5827,Z2037,Z2037⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z7280 u52 52) u116 116),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,(R Z4296 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4312 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z960,(R Z5079 u86 86),Z960,Z960⟩,⟨Z2049,(R Z5838 u106 106),Z2049,Z2049⟩,⟨(R u94 Z3212 94),(R Z7295 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z190 u84 84),Z4644,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1264,(R Z5335 u86 86),Z1264,Z1264⟩,⟨(R u110 Z2394 110),Z6730,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3495,(R Z7687 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u88 Z382 88),Z4839,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1499 u95 95),(R Z5514 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2769,Z6915,Z2769,Z2769⟩,Z3704⟩,⟨⟨(R u79 Z660 79),(R Z4965 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨Z2989,Z7105,Z2989,Z2989⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5109,Z1023,Z1023⟩,⟨Z2144,Z5872,Z2144,Z2144⟩,⟨(R u63 Z3247 63),(R (R Z7396 u52 52) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4704,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R Z5377 u86 86),Z1298,Z1298⟩,⟨(R u113 Z2532 113),(R Z6767 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,Z7768,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z449 65),(R Z4876 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2805 u86 86),(R (R (R Z6979 u52 52) u92 92) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3741⟩,⟨⟨(R u94 Z714 94),(R Z4989 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1922,Z5763,Z1922,Z1922⟩,⟨(R u63 Z3019 63),Z7139,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4468,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5155,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u108 Z2225 108),Z6163,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3375,(R (R Z7476 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z284,(R Z4750 u76 76),Z284,Z284⟩,⟨Z1366,(R (R Z5402 u86 86) u106 106),Z1366,Z1366⟩,⟨(R u113 Z2573 113),(R (R (R Z6826 u52 52) u92 92) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3594,(R Z7821 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4902,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),Z5580,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2855,Z7015,Z2855,Z2855⟩,Z3847⟩,⟨⟨(R u15 Z741 15),(R Z5021 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1956,Z5787,Z1956,Z1956⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7185 u52 52) u116 116),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4584,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5177 u106 106),Z1167,Z1167⟩,⟨(R u110 Z2330 110),Z6623,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3439,(R Z7646 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z334 79),(R Z4793 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1409 20),Z5464,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2719 49),(R (R Z6882 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩,⟨⟨Z579,(R (R Z4942 u76 76) u86 86),Z579,Z579⟩,⟨Z1813,Z5619,Z1813,Z1813⟩,⟨(R u113 Z2943 113),Z7052,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3877⟩,⟨⟨Z864,(R (R Z5041 u76 76) u106 106),Z864,Z864⟩,⟨Z2019,Z5810,Z2019,Z2019⟩,⟨(R u127 Z3164 127),(R Z7237 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5083 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,(R Z5844 u106 106),Z2084,Z2084⟩,⟨(R u110 (R u94 Z3222 94) 110),(R (R (R Z7340 u52 52) u92 92) u116 116),(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨Z194,(R Z4661 u106 106),Z194,Z194⟩,⟨Z1274,(R Z5342 u86 86),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6738,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3510,Z7742,Z3510,Z3510⟩⟩,⟨⟨Z406,Z4860,Z406,Z406⟩,⟨(R u94 Z1532 94),Z5542,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2781,(R Z6934 u92 92),Z2781,Z2781⟩,Z3710⟩,⟨⟨Z682,(R Z4970 u76 76),Z682,Z682⟩,⟨Z1894,Z5700,Z1894,Z1894⟩,⟨Z2995,(R Z7112 u92 92),Z2995,Z2995⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4396 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5118,Z1038,Z1038⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6019 u52 52) u116 116),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z7424 u92 92),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨Z247,Z4732,Z247,Z247⟩,⟨Z1308,(R Z5382 u86 86),Z1308,Z1308⟩,⟨(R u113 Z2536 113),Z6785,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,(R (R Z7784 u52 52) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z460,(R Z4883 u106 106),Z460,Z460⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5564,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6994 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u15 Z726 15),(R (R Z4995 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,(R Z5768 u106 106),Z1927,Z1927⟩,⟨(R u63 Z3037 63),Z7146,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4488 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z6339 u52 52) u116 116),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3393,Z7488,Z3393,Z3393⟩⟩,⟨⟨Z295,Z4759,Z295,Z295⟩,⟨Z1387,(R Z5409 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2577 113),Z6842,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3632,(R Z7832 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4911 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7021 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3859⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5026 u76 76),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u110 Z1967 110),Z5794,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R (R Z3096 u44 44) u52 52),Z7193,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4596 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5182,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2340,Z6667,Z2340,Z2340⟩,⟨Z3455,(R (R (R Z7657 u52 52) u92 92) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z343 79),(R Z4798 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1468 u30 30),(R Z5474 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2733 113),Z6891,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩,⟨⟨(R Z589 u44 44),(R (R Z4947 u76 76) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1818,(R Z5635 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2953 113),(R (R Z7065 u52 52) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩,⟨⟨Z889,(R Z5046 u76 76),Z889,Z889⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5817 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3182,Z7263,Z3182,Z3182⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4342 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z5092,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2109,(R Z5852 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3234 63),(R (R Z7359 u52 52) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4672 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5353 u86 86),Z1286,Z1286⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,(R (R (R Z7751 u52 52) u104 104) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z423 1),Z4866,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5548,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2791,(R (R Z6943 u52 52) u116 116),Z2791,Z2791⟩,Z3721⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4976 u76 76),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1901,(R Z5754 u106 106),Z1901,Z1901⟩,⟨Z3006,Z7128,Z3006,Z3006⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R Z5131 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2211 u44 44),Z6071,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3317,(R Z7433 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z263,(R Z4739 u76 76),Z263,Z263⟩,⟨(R u94 Z1331 94),(R Z5388 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2541,(R Z6806 u92 92),Z2541,Z2541⟩,⟨Z3574,(R Z7797 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z473,(R Z4888 u106 106),Z473,Z473⟩,⟨Z1733,(R Z5570 u106 106),Z1733,Z1733⟩,⟨(R u127 Z2837 127),Z7000,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩,⟨⟨(R u15 Z731 15),(R Z5012 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R Z5773 u106 106),Z1934,Z1934⟩,⟨(R u127 Z3051 127),(R Z7156 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨(R Z1153 u24 24),Z5164,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,Z6535,Z2295,Z2295⟩,⟨Z3399,(R (R Z7594 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z299 u86 86),Z4765,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5417 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z6860 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R Z7852 u52 52) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z531 15),(R Z4915 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z5610 u106 106),Z1788,Z1788⟩,⟨(R u88 Z2889 88),(R (R Z7035 u52 52) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5799 u106 106),Z1977,Z1977⟩,⟨Z3124,(R Z7215 u92 92),Z3124,Z3124⟩,Z4156⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4612,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,(R Z5317 u86 86),Z1235,Z1235⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6713,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3462,(R Z7665 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨(R u94 Z1478 94),(R Z5489 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3683⟩,⟨⟨(R u15 Z621 15),(R Z4952 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1831,Z5664,Z1831,Z1831⟩,⟨Z2961,(R (R Z7079 u52 52) u116 116),Z2961,Z2961⟩,Z3886⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5054 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2033,(R Z5822 u106 106),Z2033,Z2033⟩,⟨(R (R Z3200 u30 30) u46 46),(R (R (R Z7275 u52 52) u104 104) u116 116),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z5105,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R Z2131 u106 106),Z5861,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3239 63),(R (R (R Z7380 u52 52) u104 104) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4692,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R Z5361 u86 86),Z1291,Z1291⟩,⟨(R u113 Z2528 113),(R Z6757 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3533,Z7757,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z440 65),Z4871,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5552 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2801 u86 86),(R (R Z6968 u52 52) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3735⟩,⟨⟨(R u110 Z704 110),(R Z4982 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1912,Z5759,Z1912,Z1912⟩,⟨(R Z3015 u106 106),(R (R Z7134 u52 52) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5150 u106 106),Z1082,Z1082⟩,⟨(R u108 Z2218 108),Z6131,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3325,(R (R Z7458 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z272,(R Z4745 u76 76),Z272,Z272⟩,⟨Z1341,(R Z5395 u86 86),Z1341,Z1341⟩,⟨(R u49 Z2549 49),(R Z6820 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,Z7807,Z3579,Z3579⟩⟩,⟨⟨Z483,Z4893,Z483,Z483⟩,⟨Z1737,Z5575,Z1737,Z1737⟩,⟨(R u127 Z2847 127),(R Z7009 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩,⟨⟨(R u15 Z735 15),(R Z5016 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,Z5780,Z1943,Z1943⟩,⟨(R u127 Z3062 127),(R (R Z7170 u52 52) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4564 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),Z5170,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 Z2326 110),Z6579,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3433,(R (R Z7630 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z314 15),(R Z4789 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1402 20),Z5434,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2645 u116 116),(R (R Z6871 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3647⟩,⟨⟨(R u79 Z556 79),(R (R Z4937 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,Z5615,Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7041 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,Z5805,Z2001,Z2001⟩,⟨(R u127 Z3151 127),(R Z7230 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4172⟩⟩,⟨⟨⟨Z174,(R Z4624 u106 106),Z174,Z174⟩,⟨Z1256,(R Z5330 u86 86),Z1256,Z1256⟩,⟨(R u110 Z2384 110),Z6721,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3467,(R (R (R Z7675 u52 52) u92 92) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z376 u24 24),Z4821,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1482 94),Z5494,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2755,Z6907,Z2755,Z2755⟩,Z3694⟩,⟨⟨(R u79 Z656 79),(R (R Z4959 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 Z1853 108),Z5671,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2977,Z7097,Z2977,Z2977⟩,(R Z3988 u86 86)⟩,⟨⟨(R u20 Z922 20),(R Z5074 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2040,Z5830,Z2040,Z2040⟩,⟨Z3208,Z7282,Z3208,Z3208⟩,(R Z4302 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4314,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z5080 u86 86),Z961,Z961⟩,⟨(R Z2051 u48 48),(R Z5840 u106 106),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u110 (R u94 Z3213 94) 110),(R (R Z7304 u52 52) u116 116),(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4648,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1265,(R Z5337 u86 86),Z1265,Z1265⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6731,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3496,(R (R Z7738 u52 52) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u88 Z385 88),(R Z4842 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5516,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2773,Z6916,Z2773,Z2773⟩,Z3706⟩,⟨⟨Z669,(R Z4966 u76 76),Z669,Z669⟩,⟨Z1880,(R Z5690 u106 106),Z1880,Z1880⟩,⟨Z2990,Z7106,Z2990,Z2990⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5110,Z1025,Z1025⟩,⟨Z2145,Z5991,Z2145,Z2145⟩,⟨(R u127 Z3253 127),(R Z7411 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1302,(R Z5379 u86 86),Z1302,Z1302⟩,⟨(R u113 Z2533 113),(R Z6772 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3540,Z7775,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z450 65),Z4880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5558,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z6980 u92 92),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u110 Z715 110),(R Z4990 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1923,Z5765,Z1923,Z1923⟩,⟨(R u63 Z3023 63),(R (R Z7142 u52 52) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5156,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2235,(R Z6207 u104 104),Z2235,Z2235⟩,⟨Z3378,Z7478,Z3378,Z3378⟩⟩,⟨⟨Z286,(R Z4752 u86 86),Z286,Z286⟩,⟨Z1381,(R Z5403 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2574 113),(R Z6827 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3595,(R Z7822 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4903,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1761,Z5584,Z1761,Z1761⟩,⟨Z2859,(R Z7016 u104 104),Z2859,Z2859⟩,Z3848⟩,⟨⟨(R u79 Z747 79),(R (R Z5022 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R Z3093 u52 52),Z7189,(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4586,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,Z5178,Z1171,Z1171⟩,⟨(R u110 Z2331 110),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3451,(R (R (R Z7649 u52 52) u92 92) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z335 79),(R Z4794 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1410,(R Z5466 u106 106),Z1410,Z1410⟩,⟨(R u113 Z2727 113),Z6884,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨Z586,(R (R Z4943 u76 76) u86 86),Z586,Z586⟩,⟨Z1814,Z5622,Z1814,Z1814⟩,⟨(R u113 Z2946 113),(R Z7056 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩,⟨⟨(R u20 Z875 20),(R Z5042 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2022,Z5814,Z2022,Z2022⟩,⟨(R u127 Z3166 127),(R (R Z7254 u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5085 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2104,(R Z5845 u106 106),Z2104,Z2104⟩,⟨(R u110 (R u94 Z3223 94) 110),(R Z7341 u92 92),(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4663 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1282,(R Z5343 u86 86),Z1282,Z1282⟩,⟨(R u49 Z2514 49),Z6742,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3512,(R (R Z7745 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z414 1),(R Z4861 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1533 94),Z5543,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2782,Z6936,Z2782,Z2782⟩,Z3716⟩,⟨⟨(R Z692 u30 30),(R Z4971 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨Z2998,(R (R (R Z7115 u52 52) u92 92) u116 116),Z2998,Z2998⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4400,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5122,Z1046,Z1046⟩,⟨(R (R Z2158 u44 44) u46 46),Z6031,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 Z3265 63),(R (R Z7427 u92 92) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z250,(R Z4733 u76 76),Z250,Z250⟩,⟨(R u94 Z1319 94),(R (R Z5383 u86 86) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u113 Z2537 113),(R Z6786 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,Z7786,Z3560,Z3560⟩⟩,⟨⟨Z462,(R Z4884 u106 106),Z462,Z462⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6995,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨(R u15 Z727 15),(R Z4999 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R Z5769 u106 106),Z1928,Z1928⟩,⟨(R u127 Z3045 127),Z7151,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4504,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨(R u108 Z2276 108),(R (R Z6439 u52 52) u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3394,(R (R Z7571 u92 92) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R Z296 u86 86),(R Z4761 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5410 u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2593 u116 116),(R (R Z6845 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3633,(R (R Z7840 u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z512,(R Z4912 u76 76),Z512,Z512⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨(R Z2883 u24 24),(R (R Z7024 u52 52) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3860⟩,⟨⟨(R u15 Z759 15),(R Z5027 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z1968 110),Z5795,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7195 u104 104),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,Z4140⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨(R u88 Z1218 88),Z5185,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,Z6669,Z2341,Z2341⟩,⟨Z3456,(R Z7658 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z344 79),Z4803,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1469 u30 30),Z5479,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2738 113),(R Z6894 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3677⟩,⟨⟨(R Z590 u44 44),(R (R Z4949 u76 76) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1819,(R Z5636 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2955 113),Z7067,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩,⟨⟨Z910,(R Z5048 u76 76),Z910,Z910⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5818 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3188,(R (R Z7269 u52 52) u116 116),Z3188,Z3188⟩,(R Z4277 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4343 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z978 20),Z5093,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2121,Z5854,Z2121,Z2121⟩,⟨(R u63 Z3235 63),Z7361,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4676,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z5354 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2525 113),Z6749,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3528,(R Z7752 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z426 1),Z4867,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5549,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2793,Z6945,Z2793,Z2793⟩,Z3722⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4977 u76 76),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1905,Z5755,Z1905,Z1905⟩,⟨(R Z3012 u106 106),Z7129,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),Z5136,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),Z6079,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R (R Z7450 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z267,(R Z4741 u76 76),Z267,Z267⟩,⟨(R u94 Z1332 94),(R (R Z5390 u86 86) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u49 Z2546 49),(R (R Z6815 u52 52) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R (R (R Z7800 u52 52) u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z475,Z4889,Z475,Z475⟩,⟨Z1734,(R Z5571 u106 106),Z1734,Z1734⟩,⟨(R u127 Z2840 127),(R (R Z7006 u52 52) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3827⟩,⟨⟨(R u15 Z732 15),(R Z5013 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1936,Z5774,Z1936,Z1936⟩,⟨(R u127 Z3056 127),(R Z7157 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4556,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),(R Z5165 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2316 u46 46),Z6539,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3418,(R (R Z7602 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z300,Z4766,Z300,Z300⟩,⟨(R Z1393 u95 95),(R Z5424 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2634 113),(R Z6863 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u79 Z550 79),(R Z4918 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,Z5611,Z1796,Z1796⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z7036,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R Z5800 u106 106),Z1978,Z1978⟩,⟨(R u63 Z3127 63),Z7225,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4160⟩⟩,⟨⟨⟨Z159,Z4614,Z159,Z159⟩,⟨Z1236,(R Z5318 u86 86),Z1236,Z1236⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6714,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3463,(R (R (R (R Z7670 u52 52) u92 92) u104 104) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z366,Z4818,Z366,Z366⟩,⟨(R u94 Z1479 94),(R Z5491 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨(R u15 Z622 15),(R Z4954 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1840 u44 44),(R Z5665 u106 106),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2965,Z7080,Z2965,Z2965⟩,(R Z3911 u86 86)⟩,⟨⟨(R Z914 u84 84),(R Z5055 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2034,Z5823,Z2034,Z2034⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7276 u104 104),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),Z5106,(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R Z2133 u106 106),Z5862,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7385 u52 52) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4698,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R Z5373 u86 86),Z1292,Z1292⟩,⟨(R u113 Z2529 113),(R (R Z6761 u52 52) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3534,Z7758,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z441 65),Z4873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5553,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2802 u86 86),(R Z6972 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3737⟩,⟨⟨(R u94 Z705 94),(R (R Z4984 u76 76) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1918,Z5760,Z1918,Z1918⟩,⟨(R Z3016 u106 106),Z7135,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4442 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,Z5151,Z1083,Z1083⟩,⟨(R u108 Z2219 108),Z6139,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,Z7459,Z3326,Z3326⟩⟩,⟨⟨Z273,(R Z4746 u76 76),Z273,Z273⟩,⟨Z1343,(R (R Z5397 u86 86) u106 106),Z1343,Z1343⟩,⟨(R u49 Z2550 49),(R Z6821 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R (R Z7815 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z484,Z4895,Z484,Z484⟩,⟨Z1754,Z5576,Z1754,Z1754⟩,⟨(R u127 Z2849 127),Z7010,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3831⟩,⟨⟨(R u15 Z737 15),(R Z5018 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1948 u46 46),Z5781,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u127 Z3063 127),(R (R Z7171 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R Z5173 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 Z2327 110),(R (R Z6591 u52 52) u116 116),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3434,(R (R Z7631 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z320 15),(R Z4790 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1403 20),(R Z5436 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2701 49),Z6872,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3649⟩,⟨⟨(R u79 Z557 79),(R (R Z4938 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z5616,Z1808,Z1808⟩,⟨(R u49 Z2929 49),(R Z7046 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,Z5806,Z2002,Z2002⟩,⟨(R u127 Z3153 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4180⟩⟩,⟨⟨⟨Z180,Z4628,Z180,Z180⟩,⟨Z1259,(R Z5331 u86 86),Z1259,Z1259⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z6724 u104 104),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3488,(R Z7677 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z377 u24 24),Z4823,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1483 94),Z5506,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2764,Z6908,Z2764,Z2764⟩,Z3697⟩,⟨⟨(R u79 Z657 79),(R Z4960 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z1859 108),(R Z5673 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2978,(R Z7100 u104 104),Z2978,Z2978⟩,Z3990⟩,⟨⟨(R u20 Z924 20),(R Z5075 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2042,Z5831,Z2042,Z2042⟩,⟨(R u110 Z3209 110),(R (R Z7290 u52 52) u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩,(R Z4304 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27794 ok27794)
