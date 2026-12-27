import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s34488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 6936741474914936373286) (lf 57349)) (node (lf 30239724216359) (lf 1008885487811330064) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628107) (lf 9298167937122211463254) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 115461539594322) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 963859940119330832) (lf 846774592386596914) (lf 5033271307)) (node (lf 1581201) (lf 9298140883638609985564) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 909804096918732812) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238713) (lf 6789203534629336137736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371454885892) (lf 131952334995508) (lf 909830484728037436) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 1080959575597416494) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 91265841168422) (lf 6241820701) (lf 6241820701)) (node (lf 2056415) (lf 6936741460621285212172) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638229) (lf 1135024766928781398) (lf 1098999263142838360) (lf 103914654638229)) (node (lf 12953559225) (lf 8265105217603160948794) (lf 12953559225) (lf 12953559225)) (node (lf 134155989721284) (lf 105015977639996) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424553) (lf 6567806583544469602324) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3211625) (lf 7231970444888118886438) (lf 1204363)) (node (lf 8486322024707295297670) (lf 864776894657396764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 134155384815704) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 864776894858919964) (lf 1044932977333436466) (lf 86321394720907)) (node (lf 1089973376620322978) (lf 100061195714600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 1099000914021089292) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 9003056046445689634876) (lf 14429905047)) (node (lf 138001394393267) (lf 1008911876090232884) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1004413778987139114) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 7231970430594467725324) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 6862891436130552741904) (lf 778273) (lf 778273)) (node (lf 15369543813) (lf 8855401031261475225664) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 945863686705791044) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 7231952420594004721684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 1098969576328855590) (lf 10000343173)) (node (lf 1342130966965346314) (lf 1116978477548339228) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 925713) (lf 909832137216704520) (lf 925713) (lf 925713)) (node (lf 138555110105330) (lf 134155384815724) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706443) (lf 10939433000) (lf 882806689282687032) (lf 13892706443)) (node (lf 64325524299797) (lf 1135012667535654952) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 909801898767892488) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378251) (lf 1008911880586788928) (lf 990899676335767620) (lf 1946378251)) (node (lf 68723570860061) (lf 138546787287092) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 105015306551346) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7453376395475658784780) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 1134986279256391696) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 1098986069003329604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473729) (lf 9002857866071852417044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 8560136020396645777450) (lf 13355835527)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 860268902083624972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1008901984982138926) (lf 101162318233656) (lf 10134659219)) (node (lf 135802102669479) (lf 1135024762163740712) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1099000914557960212) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 7231790286609372577804) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 117660831105108) (lf 8560235117180634153034) (lf 1286173)) (node (lf 1135012671898730652) (lf 9150449851752004452406) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 105015709204536) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 1098955282677694476) (lf 3227925) (lf 3227925))) (node (node (lf 1319057) (lf 9297996761853464100880) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 1135024762163740756) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991)) (node (lf 3293521) (lf 945837291514511380) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 8117369124431514189862) (lf 155655)) (node (lf 56628540203047) (lf 8265105194513416765456) (lf 56628540203047) (lf 56628540203047)) (node (lf 892997) (lf 8855446081551400173658) (lf 892997) (lf 892997)) (node (lf 1990771) (lf 1098993765584724050) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 1008895936393117712) (lf 7453367409167124955186) (lf 10403029131)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 76972190007308) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933496) (lf 8117369107938839773192) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85771907383428) (lf 138551552344116) (lf 945859281747066940) (lf 85771907383428)) (node (lf 136902151184567) (lf 864791188308672564) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 1044940128051331110) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 7231925394598193938444) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 1135026965952036954) (lf 1044956067077619804) (lf 103914386137229)) (node (lf 17248559289) (lf 927847081992372288) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 1044938474623066172) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 9002776801278559600660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3195245) (lf 8560136018197622521894) (lf 1597587)) (node (lf 31338833174537) (lf 1008892084880736284) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 860280996443275272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306159701) (lf 120953527591004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940485) (lf 1008892084880957468) (lf 7305757431078695960632) (lf 9731940485)) (node (lf 3825639475) (lf 1116992771199516712) (lf 3825639475) (lf 3825639475)) (node (lf 53332287348821) (lf 1004396185324437524) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250171) (lf 7748479262460251439112) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747849) (lf 107214866645050) (lf 891820485607211076) (lf 10805747849)) (node (lf 138001260109979) (lf 113255335444532) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 860288695843356722) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8117414146134136815628) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 8264843985735028801552) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 9150593972437638709312) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 107758515585092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 8117396136133673811988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 9003056034351061729318) (lf 13221666949)) (node (lf 12550758539) (lf 7084387479601361141788) (lf 12550758539) (lf 12550758539)) (node (lf 50033618231379) (lf 1004418174752014344) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 123156241842216) (lf 891813888537444408) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1008919572671741992) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 105013293285396) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 74774039166984) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644171) (lf 1080969471201927232) (lf 8560280149878373056580) (lf 3959644171)) (node (lf 68723570810909) (lf 1135024762163740724) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 97863783407666) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 909804096448970764) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 864770297587728400) (lf 1826959) (lf 1826959)) (node (lf 15637979273) (lf 9150566958536455831630) (lf 15637979273) (lf 15637979273)) (node (lf 7181262891) (lf 122608834773062) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 8117450179329202356244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 734172510832263184) (lf 882798992701292586) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 9150512887853136592924) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1004393985764278284) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 8559955857719852957704) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 9003002001051137835064) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1117015860944044072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 860288695038050342) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 8117234002149041668108) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 123158389325908) (lf 111057922883658) (lf 51131384569877)) (node (lf 516151) (lf 8265123229802647207990) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 101162318291000) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212802) (lf 1135026961187029076) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1044957722653294666) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 990873288056700948) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 6936804525309719674918) (lf 1138821)) (node (lf 10847144912193109417990) (lf 8265123208911926280208) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 892941) (lf 9298240000213807661152) (lf 892941) (lf 892941)) (node (lf 111830139851395719213236274) (lf 127556167467096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 63225878437907) (lf 113254932578344) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 6936804508817045258248) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237139) (lf 100066497560630) (lf 990895278289256508) (lf 1237139)) (node (lf 1531963) (lf 102260219002932) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 91266713640998) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 9002812825677532119052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6936696433977169445004) (lf 1117015865977405536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 9298086860234290741312) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1098983325056270396) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 7305712375291212873748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 73733) (lf 3457393) (lf 882796792335859750) (lf 73733)) (node (lf 7046897705) (lf 783712102706954268) (lf 7046897705) (lf 7046897705)) (node (lf 794703) (lf 860290892048072712) (lf 794703) (lf 794703)) (node (lf 68727329169461) (lf 127556167499880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 8560136028093227171896) (lf 1171471)) (node (lf 3557187605) (lf 1008908577555300392) (lf 3557187605) (lf 3557187605)) (node (lf 12691900407449987498068) (lf 846758100181942292) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732084845) (lf 846751503984590856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302433935496) (lf 1116994973108994106) (lf 8117477227315245695044) (lf 828750302433935496)) (node (lf 9224227824150619963546) (lf 1080977167783411764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 1004406082942500914) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 7305793435686459179020) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 837748699420753936) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 963883575726997582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028456) (lf 1004423676336767044) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473723) (lf 7231970434992514236436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 9002812842170206535722) (lf 4764803079)) (node (lf 129205167055019) (lf 8264979100320919928860) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 1044940126038065160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 630578720528236552) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 138549404860456) (lf 909828287046959160) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 123151745450024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 1004423673115541524) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 9003001974662858768392) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 113262784577614) (lf 9003056050843736145988) (lf 12550643867)) (node (lf 139101174472891) (lf 1080987063388209204) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 860290895269298232) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002920912068589207564) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 1008885487811067920) (lf 6509830173) (lf 6509830173)) (node (lf 127556637982856) (lf 9298167932724164952142) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 108864469827654) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 7748524305053594992660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292462395396) (lf 107212047810576) (lf 7231952437086679138354) (lf 1188972292462395396)) (node (lf 16040452263) (lf 1008892084881096732) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 1004400582834143244) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 6789149491433807593480) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 105564055535668) (lf 7453367414664683094076) (lf 14161436819)) (node (lf 1515577) (lf 1135043453861691432) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 882810541465698342) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 6567788564747913576460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 138551552344148) (lf 1098989367538319434) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 8265006138411358617658) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 882810542942093372) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 6789149498030877360148) (lf 3490079) (lf 3490079))) (node (node (lf 3557105669) (lf 927820693713305616) (lf 3557105669) (lf 3557105669)) (node (lf 8634058124478159274122) (lf 1135039055815114836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1098989367538212938) (lf 16040911055) (lf 16040911055)) (node (lf 3424597) (lf 8560280123490093989908) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 8117396146029278461990) (lf 1138823)) (node (lf 819750800901554310) (lf 9150666003643397701648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315628045) (lf 107764958093380) (lf 7315628045) (lf 7315628045)) (node (lf 16443662515) (lf 7248535640) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 89620667072540) (lf 1044932977064869938) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 131948911951912) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 76973062479884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 828737104132898824) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 8560280145480326545468) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 1116994970222805044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553499295900) (lf 882810541734133802) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067553) (lf 8117396131735627300876) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1080969471202066496) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1004411581708681284) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 8560090972305744085012) (lf 3326259) (lf 3326259)))) (node (node (node (lf 172037) (lf 3178869) (lf 945847187119161382) (lf 172037)) (node (lf 32438747488267) (lf 85767544537116) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510206993) (lf 882780300131205128) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028083) (lf 1099005860212703327) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 100066497314856) (lf 7748515317645549535288) (lf 9731956875)) (node (lf 3825639445) (lf 105558753935400) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248956297300) (lf 1004410478975811604) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 114852675792889672658419772) (lf 882780299661443080) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101165808402568) (lf 927848738507571264) (lf 945863679793578052) (lf 101165808402568)) (node (lf 35738222026781) (lf 119852807913524) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 891817741525762098) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 8117450174931155845132) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 963849490866176016) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 1117005965339295822) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 107764958199876) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 846758099712180244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 1548429) (lf 864776895999770652) (lf 1548429) (lf 1548429)) (node (lf 133605092909203) (lf 122604674187272) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 9002641686692668473352) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 864786796906020910) (lf 945857084065988664) (lf 1204243)) (node (lf 101717107957927) (lf 981902372551442472) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 81371108990996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 6124985642184786214924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 9002956972751445442630) (lf 12550627467)) (node (lf 12953559197) (lf 1135039055815114804) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1004410481391730744) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 9002956940865608237068) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 819734302656217104) (lf 1319069) (lf 1319069)) (node (lf 6107553867) (lf 981902372551442516) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1099000917913403462) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 909808494495481876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122437) (lf 878307490117713936) (lf 828760195219259442) (lf 1122437)) (node (lf 8781505959233624260750) (lf 8043744272225569259548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 882782499154460684) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 8560036922513145774088) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931262867980292) (lf 117660831105076) (lf 8560172059089269456956) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 95663149187118) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 1004413778718703654) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 747674509863337996) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 1080981571400237142) (lf 9003002015344788996178) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 8855364999165921312826) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827461) (lf 909830485197799484) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 8117315071340380995604) (lf 3260709) (lf 3260709))) (node (node (lf 160535408869380) (lf 9150512881256066826256) (lf 160535408869380) (lf 160535408869380)) (node (lf 614413) (lf 9150566962934502342742) (lf 614413) (lf 614413)) (node (lf 1974385) (lf 122609640079442) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 9003056024455457079316) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8560054953404329705510) (lf 90117)) (node (lf 25841275035655) (lf 1080943082922999824) (lf 25841275035655) (lf 25841275035655)) (node (lf 6241738765) (lf 9150666042126304673878) (lf 6241738765) (lf 6241738765)) (node (lf 16175194345) (lf 115455969452114) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885804043) (lf 963877532305375248) (lf 8117414167024857743410) (lf 2885804043)) (node (lf 1974465) (lf 8855446047466539712540) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 945860934504169484) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185273) (lf 6936777487219280986120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645553156100) (lf 136347495456820) (lf 8117477222917199183932) (lf 10182981059645553156100)) (node (lf 66524279119913) (lf 8265105211006091182126) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 122606687289382) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 8560054939110678544396) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 1008926176385433690) (lf 127550597431384) (lf 121506840682645)) (node (lf 141300197728441) (lf 8855446063959214129210) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 103360469073980) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 6936741465019331723284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3260777) (lf 7748479278952925855782) (lf 1335435)) (node (lf 3825541159) (lf 927827290380107804) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717199) (lf 1004384089891045384) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 1044956066809110620) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940491) (lf 89620667334684) (lf 9003056040948131495986) (lf 9731940491)) (node (lf 1089971177395601554) (lf 963870381587218472) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 860278798225293332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 7231970428395444469768) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659209) (lf 864793393975787578) (lf 1098981670956924988) (lf 10134659209)) (node (lf 138001394393243) (lf 1080969471201902644) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 105014769680426) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7453331359479384997900) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 7084252365015470014480) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 8265123235300205346880) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243881) (lf 945863680263340100) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424567) (lf 7453313349478921994260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 8560280133385698639910) (lf 13221568645)) (node (lf 12550791339) (lf 1134992876326256668) (lf 12550791339) (lf 12550791339)) (node (lf 7584096273) (lf 909801897895477256) (lf 7584096273) (lf 7584096273)) (node (lf 136355885498596) (lf 5460866824533992112136) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745222791) (lf 117658683621416) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 7852171285) (lf 113255335444520) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357895706) (lf 945860935041040404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 8117513223126915891208) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 1008911876090257472) (lf 1044942872669519940) (lf 3959660571)) (node (lf 35738221977629) (lf 1008923970718318644) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 122607492595762) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 783705505637187600) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 9150548944137946316878) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 1099000917779185732) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7453367392674450538516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 9002857878166480322602) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 927827290783072284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 666609717040283660) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 7748299118475156291592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 1008913530592428078) (lf 1098979471933505592) (lf 10403094675)) (node (lf 100617327796375) (lf 1008926169741606952) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 860280998456541222) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 7453151215494289850380) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 119857706909780) (lf 945866979670638666) (lf 15944730714125)) (node (lf 1564735) (lf 1008906378532257846) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 122607895248952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 8560280119092047478796) (lf 3277077) (lf 3277077))) (node (node (lf 1581217) (lf 7600923328666862616592) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 1008926169741606996) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119)) (node (lf 3342673) (lf 8117513229723985657876) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8560090982201348735014) (lf 548883)) (node (lf 10847144912193109426215) (lf 8855401004873196158992) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 565261) (lf 9150593986731289870426) (lf 565261) (lf 565261)) (node (lf 7852679251) (lf 1099000918718709842) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 882803389405626418) (lf 11476770955)) (node (lf 32439284441139) (lf 100059182432296) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 122604942458892) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315186360) (lf 8560090965708674318344) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 837769597188259894) (lf 8117513251714218213436) (lf 1237015)) (node (lf 16711622839) (lf 100061195714612) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 1044926379995160614) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 7453286323483111211020) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 1080987066810892384) (lf 9003056064037875679324) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 8265069192104676802624) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 105015977803836) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 6789203541226405904404) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 846767996659007526) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1080949679992406044) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 860285394489851912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 122610311331932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 1008913529384468508) (lf 7748479288848530505784) (lf 10537279629)) (node (lf 31339638579221) (lf 864793387331960872) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 860285395295158292) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 846751502642413576) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 1008908582051905594) (lf 9002902928456405270596) (lf 12416458901)) (node (lf 7010609527555859234970) (lf 963883575726948404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 8560136003903971360780) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 8855139796094808195088) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 9298167925027583557696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 122608700555332) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 8560117993903508357140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3506553) (lf 1098969576329019430) (lf 882786900221427845)) (node (lf 15772115115) (lf 7600896313666168111132) (lf 15772115115) (lf 15772115115)) (node (lf 63227757764691) (lf 74773166751752) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 6936606350433440595976) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 123158389325864) (lf 909828285704781880) (lf 1187857)) (node (lf 30239992635415) (lf 1080977167783411752) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 81370236518420) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 1098953083654438920) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 1080971125838446656) (lf 990899677409542212) (lf 6107389979)) (node (lf 11658900736126696718364) (lf 1008926169741606964) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925349) (lf 122607492759602) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 8117477196528920117260) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 927820693310439440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15570878660) (lf 9298140911126400680014) (lf 15570878660) (lf 15570878660)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 89619861667856) (lf 8560280135584721895466) (lf 1122313)) (node (lf 11745452175) (lf 9298086840443081441308) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 860280996711710732) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 666607518889443336) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 100066497314868) (lf 1044936275868319800) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1135030259721961512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1004403883113906214) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 8559955859918876213260) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 131954482479188) (lf 8560280153176907939914) (lf 51131384569869)) (node (lf 516143) (lf 864793388674187322) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 122607895412792) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 1098955282677858316) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 8855301925681393827856) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 1080987063388209236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 111063493083210) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 1044916484390453268) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7231952430489609371686) (lf 1204357)) (node (lf 100617059360903) (lf 8855446040869469945872) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628101) (lf 105013293342740) (lf 7315628101) (lf 7315628101)) (node (lf 16577896691) (lf 127550328922200) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 9002902918560800620594) (lf 11476885643)) (node (lf 11289920813158069854226) (lf 5637570600) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 1044912086343999500) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615723) (lf 7231952413996934955016) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237127) (lf 107214598209590) (lf 1044938474623008828) (lf 1237127)) (node (lf 33539064487979) (lf 963872580610506804) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 122606687453222) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 7231952416195958210572) (lf 2105473) (lf 2105473))) (node (node (lf 8117288054694580748428) (lf 1135030262339436640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 963875879145603136) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1099000917242314812) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 7453286327881157722132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8560172046994641551398) (lf 4630585349)) (node (lf 7046766601) (lf 819740897712701468) (lf 7046766601) (lf 7046766601)) (node (lf 925775) (lf 846751503112175624) (lf 925775) (lf 925775)) (node (lf 112434676557187077582389300) (lf 127550597431391) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 95668450738216) (lf 846777892263657528) (lf 3154255887)) (node (lf 7852171315) (lf 1080966172666970152) (lf 7852171315) (lf 7852171315)) (node (lf 1549291054346977364) (lf 1004406080929234964) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329366109) (lf 9002857859474782650376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970997764232) (lf 1135009371618508858) (lf 8560199085085080240196) (lf 87970997764232)) (node (lf 9224227823600260169882) (lf 1117005965339246644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668572) (lf 882810542271004722) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 7453367388276404027404) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 864770297587630096) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 981897974504915022) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803303) (lf 1044942878508122180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 7305757411287486660628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 6936804527508742930474) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1044909887320743944) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 8117197971152999383048) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 95668450787374) (lf 9002920936257845018680) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 131948912214056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1044916484390510612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975676) (lf 1044909887589253128) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 1098986069003436100) (lf 14698127515)) (node (lf 12685107357) (lf 1117015860944044084) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1004406083345154104) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 945832893468000268) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 1080943082922737680) (lf 4362346513) (lf 4362346513)) (node (lf 15570878600) (lf 9150666037728258162766) (lf 15570878600) (lf 15570878600)) (node (lf 15772246187) (lf 108858899685446) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 891794095985967124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188972292932182022) (lf 819744752043212816) (lf 828760193877082162) (lf 1188972292932182022)) (node (lf 16040452239) (lf 1080949679992766492) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 846753702135431180) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 6936723444023752441864) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7748434236364146507923) (lf 113260637044788) (lf 7748515319844572790844) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 819750793317351470) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 882796792805621798) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 981902379597906006) (lf 990907372917162066) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 8855301948771138011194) (lf 1564847) (lf 1564847)) (node (lf 893029) (lf 882808887433527356) (lf 893029) (lf 893029)) (node (lf 3178789) (lf 6936723450620822208532) (lf 3178789) (lf 3178789))) (node (node (lf 6778429481) (lf 7896134284241535614992) (lf 6778429481) (lf 6778429481)) (node (lf 614469) (lf 1135043453861691476) (lf 614469) (lf 614469)) (node (lf 16040911023) (lf 1099000918181838922) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 990873289130475540) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8560118003799113007142) (lf 1204359)) (node (lf 1035927981531652258) (lf 9298239956233342550032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 12818677855) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 14966161496) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 819744752848519196) (lf 1098976173398622258) (lf 1155085)) (node (lf 133602945163411) (lf 136347495333928) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 122604942622732) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 990895279363031100) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1135009369000722484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1004410480452206634) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8560117989505461846028) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615890572) (lf 1135043458626453624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1135012667535818816) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 909834889686761540) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 801722104780570644) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 8117513239619590307878) (lf 4630683653)) (node (lf 58827831894059) (lf 963856087936040988) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948817) (lf 1004410478170505224) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028069) (lf 1099005867393450088) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 102265520603176) (lf 882806687940509752) (lf 9731956871)) (node (lf 7852204085) (lf 1008911876090232872) (lf 7852204085) (lf 7852204085)) (node (lf 1794139) (lf 1004411578487455764) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8117450172732132589576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808386184) (lf 105564055699520) (lf 8117513256112264724548) (lf 101165808386184)) (node (lf 68723839311931) (lf 123151745450036) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 1004411580500721714) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248821441) (lf 8560172032700990390284) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 1008885487810969616) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 1135020364117213262) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 107759388057668) (lf 16175145189) (lf 16175145189)) (node (lf 3375425) (lf 8117414150532183326740) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 828755797172748330) (lf 11208302727)) (node (lf 12617859212) (lf 7896071240443822080028) (lf 12617859212) (lf 12617859212)) (node (lf 133605361344659) (lf 1098983321566609416) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 6124985639985762959368) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 95668451049518) (lf 9002956965054864048184) (lf 3422724115)) (node (lf 101717107957911) (lf 1008923970718318632) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 122605479493652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 6567707499954620760076) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 1098987168514900038) (lf 14698111115)) (node (lf 16980123837) (lf 1135043453861691444) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1004411580903374904) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 990868890010189836) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 7084387473004291375120) (lf 10805813393) (lf 10805813393)) (node (lf 7181295691) (lf 1008923970718318676) (lf 7181295691) (lf 7181295691)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 8560199058696801173524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187977) (lf 927831143100301328) (lf 9002839868166017318962) (lf 1187977)) (node (lf 1581231) (lf 8265105201110486532124) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 1004410478438940684) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456441) (lf 747672312182259720) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981046450943836164) (lf 119859854393396) (lf 882808888305942588) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 1135002771930906670) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 945860936248999974) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 8560036924712169029644) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230797) (lf 1117010366271782998) (lf 1044950569519480914) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 9298086856935755857978) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 1004413780195098684) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 8560036929110215540756) (lf 3309861) (lf 3309861))) (node (node (lf 1315106070263562244) (lf 9298086833846011674640) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 6241738821) (lf 9298140915524447191126) (lf 6241738821) (lf 6241738821)) (node (lf 62129856946281) (lf 990907373118521426) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211609) (lf 1098959680724369428) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 6789203551122010554406) (lf 155653)) (node (lf 56628003282983) (lf 1116971880478834704) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315480589) (lf 9298239994716249522262) (lf 7315480589) (lf 7315480589)) (node (lf 17248952553) (lf 122609640243282) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 981874338628845584) (lf 8560136024794692288562) (lf 5033517067)) (node (lf 1974417) (lf 9150593952646429409308) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 1004418175020449804) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315284712) (lf 7231925392399170682888) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 138549404860468) (lf 909830486070214716) (lf 10537312403)) (node (lf 66524816023593) (lf 8265123225404600696878) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 990896932522786854) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 6789203536828359393292) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 1117012567442522202) (lf 1099005860212703320) (lf 121506840682637)) (node (lf 17248559293) (lf 9298167921729048674362) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 122608163684412) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 8560054943508725055508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3309929) (lf 846767995316830246) (lf 1597579)) (node (lf 2751782921) (lf 85767544438812) (lf 2751782921) (lf 2751782921)) (node (lf 131405532684431) (lf 860278797419986952) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 1044957723861254236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 107212853379100) (lf 1098976173398786098) (lf 10537246859)) (node (lf 1089973376418857106) (lf 1008906378532012072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 1004393986301149204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 7305757404690416893960) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 927843788759089210) (lf 7453376426261984362564) (lf 12416376981)) (node (lf 102816351084699) (lf 1116998268757737524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 122606955888682) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 7748479264659274694668) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 7600761199080276983824) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 1004418178778546244) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473719) (lf 7748461254658811691028) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 9003001991155533185062) (lf 10000375941)) (node (lf 11745452171) (lf 6863008536317934354460) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890732048) (lf 1004413776705437704) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 138554908754148) (lf 6124949611188743929864) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706439) (lf 117660831105064) (lf 891813887195267128) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 963883575726948392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 9002956938666584981512) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 1008913531800387648) (lf 107759388000324) (lf 6107144219)) (node (lf 68723839311925) (lf 1080981565829988404) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 1044940128856637490) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 891789699281633292) (lf 3252619) (lf 3252619))) (node (node (lf 1826967) (lf 819734300642934800) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 9298122896727891165262) (lf 13356277897) (lf 13356277897)) (node (lf 7315742795) (lf 1004413780866187334) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 7748515297854340235284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 7453367404769078444074) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 1004384090159480844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 666607517547266056) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1080959579020197934) (lf 8560280143281303289912) (lf 12013707411)) (node (lf 135801968418983) (lf 1080983764853276712) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 860285396503117862) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 7748299120674179547148) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 119859854393428) (lf 990902974870650954) (lf 18143888187405)) (node (lf 532543) (lf 8043744286519220420662) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 990896933730746424) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 990868891083964428) (lf 3293461) (lf 3293461))) (node (node (lf 1843361) (lf 864770298930003984) (lf 1843361) (lf 1843361)) (node (lf 129206509461643) (lf 1080983764853276756) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 1044946177043005514) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 945837292856688660) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408225) (lf 801732000385220646) (lf 9518817189505810874372)) (node (lf 10847144907794660253702) (lf 9150548910053085855760) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 893021) (lf 9298167939321234718810) (lf 893021) (lf 893021)) (node (lf 7852679219) (lf 120959097602136) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 1080953530431176720) (lf 8560172053591711318066) (lf 13624254603)) (node (lf 32439284424723) (lf 102258474123304) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 990868890211549196) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410180968632) (lf 801715507710803976) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691175955) (lf 864791194952532022) (lf 8560235109484052758588) (lf 3691175955)) (node (lf 16711688377) (lf 1135007169977434164) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 1044957720237375526) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 8560090967907697573900) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 1080987068958376032) (lf 1098999263142969436) (lf 121508719730837)) (node (lf 565315) (lf 8855365002464456196160) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 103361341546556) (lf 16040927463) (lf 16040927463)) (node (lf 3440943) (lf 6936777493816350752788) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3260781) (lf 9002857875967457067046) (lf 1089541)) (node (lf 57727112241161) (lf 1134992876326158364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 1004400582565707784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 1098999268176199772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537246853) (lf 1080953531236483100) (lf 846777890921480248) (lf 10537246853)) (node (lf 4094074931) (lf 102260219002920) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769431) (lf 1004400583371014164) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 8117414143935113560072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416360585) (lf 1008913531397734458) (lf 7748542345840383574084) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 981897974504865844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 860290894866645042) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 846753703007846412) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 9150666030031676768320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 990899682979577924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391803) (lf 828743702544842772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3539321) (lf 6936777505910978658346) (lf 1105927)) (node (lf 15771984011) (lf 837755298235498524) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222141603906) (lf 122604674023432) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 131952334995496) (lf 8117477220718175928376) (lf 1140973581)) (node (lf 65424633258023) (lf 1135020364117164072) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 122605479329812) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 8560280116893024223240) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361555) (lf 1116998271643877440) (lf 9003002007648207601732) (lf 10537361555)) (node (lf 12953559227) (lf 1117012562409111604) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 1098983324385181746) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8560199054298754662412) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 79170474770448) (lf 2214830097) (lf 2214830097)) (node (lf 13289160840) (lf 8855446074954330406990) (lf 13289160840) (lf 13289160840)) (node (lf 16040943787) (lf 1044943972181205062) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 882786898073387028) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 783715955024183312) (lf 1044928579286925354) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 963856087936303132) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 860285394758287372) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024345) (lf 9002677715489687502856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013756563) (lf 100060054863924) (lf 9003056044246666379320) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1117024657037197352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 860290894061338662) (lf 8389369947) (lf 8389369947)) (node (lf 974943) (lf 666609717912698892) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 136350381572180) (lf 1044946171472969802) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 7896071256936496496698) (lf 1581247) (lf 1581247)) (node (lf 860261) (lf 1098983324787834936) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 6272640663966070390804) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 1117015860944044116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 111057922941002) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 81371108933652) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 7453313359374526644262) (lf 1335429)) (node (lf 127005875364007) (lf 9150593946049359642640) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689613) (lf 105015306608690) (lf 6241689613) (lf 6241689613)) (node (lf 16846332147) (lf 127558314950744) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 89620666974236) (lf 9002920932959310135346) (lf 13624369291)) (node (lf 11289920815357093109778) (lf 117653515960360) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215151126) (lf 1044957718492545036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 7453313342881852227592) (lf 8389615707) (lf 8389615707))) (node (node (lf 1499287) (lf 963877534855512118) (lf 103361341489212) (lf 1499287)) (node (lf 32439015923739) (lf 1008908577555300404) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 1098983323579875366) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 7453313345080875483148) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939732) (lf 1135030264486920288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 981890277923520576) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 891820491177246788) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 801722103438393364) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 882796793678037030) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 837755296490618908) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 647185) (lf 1004406080123928584) (lf 647185) (lf 647185)) (node (lf 112434528969722038816768052) (lf 127558314983528) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301739535) (lf 10939170856) (lf 9002857885863061717048) (lf 5301739535)) (node (lf 64324987412501) (lf 1135009369000722472) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248486510676) (lf 882810540257738772) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329366077) (lf 7453367386077380771848) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101165808402580) (lf 1135009369000796218) (lf 909834884116725828) (lf 101165808402580)) (node (lf 1548349) (lf 1135020364117164084) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 882803389875388466) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018049) (lf 7748515293456293724172) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 927820693310341136) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 1008919572671791182) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 1044942872669577284) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 7453331363877431509012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79187223900077411688054791) (lf 3391869) (lf 7453313361573549899818) (lf 79187223900077411688054791)) (node (lf 1548459) (lf 9150422815860589019164) (lf 1548459) (lf 1548459)) (node (lf 133605361377491) (lf 105012488142856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 8559919828922833928200) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 819750800632234030) (lf 945857082723811384) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 136347495596072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1044957719029415956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 9003056017858387312648) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 909835983628353606) (lf 12550627475)) (node (lf 16980091067) (lf 1135030259721961524) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 882810542673657912) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8560235083095773691916) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 1116971880478572560) (lf 6509830161) (lf 6509830161)) (node (lf 15570862216) (lf 9298239990318203011150) (lf 15570862216) (lf 15570862216)) (node (lf 1126030764498567338) (lf 122608834936902) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 8117459186528457113620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188972292932182020) (lf 837759150552727568) (lf 8117396152626348228658) (lf 1188972292932182020)) (node (lf 96218744414351) (lf 1116978477548601372) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 1004406080392364044) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 747672310840082440) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 13086916660) (lf 882808886963765308) (lf 1220629)) (node (lf 31339772813353) (lf 837765192095268910) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 1004410480183771174) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 6936723446222775697420) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 1008923975214694486) (lf 115455969394770) (lf 86322065875085)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1004410481660166204) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 7231871355800711905300) (lf 3195173) (lf 3195173))) (node (node (lf 160532187643908) (lf 8265069165716397735952) (lf 160532187643908) (lf 160532187643908)) (node (lf 761931) (lf 8265123247394833252438) (lf 761931) (lf 761931)) (node (lf 16040714415) (lf 115461539430482) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 9003001981259928535060) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 828753598149492774) (lf 1335431)) (node (lf 1035923583015338118) (lf 85765396955164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 630578720997998600) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 134153237332056) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957189) (lf 837759151358033948) (lf 8560280139982768406578) (lf 1140957189)) (node (lf 133603213598867) (lf 138546787024936) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1098983321835044876) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 9003002003250161090620) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 105558753935412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 1004411579963850794) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 828739304498331660) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 702640709391581200) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 8043744292016778559552) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 909834883244310596) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 9002812830075578630164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3277173) (lf 1044926379995103270) (lf 565253)) (node (lf 1342130966965370923) (lf 1008892084880834588) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 925793) (lf 891817738707189768) (lf 925793) (lf 925793)) (node (lf 1135043461982863588) (lf 134153237332076) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 105564055535656) (lf 8117450199120411656248) (lf 13892722831)) (node (lf 4094074901) (lf 1080969471201902632) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 909832138022010900) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 882780301003620360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 107215269298240) (lf 945863681135755332) (lf 1269787)) (node (lf 33539064504349) (lf 131948912214068) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1004413779524010034) (lf 843877) (lf 843877)) (node (lf 9482761497348356702400) (lf 882782500026875916) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564827) (lf 1080943082922639376) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 122608700719172) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 8560136008302017871892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 7231970447087142141994) (lf 13355786375)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 1098953083654496264) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 963865988708352046) (lf 990893079266000952) (lf 5570207763)) (node (lf 135802102669491) (lf 1080981565829988392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1098983322371915796) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 1135020366734786638) (lf 9003002008747719229510) (lf 14698373275)) (node (lf 139101174472861) (lf 864791189650931766) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 1004413779926663224) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1044912086343942156) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 837748701165731856) (lf 12953329821) (lf 12953329821)) (node (lf 58829174300683) (lf 1080981565829988436) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 111057050468426) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 909808495837659156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 89619862028304) (lf 7231970451485188653106) (lf 1138699)) (node (lf 1433745) (lf 9150548916650155622428) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 891789698409218060) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283625) (lf 9002758780282980319240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645553156114) (lf 123156241842228) (lf 9002893916859104002108) (lf 10182981059645553156114)) (node (lf 66524279136297) (lf 8265006131814288850990) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1004418176765280294) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 747674511205515276) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 1117010368419266646) (lf 1098993765584830546) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 1008908577555513402) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 945859282216828988) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 747678909252026388) (lf 3326245) (lf 3326245))) (node (node (lf 160535408967684) (lf 963849490866536464) (lf 160535408967684) (lf 160535408967684)) (node (lf 7315480645) (lf 8855446079352376918102) (lf 7315480645) (lf 7315480645)) (node (lf 7584211053) (lf 1044950569250971730) (lf 7584211053) (lf 7584211053)) (node (lf 3277145) (lf 6567806593440074252326) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 6936777503711955402790) (lf 90119)) (node (lf 30239724199943) (lf 1134986279256752144) (lf 30239724199943) (lf 30239724199943)) (node (lf 761925) (lf 9298276023513268551766) (lf 761925) (lf 761925)) (node (lf 140753663541480) (lf 1098993770618060882) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9597722763) (lf 981891930814890000) (lf 9002857882564526833714) (lf 9597722763)) (node (lf 131954281660560) (lf 9298167905236374257692) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 105012756414476) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 801715506368626696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 138546787147828) (lf 9002920938456868274236) (lf 10537312389)) (node (lf 12953526455) (lf 837769590141796404) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 1004423674323501094) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 6936777489418304241676) (lf 2023647) (lf 2023647))) (node (node (lf 121508719763613) (lf 1135026963804553306) (lf 134148204101720) (lf 121508719763613)) (node (lf 12953526433) (lf 9298239979323086733370) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 990895278490615868) (lf 7047274567) (lf 7047274567)) (node (lf 3260715) (lf 765693307761541140) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3342697) (lf 8117414160427787976742) (lf 1335443)) (node (lf 7046766631) (lf 981870486713860124) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 120959097733212) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 1008895937198424092) (lf 7231970454783723536440) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1080963973643681832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 860280997248581652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 7453331357280361742344) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376969) (lf 102265520816186) (lf 891820484265033796) (lf 12416376969)) (node (lf 138001260109995) (lf 1135012667535654964) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 846753701665669132) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 702640712344371216) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 8855446067257749012544) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 107764958036036) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 828743701202665492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 1044926380263669798) (lf 13221601413)) (node (lf 15772016811) (lf 819740899725983772) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 945860934235734024) (lf 1728595) (lf 1728595)) (node (lf 138555110105316) (lf 6567671468958578475016) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892968591) (lf 119857706909736) (lf 8117459206319666413624) (lf 13892968591)) (node (lf 1499191) (lf 981897974504865832) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 1044909887320686600) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959644179) (lf 1080969474624847936) (lf 1098986069003272260) (lf 3959644179)) (node (lf 68723839311901) (lf 1117010363385823284) (lf 68723839311901) (lf 68723839311901)) (node (lf 13060808272824844976194) (lf 1044932977064927282) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3285391) (lf 7748542315054057996300) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 837748699420852240) (lf 1564815) (lf 1564815)) (node (lf 15637995657) (lf 8265123242996786741326) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 1004418178912763974) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 882786896731209748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 102265520676922) (lf 882798991359115306) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 860278797688422412) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 8117233999950018412552) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 1116988376039227438) (lf 990893080339775544) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1080987063388209192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1004400584578973734) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 666609716570521612) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 123156241842260) (lf 1044946171204403274) (lf 33537050976269)) (node (lf 516155) (lf 8265105215404137693238) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 105015709368376) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1044912086612508684) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 7896071233846752313360) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 1117012562409111636) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 1044946171204460618) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 9002956945263654748180) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 9002812839971183280166) (lf 1106053)) (node (lf 10847144912192706764806) (lf 9298122862643030704144) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 761869) (lf 9150666047623862812768) (lf 761869) (lf 761869)) (node (lf 7718199347) (lf 120952655151192) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 1116982327450206224) (lf 882803390747803698) (lf 11476787339)) (node (lf 63225878470707) (lf 105557411659816) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 1004423672578670604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 9002812823478508863496) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 927841589735833654) (lf 9002956967253887303740) (lf 5838921751)) (node (lf 136352328261814) (lf 864793387331960884) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553499295962) (lf 105014501408806) (lf 138553499295962) (lf 138553499295962)) (node (lf 1827007) (lf 801717706734059532) (lf 1827007) (lf 1827007))) (node (node (lf 121508719730829) (lf 1117015863829921888) (lf 1099005860212736104) (lf 121508719730829)) (node (lf 581699) (lf 9150512907644345892928) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 122608163848252) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 7231925398996240449556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7748515307749944885286) (lf 1409359877)) (node (lf 3825541129) (lf 783712100559470620) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 1098999263142862940) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 702640716170477700) (lf 1116982328255512604) (lf 8117414170323392626744) (lf 702640716170477700)) (node (lf 33538661834773) (lf 963872580610506792) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 1004403881905946644) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 8560136001704948105224) (lf 2072701) (lf 2072701))) (node (node (lf 12416458889) (lf 1080966176089964602) (lf 909834882774548548) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 1008919572671742004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321753) (lf 846774592856358962) (lf 6510321753) (lf 6510321753)) (node (lf 17249050817) (lf 9002857861673805905932) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 79168327188496) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 9298239982621621616704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 990899676537126980) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440955) (lf 9002839851673342902292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 102816082649227) (lf 7896044218846057807900) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 990896930509520904) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 136350381572136) (lf 8560199078488010473528) (lf 1140957193)) (node (lf 65424633159703) (lf 117653516222504) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 990866692060708872) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 1044942872938086468) (lf 10537361547)) (node (lf 106115557187741) (lf 1135026961187029044) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 909804097791148044) (lf 3457287) (lf 3457287))) (node (node (lf 4362346525) (lf 963849490866274320) (lf 4362346525) (lf 4362346525)) (node (lf 127556637982856) (lf 9150593980134220103758) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 9002893894868871446548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 89619861766160) (lf 6936804531906789441586) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 981870486714220572) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 801717705861644300) (lf 51132995625029) (lf 51132995625029)) (node (lf 66527500640313) (lf 6567788562548890320904) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 102265520603188) (lf 1098979471933669432) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1135039055815114792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1004406082137194534) (lf 6241869853) (lf 6241869853)) (node (lf 909407) (lf 9002677717688710758412) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 136352529055828) (lf 9003056054142271029322) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 8043645209526441345082) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1099000916973879352) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 6567788569145960087572) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 9298023783451228373008) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 1135030259721961556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 122609103372362) (lf 16040943791) (lf 16040943791)) (node (lf 3391829) (lf 1098959680724205588) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 828753596807315494) (lf 1597573)) (node (lf 127005338427527) (lf 9298167898639304491024) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315431437) (lf 105015977697340) (lf 7315431437) (lf 7315431437)) (node (lf 16443662547) (lf 12818677848) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 783715955829489692) (lf 9002956961756329164850) (lf 13624500363)) (node (lf 102816619585683) (lf 123151745187880) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 105012756578316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 7748461248061741924360) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 981884785264377910) (lf 1098981670956761148) (lf 1761431)) (node (lf 67623924949035) (lf 1080966172666970164) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944732) (lf 1099000915765919782) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 828739303156154380) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1008911876090396736) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 891820484734795844) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 8117369114535909539860) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106501) (lf 3539315) (lf 9002893904764476096550) (lf 106501)) (node (lf 1400875) (lf 864776894657495068) (lf 1400875) (lf 1400875)) (node (lf 7584096335) (lf 882810539452432392) (lf 7584096335) (lf 7584096335)) (node (lf 112434676543674628493180980) (lf 1099005865245966440) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 4496719912) (lf 7453367412465659838520) (lf 5301985295)) (node (lf 4094107701) (lf 927847081589604392) (lf 4094107701) (lf 4094107701)) (node (lf 1549304248956297302) (lf 882786897200971796) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329235005) (lf 7748515291257270468616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165137297544) (lf 927847087293972544) (lf 9002920942854914785348) (lf 101165137297544)) (node (lf 35738222026805) (lf 117653516222516) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 1004410480989077554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 882782498684698636) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 79170474672144) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 1080977167783460942) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 1044957722250641476) (lf 16712016103) (lf 16712016103)) (node (lf 3244349) (lf 7748479269057321205780) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 828755795830571050) (lf 9597689991)) (node (lf 1400973) (lf 9297996768450533867548) (lf 1400973) (lf 1400973)) (node (lf 120410953375891) (lf 74774039224328) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 630578721870413832) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 837765199141748782) (lf 8117513249515194957880) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 138546787287080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 105013293449236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 1098953083654602760) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 945864779305205830) (lf 14698111123)) (node (lf 139100906021021) (lf 1117024657037197364) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 882806688410271800) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 945832894810177548) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 1134986279256490000) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 9298276019115222040654) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 1098987168514957382) (lf 7584194667) (lf 7584194667)) (node (lf 3260743) (lf 9002902902068126203924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 864780748316999696) (lf 8560118010396182773810) (lf 1122439)) (node (lf 131403384938639) (lf 1134992876326518812) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 882810539720867852) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 8117315064743311228936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 117658683621428) (lf 8117450201319434911804) (lf 46732801187861)) (node (lf 66524279136309) (lf 864786790262145070) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 1004411579695415334) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 7231871351402665394188) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 1008923977362178134) (lf 1098993765584666706) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 8265069188806141919290) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 958565) (lf 1004411581171810364) (lf 958565) (lf 958565)) (node (lf 3227941) (lf 747678907909849108) (lf 3227941) (lf 3227941))) (node (node (lf 160535408967720) (lf 8855364976076177129488) (lf 160535408967720) (lf 160535408967720)) (node (lf 893003) (lf 8855419057754612645974) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 115455096979538) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490135) (lf 1044916484659019796) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 9002839861568947552294) (lf 1597575)) (node (lf 1035927981061849222) (lf 837755296490520604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 1004379691844468744) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 134148203995224) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 864780749122306076) (lf 9003001997752602951730) (lf 1946296333)) (node (lf 837769598262853778) (lf 864791188308672552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 1098955282677751820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 828737105475076104) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 1116992774085738550) (lf 1044938474891575356) (lf 14429642887)) (node (lf 103916399648923) (lf 963875879145439284) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 909820589593149482) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 9002839847275296391180) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 702640710196887568) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8265105220901695832128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1004413780731969604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 6936804515414115024916) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 91266713583654) (lf 9463472261)) (node (lf 1342130966160039946) (lf 1080949679992504348) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 794641) (lf 1004411577682149384) (lf 794641) (lf 794641)) (node (lf 1135043461982863588) (lf 134148204101727) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 113260637044776) (lf 8560172056890246201400) (lf 11745222795)) (node (lf 7852236853) (lf 1116998268757737512) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357961290) (lf 909808494965243924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 9002893888271801679880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378259) (lf 963875884313002048) (lf 9002956971651933814852) (lf 1946378259)) (node (lf 68723570860085) (lf 136347495596084) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 9002893890470824935436) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1116971880478474256) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 8265105228598277226574) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712081641) (lf 1098986074036666436) (lf 16712081641) (lf 16712081641)) (node (lf 3440961) (lf 846758101054357524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 846770194340085802) (lf 11208351879)) (node (lf 25841409253391) (lf 8855301932278463594524) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1099000913752653832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 981880387217866798) (lf 1044936275599753272) (lf 5570453523)) (node (lf 101717107859607) (lf 1117010363385823272) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1098959680724262932) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 6936642381429482881036) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 117658683621460) (lf 1098987168515063878) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 8265006136212335362102) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 945860937456959544) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 76973062422540) (lf 3195157) (lf 3195157))) (node (node (lf 15100813469) (lf 8264979093723850162192) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 1117010363385823316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 122609103208522) (lf 7584211023) (lf 7584211023)) (node (lf 3211601) (lf 9002920916466635718676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2885787659) (lf 107212048072720) (lf 7453331380370105925682) (lf 2885787659)) (node (lf 1974447) (lf 8265123215508996046876) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 1004411577950584844) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956283577) (lf 6936741458422261956616) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981059645083369476) (lf 123158389325876) (lf 9002902924058358759484) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 1008901980485746734) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 105014501244966) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 9002758782482003574796) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 1135024764781297750) (lf 120953527566424) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 8043744288718243676218) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1004418178241675324) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 9002758786880050085908) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 981863889644453904) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 9150593984532266614870) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 1044957723190165586) (lf 7584194665) (lf 7584194665)) (node (lf 3293529) (lf 6789167522324991524902) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p34488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179438850c58a4e0dbc3558710a0af188c07882a28337184c2b186530c8506660cc81af0335358e2b681fa9ac3162c02983b090570894410c1f90fd301bc3c1c7750ea721443a942e385c6437c2be877fa1761d1e20490e08e8b03943a1c04503120422171c2e31d3200c43a190cb21c2159411981f90eee1d1441585c50e8e0b8c74c803121c21d0c865920521c61ad4856840504b23c5a3a3c5ff0bb51a363b987c9103e07ec1cf862f0b591a2634686f50d111d0e3a3854f0a961d0c1c990d521c20fbc262840d21b91d3639586d08e870b8c74c85651ac242ec870823308223c5c02381f90efa1d343f685ff0a9e152c3a383ef0976481487185650aa21dd43bb87430e8a208441585ab0b6215042a185870b12431480b80670056036420690dd098a4354229862b0bb51d2e11981f88e8f023478b874188224382171d20521c615442a68747004201f43a585430a8a18348398d61217643846b190cb012e023482b8f17006e0b8c3b987410efe1e0c12087e90622405c1538227058e486c1074d6387ee43826b0c39d240a16842c0474ba1c20fdc2d092050b021d1c87185652196023478b80370e96405c3f487830e821dcc1719219056641ca3f4c7472196025c82b85c700fa00642a88549047e097410e474b8e8e023478b8037012e415c2e385a1240a16042b28589044e07e43b98741102a151c1c792068e8f481487185650aa2153c2a5920d23ea1d2c85d804321c200ac6b08fa7007248046b190170b12484c3b987790e821d1c40a87e9072217142a34d63a40a438c90685510a9e47d43a590bb008600ac9008d611f4e00e487085650a9615246b19203043a415c12e85c703fa1dcc3bc87410e8e1e0c11f80850fd31fa486552018c16183486a80f120e5358e6b08fa700724814871920d23ea15940fd87730e8220543bc87470e9642ec8708d6320ae171c90090cb0722151c2c39206a40315942a7854b0fd31fa41f74d63a41a15442a492009ac348342a8854f240a438c8fa874b2176010c01580d90aca152c07290730c1a35840fb87730e821e4414a83111ac6415c129921d04d2405a90ec54b240a438c90691f50aa2153c3a590bb008600ac072907301b218342b28d6103ee1dcc3a08791052a0c446b1905704a609743bf8589041a486e0299207878a43126b1d20521c648342a8854f23ea1d2c85d804300560394839860d01b215948708d6103ee1dcc3a0879105260b1c07390d5102a0e4c2a485c70a8e162410f90169ac348342a885491ac2358c1139017043a09bc9035219806e07f28fac5510a9e0b0c1598fa720e60104072802a8e974814871854f0a9648643b987410fca1d2c01f80411e2e3e9c1ff8415091a432c86e91f507dd1d2e90c877b0e961f3c01e838d241a481487185650aa2153c015921b1f4e12341cf521b8ef61d2c3e7838d240a438c2b280e721aa11d41cf5219807a15940fe5215857e07f2908c1d90269483690880371e2e483412c90aca41b016c80b920521c6159411382bf21c248340fb5211a422485290bc8431055485602d90172427159411381f8a4234384906c05b202e089c2b2920ca41f1ad431b520d8eea1d0c410805d218a482e2c392098bfe16aa902d20521c1481e2a8854f008200ac09480e0a40715442a48227240548162bf840921751fa63f4848b08f2437426290d48fd31fa441e91f50c6e1acc86e42e38afa437c2b285510a9e15342a48d611ac647e40fc81fd1f4e08cc11382bf0092039474c9017054a0a8c856805b05c6087418f802b017e04a40e55203a02e4806134821ca3ff04a409181caa3fb157c2a683a2a3f7188435582a4820311e406e8100a3f315dc16181fca3ef198409084a2a3eb12ec26290d50726182c06e8452a3e71de43b1c82f0ec547c633b867d0e2147be34f84d6a3db149429d51e5873247928f5c59305be018c10f51e98256479e09281caa3cb174c04b83ec81c3038c07081caa33317d421546db82ea05fc05281cb01c2466236cc6d90de61b6a8ccc1eb015e00ac0ba817f233146de0f791b6a3c7183414951e18a5610aa8efd1bd03951f6640587d88fbb213c3ee51dd872a0e8a3e9c7410fa5472e1ca91caa3b7213c3c151d98006475e2e3823ea3ab045c0e551d38b8e171483251d18e8e1fa28e7c587075d47363a188208f2b1d1c3ca47d58e861f528e5c57f074547260728108a38f213c3bf51c58f261e164218784a387039c08451c18236047c01551bf823a046401551bd822604440154b618d3e054c26b4abf80ce087a1bec36506f92aa6047826b04a5191e07282a28c83191c2a68640953f2a7c18082f305fe2aa254fca9f16c20bd455f4a9f85ee0c0c54f51bb940a280425689fca37346e4233847b217146e685d846f21a946de0728619054546d60d881b9032d46ce0ec8115027146c60a7815307dd46be8d790d1082e42da8d7c40507fe43028d6c41721e146ae37d86f902f2060c0e551a9836606ec0cb51a7857e43a28cfc1eb0aaa0a64110519da33e469c8ce4f079e0e0acc79751a785760aa484351a58df61bcc1248330a33f0adc8cf51a38df61bcc0a8832ea3430e641ca90fd220e0fec88e519da33a467e15f82ad20f5467683782b32169466e85885ff2165466603181caa32f011c1d15195808a04228c9c46908f63f8a8c8c1d706f5) (ReplayFast.packedGroup 6 0x1e7a40dc82f10791ff641787fc8f6f210c3db47fb90a21fea3efc8510fbd1dc642787708e7f213c39f47e5909e1f92378c8650de1206643186f0902f217c3784611906e18422a3c8190a8d205640b85468ee320542a3474f903a151a3a4c81b0a8d06b63b881ac80ab1d3c02a400d8e92003239fc73f00194c2e2b79214a61301248ee431b86ce0c6a18ec3670639130628f84c0892b148424a44998a42126224bc521092d114e1c984528a63147429851938906464a970c1d725c14b561b792d4a3df149c8f7453b8a4a14ea94ec36d25394aa60f592a8a32f0e548cb527b8a5249ea950c36f25414aae1cd92aaa477167491d52058e4e4812042c5c9010949860619260a46f0e6491b5239873248e2920c623248148761cc921ca60f15cc90c51fb83de47ea900c3672401489e1cc92269ac30e3c6b051fd808e47f25b0c50b16c109e61b98278885f14ac21753058732465a269c52709a50fc61cc83f087d70e641f543e987320fa2323c1ef0c8d10a62958428884f14ac213442d8a5610b2174c37105d10bb61b882ec85df0dc4177445d87361172199c36f06650cb61b7832c86570dbc195421f83d6087a10dc1eb043508860f58220955307b4554429f83de0a7a151c1ef054511961cd846488bf0e6c22f421983d60862253c529094d129629484a4894714a425142e786e20b9a175c37105d50a9e0f782a6854307bc15042a583de0a92129c1ed04a50f061cb83c087db0e641f643ef87320fba231c39b08c5127e294849e894314a4250438b86da0e2a26dc52709b5135e29384d689ab149c26a44d98a4e13628d8c399236114d629285348a67149429945398a4a14e2974c39725d14b8e18592e2a54f0e6c95351f78a5247da82bc1ef20ad47ae0f591eaa60701248e5421d8b3a0872980d0311efe41042419036a5ff00ec1cf52fd81ba4afa97dc57b0b824be62aa863e8f0321243c047f790261fda3d1c8490f454bde121832aa5eb05440c852f3825a0f5241fc635073e1f3c41f476590161d9408152f1a4da20fa977c05f25ce48a2976c1e502714bae02d806707a109de388827703954ba6033859d0781477e0f080a301a6477a973c0c3017e00aa1cfc38d073d4b962ab801f24514b8e1b88657022a0baa970c51d0e4e14c28d2c15923494b7e9678606a5bb4b74235848509023f1296dc33925b54b7696e847908ea3f1a96ecfe1091a44e2230c39b08c140c696e9031091a3dda96ec48509023dd296dc4f725614ae608b92b8a5b3073c19c814302d91fce0a1852125ae1124401880510c2215c3b487f302da067c24a476f8f8e1dba958c1d725614b5e0a586990892130296ac6a106594b4e25784ab173d4b4625784ab15b54b3e2f385e50ac54b361b8811505cd4b2e0a6802aa593203c423c849108d4b1e2c985c0a58b0ff420b8f50a5873f3c8a3846d227d4b0637a86fd0da14afe1c6803b01fe499c1cf44618c46118295ec14f014a064295dc72b0da54ae6294865d0772129295bcce11c1611dc6e152b59f82443c23b90fca567079409a446181e21182792cf251dbe11dc79052b18a3a1c9c298921306f914de29281e50e5a14da197c36f065d4abe0d781b902614ab60ec81b903294aae0738462a553016c10f52a78a4e14a422e52a58b36165c38852a383b204c294fc39b01ce1182885d29f22154a86350832ea217442c2369110a53f11fc23981692211437639590dca53b1cbc1c5529b87361182412c071104a1d564058754a533078409c5297822a0bb294ad12b083a44da949c1eb0b26086a948c0b304cd0cc61b78330a51f0dbc3508330a51b05440cb528b8e2a18b435d52898ad616b2943c5c70b9244d2942c5f30bde158a940c49309693d2e03f82408a771cdc29d43fb9e960fec79c83fd1ec90fee7a5928107f63cf2941c56b073d4a062008f4b9e9e3d2c2098f32a263102c1fc9130a4ff1bf4379868aa4fb1c5c35d527b822e128a93cc36f0c2a1864199527788060ffc8a55275835e06e40994085810a09023e7c80b0f9d49ce0d781b9027149c606e8039058611e48fc926fa3e603fa936c80b0ec949ae30286030e2149a63678640a4cf1f443b3c7b90ecd499620984151cad2afe2ce8abea4c703dc0b652618e061bfc10b8278a4bf12bc298442b8a4a02f4215525d8e7614e292dc72f0dad496638d837a8db702ac05286db00be00aa92bc56f0062485292ac5730b8e01fc90c823f24a7476c3b952518c1a121406d80ff05261e443ae524fa45a1ca4388524d872e14ac29483c0a48f1cec923524b8cf61a0c3885249810a08fa3c8c84f0f21491e29281e90a7549160f09243817a035a09dc5770ae6454a09bc137036204ea920c0f108c90b561b482d4a47f1d4c3e5520586ca481291ec39700c2031c1e0421d83d6019c138821ca4770b6455f5239811a0faa91bc153029e0faa91ac7bb0f1721843c55233836a071c06b5231901a1dae42b876aa45f045c09c522d8d3a1a6c2b1522b8b9617da914c1eb0439489e04683ec957f07ac55f52258b9e0fb41f480230d46158a911c57b0d021702910c69f0a161b5a90fc5e10402099a8ccc52b018e466290ec08d07dd486e285835f0db1484e3e1881190262042906c36905f24812903c35b0da548160eb837ea40704540f183070271480634c814b063547d61b786a921bb)) (q (ReplayFast.packedGroup 6 0x188499e53cb939210fc59041f5807207d29e4c09f039a05ba9e3c6f509494f169c783f0968f478421683e1168d4f0e08b8132a78301c49dfc78303f54ef60ae86ab09ad4eee3998686a77302e405d802aa76f1ccc94b52efa5de0dfa9dac14327671a5c18d483d86aa4a3a0f4c1e910794ec632f82eea75f193c08782d6a75b13f40b753ab8f461eba9d4c4fd15ad4e9e2bc839e82d705ac875866b231d05ae333866f21dd05a60b4816b1dcd4e9609084a6a747192c33953a1829a0642898d13107f503ae07780eb03954e7e8b48f5f07fe45129cec4f909f613cc53b539ba736285421889f8a73710fc21a8bcea7331c6c34a84ed265d4e5e1b7815103954e560a88330a7272ee421c8a04a7234e446078a1908722f4a9c8d391088610ec5e75391942a10dc4fc538f8bea031c216536f821e4dba9c6d37d23394d1e1ab9346a5af075c96b5389a712285421e8a18a71705449505389887e110460753878c32190a9a6c15126994e169c28157053d083e027820ea70b415c9c282a096b72d6c0b651fb854a47ec31184d6a70b188426b538385ce196c1525381851648029bfc28b06354dde0879376a6fb039414f537b824212929bcc11709494dde29083670c9e0a2c16a93758f521bc29b9c39b073213529b7c64f05a94d9e31880f71fe94cfe087864f10314cc615282eaa62f055c0e552cb8376478293bc76f02dd2d6e3b687b296af045c8fc4b53a39a2052599c52b085a072c1db92ca93ab077c9984497a6ea2d5c9b789d508662ccc24b81db01564c5a5a6c6a904960cc2592c36f267d29060208059005512fe88b8fb9091a43d224bd373092e290425f8b52948329049b94b199d5a08948134a41887a49da24bd377092e10f49b18b52892f4ddc5209367164a073c5ad871b068e13749b98497087a10cc2ec8b5316664cbc0f3868f0d2e1a5458c8b4d02ba0cc403d825724854dde5ab9375850a4dce4ea936f887e4dbc5a953718e6e14ca9b7c4410f822d5a9b6ceb126d708948155367850227549b3828316ad4da69498abf07a54d9e221924716a54d9608a8134a6c71cb492453618a964d7e2ad8642a6bb0ecc1e5535b8af6190a9acc1d925192016402880ca6af0df40b7876d0f854d56121825aa6a717e41435351a6560e7a286c72d0a194d3e30e8662a69b090c947534b829a053c01553498c2e4a7a9a3c151251d4d162bf8642a6871bd437e86d6a6831964388533f8d4a0cbc99ec61d0e214cee2d69339a39a1dd299bc5d104a54cd63548330905f0d1c41753338e0a09e2998c7370a71475629491d4a65f0df435e932d903a1ef23fac1070fe94cae3be87d0a653091c2ea5327a37e0bb2054c6ab09b5028e05480a300554c9628c84d8a64704541755321808a02ba948c6a502aa0a74199476f8ede21720a5c14b09851fd6082802a892f1fd45a98497087e4a4298fc29705cd4c460d981c102654c3e2c98b3e968f0ed42b14b3f80b648a254dc5eb0c0d240e2c99228905f1c6c1be47f5892e1f0639b92488dcb054c26c469183be14d22d2c1bb01ad168e0f28534897f079c29a449796ae4c3c5ab84970882275224bca9b16ae4c4438986f70df21bec396873b092e077c5ad85d9066a10cc59980bd23c210b41eb83b3168e14d426e8509169a2cfc34a84490d7a12fc3dc885a892f2c945ad85d9066a240c52083610a0a4c4c3df87bd0f821fd440e882f0d821af437286e70d261a543488601169a110421985a30b4a05744ea8b330ee2079c05e842d1072072c1d283b30c6a042c5a3849708d61262922c07b24894c761d283cca6370ecc21693198e0a129298bc07b24854c560f391eca627073c986531196ae4924987c43d16a54c36392837ca5ef184c32152ef8eb61f0a286c50d252d4b5e393837ca58704dc08a830e906b1f1441a529783be14e2948c28513a94a0e0a286950892130293bc28516ad178e2f18266a4bf164c954525da3a21f3292cc1c1027149260f291eca44b077c8f6405980ae01640e54749801a1d2240cc1ad103148562f4842c907f15d441f520d8bd2181a8fcc3b30949477e38c84fd0a61473e078862305494646007801b0211437605491de8db7011436d468d8aea1a3213bc37304ed1fce27587f290cb0dc494b482b806220aa431c1eb25dd218696e92c290bf1c7c92f485786de4bda42ac51f25ad21462029276909f00cc94148498d3a43721d1c3990745210e1b59290907b149492e483786ca4962419c5c9249120c61c791ce902700e48fc480b8aee4852403c72724190f7e1cc922486ff0d941bf426586d609921c8c39107bd0eae1c783aa87630e3c1d842d786d20b5a133c36b04cd098e1b5826285a70da416942d186d20b4218cc36706311f1e1b2919086f70d941bd437986ca0de21bbc36506ed11461c98450875b0e3c1d643af871e0eba226c3930899113e1c9844e8987147c26144bf8a3e12fa3e2c7c70f891ed63e387b48f531f1c3d441ad902606b23b6c8130ed91ee640988068eb7204c3ad477d8f721df23abc7b90ead1e663dc8798801b202c00647ff90161ffa3f0c80b0fc11fae40587ea80ab20cc02a482f906620c23c7c8330f1d1fc642487f08f3b21243ce47f590921fd240ec85710a9201642b88048fdf215c3f747ad90ae1eb240bc861102d200e43088028f5721843d5479f90c2) (q (ReplayFast.packedGroup 6 0x171c66b4d279c4e349c01e83db044e358c9ec94211c0310247004d279c4e00f41ed8589044e0dbc1b8837305860a7c15080210c12156c30c82531a4e07e41c687730ee2171c71e4e2785120dbc1b88e2726fa37941618cb49c4f4f646d0839307b61624113836f06e20dcc14f937d0542008465a86090ab600e41298d631a321dcc3b885c71b7137ae1b9836d050d000e18980029ba3161c2d54d9586e60db49198607050d35161b9836d24660a1a69cc6172535324606e80fe955b0c4c68c43db955a50041ed4c678ab6094a620c0dd06de0dc49ec82a70c32381a040c07f01023464a0f8d9a987b0aec0fd406f80660e7c91f806e87b750141ed8c2b8ada15e46d943dba80a0f6c5564c298efa07da418c4c508b920561b8836d061d1d4601c822f2781175e2ad863e87b720c41ed94270bae1d441598d448ea3509ca01837106e60acc61545d7856634ca1edd40306e60db41ed8d951b66161c9e98c3700a208cc01881fb0ef61dd43aa91cd00de4d4c2d543db9062500c63383db081237421edcc410bae30f401e85870c1a0e3402882330ea24cac3e98771073e0ebc243847508360f6c7138e011bd613149fd45d7988218341b7837106e6175c119821904364f4c40a80190aa6171c1298c2898cf319ca138d4498cf509c69c4629a6a207ea2ebc03d0b0e0e340fd868d0ef61dd43e791cd073e319c2d586290bae1dc2418c36f06e20dcc4188c911a7250a400d82a70aaa086aa14c37106e60862a10c47726a134e6a01837106e634cc615cd39043200f402d8c2b046650840fc542786de0dc41b98e3785420a7c2aa8e31803608826f2c36f06e236fc6878d3299230dbc1b88e371a1e3512418c8311b6631067188c41082e3242627c10906be1912620cc4107fa3792620d4030e1a071c1b883730436154c21692269063509c41893d3186d20c64188c3da7a63152418c3fd187a507c41885c7285120c61fe8c3d102a183c4184c3da7a63102418c37106e6086410d93d30032154c62383ef098a104c627481587fa0e34a1588150faa500c1b883730432086c9e9804d0032154c61e8c4107da106c418542ba8060dc41b985830b0e088402d8c3ca8534f4c614542780d6500c1e7542180665082995c031265550963be81f8a84700c40fc942180a21dec3aa80708ea300c4028875100e1507e1b78373283b174c04b8252a80b2ab41b88373280a152410d541b80620acc6b1541996a616b2a0bd3390b5550562e38770a827004c8ee54118e7e503e3b981faa81b003c8ee5405a80a2ab29f1c569056a4f8a8e8c4510faf47443eb540b8ada4cec6b147838f0607e2676c0db056233b29f1c60d27c550263e98830a80f1fac3bd540586e20dcc8ee800f0431500e1b883730b3a019c110540186e20dcc94953ff8b7e1a129fece0d1c5a19ac6b253fb86e20dcc1f483eb0aa6006411053f9803202ba9fbc57d26114fd69a881fca7e7161c1d553f1898a48729f7c4c50a1d4f8e33384850c694f862bf9196a7bf0f2409953db807203fa9ecc36f06e24a260788623054d47162be91969a2b485c2ed40038006001412091c50529343e30c82a09a130ce458d4d05862633fe2e38f4a99f747841e04a378316465251aca37146a0cec5214cf18cce125a676c0ff23e6358a674c0510761339601c8ca381fe47cc0fd4c678b0e4a22612c60f01be1142556c36f06e22ab467282a120ae4df430c8cfb194649c468a4aad955a1bec1b8870906da319c68a82b316122a2c6128ce9060a1a1c24b4c2586e22ab41b68c671a2a0acc3068d05061e2ad467f8c25025a328c01c9250984b33fc3328c2500624f8a671c81b0ef1319e682837106da319c15882a9194633a4187812d0cca1a046128d0900624f6c0fc837306da4f7a633caad06e22a2c633857f0af633c46848231046633a4612812d19fe328c2418b0a98cf2ab46718ced04b2319c2088d0e99c70dc41b68b0906de2c1c0da81bd066a0c4c19c8ce31466095c0c88d0f18ce4c2420b8cf0a7ab49b407f4d058ae6343a556cd0527aa33fc9f0812d19464fbc556856d0aee4f629f7c483090a33c468a93ed8afe4fa602191dc955b4f549f0812d19464fa401c8aad27d703fc3b1877903f94fa61b7837101b2036c14f8ce4a7c333fc1b893d51a0a199455681c306de06d4612813300624df467293e11a121a0468a85770c1a4f8e9f193e78c6a21049f2c77d03f94f8e1b9836d090233c42be9197246616fc14353e180620db46828665155a0dcc2b682331ac64f7e3bd87750eaa473403a85b126a7032c9a953d795260be458e53d599d22ab40e186fb036a1c241b693d705f208c41178d09184a33fc8f68b21163a12a49ea8b1ea7af2ab468281c30df606d4384868b02724f5c8f68a96a7bb185c95553d799fe2ab40e18709152612a454a93d5878e1292682caad06e20db424b830f19d20bec17e8a8e956b1bec3848684955b4f5c9ea8ce506de0dc41b682a905620acc1568ce919463454676830f025a30949ed8aad19fe0dbc37d81b5156a1b3c29c8d050a5e2ac255ac36f0df60db455a8361031a4a5c68284f515614f561b7837127a94f6e11982b327b334243408d14a7af0dbc1b8828b19ca4f56150937d0c32328c1618d14a7a70dc41b993d180b608629e7c345106d4f361b38697102d4cae99581f8a67b) (ReplayFast.packedGroup 6 0x12f43598be8992b4a9c2a68e3519aa37a420291971929504e2a69412a883510470a943f038a06dc2498dcf078a4c0c099545d886e2f92a2dc5290a4e14ac1f583e9004211962ad846499ab14a42938cd51bfe14aca2d83f10042117aa2dccd51bfe156c9534cd58a4e14ac66a92391929514e183838a99ab516404d825b28a6335471a85250a4e1064712818d0a215166293852b012e174c1f8545781ca515630c82a4a8a738d407a943f038a06dc70a81330926373c1e284171b6d51463678512a89f14942938510a89b149c29583eb07d200442a591dca87b14a42939410a5e34bc431b543b8c321912a1cc2ed054150de294852b286e50e45e0943b2879512e294852709c613d45ec54498a52149c5f084df17f5499e93380faa87f50fca23c70b0df2181aa22c7fb0f95510e21c89fca87f50fc29285290a56510c2198bbea88710f4a1f5441a85237faa1fc5250a5214ac5fe8431178150f621c8a0aa87707240db9434a873072429481b70a5610dc221943513e550de0e485250a5206dc2958bbf17fa10ec504943580f6035aa19c5250a52149c2958bf517ee10dc5de54318e4a0de2a17d32d0d7550b63c18074a85714a4293941ea853185c953542183221442a0fc0e708bd50461cd9240a80f0b0c0fd4c7f98fe4ba4634540594ee138c53754038d560574198532f8e361a5499753fb8e621a2a2d2c1af0b49467e16c919f05450836029820ca7eb164c65547ad8f5a0c6a9e9c2b3058639729e0d26d01f51fae3f58796a74b1cc434293578e0a181a9a9c66709614ce634f84d2a657155410f526f8cce16a2905c5d307dd389e2b3920b267207e2703c2692451380628781530a31362e28785191adb054c26d4cd7801201c2661c6af02c2145a65ec58700a20eba655c2d9043d329e35086d2841f16241074ca385b20a8a64ed26f260d320ea03881298db045c2504c6b8cc24e92630c01907d9316e1e0805d07a9314601b80311c992be6124815906551e1e06f82ad052a2be40fe453f80720c4c06d82410f0e476c3ca8773052a14fc0fe4c4787b60dc41b68227044a0c3c096868118a130de9a88b078af200f40fc474f8af200f40fe428f8e420dec426867284731d3c11c828e95f31e443b9428f84b231da11cc74f04b23184583806f18da08e463580db056215e401e838d07b60dbc1b8837316162c4457c828f040207ec3b9877d041108e606d82b1160e0f6c1b7837106e62c2c588823915f12c1e2418c8695ef073c9ab4239847215e401e838d0402081ca0847658d9e0d823a7c74f1ae210246c5474f80de06d40de876518ee31b46308191007a15e415681fd0ee61dec3be926d0e9d08261ed836f06e608223a7c0db071a20ac5838af706261d3c6354af787b60dbc623474f87b60dbc1b9836d051e0ce457b82098412081c3a7873f0b8601f41294b0781b603e23b2c06f0eca01bc69982ad07b60dbc1b8837304ae2c1c68c476586de30dc3b28cab055a2c441898c5a8ecb15e401e836f06da0af45888b1d067207f43b2877a986f30dc65584831a8130de61b8c5b0906320a648c77b24da03e2641c2571a45316e653941f197a0ff466b4c37855a0f6c1b7837106e62c1a426c7c510992c1e1898af595ea30dc5834c4786e62bd461bc20115191e6614a87990e9d308642687c506fd28ce390837e8baf152c2eb482b86de0dc41b68b0716120ce4519468d8e061bec369406f80de15e42b98db880df38b461b806f0d1a316c61b8e2d00de1a34630803d05864f649a98c828d1b1a3401e93d9105619946238c2127ea0dbc1b882bd053e4cac6178d91031e389c71e4c47a7b20b0c24688130ef2206c31a860b1c0131063e8877d1025308624184771be920ae9ec882b08ee12349958e06905700f440a882b18420b0c0fd877b24da31040b0810298830dbc1b88c2f053d3086415803d184218a2617c013004202ba610c36f06e20ae415086191ad920ae1ed82230812359a346c40919ad01be716806f18c2032c1ed80d51842013c415406f87b601bc11180cb186e00f49ec82b903f61dec936875527821a346178c4108ee03546234c4198820f6c01e82230572328a620c0d9188130be9ec848d01aa3244623468d87b600f411182b903f61dec93693d91906037423b80fe80df30dc01e8e2d0d1a4f64617806f190631849e98c5ba6563272037c03d198601ec037848d058618a2037d32b01964f641ed8e0718b611dc03753d385864fec0fd4cc3a7b2330c9958cdd08ea032c1ed80d5184201be027806e985f0f6c1128c2f18c203546104c2f807a4f646178c83265632741619353a7f6204a995c36f06e2343a617c3db044a30bc161932a985f03541b8836d185e316c6288681061d4cae1ed8225007a4f640fe80d527f6311a61bce2d27b20a241ed8c771b4232d401c935326564f4c9fd81fb044a30da9fdc47901ba49ba9e9c2891bc930de06a8c36a783013c036535385863792995cdb9265609646b8532b80724f646d0836f06e207f43bd877924da206c9078dbf0c320a9c009802126560584057532b81ba03e2907c4790c16483a716c36f06e24df2713c4131c591a361b7837126fa1a32693c6690c691a367138d2706de0dc43468d0f19b91a369ec8cc3007a0e341ed8589044e0dbc1b883730c160a7c15080210ab6094c653868d0ee2)))) (q (q (ReplayFast.packedGroup 6 0x33ac01c82310ada33c60fd877b24da372407fc0dd08da03fa2a2ccd519ee016c0e2870705121514175821e8a8b335467b92a9167e33c401c82b10ada097467b925118fe09a468e807f03fa1dcc8ed8791047e151497e525180720ac416385a11b920f2c928946699e31684a2e4c3f8b42160c2c48587187e309c66a8cf118ca503ca10946b025a33aaa07c5830b12161c61f8c2719aa33c4926946519d5493666a944099e316242c38c3f184e33c42c18cf71ab70ac415c9421281e33aa61fc23319e2161c2c48c3f28420ac42c185890b0e51b467b924d003630fca108cf10b42100c6328c7f055a356aa36c06b0a5214ac2d092e907a551ae1548cf0987f01ac0e281b7027201ac0e281b7187e03d4099546985b20a8c00d8caa987f161c2c4853d0b4231940189469286a46dc16c8cf7187e1dec0fc4c3f8b061d5461f54698b4216242c38cf1057e336aa10c5290a565082a32ccf10b0e16242d0840318ca31fc15482b71a761d146bb4cf18b0e16246788dc8a8c708cc0fd52fd858e0b6469d80db052533c62c3858925fa33c4a1a544199ee503e02d8caaa5fb161c2c492fd2852371a97ed2fd2882503c2c48587184e14f42c185a1006208cc0fd877b0eaa30fc1e9540fa81e161c2c485430b0616841e28cf72552016c65582c71a76037c149879724da4f6ca2ec12d18c94bf6a319441281e14f42d092fd25e63192a20c5870b125104a1a942928ba371c2349462a883161c2c485a108d61214a208dc6a8bb161c2c485a12852371c236840327c231faa07c5870b1216846e4940f080631fca2e8dc728ca11a4235946328cf4f84a1a54658b12161c67585a10462372433787070df21a2c56a545d8b42503ca20d42b18c9508669d92e919cd503e0e281b701ea04d26e3c5290a5633f49748dc6987f49340268070984f14a42958c3f25d2309a678c6270b0e162437c87070b421a146788dc899b731940728627080631fc37c8707057633ac6ad8cf71aee0b641c08cda9ab714a429592e90e8633ba675c5290a56356c9748cea8f331e643b88005281d506e119941a98ff14a42958c7ea82b00c402787838f0601c2978c2270466309a314c03d0c51336e342830e9983330415482b71a6133066a982ad1a55319666d840318ca149c29583f719813d2e293852b011a0fc271dc5270a5648e2660d239198137fe40f85a897bf11ac5ef4d7b8ace5052654c2a30665100e2018c951952104466d8dff1af650ac7024dff8a5214ac2c4858725e135ee293852b0ada37fc6bd85c307d137fe01b856d0ee607e43a5823118b204b46b54d7b8726476c3b88f4b0c1e182c1888d4b28ae3902692c381050d32a620194591952516469294590a4e14ac1f4854b2612105c68d4d21a82e07e2668c2bf1c75311620e8de88807100c6689421080a00dc64a94210ace34847128c4503f237fc9834c45992a50ac6ed809b0e161be46bd8c45082e367c1e28dc51bbe181c24994369af71dd48e694650ace08cc9044d21992a51942b38df3288235ec6908c4504661d2c3ba91cd24115106a158ddb0c16159c35a930b057e1de440d863708d6377a690d42b1bb637cc3058393192a51942b3812d1aba08c412a81f91a4250543b95421806e50823a5c56d0e955086a208c59192a08cc2b681f90ef61d54a108070a8a315b40fc5441992a04b46b586f90e0e1a2c70d866f0e161be4292852b0c0e01ec9c854218a5214ac028804f25e337549748d129c4b0634292852728a138561648cf49bff08c41138e249b63075c393837f24264b82668c3f919812f9e29285271c2a1b3c2874403813606dc0df840317ce33440c98ce1192a1be42928707199a1a14333847d28ba2fb42728a7497cf100c6d894411bfe5084a1586f90e0e149c34292f128ce12f42338be6a8cf1494705943f88fa14bc5f652f18a4e38846fc847125e150866d88403288237fca1585250a52149ca108e211c16119ca1f5421813632543338df908e250826ffd42b1bfd5196294852b0b12161c67c92e91b89518e294852b0b12161ca30ccf525d23662a20cdb10806325437c87070d0a51046cf8dc31b56199c23e945d097a517ea158da4a8bb149c5f35441882a36c26e4c5290a56340c9748dc8a87f12f45f184ad17b150d6294852b1a2e4ba46ec52f1897a2f9a6d8cde3080a38aa201d2f1260650d420183ff1b61100e20194359bc610546cf5421897a072429281b70a4e14ac5d98be30a5e107421c8dc9286a27fa6ffc09b0392149429481b71bb6377c6f184670a5e2f6c2498dc5078a035c6ff8c44a5e333442018cc09c7715b490c4e3581ca0a92712cd7b055a33e46ae8d3d05b246da70ad3e10a4a06dc0df8527260650826ffc0cf140137a6029858b075d36de30592f10201335602e924c992b38d464a8db719aa0ff46f44c95a882389464a8dcf8e021be429285270a1e14440c786d2992b1c2c37c8607192a37fca1f8e15089233546f481c90a4a06dc2958e3b176a2fac20e843b1b9e50d45004e3b8e161be43038c951bfe50fc70a844919aa37a40e481b71c76107421b84391b9e280ca1ac3c501ad38ee0e481b70a562edc221943513e1385664a8dff288238eca2e846b1c2951762958527176614945f1870b0df2181ca2e4e25992a37fca208e3b1c6a33546f487010df2149c71286d108e2) (ReplayFast.packedGroup 6 0x8362c5820ca93f45b47b383ff229d52767b782b31efd521e0769486a7a7073c1a3883682e74f4c73682b11d1d05c60b8819d02e5526e01c81f8a9332cc44e9843916a1525e55e82fb154d52564de89b5292710dc4dd549180c6087aa47d1cf05dd1d2606d8748a91b0574199548380ce48a2509c063290527de4fb84311425522e5c68439174d52261bd884d0ce9521e18f82a4a90b1c543168672a9070b7c10f54818f9251fe3e983b0a8fb19343395213a5c2484c3e3547b8cd2461a791c31321413c8679183fd1e413cb61ff8f2ca8f3454c8b883ff1ed551de07482a2852b183406d8294a8eb199c81f547381b6478a655c54d0a920b64655801b054d51c60a680f28db707ac36d47878c1e1e1a64ec037193914fe157853e9a4f15a4693540583a65012a35c0371c4d48262b39208a41f0b049074ced807233b23a8c2b90ea14eb60e893aca6cf140c9b35463890251aa995c0ed2655512e2b69462a89300dc0fc4cf9807233e22b5c56b25fd4ed6a259448a50713ac941485f8a3a217a90fc36b243d083e116820e98a300f4628534d86824ed2686c355269920be0e7882e8f8f1c9c3e34b618a4e2d825a9cb531a1951bea37947112660ce4458547186760d1c44e546f9246253c1a0889e889711e422551d780fe475aa36c483073d51ae2ba839ea8cf13141f7546581c204229bdc66126f551862c6858f0e21381e2c98e06a88f193416a54418486500aa1ac15309ad50ce0dc81b10325508603081caa81f0af41568f94a80b0ddc91a88429f233e4415982b11fad3e467c882c321254f5e9eb90a305863e629ebc2b305623fe2995c1bf037a4c5e99e82a4a20707ac1cb859d245932162568c84a1ef43dc20983fd220543de87b840121e14bf628e852117fd4ade19b8339147928ee19b833914750b1614582c4a54f174c04b850b07dd49462f68562a49b025426583ee9e971bdc37f86d09c0b1ca43424ddb8a4e4c5a6dbc1dd0715341e23684850906341c6e14c858e3e4e8a613d41308bd112e01c82c31b6d0f7622585a1184e3d2c6428c8b08060f7438586f90a561684a268ddf24a2386a642cf4b184e50a4225870b0df214ac2d0924d190a100ca2683dd1bb63814928c607083a17fc5db524d88963d2c2d08493288e50da920c4111c553d2e9f08c269bab48e46ef4dcf892630926e5c0db05624afa6e3c4e513fd371618381349a3b2b3c2568ad09a2718646514d07a8523692681c6190c7d33f6a028a7099f30ae40fd4cdb85620af46984cbd870247ca634cbb717d610e45014b5396a6340a585d3d716152d4e5a98c2788960e942d083ca96a72d4c6348c271a0e31fe9f08dce984f309c67c844b0a4a14ac2d08d13288e14bc2ff841d17992d4e68985a108060f746138cf9089614a45a9942919fa511c24985ff17b92d4e22586f90e0e14ac2d0868516a610745dc4c2788960e942d0944d07952d4e68b86671a051d161c0830e8c13090c41e454784d20cc21eec3dd2852151c24184771bf1151e1ee94290e8a36942368daa87bb00e42b6874508960e3c61f85290a4e14ac5a98cf51b860b0c23c8da50736490422f92a71a6e0364010801b0aaa18242ad83f11b3e0f7461d92a9058e48a414987950a8e09a42e48d1a96a715b43a280f508960e3c61f85290a4e14ac24692b71a2e0e6c920845f254e353c06c802100361554304855b05620fc46f98b5305260b1c10f43dd8ada0e3c02894630ee61f4c39f877107ba32f25a9c7950a8e1714720484f80364caa3a2d44d16a61214236884f28521d125a9cddf07ee386a427cddb07ee38123a2cdf307ee39022a2c7d90ef5112e2d08d1d18ca112ca158dc68897168468e840318fe151461380310ada30fc1c9844b286a182c42787450ee21dcca31941b057e336ca1047458b863d2c3a28dc4909f14a429592e9089650d430583930b4234742018c7f0ada30fc689884f0ee2207c5a9484f8b8617147a58cf888970e4c68e85a1080631fc22593e10979112e68e844b0a8a309c119856d187e14a4295884f0f9647345a992e9241237525a9c545184e08cc2b68c3f2412344a25ec5290a565182225c5a118ca14a4295942b1b8e4bf4974844b24a23662225c5a1080631fc632942b1b8e14ac294856d25fa4ba46e583930a8a309c1198c3f073a38ec9268dd51b8a511c25e85c5286648242258b529b9750d42388dcf1b954bf62d08c652856371c97e943508d6372297ec5a118ca50ac6e3840318fe4f8467a925188d23722926cd9917ce372a3a5c0310e9547ce16c830e9ab747cc9ed4d1d8a8a03d4678c1b7038a04ca2a2ccf10a8a31fa678ccf1082237522a2ccf10a8a154c7a58dc507ee375267bcc9103f933c6295852925d20f1467a84091a2533ae292852b17da01ec9c947458b8a37522a2c545284249346758cd519ee16846788d5b056e100c6328d770e8a31fa678c5452842493467582310ada50f46e3839319aa30fc2d092511a3a4bf46cc8cf118fe38ec6e285c9281e50d430587710ee607daa07c6f90e0e15fc345938699e31514a10924d19d608c42b6943d1b8e1684201803719e14bf666a92fd18fe105c6ea52fd99aa149c295923925f949462a2942119aa33dc02d81eb0b4249442018c6518fe0104072808b00560e546cc945925fb0fcc6e252518a8a5084a1e8dc7249a)) (q (ReplayFast.packedGroup 6 0x67c0ce87aca2631efc3dd87a30f5644c416a55ad83c60e2aa47c6ff0de6181a090c12126f647dc9ea948eab57078c1ad929cab53569c2da922cab4f1bfc37985bb0c0d56962dc85b32459568e08a82eeab430f7464a410383ca03f639991ec800b040c00280fcaa7b0c343214f4f872e3d3a544c33b15115436a9e950cab3f2b8c57584f11451289e27b8a26aa2b12349a8444b8aee112a907c56f241d518e38f9514806700cca31544b8062512aa24c573289152de3999314a9431a7ca5b54838cc252829eac59d29054e2e1ab938aa1bf03749ea5017a1be089c80b559d8462088c81e4f1588220fdc78a4f4f8b2a158a799cf331e9d566eacd840908223c4aacdd0c108163c72accc71f0a6142de1fb90b6ab2f406411390e4ab2b07b412d51358b960fa27a7cf4f07f2102c89a4f4f9e7a0fcc7a75593a056089c88f5591824e072a2c6c58d0bed487e3c5921eab1f218496e848308d23f9aac6d113044e4092ac5c05b0b2d562627784fb17c528c652382011461561e23c8f349f6f182c7db5585a242089c8165583a042089c87c5581a2a2089c81b557f9eea089c7e5557d9dfe089c7b4421180a60842abdd18b044e411273bce770466089482146018c025512abcd011044a3a42aacd559157955de8189040aaeb55d411782231cf555d674f822520393b1e76382271ce93cce1fb841108123ccaab9c41107ee3d22769c433179d20d641a9047044a3b4a41ac233044e39ea300c8350c0155c60eb81d1144155be236847f22f13f8e242847d08d63f8aab6c4851cc139de73b82271d9955ae1128efa944f137c5135569845e089480f55679c8a089c72a53518e9e15e401e9350aacb3e847d784751f49558e06e8477257d555e37f86f70da5406e9f086d29d3b01b4aab85771cf315b48c74e71a03639c411882231cf139c67388e9ca03708bc1198225203555862b685730af2453a2cbc5972451557e2cb8271245139c61138e70aabb089ca054ec59d8a123423b90da9d8b430c23c90b89cc73b147308e6308ea39b2762d55d091a11dc762555d9d7e11e475b406d844a01b231bc60b0c6d556eaad8eaf044e39caaadc225046640a2aabc2252aad5566559833914553a6674c8225202d553619c954ca92f525c576406d809e01b2aabc04f0ae601b6018806ca457107c9155555a37a04e24afc96d12ce12b44af5553aaa645148a9846b2279554eaa98469090245f2aa9d18708ea45d2a90c6232a41554601c8e60aa9f15cc0fd45718ae204eaaa6c14315ed552e78e83f921a15526007950aaa8f03ac22f55458e4a0dfa4bdc4a9095e25ea300c7250c01550e3928601106a4c32aa0c1b10382035aa9fc397072a0f32a9ed53d06760d1c528553d970a0ce4543553b848605441a983308edf153415246bd8ede1af2a9cc43d181d54de1af9220aa6b276c4f740998372070404c91bc8f5b1eb4a2355338e1a1c2c2e682532a22023c0e5436786ce193417b828b0de21ea43da9531a88e44c60d1831a90a312b4a4443fb87f644c44288419082a44d2a95c9ef069227224edd52b13460d044ed47ad8f5a1e82530c33d067e29824d0c343066e2682a97c28b17011d9e3b38826aa2b1c84a8a552d807e02baa95c33b068e2682a94c43517994f3e316871503a60c049e7884d27452dbe34a8b6eaa4f3e7c158906eaa4b0d4c1975523887a27aaa90c0f108c5547e1ad925aaa3b54741a28347133d54764d6834313ad481e37f86f7240d546e00a8023015d54661db8068a7f3003c9fc54c18dfe1c14a604b5b85162d6aa8bc0371dcd545638a8baa9fe33fc4158909caa2743ac78d8417217d544604994feaa1f1c841bd550d94ba2dc41a08baa96f70ce45bd550b8b2a0f02a84c3ff1f99541e30c82a2aa0b02f42145503962e2c8c5b9833d14bd54061598f9aa9131c84a44422180c60882a7fc5cd04a553f65d78a5f06822dcaa68d4d329a1295e19b8343068a295aa7dd36f05162dc258bd4fb147e0ce458b54fb86860cdc52942218e1a1bfc38586f7044153e61998360a9ef172c1f654f58112021c0e554f3887e10c44da54f1801e004406454ef81da0c7c14f54ed85164dba110d2a5044125164a28431127153ae3209186a9d3168433a4c5b98b60f2aa73c201275d53960728a36a9c7500c28854a586025292a6bc1cf068e20dc42694d6a9c315542ad85f6a9bf06c425154dd85d60ba408e9228a97f140ca5f54db82860cf493154d983d607bc17452518b1a17025add34d0682050c5ad45f18be24942a6bc7150c5619ca796d1051e5a43ea7f2cfe508d23f32a6ac09f02e1534e1cd8397093d53468e084a4a99f185c32154cd82a6118aa65c33b0d2e532631586baa98f03240e554c583a2268aa61c63101ee123a56bc62f0c5a2b5aa56c4a5295a127aa60c4db0372129aa5fc6bb0edf1dbc0b654bd8c62125aa5dc62d0c562a4aa5cc4ff0c621b02a5bc50b0dc952d6010801b019152ce09082ee892b043c24a54b18dee1c1434254af8e3e2bb29bac3690c9e4dd49d7521389fa0d1c90954ad8236118aa55c1b905dd52a626c84d302ae4a6a607cbd30862303a9dfd2ab24f50b5e3d182d680db4efc03654a78b0e502aa16c031285946be8d78f1d1e260ff478a54a58686484aa51c15d02aa118a3f4c0310e9601443f454a182420bb268acd150eed) (q (ReplayFast.packedGroup 6 0x365c6ab822719bd0eb60c6810880e730e422783ad0896159403984b7105208cc3a584b70bfe0fdc03980470aca148c28e87730ef61ddc3ba87e50fc2485c8e684450b6216ac06586670a8237742a58565011a4fc4057818f0bb657f4315844d1af920a62ff840d04661d2c3bb8775242e47342d5854104b257f46c3444b987215f422783ad089620a43338073096e026c29181a70dc620b439b92470c0e14cc91287050dfe17a426e82590d0a1b4c5eb8a69171e1ad457b482d889e30e41d6844b1052199c2be882d1927148c290851d177e4bf42f48c4b8e62181a416c44f18720eb422588290cce12dc039857d0a96148c28e882d078a310c5e785e9242a181c0e093c698871cc461ec6550d0920b61e983b3244e0fdc6214829875a113c3338c39096e17fc039857d0a92148c290851d105220b45fe95cd179920b602383d3105a52c4a5b80fd0e6606cc0ef8685015e4fe432a808d19f520b6291852117a657346014829889e15942a58c39075a01cc25b86670bfe011c2a8854f081a0fdc61e8de104b235e435a82bf1896022c68f85c70bb620b4414881b239a18cc2a185a89897035412c8d790d6a02bc12b818b1a3e32fc2e38d15102530f6023851d011a487461e80d5015e096490d86911b0e1ad46084c3da43a023402393f1187a1424b034c3d8a4214745fe83c52c11112e2a58073096e011c62580d5081a0fdc7078ddd04b202349f88d83015e37dc35a81610316112c66544b78a9a159470c8667096e1fe440087fd0fa61df44118e391ba6334466c8c93006208cca0d8c3d0b5a35246b485890c8e0b646884cd18586512c6494c7da84a1f6a25bc6670a42147425b43a18a4214749a9407399a217fc64c83a10aca01cc6e98e390fb61df42078c7d1c5101ce66885ff19320e842b283c518ae033c119840f1c5231f43bd875500e533461d0856519a210442068c1d191a0afc1618c73031a318a668c5230a3a32642078e2918fa1dcc3bd87d30fc238e469a844498fb334490c8d8d0586063466c43a18aca36241d08c990bfe370460ecc7d183a00c4119954f0eea47342d88667191137061618dc118c531f61e28c7d1912161c71c86670fa637fa6e0c2b3021203946374d898aca10441d08d8924320b0c1598cd9239235226c4c4110ee61f4c71c8dd31b120f141198c569b131dcc3e98e391ba61dec3aa83c518ae033c0394d359ba6033c649c3c518ad0eb661c857d075a324c2be84111c650eb661c857d1c66152c22783ad02c210341fb8e231bce4fc40c5818f1bfa334c6c48c538d6a112a1d6cc39008e15f47198549089e0eb404683f71bcd0eb671985230a4202bc12c80cb04fa03546c48c53057e495c74e87731a161f4c91493d5009a0eb261cc54b089e3824b018dbb08220fdc63c8d9d011a4fc46d18d350fda1f943be88391b82204c65b8045015e035412c8c3924ae35ca61ec231187958268de84a0ac0738246d78e3f881a36ea717c48d1c5d3826704844e9c5f148c28f852117664d745ec4e098812159401e8e1f1c110eb61d68dcc9c13101c7044e1f88ea387a704c40b07e6382270fc39f24ba1132704c54b1be338a464c8ded27e2380a226c51f0a42182c2264dc18316063c65b920f1ae534d6305851f0a4211342358da899bf34d491d8cf2993f023401547e3811600aa227c44f2c063702227c7e319be327c7048e1f0a42147423684b3089e375e3f287f8993f375c2a58e3f082210341fb8c9f1c5e4fc46f84dd79bae465c64f560781aa02ba9f9c087011a478271cc5230a424fca67cc23119f1113e28f852101ba113a62ec0e70055208639b920c8fc720843f18df090430fdc71f47e3ac12375c64f8821011a580c6e080490a4614740c593f7015e38fc71c80cb0bfe0f142228c5d2bfe1f8a6ebc4111c7d20866eb96031b820234b03882103165826717840d1c7d581e02496058aca4772410d6031b820124057882101aa3172410d6031b820124028882104664fdc71c5603881238faa0ac225282958063078292904300c405780cb104157fe3be874aabfb1ad42b785daabf7110c21d8b2eabf318e431d85f0a4170dc432b87108b73025c90545b38b7216cc2b155f785860acc7c755f5904616a2af9c65d094957c699e82a0a7cf15dc9f355efabde25c44cd862f121157bea5e896f0c5a23d2a5ec62b297957b60a293c8abd7187c30d8710abd31964388861f094d579e2c9821eabcb18543098710abc71a0493455e18c1a037c8f187eb08a1178e2df8606816f02dc2f14b2d8a52149c2958b2b165a112459455df8ca619442b155dd8e52078c186835b0715576e86a90e308ea42eaaecc11503ca195c971830b026a515c9dd55d786162192aeac6552ba70ecc8fc95d1838210b2ae7c5bf27f557361d983d2ab9716dcae54c858d3e1a6c37e8e050c7652b41dc922c98431c7c1808c211909572e2de922cab931ca4368402380460fba2b8c5710bb5571e04d87030472062c0c486d6ab8b18e470255c387b6089c70840758caa1292039c075000201caae0c7330a652bc62cc871095af2b5c57855bfa4ea064aadec7330a7156ee083810506e64b9c0e5814f0fe92bc624b8ad50c622bc2adcc1eb04f14cce99982eeab6f074c1be55b589d211248bc55b3822a04c2ad8c039192207eaad7c61708b91eb62e783e8833f) (ReplayFast.packedGroup 6 0x11042ec89fd017a079c216853509ba14247198e1914da0f0c1e383471b76315c35e8c410065116e332844d0442113c29086f70a664c5428388230bd2307422ac6650c561fe42208c04889b08841d08073089e148428e849d089a115425b8bb30faa0e6c3f383b312ea118441491e10be2116c56d8bff0c5e2d0a56dc3b30a4214742f486f70e0a2ecc8cc8b0312ea0f1c1db868715b64f54640903104022d9c177830903620a1c05192429903148428e85e91686148428e8631180252848ca9245179f0c3414348298a42147424e87e7076625d41da87d507361154039844f0a36071c2128829253e186c5a1862f0c624bf49278c00905307040d984550fce113c1d0844d096e0f1c09947e7893a113c110844d08aa2ecc21384290e0a17a40e091f919a11f562278221089a11545d9849d19be113c110844d08aa2ecc24e8c81074212dc03985210a3a0e5c1d983b7076a0f1c4ba8bc9160a136c8f0815b02ae17a40158bfd008a16946464455893a148428e87d508aa1274290851d179d115624e822100e6148428e839b08aa1274290851d0fa9113624e822100e6148428e8829089a1f541ca85210a3a11565ed845512ce2da2226c5210a3a12741d08829089e11343f383c3179f2b8c5ed47e78a4214741e987d587662f6a226c5230a420f141e4938f1b9a37f422687e70faa0eac6b08583167e342a414c829089e01cc110849d10020e541d09309197e0f0c213950508521c145e781c123f212742f485210a3a11045fe4cbf9c2612146694c098dee109a5e7c5210a3a222450483b308aa2da2414c44f00e64c245e74801a3ba01244008829098a2f3e5e7848508f237da5e7cccb08d6331224ecbcf093a37741fb8e18893b148c28e8bb5089e1214039849d179e465c9848c6307f232fa5e7c5230a3a2f3c5da4bd982ae00aa5e7c49d179e148c28e895712aa14845df8221074201cc2278c091c260f4c23583bb07722f646fe4c0980e61274291851d12ae25542908bbf0442113c6048cf3281a2f62679c5210a3a148c95c8bbe981312741e185230a3a14846368bbe97b3115c22a84c50ac60f9c0158049100220a224ec51d0a4608842278bb5093a2ece5d9848108fa11ac6d784c51b452ece6d48475090e37dc2628e0e893b148c28e844f176a33cc5ec85230a3a01cc1108bcf07aa0f342c88521177e255c4aa8bb308aa158c24d849d0a3604cc0da81e11a012f66291851d0a422efc1108bb308ae113c5ec801118122f44a5081089a0327d4424844117993026291851d18122ed2679cbd1181318c45974bd98a4214742918bbf04422ecc22b895512ae2f3c1e683bb005601147994bb38a461474227807304422f3c1ea83cd0b2214845df8bb512aa255c5e484db0372128c32a8bb2979f113c03983a127d2148c28e8bb5096e0f1c5e744b7896e384a5e7c5230a3a2ed42908bbf022e113c290851d0a462efc03a8bb3979e18bc5974b698be2109c21683e1038257cc2b14b058376108426d4ae38942127c0e087050859284607e865529bd12c69b185168047008c2b142218a3e148411084b114224d8c5fd4a118442148428f84b1089e49243998bf90c562f62258c221089e28441d98ae3020612c2571d363044128460f280fd23da1bd437b872d094a5744258c5230a3e12c45d944b7890236d2110c51d0a3e2f8c28e851f0a462f1c25b938f160a14845fa937b16d201cc2278d1f181211045089505017a10b438285cb094a0fbc110801123ba2b8c1008d01090233ca68fc5230a3e14745e3852117ea17a4aea8c0b0c5e2d2a640cc811b4612346624c8188ea3202688c42708521c1467dc1c1094d337e21384290dfe06ec26d4cd18a4214745fe85210a3a5414646c4411411320623c8cb689a7134c26a86ff259502a60ae80a898df147c28e8be29873148428e8bda9047148c2908822983b27f42208bdc8963148c28f84b0979753042134bc98d461a9c2b14a0f8bd2478241cc8391b5e10247144839880e38fa411cbb1178618ac5e247f9941e18ac50647df8e0a107c25345418b1e19642b144b1979218ac5e5444b898a519c2ad845c888b103420891dd008e32321d0c44f0a82102422584450742103460e44458a4214746d48da30cce11ac61c84b08743112c2a085ff00e6113c291851d07ee0e846fb8ddd2612332c23c844d0fce1f943ef8839088a483c20880cb1b0632240c78543808e023405743a180e6113c1d0848508d64c2466243a1889e199c2a085ff0ad201cc1d087f90ffa1fec3f28823107611342d48543261218d41618cc4983b383c6fd846b19a1112e2a08cdf07ee113c204840d082230746ce8daf18f213149f8855b2556112c65b4c1d8a82104420685ff07ee113c2b48cfb191a3204262952118de0acc60e4cfb80e6465a66fc541081201cc6d48411232e3222668ce0f1bf60e8461ccdd7089920b69228a089053333c2428e0e900311f42458cca8fc3103c64c45418a8201cc22785210a3a4c2466c8e190cce121425887f910021f4c3be8e391ba647741e2802d18ae08cc1618d628a8336ec2058dbb089e15a42a0803d1c3d15062a083f31bd9150620383d71c0616847148df1098a156c9558e2f19b112de291851f0a4214745fa83b3178d112e2b4848500720b0c1d087f910021fec3e9877d107638e467c81fb27c6))))) (q (q (q (ReplayFast.packedGroup 6 0x684371c42b17e9068628d852102ae1cdc28f86e317ee1cec5ce81a100e61ba42bd8e330b4e2b62371c42b02ad068603986270dda068437185ff10011ba60ab872d0a3619941de863d00e514d637a811703ca4efc09a451b82ae10ac28f85210a3a2fd43998bf8877b055c1de873b0e5a1ccc29a80730c321bd431386e90a3e068437185210a362fec5ce8bf90b4613743f387df05e20bec9918b648fcf147c2908335068e0cec53c91a316fd1f7e35d932d2a1d0ef628e85350a3e055c37a86f700e6185c2908bf507660ef229ac0730c2e055c37b86f30dea148428e87df0a6a135ca1a81b90faa128c3fc8bdb14f614046fd846d08d2333c9818dae8fab055c03987330e5a190229ac15700e61b24379851b0faa14d439886408fbf109c58291e08a6b148428e8bfd18022f6c30b8e010bb214d426d47d582ae01cc36487330c8114d622a8e191c064c0c2368cd88a37055c039861708b71bd493d43bd99f610b20abc0730a6a055c30b83bd076634421dec07302ae185c29a83bd022e1f7a1dec51b08b5055e29a807302ae15fc2bd935c82af14d43f387d52492055c28d851d12ce0ef23eac39b07320e5c5e543bd8be20ef45b48bc90ac60f848f081c70faa1c423f3d24902ae31ba29ad24902ae30e224ec3b315c5113e2838532888b2e741828ad8844310442058dba82af4924227866500e6190428f851d0a4208845fa80730a361a7c222849d0a1614d4226815723c2109c0e380bd160a579494d8013185e477479941578a42147428f8bf5089a142c53d80730d3e25d44bb85f10c2e2d0c26d80f702ae134c51b87e1a6063cca29ac5210a3a088428f8bf500e6111424e897512ee146c26587e10afe15ec29a920d17fa11043f390dd14111f8628f851d0a4208845fa8073089e1994222849d0996142c53d869f0fc2134c9819387065e2e045a1833d1ae610246c647e18a3e1474290822117ea111424e850b14f603dc5a144d380e63364208840918c64f8465b449d8a3e14742908bf50d3e1b5a222c51f0a3a14845fa869f00e61b3c24e88390afe4c1422287e11c511276a54861709a5113e11080730c4e1ba428f851b034e068437185210a3a49245fa897712ea4bf42278a7b168603dc24e8335297e300434f95f90c7218ec3678a6329524d241f08c131059298e34f95f90c7218ec36791ef295206f41f0882d83361c4224ed2490a42088428e844f14f62d0c07b92fd0a3e2fd4039851b093a305c658934914c64b8c41680e503c204a48ca8a091866033c6394a638a3e14742908bf516ce46dc697828b170221360ae86ab065d20b632b92e3022a186471a815d0152431421181ca90530c34ad6449d86920d0c6008b9f0c7218eca9e95ac86fb21743e2837c889f492411085210a3a146c039851f17ea25dc4ba92fd03b220a4600815316861274416884d0c8a113c1a28b9f061a36da426c5210a3a186430a92e3065e2d9c5c0833f051634ba416c22124921474290851b00e6147c5fa897712ea4bf40ec8829093a0cd422786450c2a1474290924904424bf4039851b0a3e2fd44bb897503b220a424e8335089e191430c92e316ce2d0c6b6943507c2063c0cd87e717fa17a4af290c52a5e30523f3c5210a3a1104416444f80e6148428e857f0af61f9c6498bfd089e380c23b8dba893b147c28e852117ea054c97e80730c2e118432292e30af6324c5fe849d0d565492414c1530d3e57e431d94a116c2142c1f093490336064c38893052b8d1f9e03985210a3a15fc2bd8c9317fa113c6dd8cd91b1a4d240c68e0308de38a224ec5210a3a2e045a18b6705420a2c6a385ff1a91088624e81b3038208843f391ed0a3e147460588238caa47e23f3c49d038201cc33283b310464bdc8fc46ef87964fa41e944a788163262110c49d0442129c3f387d5084e131432a81c70a3601ccaf286ee904715fc2bd83ca8ddf01cc37785510c8520061bf884d0ce11bbe1cc80730dde2da23fcc0731c1e101c2078da9191215fc98247e7844212742538ae30fab1bf424d8b04894f071c0e0851b0e220ecc25384cd084d1bbe2bf88388d7b15442b0863c8c0326ec2208ae68a6b30642048c1a896f185c93d449d84420ecc216445babca185c30981c3094511566dd8e1908d211ec70184c51c51113e20485ff1b691136039857f074312746f683f31b7508863828b5680e71134924844d0b46088422680730e5a1cdc92383a10dde148c0d08509089e2e245dd8bb714c6176422a444f889a01cc39687370e66113c29184b708b617645eb862f1669116e291844f089a1ccc39680730e6e12dc92383a108b62e445eb8acd0dde0684182860088b7148c227844d0e661cb403982210e6e12dc28492470742116a25bcbd50c562f4a24ec3f70812367222dc6ef0a46068431585d9171e29a422ac3472a8501ce039842b8dee1bd4ae943bd8aaa15641de8b6880e71134110844f0a46148403984550dee1ccc39b872d1786301c60184410bb228340f3842b0a6a13147018bdf1c311156924844c80e711341108073089e148c290845b093a18ac22a853323da141c0d98bc5096e478222ac44f093a18ac22d844d044201cc29185210e6e1cb45e28455085612de4008bb2893b148c2908bb10442113422d92470742113c37481a703421b8c2908b9324921cdc3968bdd17c2) (ReplayFast.packedGroup 6 0xdbc37d8e1704b6465c2b985c727c215f43698e1d1c22570c30686b50b1224d43cc48018812385a3fdcd05055a476c3b993068ff3156c23147ef8a524d023f3d33d054d1f7e8ce84968f5309bc91447a5808231723cfc1b5038604ca3cdc7ef10191d9e38d814509e22bda3b2c6a124b51d7e2a485550c891ba639a81dd06b20e2a02ac33f00a91ae631695848d230c14902464d8cae1a2a319c4c708b9184e76295648c23154c2ad82a529b917eea5d8a9c8a47148c7b584091e7d08d62d382348b0b103c2068f3c8ae3037cb004523881610448a9451f881610448a744d38e0a562c176444f8812113a1b1d5f721220ac47e74317a3ba0f142a694ac859b11a42408f58859742ec86a84771f4d0a4e20884091e6d0a461fc916c84c355cc7af83f922d1097e2a9854b0b8108ee2ab854f0b81081e2ac85510b8108160f695b882cb47dc55f4163a6f64f54a414081a6960642005c3db06de0dc41b9851f001602046b882ad15e90206005851f04aa096468c8c771b7233fc8ed8773260e512415882b3055232d46df8c471aa9002e28f836f06da020463b803700160ac415982ad196a36fc6b88db902ca0d84367816282cb36e40c68163883236b2040c25704b2134a005c51f06de0dcc00583131a32507412b8d9b1b72101463b400b80160f6c6b8825504b2346463b8db901024c1c92a877302c6081c10088b70e7d058e12c8c771b724c1c3b982551a32495404083db06e223b439f82031515002e1b9837107b6147c0b1800b051a0a4457981651ae2095412c8d1918ee36e411d8573260e1dcc3b882051515059628f80df1b420db41b8828d16121c0c1b786fb06e60cd4189833b10563464586941d29424f7436941638a3e0f6c1b881631b7e05946aa822305922a2a0b2c51f196a036c11c83db06de0db440a86811b6630ac6d3822719da56c423f816102ce36b43b28d7082c7147c65a80db047230641ed836f06c60db431385770c1a204c3b9877b0ef21ddc8ed879124da206c90b8293059a0b2c07c816102ce05940b18d7104aa0d8468c8db90d5e0c5c2e391d70ae218cc130825f0e3a206228fc36f06e234cc6f2928926fa36849388cb489a72ab46b8444f8816101c7b24367808251940bc91fe86330b4c7f6914508ee45d2169cfe5090611b489e41a7822a0dc438882ef06524caa0a4c1491c76378c1fb8e2a833f110c5644149a482323a0a3c46d1761043617190e321aa11d423c90bb26123e9a07dc0dd08f2182c229405585ee0a2c32686970e2a18b4898844f033e1e6c4228853106e0b14a4286710d761ae407a803908fe159c26e810d0f5e4d3418d8319034a068c0d3813d028e05242e3944706ce1e943d485fb0b0a0b4c119822701f61d743af87fb09f212cc26987710e7e1844249805489a7134c454894303ba0d640ca44d383d222844a484a783be14ea169c03903f24f043bd410d8c5a1a5c38a828b05ee113c42986b90d76137432688450ce2159c2d0879b058a521401c80f52262067c41b82c70cca1e8c1699447044e162408581ab021a0d9c2ee85fb09a6129c0f4830f2565134e23f84fd01f61d9c2d544a795ce2aec39c8606833f0bdc145819e889f1e7c3d595308743054c0ef8509032908861b985f30e21055e72382b31cb101ce110844f04424d8c1d080730afe134c28f852302ae14845de91dd00864c0c29a85168743129c1d043bd822e4aca1d0c157074248e41de44d38b460882253c221089f1134227807288ab1424348444f82061902226c72d089d08860ab80730a46148428e8bbf0442045c22684a30c2619549ad444d80e6088430b935b0a4214742918157177e01cc3748221078e045c2df8681179a4a6422089f48443148c28e81570a422efc11086550a3e2f1c226927b08ae115425383d500920422253c0410211115628e852302ae2ed42268a65165e03dc26942218a4214742918157177e088403984550372190c30b86130945115611081570a46147c28e8bc712ae25542908bbf0dd20ee45e484a709b61154008807326be0fb2253c0730442533a22ac22123ba11541ea43bd877a129c6dd4455844201cca67807b0dd20f14290851d0a46055c5df8bb50442147c5e3895712aa0ee45e4844d00e6136c93d86130ac60f9c22a80af0779056e0ad8bd88fab00fc64f46e98a3a055c2918521177e01cc374861326f11ba628e81570a4608842908bbf00e6045c03a8642889b148428e852302ae2efc226855507721ba2226c44d0a4614740ab822112ae25542908bbf00e6158c30b861324f5113628e81570a46147c5e3844d0a160884039873b8ab61912374c5230a3a055c039851f178e113428582210c7a14845df86e38caa4de21dec411077914d608b851b83b204ca226c8390442465c03988392606148c28e81570a3e2f1c222c15303b2064a110c44d00e615fc2a58157244e1114039857f0441111664c83bd881231e20d0d2770d75055e0ab842b088a14843ea851d12ea25dc0d083bd02ae1bdc039851b17fa110450480bd168d146e398872b0c7911163ea85210a3a055c039857f034215ec41c86c90796113421083e312ea25dc37d86f70a322f6c22a8411081231e40568185237a2cca0d0c1570dc61cec0d0851b077a147c290844505e214d2371c1570a3e147429086e28343055c28f85210a3a)) (q (ReplayFast.packedGroup 6 0x1f044bc8879110610ec4a98c09249124264b084af121225f2609c9790bb2554a601d10f08d243f24b2c965095a25a25ecc395072e305256cc39707320e6c8b1849322a928be183864692e312ac4b442cd859a3cd42358f3e92cb0e541cb896f12d20f2c1e685bf00f625ac221887e92130e541cb890912a610dc1e585bf12f12546236848321e5252e8968493224924261cb83991212541444149098886300c4bc48fb8d2a1c6c35d48f58d9e1912449c1bf0e21221e56c8f3690e3195c17441df82a20caa012c3950732009460988f503be305c8a041df815626240ef84e109e625920efc98903be222c443850d09da224a0efc8711312077c4a888fb03d24a5c40286f50e66534c4b78971279e258247dc99509da260a0efc9890a1a0d7c4c184e703bd21c64c488fb015621c44a584ed09c2242428688fe9297157c2a78395228210fc9a888ff17b2143432248f5982600940c58a2f015621c421f88ff0a1a252c47a4a2f982600940c58395073228bc15e8fc71fb20ff47f64a2f982600940c78a2e9297157c2a786451295304e1ca839918252f1615f82bd1fdd00961ca8399004a304a517c395073228bc87a4a57978a295a609d39f182644bc2028f36983341cc15990e2982f0fcc8b24025aa7e009400b960698270ff46094c158b7e0f2a609c4171e91302e112903c980f1bf43798686980b0d64346494b872a0e6c96e9147128b3fbc23b917692731bf4369487980f654fa402c939129625143e08397073221e44a5453189fa074438c84a9250620142984945872e0e64489894498070e5c1cc891292730e5c1cc8879888221e4219950512712f7613e8bdc980320043fd4bff85c2087a5fdc2332ad52fe60ee835d25392f7613d8bdc92b710e4221895a97ef0e641cd9338914b229428184fd12d1229645284f511552f7613f8bdc97eb03dc31894be97bf0e5c1cd8c6c97bb10bc49c894b087621e211dc395072e08ec1e5442f8bea0e5c1cc80c7085d2f661ca839b13ab45cc8a08475230126260a9937292a313fc2738988927b22940ef87c7872a0e641fd41df83be06ec3e38969127a02ac43f493d927a10e44a8493d872e0e6421785e9125310f44b549138bd2109a3e3c0ab03be06ec43f839707322754214896b087625420efc8f50abe153c3e3864512e24dcc4b281df068a24f414184ed12d61a342ec95ef2319077e2af854f0f8e1914489896903be56f4af791a092271f1c4b8937312ca0e541cc84e321ee446a3e3c55f0a9e1f1c32186d88f8f4dcc4b2855f00522f6448982a3271624a434c828b07361a340ec8943127a56f44b082f3066e25a432791310f8d2f662af802925c60a94350939504ae4d625ebd455239e03b48f74bcd8c3e11725e5c30b26c92f1e0ec9396978b0d1c1604a578582295c6844bbda1860ae47e74bbb9f7e0b0c8914bb3857e1fea513ca272b3d2e761a992f497270c1c9664b91a3fe064a5c7c4e109f613cc537499da42626725c3d4f5298d2c6e2bc8b1a9703110421989b496ff185c3224b759fde0acc7ca4b6985760adc88b4b678e521a2a0b2d19902c92a26a7e8a8914a60d1c5c34a8986722a22565cacb08722b9a5b2c8b701e247da5b0c733244918a615c84830c512d2630b8462968f023c04885d4966b1c1437b868a87cb03041f24b338c7218ec2b14b1b807a30da586cb51087e274a584d47b230512fe25f8b05960a3ec42408fc0960b120c24290fc96070dcc05f809503952bee1a48b7495bf12bc2548ade95eb1cbc6534af3a17211ac8614ae39f9e11f47e44adb95b63fb42408ffa95b7120c246918695b30b347a984751ec12b262cc865507811f8e0f6805d072e00fc3f14aad88223bda446c88d12b310d44ac451f8a3e2ab47b34a79881229e2556c51f08123cea53cc3f7226529a67e5848522a1298e2628514949310d45c54a43886a2b2251ac589203128be1f9910092ab11b486f43e587ca4782314c5790c5125262f4950a9287045c49ac6550945241e17e8b0891db0454a4848b78cc252ca454c4c52a4122860f195b2908b0cfc145938127564dba114c04f045105960b292e8845308a403844c98b9e13241f74839abd6118a416c2c3193920ae2bf86449053185c405c4c508c5200615982bf05863e323fdc7fb05620af484347fb9f820ab47ce47e98cae575a3ccc4ab0ce91cee19c93128d1b1cd4414428d8a961cea104c2330fd1059e0b38c870822385a0b3c16704b236020b3c801001606d40de8335051a332410486d50d1a059c9f08c868dab4f840c8468d8d1a20ac1ed8373145e080450e468d851a0af466442c1946a295c5308a4884130a34664836f06e20dcc70e82c1007215dc34681fd0ee61de43be881b1c2e1ad49078b1b120e2c3457d8df527b2350406d860d06260822346c3350d191ade2c49418851b2004005930306de0dc49be8d41055a0cd438186fb036a387414685391c1a1b5435b8b4109e62d52146c7991bea039c70e857706de0dc49be8d410c1a0ab419a87030df60dcc51b8e170da6321c35a8b1b006e202c3fd8907161a2bec14687730efa08261048d228f3338741b7837126fa3504156833503861c0c37d870906e60db422384a31c2e1b4c35a8b1b164e2d045a4833908921e645218b4f283a35b240ccc2910811e666c08d230626200400583db0e06) (q (ReplayFast.packedGroup 6 0x73c469873b0f861eec3b687ab02da237c45288d706c24d344c680f5056a1fea0b6c35d11b2073c39d87bd103a1f0c3dc876d0f7e1e8c4c4834703d605142788695106e4a2c0b684c111ce0ad422387e9128623549b788dc931b0d7446c850525b1260e4c188d313130d7446c81eb06020bcc47387e911a9260e4c187bd103a239447488d306ba23640ef88d706761c942ec94b911b5260e474835d11b2077c46b833b286223920f3c1e712e125ce42e87c5105d20de27888fa8e770d7446c834503de07ac41b82f105e64b3446a41df83de07b41a981de83cf0d7446c88e503ce260444b81cf12e60d5436786cb11ae234c29c88e10e761f0c3b6855711b525ce4c088e506ba23640f781ed25aa260c4b9825a930326044c1c35d050d26061af897783da22ce055825a83cf23940f388e10886078443641e786ba079c143435d83de07ac1ae8b9311a90d7646988b3061a1a341ae897711ae56ac1418359050223a4472889710da1a5c38b8143039a2fd446d48b391a622cc14188e4916725dc46b88e700aa23a414588b306ba07bc2fc85a7040e0d6c842435d86ba25dc46b856103de154419a898111a60a0c47288b30d1a0c1c473820711aa169c145864321452606469897711ae0cf419f889717f223a21aec8d306ba0cd434688db0c5e239a1aec8d306ba23a431688e7061a234c4c088970c4e07bc1ac919c86bb260444b8bf906ba234c0f781eb11660acc4009007044a04b47414981930223a4ad5898111d2234c4c181ef03d622cc1ad82831002081c4c2c12d2ab5260e46982c311a605844bb88d703de009c0f5801502120c343f488d505160aec7c5498191b618c4469497783de07b401485610aa2234c1a692d506560cb447481af0de60e2c4bb89810c8a1fee0f787fa930323a44bb889711a60d242b0855103d604b4346863f116625e681682251d6525de469862d061a239a452c15d114925ce392809b04fa225c46b833902862bdc28088da92e315442b0864492df17bc13c46c1861a190218bc043062d1afe36086dd0d7d25ae00b95a524d525a614b833292cb17d4a7b4961937e26e425689ba92b7005c39885bf25bd255e0c5894b811a4c824a2d2d11a3924f62c4856d044e16b248ac03b122924b659d8443139924a61618813007232422cfc6530b3d246e01d80dd122b499c1cf4861a5ba2184ac7894492131c6ca17837891ff02bc990803f278523e612a83328b67005c35286a90b65238e240846b2275119e23e847b08ce44fa465c4eb0a0613dc60648c586822c9a455c1d1039e07344f448a583de07b435583329117070441148838bd221fe39885e290f310fc43b4817887e2242402d51b2b291f1e26d84d50d3e14623d2c0170382030406281390f4a04d23acc42b241918f631e8345068629da31ecb41068e28e2012c5a50321005e00b80248abf1cc49ff455789ee536a2a7c1e3060e1cbc1a8838a8737095c9ca439784b21b621cac3f721e10d3ea3c92c5226e101479f423b9f020acc7c44029869e077a00fc3812ab5005e5ef823b073657041cb80170a9e265200bc39704760e6cae08969003e22ac014801717ee260c27583948a9f08ec1cd95c1072e25a400f8029002e22941cac10907290e6e11d85a318550e6617a94e6872f2424254852d12c90e5611d8395073610ba00fc23b072a0e6c4c48397276e007c4b9896112ee137c1cc842fa3263f24236913a87330e5c11d93b7003e25dc4c4897312c2137c1cc8915118a23e417a842f025a54fa217c23b072a0e6c86b846921790e6618586570fd246ccae792e500f610bc4ad8882803f08ec9db89890a9e0e6411d8395073612a44c188ff0892232c00f830b0fd24b945ee82ff2372435a00fc8cb0476007c2ab839b1236087c17a855f21ae40ec09682251d85157e1ca839b08f646e4817812d044a3ada2a7c23b276e26241ca839b073212a48c9898308923f1423f913a87332f6411d93b7125225a21cbc23b072e25bc1cc854f0b4625a22a7c96f0476157c2a78395073612acac789910a6e18f21ccc96f047626242af854f0736190c1cc84ab1322261429b899b2bde56d21ccc161127a06243e343978476157c2a78395073625e44b089770a6e1f044c0863d18250dfe2338fc4847708ec5ef89091296305443f898d12e2026c1ca83970732232c43c888b06fe22ac0e683cd00d610ec4ab842f0852238c97280b10fd2034448d921f0eb10dfe56c8c090a420e641cd818f02f6306c346891b100a193c39281d305f20dfc3df87bb0f46205c9b7868f051235b419789830d3224b243fcc1517be2424254896b17be21fc4844c3384b21a3260ac395072e305411d8bdf185724244b88bdf12de242211dc7c1020608ea614c3470ecd306e0c5818517952bce579848108d2436a60bc1d9032225f60dc813488a34a0424980df0c1e375c228496f895212b44b7497992c212bc4be494b929625e24b8c971132130261b2836b17ba238a56cc5df0bc2255c21788e290ff21e422184a910fd252e1ca839707362b64604894b080a306c79a4ad9872e0e6c60b8ad907fe3d5c2498f44983b0d443464c1b89263cc24a5c395072e0e641cd894a9813105c1fe8c08982f0e541cb839b227a124c8944c09872e0e641cd8f4109263d1a4bccbdf1211254e37a91ec921324244bb83970732) (ReplayFast.packedGroup 6 0x88c1138e7f06ee1eec3d58691063a0a1c4c586e701aa550c2088f008e3307b40f7904d03d640040b6825d0aa2156434882870e32260411182271cfe414c83080d5079217049118f0120ba1994831803720be0acc306848127cd1c6621e88cc8d2307b42f1c28511cd098e0f781ed001a4b5449581ef03da003496a8719124605b412e828703de07b400692d5117605b443a80b3113a0744395825b013610e449285e90bc6098c100890b0d221f0c3ad80d113021d9e1a188ee8d2307bc0f592050d220bc443889308bc722ec3c587bb0d22178c498471983de07b400692d50d270a14167c43d125d080e0b682011179052e16781ac827f248409f8973113504fe44d890b106e229448b402983d60fdc1f9902b005243ec11383c9223d00a638c8eb0803f080c495400d8052003409f8693003e51bc4bb814a8d271a4c00f816d04ba22c44bb87668d7b43c420491048d2722440f688b304ca22540f594b7115e1af447088a284cb0a142a8855911c9052e3c3816c82831ee40a5413f80520504132813f13260cec495413f84ca007ca3781ed0d260a1412d8817067604fa349c01f02da0974143801f12ee51ba132c01f28de07b413289408a7710dc92289368283003400f8141113e250400f81ed04cb096c0558878828300340a088b11326565405588168283003438d82650f861ef43ad881d028214ecaca809b0d2602ac27c816d111202cc0e980d1081a1c660f5936a8d27229c27a88a28a7713e4464426583de07ac1bc92d705e2236c46441418e360034014801f02da09740f581ed02821aec12d809b04ca232449588a701560a1c44480b303a656dc3e1875b01a201acaad85bf131e532c4b3426583da096c132951b08030a1421e88ac84cb07b412d80ab087e21bc318887c840704fc44e414183da1a5c495889d04b604fe055843f10e90036014801f02da0584a378401100a14ec0d28143028204fc49188bb10ce24ac41784fd0f861eec3de876d0f16207438c86e70d26099c132820304821e2400681f111dd1c6638d81ef03da1aec12d809b02e203d4400453b803e00a40b0946f080220140f5853b0f661f0c42d882f1246250434b934d0e32074427e86bb11d223c45ad862d121a1fa44a648e9856a23c229dc76d003e00a40b0946f080220140f6853b11d2250229dc76d03da14ec49588e9931a4eb2400c80111dd14ee29d84fd0a06259a402c401003e00a40b0946f0f82201445e88bb0a0a14ea402c55103d615640f6880504b60354aad88e5a96e1702470c62b2b0914ee38d814303da13c2200c01f00520584a3789330802050c00f894f03da14ec4c9872709e114ee2008891050a050c00f894f03da14ea448c16d003e1e1e12e87678f820a1a29dc9970e4a13c64c68af6880313742d184fb132500a600f81ef03da2294196832b00521a3c379813d035e0544278894f11a224844c388b105f2073c200853b0ece130a29dc8090f8a4814aa289930a76265a200c16d09e2234401489210402007c4a782f903de07b41958151116204f412d809b08020d0c482476789ba139429c89928803073c0f5837720561f0c3b6840102dd13c6278876703de07b41958151003e227c1a288988ecf13c41a38349003e23c2001c60f00061e1a278c01f02da1d9c278820111211d9e0f781ed0656054401488a5121a245c3b3889a89e307ac0f790070052007c44884f105ea0acc1589011205a3dcc1878681130922460f781ed0656054445288bd118e22543b3c98d0ecd13c60f781ed0656054444c88a51122140c2788962912307ac81388a503de07b419581510a2d007e140801e8ff70a2c803430983de07ac184402983de07ac0f6832d06561bf4a55401fa48e2394141801f1122110c4cb401f932a1fec14188e90aa2156447081ef03da007c480833f069224bc01488ac91d326543fd924711ca110c56c88e9003d2b6614185510ab223824cdc14317e92656141924711ca264643584431199263604d825a8ff70a0c92388e50ac207bc2a8868d040e18fc4c688d1119e22d4316919d025a1fea4c6c5510ac218fc4c68989931221ba4c6c1ef03d646740968bb3100256124c4c44312010c261848870930707bc0f58b92930307ac0f68225200123a60f781ed10de0cfc1a48875005221a2473d51b04b523964c988e511fa07bc0f6833f069224ac01488a691cb23240f582831316237c346898f040e169c81448e18d1a170246fc8c902da07bc0f582011726246246ec1e32539236e17c92cd12312366ace901691af4b3445c401f83d6007c73848d583de07ac96648d3927613d427b894f06be227a446c72b0c0d13ae80e822721d50816275885482db05b413f827d040a1a54446489783d621ee5fd956690db0cecadb46958866110443d4205818e17d410241e7844e3caa0b6c16d050a21b43e0843f11c105b60b681e71302225a1aed11d0566420a0f3c8d303ce03dc46d41e786ba23644698343039e2394392898906f61eec3d587c30eda05b439d88d702864b640f3831b0d1e1a5427d88e08e7707bc0f6835525a9079e1ae88d911a60d0c0e788e50e4a26241bd87c30eda4b6414588d503de07ac26e816d03ce045496082ee8d2b0d7446c88d30686073c472872513120dec3e1876d25b213740b681e70e5a1b420b6c1e706ba23644748983112e)))) (q (q (ReplayFast.packedGroup 6 0x99419a825d0ac207bc2a881eb121a0a1c18281d306ee1c8480294050f7e23ac37585dd108e0acc80f86710c7e168444642f983de07ac43882f90a760994006856103de009c2a881eb002a23ac15d82b90552403c6278f6e8a770be40f581ef10e223ac13281eb03de40140068561004e154400a82b105663dc4627901e85f3003412c826503d61e643fd800d04b20bd417c886f050a0a044a381030a7625023fdc7fb001a096413281eb10023bf411782311c8a3bec1e484091ded2006067840b04ca07ac2088e7b206a08c41e490468ff7003412c82650f7b07ac3cccef30822407238ccb3510fd099613281eb03de1c6408a82ef0ecf1bd4924471f8bfe4f5a132c767001a09941c08799128207ac0f78719116e24fc178816d04ba0a1c43b81150fd20bbc32486f50e0a19d64a684ad0e3e075400686070b4219d4425881111a656623ccc719001a09941c082f1066a05b412e8767050e007c44492d70e4e1efc42381eb03de22dc44081150fd20bbc44786490dea1c1425694e90c0d007e006838102da097414381eb03de22dc178833503a60ddc3df87c3108e20443cc81150fd20bbc32486f50dfa1c14303801f12f6257a00fc5a10e4e158433a92e109ba007c368896d09ea26623ccc00d066a0bc40e983770f7e211c0f581ef116e25d40068335022a1fa4177898f0c921bd438287210c0e1684a44879912bd1e268f783608ecf1c640f581ef050a1fa410388b70e4a00742ac807b248a0f041e94719801a09941c0872502da08041878767050a040c38c426591aa09943b3478782da21cc006825d06b20a1c3e0843f12311d9e3b387c102da09740068287070a49223b3c16d0402246421f887284cb05b410088d50e4a0a143b382650e33491438c476783d601ec738472584b2003238cc919121e10dc48e46e78b7e19549fd46bd9ffe089c82c46999de6089c78d4693837a224a348c71b10d9155e0e885568c6711f4471437586ea295a2f1c335176515760aa89688a3b187c31944f1860e2282272c56d19f1100632895c487cb17b41f24315802e09740b692e6859f14849ba42638e36532a101c5012b110506242956e80530cdc5304023818a546200fc5bf26b5003600b800d0406098c286872b059e15842a8855d0ab207b412d92210046007c464919700521af200fc00d04c61cac101922105060a1400f82cf062a1a64270843f10ee21ac96b87c30052050218ac43f1109098e18a84e5003e0b3c0b681ef03d62334480826308022472131c98304c51396220801f04c60b3c0b681ef03d621ac4c1886f10e6100610087fa863b423c2088f08859f0b3c18ac1ed1166080a167c31d062a003410182cf087e14344a042cf859e10fc18e42cf803e0cdc16788fc863b0c5400f8877066e21ba00fc20302c207bc0f6800d25aa096c286801e862b0a0c18a81ef03da003496a8875088224ba18ac00d0406098c5fc8315063a23342008983123910060b681ef03d615641458201057e0af48078f6f2446402c119812d1cdd0c76131800d04062fe418a816d03de07ac2ac844110d6260c439828b04020afc8079223063a402a18ac86f08822402167d3630019080e00693630405098e0b6825d050d080e0f781ed001a4b54101831504c60a0410181ef03da003496a82cf088621d4434833d10dd0b3e348820303de07b400692d5125e0b3c456431d8b4e1a3444742638d22098c4a3843d12810c564958789114d0b3e19e890084c707b4006820303de4b54131889d066e2262131c1ed001a080c0f792d506721d9a101c1ef03da003496a840109e2080c485889b04c6243439382cf0e56096c04d954d09ba139436b869f122d0b3e21e891c84c70a04141887308862472101c4f103de07b400692d50406098c167892305020a0c38c42cf83de07b400692d502da0b3c10088ba859f07bc0f6800d25aa0b3c0f781ed001a4b540b6828510ea02cc28e426383de07b400692d502da17842f1892e8407080c27881ed04b6546c140831c840707bc0f58203200e098c18a84f103da1c9c12d902b0136546c142840d087a2bdc456451da5ae48d4133420389e21474101816d04021c9c0f6825b0136225427d954c8a3b05b4100828105062642278c401123205b40f781ed001a4b5449581eb11920804803828b11f910060f689830802250445384f111120a144c58725131a07bc0f6800d25aa24acaa6850112cd13c60f680cb11cd1006278843f0a3a050c200451d83de07b400692d50d2513c64c1816d0a3a02cc2788877063b0a1418e44f182da147405984f10803100443444f18e4e07b427d84f08a3b14740f781ed001a4b5421f86938d2621d228ec98303da147447382850aa207ac2ac81ed04b60354aad87e90b81147645e87272ae2225428e800d02da0dac0f781eb03da4b5c3e1825b035a026c085954d05de13749a1426384c60a0c13186e711922334140844310d51b9e13181ef03da003496a86e71256229c3c38789867a23f23c3c1eb03da237c80046e784c607bc0f6800d25aa0a043738719925e110c43a46e782da07bc0f581ed0d1a260c10389890dce08041458ffc8dcf07b448f86e7123a169c83046e791360cf4475426384c62504348831d887a251a131c263063a0cdc19c8898863b098c0b6825d03d607b48008719114e23240a181cf1302) (ReplayFast.packedGroup 6 0x415c05440a7802a22d4053810b05e20054141888505e61e72085c015014e042c435843f094e23220a5cf1f05663c12085c015014e0b1400683350506221412c886b112a074c1bb87c3021622ec452873b118e234404f8c2882171db40e9816d0166005444a800d066a0dac0f781eb0622050c1b0814b117222dc4618521035a042c17792c109ba498c460414b8286003419a81ef0516027c9e4840d1e1d029e0b6825d001a005444480a7061222e41438881119a0d341ac88d10bc222ec44a87170d2e0a2c0a181cd029506ae1618f8a829705b4059800d066a0dac18d87af0f661ec43da87a30f1e210c0a581ab0dda0b520a5c14b0de10c2634a801502da09744678309050d029e34a801503de07ac17880a710e2233a053c88b02da09741438889002a003419a835b06b2233446888910e2e073405388c091170054006888b05e622f41a688ba9117005445c4695802a1a5417882f70f3b07bc0f588d68d2b05b412e800d1a4a1a5400681ef04b20acc83c84111e091a56162816d04ba07bc83d8287002a00340f781eb259a0d3445c828b11750b164458283002a15842a886430d2a222c43588bd001a0b1438d872711a2232436795c0858b1cc445e800d0bd2189c29583352b6e1efc3ce888f11a21b141af873b2416225445d88c1117203dc17982c4911f1abc4b8488b92e222060b6825d111e003234ac8890d2a2564444888b08722202445c7c11115224e340935a9123005444a488f86b60a1a445c0151191222600a886a910b005445e4881802a22fa43ec265026521e62bd864490ef0194a1048758b7a16dc09f48738bba064a437c807032521b637986ff0b66181a434c1d90329219e0ec92af0321218e0ff92a50b265682428c0c50055029e34b899a814302840538264909710eca494837893e4dec32c82a2903315dc15d82311032349a2d8c1b300ae48ba191c32306c116be1af81988a7b16c429e85ae805f00bc03848178b2a2bc200bc01716651f5600b87d49023005c5e44541802e15020adc01702b5020600b8080900f005c9a54805802e572a400c01719091fee00b95a48feb005caef47bd802e56ea3ccc017264d1e2e00b95f88f0f005cad446db802e555204cc017013117c600b85f08ceb005c9dc4671802e1fd2324c0172509177600b8a408147005c0514563802e218a215c017259d0e6600b86da85f3005c927419b802e066a168c0172459099e00b91be84cb005c8de41df802e4702015c017005504fe00b8562816f10ac924401f80724faa00ac00d04ca096417c8381003e0b1c09f830f016e25c40068561004e15440f580150d9e313c7bc8f7d08323b6205bc0b703be25c439d88ef01ee249a0efc971001a1cec1af889c816f07ac3408b530cfe19e400682f103de02dc4b8835f11320a2c0d4cef10822403205bc31107b600340b083610d8a1c442ee80b711e203dc49d40b7801a0cd40b681cf06ee50143df87bb0f461e2c05b826703520b44145886f248a23ca09fc01f058e003417c8381061e007c00682f907020bc4132833502da04fc0ef867111e222640e783770f7e1eec3d1878b275e02dc47b88f30caa2d5a0efc13f001a0be41c082f104b209940ef800d066a009c0f581ed002a042447888991efa3b647b681cf260e0ddc3b987c323b61db467f841925b1077e01380150212192209fc01f05f20994006835f03be19c409f41df801a07641c082f107b60cd40b68561004e23c4482871b06f21efc3dd87a30f164ebc05b88f711e6250c23181531116475209fc00d05f2007c1af81df070209940f781eb0c920634ae08675073204fc80682b320950e660f781eb129e248c1cc893a8ceb07bc0f589671256264c1ccc28b0c62403a09fc00d04ca19240c6817705f2007c09281d906be0f6c0b681ef03d6201c3df87bb0f461e2c1cc80b7027e19d435993b512fe257444581ca827f003412c826503d63bfc20c9044803f003417c838105e2099419a8027002a007c185890d11d604fc3388649122204240ef835f031a242c49095c10d2e18c448c84f5121104fe00f82f9061623ac0068787027e0d7c44d80f712211e1e3cc801f05f20c2c132800d03d604fc1af86cf11362444ae08f7909ee246209fc01f05f2189c006838106162434178825904ca0cd40b689210e360de43dd878b016e243c09f92450f0d04fe486800d066a0d84188813e8f3300342b080270aa20054627467585664022338c1ef03d60b0c158900e8c9307bc0f5949c803f007c324841104ca07ac0f7800d04b23bc42b08551092e0acc3218efe8c93007c13281eb03de15842a8900d092e0acc321904a803f003417c8381061e19c400682f9070205b412e828703d607bc08a82ef0dea1c1430381eb03de0be40068381022a0bbc324816d04ba0a1c45b82f1066a16843e0801f10ee220444481d710a1007e17c800d070205b412e82870f8207ac0f7811505de22dc178801f0e0a1bd4324893f0cea2502375c2b11ed919c60f5800d04b20a14103807b112e14ee208883485f3003413281eb05f219c429d86eb203a09642088ef28dd70bd417e84968ce30be4006825904ca07ac14282070f7a08c477d8411208d14ee46a82f904ca00342b081ef0aa207ac48f853b05060d6c48e820711d618fc2d3900b05660c0c876453b82da21cc17c891f001a)) (q (ReplayFast.packedGroup 6 0xfd40a48c7f183e4c1c62c41c9987600f40e447b1a856312423587b090c7325443895a083f716b40fd883f8216125c3d8810b0a4a14a43e5c4af09562d0a3d8c10b0a4a14a43cecb3b095a2cda34ac3cd0b22170225ec26904b50f762a685c083f7199408583dd0d0216f4018879d0f5e1ec42bb86950e7618d4420877d03f6089498e84bc8f63042c9a88dc28f5f341c3d78dc319c211a4a158e0a8f5f341c240846b28be32e23cec1c5036e1c3e984813287bb199408586f90e0e32543428c3f07ba21c4018940a8d2b042c9a845ad838a06dc09c4547920609fc96342518aaa190a0e4c10b187620fc62f41bf871a0e3c6cc410b837e0fd40a481c5036e042c45c813280e300c403893a6821709440e4810b025a3332085c5470392042c12885ad0f3a223c6708c6508d60f1c4488cbb194a014c2c58695197200f4a4093a68d2b0f2463245ad825a09422a3c251025a0724666810b111e319424983c719750726387810b0f5e151c0e483c70b5a124c1618dd88b5b042c38787af08da1494294852b17622f6c21c807b13f907262a3810b0df21c1c34281c91109151e08582c31c41072637c810b0e0e1a1434a81bf04a2072465e8b528393089c64a410b821606fc1fa81491c4a33c2038d23f00e1042e2a395a1192a089c0e49429021616b463d8da51b561ec42a48cd51b7a3664a24854511291ec608587b10b5a34dc30c81bf07ea23d40a445ad837e0fd40a48547192a5684113856d187e1b3c71294290f6249a42bf83c50cca19142d68619103e34fc6a188990fa62252085c5472b423254113810b28521f2c6fc847716351f2e1ce85472b423254113810b1a0e2c6a2a3c1bf07ea0524af1825083930fd40a48527037e1b3c292818f0a25042e0df83f502921b3c71282510f6231940858cac837f09440e48547037e0af4a2e41bf837e151cad08c95044e15b40e4870f0a4a14a46bf88971b0a363c01c846d10c635d41cf87cb239a251449e4863a7c20f1463a946b1aed151e0df857b04a2072434087b1270e336c0968cac839306fc12887b107ea05240e48c35185a0af430c8c2301ca28dc60f8893080507260e485470f620fd40a48863080631946a194e51915218e15e8d848a8f072464a81bf2b4208b461f856d0a8e16b4380d5ff104d151e11685250a5225120e4c1bf039208942bd82510d021ec4294852b270e339c6a592e9079a51349f08d3d080a31c20e4c1bf0af6094434087b103924e1c6a141c9837e09443408884837f094443181c91b260af46708e21114604b462f81bf0a8e4fdc6e1454788d22c6a0dfc1c91b26228c15e8ce10f62353c1288701037e08942a38d1691470af43d88d4f19c203941fa8149080628dc65041c9857e361415f82c31966094409681c89123016c9fa41c990c611ac15f889107ea05240e48529036e30d44518d75078631fc6bb8c7501ae124c06789fc91470afc1618cb3112230d401987d10eae1ec469882510e0206fc038854719dd01c6018804f044a01c2448c7b11a620b0c65980e507ea05242018a3718e9151e16c92930a8e4df2431c70f1c160afc6bf470f888e50a4a15888e84a309443878d6f10c60afc6a9486384a21c3c6b782c3195e0fd40a487b11a56063407288ae875b03941d6470f84a21ec469583f50292071438385270a56186438795a103fe0bb48db82a30042228c367943b0a9615fc1f88d591ad60ff46ae470f838a06dc09a857b04a21ec4695861903de0fd40a4870f0e02071437c81bf0e0e38948db945705da0cc49c3864510c6092c00b47b1855a0ac4144825107ea052444887b1195e3194af1879c8f631ec415983f50292389412c8ca107ea05247128e4127ee105c6e147b188060fd40a48e25051209643d848919122225e659889719660fd40a485250a4e100c63a818b0a21225e1288d531b0a14a42958681025a221444b92e927ee0f32442c5250a5222144a288ad95be2ba2128c8b105e207140db870704a207fc17688b484a322c417881c5036e56842bd813511620bc41fa81490e1e1c040e286f9037e1c1c4568e2529b20bac1768619270e515c431813f094e094419848b1916222ca457c1c5036e22ba45cc18d289d22d6456813491670ae415d8ce091630aa417883f5029207140db82bb056e353c6c980e5031a22be0848041027122b617883f5029246dc7128cc0914f4bac10f48a59ab2071438382eb1a6e497c70a85709147228c65782b71965228e15c82bd1aa522862c883c08faf124c44a87d71849227e1868360912322446c982ad1a9d227647c8360913730fc93740038626000a232c46507e1226665d82b11a75225e6778225186922562498d6091230acc15f8d30911f149c294879d28221ebc663488b850e222612a827885ab0b545da48858a4a14a44a28ad4910329c453684ad14e921c60ff92f090d710e45c44837807255723d9c4ad17e51ec665082b318e11ebe1618e0a8f3b1a5467082b319591a5616182b11a9d0fd634a83f48f1f2bac3168ae88e77182c30686ed9b4a50f469b43f5881a0fd46f746958a4e14ac91c944d0d2a36f420c8c7a8d2b104c20a8c9a894f0c2c32b87e90d16164c59f9229026e46cc8c844958c9e12521b5c2c32a010c26049812f2b210b5621c843b17d50b162969538835b20dc08d84a0821715ec3408d028153) (q (ReplayFast.packedGroup 6 0x3c54aa549079e4210148d642fb85f6125c18289069613163c3314b0392824c8a578c1c1036604d256fd1eb02651aa635486a510e92b662ee922292ef164c44b891886670ccc352897695ab251c7fa49858e0a1bdc34342eb86de072c175898494eb1c240e184a48fd71fac6124a618d4a0cca2eac6fd0ba9295e3fa86848bab17544a04a418d5652324cdc735107d266601a83c0928b1c2c94d46699eba19a47b041c5928a07124cbc8970431265637e832105dd257e71882a28d8f1b1c4af4993a95211724c8c9410395263e02f821e926724cc7d6498d8e521be235fc81d0d7d262e089806893130fd410f498785c2072a0d6d05703592616352813e8fdf1fbc32e813e930712347b0498189d22e8a4bfc4df09ea2e924bdd291066625de354813e92eb078c376497386e6205c91e497193e210dc500496d9eb619bc7b1496b82d62c224b4c477091a3d624b3c0eb2535258e7708eef08ea3b924afc6cd0395257678b86671e352566a848fdc929f3b8477683fd1dc52536246848b2281251e241848508fe45324a0c65f0cb604fa49fc265039124f6408815b09b124de21e893684431ca412e816d0cf2088400b493b8b9e072a49bc43f13ed24ce158907892632b6c8a2492f8cf219fc0e547d983b21f62496c82701e524ae04780c8924b249449591210cd6444a495c6690cde445a493c1d90321249685a90b10cce42b2491d1e51e652486006872b0f0e1b4a48fc59b17fd1f1e3e38510923b1ca43694919843e201c13381c8922f06ec488c1b30329243e0c2817b03911d5e3ab802e921b24b459e490b83b24752484d0b505863e7a482c0e511a1240614e813e91fb1fd417c48f9825e049c38848f7825e049c0e448f5900e0722479c0e5005523c62bf8b7e91df06ec0e080f291d71ca4474c2d10da1239e40888ce91cb099490841f59ab607d2471c15b09ad23862bb8039280d237e2b985771ff5077e0ef84a091b71c2437d868691af0254048863491ab0c7c192825a91a70b0c88b48d18a560a8a467c5cf07e113462688692918f204426c48c38d3e057a460c36f0b66072a45ecb7505860ac484d48bb82b222e60aa802a916b1a1c32882a29147011409181290e22228c057817500b122ce04a83ee916348f49ea48af8cea035a456c371022a0722452c30b0cae1ca45b386870b6e16f400b82f90bde129a451c0a70e22011433880ae91371cb4283853891330c5413c489780c6017c0e445ed837648dc8d885ed0859224e07886231945223e2bc8dca910b120c58d4877a59a520c23045758aea4bfa439c2b528e521c637681750391218e6c882b31a59212604981c890830b0ca8a483f8caa1a2a17dca9f1516125c17d8a8e806b00d443b4817806a205a184c035061120ee01a8872907300d44b54827806a57c23f3c03516051f9601a8b868fb300d45c847bd806a20e23d8c035178d1ebe01a87e6844300d411041a7806a069a1b3c03506cd1e5e01a95468ec700d4af44749806a4c5a39dc0350f791c4601a94f48e1700d4af54707806a579237cc03524151bb601a94648c6b00d48ff45dd806a51822d6c03524d514ae01a933c8a5300d49cb40eb806a03aa293c0350bb9149601a8b2480b300d402c4277806a09da201c03510910fd601a92a4873300d41cc43a9806a492a17cc03505f10e9e01a91f085d700d48fa42c5806a47a2115c03523cd038601a80e0839700d438841c9806a072a0e2c8ad15a906fe38a94c88343050c34b81a082930764a19813482170c142578db080ff1ccc61e406d874a0f2a01ac0350812102c64d83f31c7637ba01ac07f006a01b41e486f902921c1c342870b0c0e3254292852b021617fc7208667058a3b4a085c07f006a01b41e486f902921c1c342870b0c0e32541e285250a56303c3338dd91c820fdc6f98e3b28b650dc2498e0a80ff386c1fb8ddf1c76104464540359b5605243d78dc30e7601b408586f90a4a14a43838035192a1a142b486670c6a2fb441d807b239a46ec221889a806b01b41e3803500fd06de2c5877080ff05243d78dc300da1be43838d590d0e19ac67540358292370c6cc87af036e10746cf8dbd0ade38ec63d94591a3601fc2e3806d0a4a14a40968cb900f600d40df944317b506fe6cc81bf0292370c39d8493074e0ea43a486ec836f042c2958b28829301b40859429029236940db8c7b1c76367c0e283c71b32107459641c5829207146ac8c952b4208ac6d586f90e0e1a2c44241c5a85205246d2806d021604b46d58cb901ba341c01c93db0ec61de40e2814900da36ac0968cb91a0e042ca148da501ba4f6c3ae87e5078e15ec3408d991b9e4e1c69b41c5992a56841138d62836f026ca1481491b4a01b408581c50e0e36ac0db8cb908060f1c2bd8d9903924e1c09688a505d61e5c92f87d9112a33d20e4c1491b5650a46d2806d078e366424986810e0e573ca1b41b7829236f40a48dab1a0e50a46d280dd021632720a4c3f517ce0522036c1b700da36ac1fa8149039231fc64541c98822386a036cc4d02160e742bc83cd074a372403680cf0392322a0fdc775239a37420e4c5270a560fcc6ea41b78b5a07ec0db8c5f107e042c3328681192a56844318c3f127a502c413803d0efa21c461d41b7838a06dc09985770c4e042ca158c490c1611ac3d8863510821df40e488718216) (ReplayFast.packedGroup 6 0x430a697cd2f2ae934f62ff853c8bbb177409f4c1398263a6269dc57d258d34de2fa80c704f134d699a813e8cc7072c40b86629a6700640af889685d325041744d31a9ba4a4a697c4110812088c77b4d2d8902120c7d74d2ba7aa0f4a693c8750b9a17441d3416582ca0f4a692cc75054d348e9ea83cc9a3f5244252495d92ba3c7a68ec8971205346633e86771a31346e8fb8abf093e12842cd94909a330be438388789a2f42b415f90e29a2b31d41524d11a80648725cdc441087a2742540c5f1084d232e46584f515012c5658a833b16a918f631e8b9b163910be158907c847708ec15882c320a10dfe8c9842f08fe0dfa67ac67f0e0e33d2668d3bd19a111ee23d89469a17290412a884c9a132dc419f8baa8b0b089c7be82b12019113e22785849a0f1104a944d059246096a524ca49087e10c44f14a49949227a22c2c5852296104479c4bd5886611044f84bd1844e07da105c589041521ae4f2886b172d27ee5ea89fb142e10ec5e849fb886e110c4fd4b27964e36c45aa4d019e120acc79f4cffa2a60acc8474203840629c267dc15b1899239e47383a896f70d1c5bd4cf99292181a67ac6ad125d33ce0dc81b1038222240c84cf185b60c7c0e44cef857e0ab48484ced890211ac8794ceb936e10fc5684ce78bea542a670c5b9233132760dc8c9c830f061c0be81c892f7056c26d415582aa25ea0b2c16527a9175638285d497ab286c608843917a931d60748c7499bf43b415990768c9b1ccc32649599f560ac483b494f929e256420284171f85336e2b6933b03f13366362864498bf519c2ad880a89a3134462f4cd5aa0e186454fc0ed01d22a7c1504cd392760fba668d43506c1172e2e585cf0752097a667c0170a2530de3978c369277172c49d4ccd94e6269c2218a70999726bc54c8443152d332622b8934996f53dc65b4cc78d421912662cb3b1b622c7222fc4c508bd272e66284410866272a662c9d3086a2cc2300c601087e10f44de4cc1a93257ec4e5843713a132fe3628cac997b1b0c6564cbb8df2262265cc429084e4e3c0d981c12a651d8e98c8762996300f4658499186e2264265bc3df039532d6285819898cf0c9463382a68cbf197c59f4cb3a2863fac2469184996300dc01c8ee0995f05446314cad8dfa1bcc3424ca98b722134a0e46258e0a1bfc31285f087bb15541ee446f88de45da653c1ed01e24a24124802a96ef27946d88a00959706d40c84a83888610ec5bb4a6794ce26ac21c8a82833f525456594951096067a652c5f10859328e88b8fb90916444252ac5a714a9328665082bd055a3e62650d08505623ef264fd04f05623e1264ec1b10321230639888c0914b0dc44524c9b8a06530a48dc47712351e960d987a481030034040473b83b21cea558c4fb15612536242894c916316744584801900a2002627c621189d07460e891de9933046498f4c95807a4e9a5e4c6211791324e262854b07de00842a6846287eb07fc1fa45218a424cfa090c661024130860eb8c2099230764adf48378b1220da647c4ff150d32369ce8ab114e1321615e82bf1f5d2b8e06481c885270a4c8a2840b1ebd2b5620483f321a124060aa890088f711ec56a4947990a251c5714c8b83b24af44724c85a282451c2458fc698f331e47d0846d217131de6428c76991340c481b4309811e0c2256ac48115a931ee8a2840d228131e623484831f4928f663c8c7b068a0d1c51e4c87801a19c44934c85880e10348604c8187d20fac2a98c7f803248a263dcb210692297263cca8717560d0c5aa4b9b97360d2452c4c718c46528c8e74799a9b21e625c4cb8918e2103c7894901801a24041984c77a1ce102485e4c7581da072233ac00d0ce931ce0108159195131c65c490bc94a329446388b21067a2dc2638d2b706862c52528ca5d256e2942558c5010a0a2fba552caa515d62a5c574805515612c3ea078fb90562420257dcbef16fa0cec5cb49018496240419748c5918a2c3a014c02915f531be00687fb0d024aea632cc651c9e0ff472b4c65882e0ffc7604c638126094a62acc55006638f262fc0eb0f7931763718117078e04e262cc65516cd1fbe3f781ca98af1cac36b4c4f86420a82626c09507d5312644b9228988f16ec09f4c4186421d2261fc70726b530f617f8305092d30ee9ea8e7098731a8495d4c378d3e072a618c72b186130d637f86d69863523c36b4c0b9d8e08cc6054c2d845e088c7394c2b985608c41178eae985742c41198e9097e72fcc118822320513096246847921e50de6390837898470f6c1128c30983f22b4a4392cc983715248ee4c159a2a07f2609c22f044639d2607d3bd08c22902604c1ff04360fd61ed83f497ff4e9431d895a97f71cc4301867b11812fde1e98bf580ca04ca5f9d011044e42c25f3c3b9077624f25efc15b09a92f769d48a2497b311844304bc9865203b4153432d86620554468832c978f0dc4133802b039203b417748b382b622ca5d9ce9b046643925d2c5a52466490c4cc4b9389ee13d451647638ec657cc09f4b91a026089c85f4b89880e102c78c4b878bd6562a54fc36f03910bee54f82fa96ff1cac30386ff20352dd602286ec96b71bec38686069503137c540406580ca045c1e04b578dea4d5a5a9c3f71e99079e0f38ef49687152497c4b33812a056c1f84b2d84ca00ac0708134964b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ec1e84de5848638d234ac69507a9378e9a890a683ab0754a624de1a34e42ba6efc2b9056e0aec7e04bc5854624041504b6996d2432a4f0c315050d276e63a829e91a72f1446944ef8a0a13ba1dcc3b9093d26b6a9a89db13c20ce44d64ddda0fe0acc8834dd99f760b0c88e4dd7a72a538a469c8d31f712f4e6008b0c97834e3c49b4a199c860b0c72c4a0b837622cc21440c5a3324f5406249f993f2110421a8bd293f3286421989f893e727cc2208435178127ce505843313e537562368485221d374e0f28132963f3ddc8209271207128ee5898a3b163d37367f4918108f245ca463d41f02a6231a6d0cda1235201a24a0c941061d0c7e18f83609b9706040bb8058982330446604b33837610b45994a1b85ba0c840e54a17942e10f421f8a1a9b9321442164dc39f620b0c87e4dc186de0a7a0adc15b09b516662cc934e922324444f5432386c20dbc19147d590a21f542144dbf814e30bc3ea438387061cf2513ca2715a1312662492288647072419181ca9b6f0c9c6be4d919d7e0acc7424cb9a256358481b4bb797aa280c21a8bb68a8315049bc4375801636a40b38d9106e914be2978a3c89df13bc60640a981520a825bcc2991b6d278ea0e8cb89223278c4f4406180c203222f6c42d0bda244221cc44308722de25c9cb9315a136860068da1192133b622e8860980733b46014dbd832e4a346314dbb814a36e6056802a8a0302940568500971f0b6471b450183b219c443e4203971e14041014ae3866e287a52ccb1d16d60cf452c4941928236ca062c429084e03142cb48c7a53e507c2aa88c693eb225c16f8ae2926f24dc4fa4db795f22e6a683c1bb0366064258ad27b0e122c52349c2db05ba0ca6194869303912e2e5c58d069b530db41b780289a0f0afc611ced5044a41225c5c2bf118b08cc1138e7c86eb308c6d442c1844e396a014c8c505820dd401449e3886e110c4f148c586ea231416049f788762e2a4facd0713ea10cc4fb4db59da208948224c1193f618b49c84a17942e11046084851818221424d2c437134936cead1830e89eb13d4aad4daf8d1a0a1a0c1c18302f207226d6c8b71b3247da6d5c2bd057e3f3a6d4cb1b001536462408d909a1341f415990fc979b18849ca432983920ca468a4b9b84ce0bba5a7ca3909de2ce2319c69f179913d615682bf1d1e08cc85144e38e164a7a233c4670c6511be5a084e31671119e233846f090e2e6a237c46708de451a26fc4df09ea2d3a5eec279050d29fe53f8b859a120d1419b8b8495a32f745684203971e080a6d3c94323ee0c3a58ac11709461fbe37a87ee94e32e5c538834717dd29fe58a8b2093ab2afc1e8463393aa18cc8a6846922f11406273850114fd36960a984d4930326045d54a87950e13a453f4bc9a84e2f226d1cebf044a40da3f7c6fd0e0a1fba6d0c197029e19c26cfc647054604440994d99aa42500c8e7435d9b320d725e4c21b132e2f241fa4d9daa4251048e74d9b82060c3a6ccc2bf055a427a6cbcd97057e0ab484d4d97a22e0acc8404a6594ce26a421d8a64953f2a7c1514d93a71e2afc69b4be18c864e1c32d82ee973711c489c47b397c21ecc5f74b0d97362c326c7c75f18b5363692f8abf07951f960c2817b0fc9230e10d83f50d42230a6c0c5490aa6155471a8b02918707fc1ed821b0432265c1fa80190036230a56bd2651d7a10647264969951a287419c8a8e90cf360443344db9022136a2fdcad70bf6125a4b1c96312d2561c79f439588120e522d5c04f0b1216aa514c50314513626335866f1ed134ce1f089408a4b14946998d349b0f0b443694d85806a0724047802a9b0725044324d81815a029413292a29aff34a46a84849811e212269ac5251a6935f607287489af3074c9cc4c618aa63182694c2ad1a5135de3988285014e18e431d842b0c0d1ab619386ac9aeb213428748c18e620a1405388c10e9135ce20b8eba9ae339942468eca9307260c7734d6f857e430a6b6c18b264126764d989bb133a27024d1d51d2a56268a6b5c5e927e535a604883ee98f731ec203840922fd357604881c88f5b4e54a0187ac95232a4454b8439135d209613f93d48b5720942d54d2f9a5e0f526acc711015d355e04880c89aab02bc8d74d2f8f8234ba579caf32bb51ef68ee80130f7931de385845c942b46ec63b8a09095628526a9c2bb05523a3a23ad11721ea11d48844d4fa0e20acc8614d33849604fa68fd37b1a3d34be141827f050a16ec2df81370f9634cc6a7894b261234bc17d8163038a0a4a697c285026e0a0c2df87cb1a66353c4a5827f079a4f546974d4f826e16ec98485bf0f96353c3018d4323c20a0c6998285079a22849fc8f329a9f0a0c13f816305f534ce8d982fa976310e45d884af09522f0a63bc4af095228323e5c1370b761f2c9848c7697634e4c21c84ad17611f2e09b82850f96255c9fb959a8f9704dc9fb8ad48f3b125c3e5879c948753cc52189ba9a2f10e459d4ad595aa42dc8604c49803634ca5b4d0cf0cce434a356c5d10d591d8e1fa8c48896f045c3f787630e0a12dc7a74ab996d2345a549caa115720bcc5494d4b80921b6a6a4c11726f657cc10f40a1831200340504d47836a070c09c4d43836649621ddc3bb00d12a5654a8497095a2a5a6a0ce4904663c6a3cec79d092d34fe974897312dd34b66968fa1090a) (ReplayFast.packedGroup 6 0xa140c2817b015a0294697870f127d1d1e44685bb111a1cac141835f001a16d4168888713221d1a443c72b06be003444685b51b0e16fc9b047478e5600346c38017027e30fc17d86170c32002c6a88d5f150e4d4423487468da3154c2a5936111d11a6e7c983fd1f1d069663b892c82df4f74955869b0da103360d280cd02dd0b361668886945340b4159900692bf010409a4725ab2e08c439246938d262a7a491c54d0a9251a2466d057277a4e12464c12519391a463e28690917f22fc39194ae917f2b9c38e8ae8915f32141ea48a1955a40d2402c805123920a62e38240902b1bdc61a480b94522b423cfc13703ca352a3c1c0eb10511d0e0e582dd104d0ad60188782852b0ad414a470f80ae0322356c1bb1c0119d6170821a8bef4c846b692968b4b08cc5f145958baa0bba1ffc4570a2d081e7ab913d07fe458a0edc5490a9a257a012c1db004907862ca922a82b7056c28741318a561ab40e540d79c8e104474640a19a66175203dc07b01a602ac91980d30156028205cc6710269028605081e1050a01ec92280d70172081c00a94b7026110de0bb822a81772cf42ec8b408173034c05c80bb0ce24c421bac3dd26b5028603d80a085034e2c6ba40a3831a19d40c140a181a607840518281020e041405080d30502041408394b703c2490c21b88ae8147034c0f083750146041c08285f7014302842d245f783c2490caa088af25da10de00a8131919a232421b88be81470dd40f080a302610dd606981e105020494083810507a60dd42d2c8710e8619d21bac0d303c2490c06b85a5115e02e405d8c8703d607bc1c08e1f061d0a0606980ab03c24c4406b4121869e253c2468d1681a701ec09081e101a6070c0e3828501ae096471086fb0e061b4c3cf8d47102a16f49848374824301ec0698d470f3e04845f48ab48243034c40a8d4681a709f45d280d3079207842be80a30e1d034e03d81e118ca0a040f080a30266388c0f080d70172490c0698ba50b7a1a0c33d83cd0b2232dc79940d383c22e941e680a30266348c0698b7501ad034e0f080a302664644187828504be0f742c881bb017a034c45085f71c3e369c5b286610242548486289230b46202c7994923850a1cf4491883c859731e4165465f85ce197c9914ba580f62e92712c5170b45295e2c08a569c47034c5ba4ba583c22e94632c0a302712e960f083d5014604cc0248c6507a6028c0f083d502660124140810901ce369c60d8ba48147044408980a32a81388609c868104a2488a396c6a10e5a1b4a5b3c68916ce19120b9c17304664f5a70fc8b727620f02632c0d30dd92f8e6328be29c3b14442274b0b96160bfc17a8b5c9c3710447fd436b86d642941588ffa827715e409d4bb3951e4ac454b4b4b96962eca128c54904a1386634f94a8930f09c44c34c1f860e4b3443286f50c3a307c1c54e17864a276a70ac2ad057e3a3a704c2232065241e4838f2c882b105479d8f6708263d8a20ace09229e10548c44e098832105c8a4446581de025426784648e4b3824acb40a38e4a028a3c4d3bd0f11384e74682b31dad38468c782b32141000e2e380029c1f461415990989c1b462c159909c98eb1c0c3694093839231d40494e0ba4da4f6a704c2232085380e08a81329c03070407988509bc30bac6be4d23a61e348a5facbf50799370686282dd1099099e053826713ea0bba68bc2b50639342603c802a99df3df420b8ed897c73af475a84051c9906b69bd81ac93ef33bc68449119222522c22189f691a3370446844ed97de13b45f149499652345c4e6411d8e0a22dc177811d129136fe04380c89b531c2c3314d6f86660d826b1ced105663a225c9cecb05663a1a575cb3f1b024f42514cb9314522baa597c435087e2cba694c07710f92e0e34092fa950703cc0d7813491972a0c5c144ef89de232a4f8c1d325de034245cc32b15f222e2218c431140210d45da4431886210fc4f84cfd86e236a417d8d5099af49d44934cc9820a0e6213ac2751255321645083cc981b397c1198fbc97d34c0c9794b6da22e442423c8fb896ab543421f89ac969708bc1188ecc951b136c28948ef84f223bc44c4a7b9bc20adc6424a3d887e28f252dca8d153a0cec54744ff895e12ac53d44f994b60cf45b644e99ac615b4a0b44df8eaa335a237c46f09be2d542748b4a89c3138427c8be889cf13cc27384ff181931a615b8d6e98cf242471a919c97a34e3448444fba7f236fa277c4fb09dd1eb68f287ac950f0adc694465d8ada2f42049c09318cd05563798a86804f009c0aa43b98cba0ee261bc36d186d2bd61a88af49883046c66448f383de23ca466c0a7050a23324bbc1eb12ed24660f5891890e30114438452189064afa1b4c3690a41000e1568002950f1bfc620497586da25d24b5c2f112d5232e67e88cb150d25c615d90a688df11bc59d42d598d20b544b848c7918e153494f4a679212191c8ce4a65876e37224d2ca6714ca110c53389a514c90b5622182d49bff201c0cb4dfd81ca191c5e6829e93331e7c4cc4ce199c234da6fdc43f2a45266693a83d1278626626fcd52108ba118c45b826f01d50ca62fa80c7065137de15182a101da4a3a6face350c8e04543d84df380ee02026f8c12300ee37be39d8286873307fc1ed8398990b0aec88e49099bbe32144844ded80f2379e03b802a9877)) (q (ReplayFast.packedGroup 6 0x4b8a2b5c26d0b1914ae75082b31d01127e2958692891b242424b4407843e155469243b18dfa1bd41fa8674875f1bd416e88d085d71fbc24f424fa73629241828a42809f0084008824f113100de2b99414805f4de44b04009891a15d2003c0092146001c80782270b1200bc747874b214a1dd48e69208805f00bc01b8f1100723e7403d8d4d114500be00490a3000e403c11385890ada348400490a30bfe4292004c07b005e42442be9309001100be004840707e6102c84f909512ae3c42004cf9d001200bc74783c92122120c84d402f80123e740179095009e42442be91dd0022004c84d847f08da427c62f9096809f1024852402f805e0fcc848402f800e403c02782251f3a0f0c8498c450eae1f6a004c009005e3a3c17583c321210bae0038071201d00be1e38009800e403c84980531f3a0ebc7478225005e1d4c3ba80090ae64292004d49b1f39001e17590a3214a0ec474784111e2209640188573000e476c3b981fd180210249fb9090800f0bac8518593001209fc13e90a507623a3c2088f1104d241442e3857304e209740f58d4d106608fc84a800700fa15ac7ce84090ea2424483d857d1a760f0c9c788e68ad701144a5817f02ea16421d8c2eb21460ebe85283c90e8d0bae85282eb1d1e0024134905104ba1d2c3b991db046615b42e3823f000e0ad2175d0a5001209ec02d826920a209bc12e81eb1a9a0bac83d8231075e10447888259210e467445c8969014a0764403893e875f00fc0208f111f3a0ae492a42eb801209f402d826f03d63534093812f0392353403c88070822356478841fb8ada08cc0fd874a80130bac851856d27aa424c5ee8e8f167e4f442cd8b0b1f3a429401c800903fa300412c84111e2100269ea909305d6428c5ee8e8f03d62cfc2a493d10aa62c0c84d807b060e0a1c2fc859b16163e7401c90a5025e04542c3856d0ee61dec3bb877523b61f4c93687cf242e47342d483af000e00242088f1104b2095c8438c0120a203e42e388290682176a1d7d3d521264f44ac5805b0b0e07ac6a683af0762106c255856b2122010c20e9095166635744fa4be98ada07eca4d4bdd8ada2e961199422961704b499142eba14a164c10d92e305d634ec3a3c40921210bae9878e8f0c0618140f58593120601345858f11214a15cc12c8283210e1024848857d1b0e0ad4117907b0cea0bac3a38028961710448524ad1860e0a1a50ec6031b910d161a28349068e2a3a1a2ca1d068a2882565c30f18d6473c45b47e58dea1ce46d94787912e579a34ec269050d1a5634e9328815702ac3f242679a5e0a1a051c04b1119009605180250afe1d1a0c1d3a3173d00960c180a30afe0d7c00681991a0e32748ee825b0022010c95382670f620d7c012878703321b2412d8695009600342868805111a24da402c64929fd1a5630c8707271609b4a7f42678afe47848cc85f129fe18649c54183a606028e1af86d90d2a4c242a5804904ce096caab804b111a060c0e081c715524e2c07280a31009060e1af86d90d2a4c242a4826704b64a9caab804b23c2060c091897780ca0f4a0c1c6d9030646ac63a469586be555c133825b1a0e1b64953804b0a1a478444685dd80f624da133c35f0db2062c055804b16fe1434aab921b0e8e152c90e893703bb109c8f083c52621069e082947080970d7c02581dd02fe069c05580ad12ee37ac052800d1146099471041dd86be012c0568977014a00340ee868111c907761af81a704ce012c05589771bd615ec006825f24a24b1c2ee81dd0d2917b62f6922683bb02b41af800d03ba065403b880683bb02ac0d981dd150f095c5ee497786be069c02580ab015a1b640c5800d014a0994556921b04be4874aab850d0a360f1c4bb49398dea24e24bbc427126d16461378976809701ec025835f0b2215ec36c825b0a96069c0068deb100a060c5438245020e0992543c04b06be16442bd86d9034e37ac2a5825b100a060c143812517f120161358aca80970d7c02581d900f237ca025c35f0b22152c64e825b0a92099c025892702a200340d7880718c609a40118bf48b232a1c2c8812d034e1644543807b06be00345fc8df08b23069c40285c10b22099c1e64acb95522bd41434805834e01ec6f5835f001a20141af825b001a18e46934ab595760bd45af4a9396162a4a543c35f150e2ab43408c16955b00344024a8786be32746838cb504ce069c00685c1258e2a1c2c8804b00d2201c4934a87878e097c1ee8ca507d23cca3c3c1bd1595177636486c30e0e1772133c57d0e8e0d7c133825a8e8f02b48ee426787920d7c12b93f719ad069e1af800d0f0e4aec0d3826727c20f2466b426786be00343c392bb0b7616fc9b082830e560d7c006874704ce264418741a78e560d7c00687870dae4aec2dd85bf2a6e0a0c984818b04b6180c13f85b9150e069c1e38426950f30fc1b8830f1a5d24b6a568cec910f36ac6e1483d837a08e404d8926834f0f2498782830e560a141af874718de0c3c133837103b2045409692bd0e1e07240d386fd0cb64d6c95d42678e8e0a0c142835f001a1c1438685eb102a555c2f485e50bce005c187811503b2221c0bd80ad014a1f94133801b28aa095c41e488783b204541af85eb0e1a1bfc382874704b654cc2d692f317391d1e395953706be00343a3870d0bd620542f491351e66) (q (ReplayFast.packedGroup 6 0x3f5c7f780a71ff617fc1fb8fdf011a150c2068ff506264e3c8ee854919262cfc7f381df1efe124c1138adc862724dc22a923883f707ec7fd422d819e50b20fdc86303f616247fc41fb9ff207ec7eb8313008e33747fd822d0b3a019c1fb840d1fbe3fd40468543030a4f541378918862709f418941fb83f63fe2189d3d5045900063808ffb10c60c4c0008e6d045a20f2189cffb000239b414285f904fe20947eb84111dde07ec7fc840d12060f6c7fa406d845e3eba017ce6d0e1208947bf400180ee3fec43182850f5e3f5c03680430f061f045ab9379050609fc9d28fef291e3fec7fc80a719ba096412b8fc125763e240008231044e3ebc7bf88f9043200ac16c855d000e300453f8313092e12b458940018ada0a142fc8dd11c4e00bc40f8001086a50223d7c3c50e0101b63c1806c8e131ebc13f87088f5f21347fd470999ba09c41348f890e120c443d7800706263f047fd825910c51c267fd8709109b4f547eb8d230f0639b4426886388223bba384c7831cda337412e826904e2218c7c485c708223bbc01888df047a476c3b981fd0e12164c0f585c10d520ea2431c2691f1209c412e8cdd0f5e218c70d8eee90c71e0c736803104b230047fd88df0b8e07f4929823c8f5f0b649fa8cab00361ebc3418605258d213646f8ba5107b47147fc47d188123f3a384c9230e111e0e1e487018e023f3a384c25918011c062048ffa8d2b15b4a0a45898bfe3fea116cf7f045a16247fd8701241113a615480068827162427443db83fe0f6c9fc805f00c6243a1b9c1bb0366064a0e3c5ef0d2901be037816786e60db43d8406f96b616fc5ad806f0792351c716883c80df1bec38181c704b21b4c0b3836f06e21c241b6809b001601bc09d87830d0e2f4417d8cfd092e359c0c5841327f91e0e01e83db0f061f443be8b0703fa0894431812d1c291e0e096840918a9071e03d878307b607fc38681c70df60db43038a868f0701ec1b9836d0f061a0414387092b9d1e0e43683c714ea213412c878290db351c426c371236e20f61ed81ff0e120db46d947b180f60a1a3c1c36d06e60a1c9a4800d06e246dc3818709008a1e0c41e81670f62006404695cf0f8225ec1ed81c50a22080c1118d64907b059c1b8870906da039c93d95cf0f820bec6bf879c8f6300340208de68f07003405280770ce11d5e0d684608a0301ec05385008ea701ec5e740758ea60d7c14e81d917961d7c03a92a91426146a03ac29d061a01ec143875304aa37ac03a835f051a1d7c3ab819103b22f2c6878d370f061ec45fb87ef83b201ec053807900ee049c0c3886e8f6301ec05381c12622030c05f81a71a111e0e0c881d900f6029c478899900f201dc093886f030e09cc49784c719e91d5e12c875380f6076414e80a7257a16cc5b0875127c202b4132883d121e24dc140c07b061a0a023a8c1d900f6029c49393a11bda49d23a5cb211392110c59145b383b201ec0538195033249d4044814d007e379a14ec07b014e076409a813700f2099495e81d9026a04dc03a8689166a2f2c03d80a700f209940e083590b66472c6c6407580f6029c0ec829d0d0204d409b807916c20f242db8bcb2922070c03a874b182e50cc1ac8255050e34dc04c87831982067c48882d505fe0b2a3a5c07b014e076414e86810dd304d409b8079014a099214ec29d0a3604dc8f5830d00f60a1c3428b61126d1a1669b85f504ae33ca14ec07503b22f2c92f829d00f6029c46d81d900ee01e459689850dd216ce03d8287048a09e214ec07b014e01e403b880703b2049c6f581c880eb01ec578830d00ea0a06063828680eb07640dd81c72622016403d80a700f206445e58af1061a0a0401581c1078e01d434185b70b7a032413983a910220692140c0bf050d06460ec807b014e0dbc0a882811796064414e81330f6204d402c85bf0b7a1aa42db8079075216cc18a802b10a20c24a708c728b670d4c480429d85020a720c8c1d9050206441cdc135053b076403d80a706a62e7495e80ad04c906460c8807b03b20a042d981270f621a140a88353032a468c42692490a1d064603d81d9050216cc0a8836f00b2029c0c8829d06a62e7495e8db883230d4c0ec828102a206443a58cad07351d2e0ec815105021b542d9807b17960a8c0ca8021024e1ec4342874b28062d84287474b86de0c9c121892f0e1e1d1e21283ca8d0b0dbc053872906ae1a849a3808f0da63434497878b0e1d16ce140851b0226076403d80a70a022e72140c5b305020494083807b014e04140a887b1062a0c341a98685065e21b4143468586160c3409681d900f6367c8db861d0d0a1cc414345b3850204943d88107020a0c54186836f00f6029c33d82870b6616b2140c107020a05441b781d9050216443a38635010e0d4c8d447478db646cc1a986748db707641b78151020a041c124859180f6029c29386da850306342c882808d2701ec6a1808f0e1d19d60a88dfd06551646083810502a20dbc0ec807b014e1fa48d988ad112e0c54428892b261e49fc9ca4281831a041c08281d900f6029c14088510a52099457c818d06de46dc1518dfd130a15542a6861d012e1642140c0a7031a0dbc3d68281236e0a8c6fe89850aaa153430e859185f216422edd1b711690a065b082808b23415c8db82a3064e18749dd8d8a8b1b08c45c845758512) (ReplayFast.packedGroup 6 0xca600583289313002c6ac498180163122271c00b09c525fe0058d7c921f002c48747d180161f423b1c00b0ec512de00584b68cc7002c331497b801633d2431c00b10c52516005894492cf002c68a49618016334a0c3c00b030d172e00585ca92ab002c4b3494d801632da49dc00b127524fe0058cba925f002c59646c780161b1a48cc00b1311242e005892e920b002c4cb49018016242a47ec00b11f9225e005889691ff002c48c4035801600d240bc00b102d0c2600583089077002c41d4839801620e2413c00b104d1f6600587d886cf002c1b3479780161e5a3a4c00b0e911c4600587108e17002c385470780161c1a47ac00b1bb51bb600586ec91cf002c8ea4635801618d22d6c00b0b5903ae00580ea8a4f002c293405980160162201c00b08050ea600583a885f3002c17c43a780160e9a162c00b058908ae005822a81c3002c07041cb8016072a0e4c00b0391238613594f091bf09c4ac548db84fe4c3a244c1030a25121e244848691970aa415c8f9891830aec00048798016212412946879bee4b52326c04123910a66971830b0cae1cccaec86870c9a0a6443c456b801623e4a9641318256232c12a856b00161a0c1d48d7d0d42002c07283af0eca35f46e081308ad7232c34188db025a095c12a80e5075e23042b592431b5d232e07283af119601ec46f88db15a2002c3018db70b59237e03d860507120f746f282869197232c1c4830e9183002c30188c091b7002c121826d1af9232e32387650c060f72461c00b15b21b145c144a38016076447a43ff87fe128a451c07b014e322a240c4810906000240fc8070da91c360ec80808b5316a47df83f71f6916a629e8fbd0df63ec42d4857d260916a676f84111f7d14f67df853d08223b7a29ec5a10b5230347df85ff1cbe00c437d8fb127c20004a288775239a14f43338fb88b531bec7d883c51f723efc2ff86fb1f62010c2b98fb30b0e1c342d4866723960002386c587071e3efc37d8fb1103e1c347c184111af60fdc2068edf1f6a3eec9f080fb1f6e0002386c6fb1f62010c38682271ee609a4396cc1b167d1c367df946b04ae3b7a243c48700011bee2048fbe89bf15f48ee437186aa1cb21b6d0f5082e44520e1c047036b01ec05741679a22096a037c2c309bd002e1b6806f0016070c0da93df02cd0db6005870d0df60db41e183c51b290db6451837106da0f4c6a285bf061e351a451c00b0792059e5ad81668473124c451400b801608e4461840b192d230e204800a8473026c03782389173500468e48b5941210d45df48a3a3a233a2438c6c30d920fd240dc5931a6120163988a9a8fff1cbc1c3826911851ede42884288ec31edc3b047f9895a56623f6d55711191f5e88c918b0d6a462221cc43911950cee535833b149511ce61292b482831474430402f805e0504245847322ed1eb64a3894d08f612248c0478d9946121423f911c899f053426787f9236118de09791ec8aa3287c52a8a52836f0e3c0db42df85be265a268d3d512060f3a16bc2d70f1912ce1b88661080504062088003800a10347b180031eaa03ee64991dd0022004c62f400380063bac2b980dd01f63da48e58013008639547ae846d09a23c6ca0a8efb02020ac46898f0c820300e408084538ae607f2080c0dd1ab503ee0018eeb007210347b18573058603ec23c84bb10261dec3bc926d10360404661863680073d740018f4300924c0c2068f632612001464985511e1a3d542a48f690ffe11ac40287d707a6578477d82c72551000e2068f63000a4c0c7b480490ffe4c246498f550aa2000c0c68f0d01be182c1e28e551eba00c423584b308a612ec258c4b10a2112ce2b993e50fd9000e78685731e561ad40018f03195247949c783c51eba39542598ce324ad000e2b980028aa315442a6840d1ec61eb4002486f80f6285a3d6c0e5239238d40c687ad10a237d2402c49109263d5494f854d26111ffe15982bf1e1a0eb479544df8072238467284df0ef515be03d870289a30ae41178ce4800b0fdc00244b388d618da069c1170e22034a120d1db06220902002ca7909a210348b584b3000a3f6a259c047031601ec6178108800b13448b3807b000903ee64180fa800b00e41fb8a79081a45ac9f0916f05861214402856f03fa1dec93687ff10de45848fe84b302c20012259cc2f0a324a6c2968491096521be3bd803905862552402c07b14f24f8440282592aad20164468025008e02bc9f99363126d1ebe12c8b7e89a310445a941bd837a13423d4c06f10e11d9671689048ad717342b541ed83da2012279c1e3183d007600e87ae89c313cc270470380de228a1d7c705075d069e08881a680bf017c3d4427586a21d920ebc05f04e90556381815483ab075c03d81d490db07646d048638af63462426c3711bf120f60068b788fab00fc3ea47d183da3612065c0cb176114960068d3486df0034292432d86de0cb2268c1af09a1034e06988fe8f5f003c532478392fe2602384c5591b011c0600681d91bfd162655284ad15462b8402a8aae8abb01248e14345985a55e2189c34515822a741a18a2c83f7076443741df8e6233e2036c2c322a101469238286805f05046e640019ff61f4401780010f0639b41e18fd700a2237c15a402f80021e0c736806d00021e0c01740019c363bbc7fc81fb1cda010c00083c500f6)))) (q (q (ReplayFast.packedGroup 6 0x5fe0bf87a88da3228c320469b8516001a1c6c38d071e449a2d7c69b1f351646022878c8a1b00c4aa8445b85722302215c9690856288419e8aaa88570d0c57142678be21c3a074c42b0c320d5415280e900360084150835b290e1b2c36281ef0a1a1c14aaf82ed04ce0f549ad883908b5099e03d826711ed143612c861906aa0a9401082a10d9e2f5c36586c503de1be436883ef07f510ae30c8355054a004c8e543f599824e44180891082330fd4914408f86be186404782a1054a04640a6801b0042515c0ec88ad032a1b24361945303b204d4133c74304e60a1c2f480c8811f05449a3842b0afe18640f7850d01ca16445fc81d91bea023c135852704cd164628680e5236e05449a3842b0afe15ec095812d05b6041c3e883d08a1b05449a38257124d10ae0349386877f0a14053842a8443472c0098d38838f00d4564406986be01a20b6c25d02da1922034c19100d2071c1108c1683db07b412d4221838e01a4006863b04b60764082810704421fd49a1824d02f21642110c069009618e431d8b66838f01a431c863b038e062c9a1804b16cd071e03481c7042f003443341c780d2035438140698d0219e43949221001a01ec03480ad014a35dc12b826512c22f3c0e38221002e1b0c930873b114101a60ec807b0cf223240348bcf080621e412d4069919201ec33c8729001a18e431d850d0c9209fc0e582f90d8616bc8d4812d0e76085c03483bf126d09de13b8db28e77049439d407380e64f32378c0730de1228e36586c50395228648b84a290fb041c251427784ee1d8a426d25f15bd210e44b821e8f5b04542514487a1d20acc83a447b88f6251c3d684871fd1127e24f8c00906715ec383813e8f2f240408388508f1b02bc092812b0e211cce06a84fa815706140bd805901550b5e16b884285fb1a5c5b7405780ae096417e86598446118e53288a080af118c178807b05fa0f1c03c80570e063412231c07b05e207642318703182e096c09188490cb11c0e38180ad1145118e17e82f108c51966178807b014e14e603c80770ce22392231c2590b190bf603d82fd248e489439b828685fb0f24021807b078a0bc402b893716ae573c432939b06060bf459789c480af029c03b880700ae485431a828706b2228a22ed11f1e4641b222dcb830d96230a22cd1f304e20ea222ace9f08223922225c5a91baa2db2219c78d0b510ef614f941305410436613845c81772c240e5405188aa014405d8117021a061c2d1410d821a02ec03d80a70a9a0ef42ad8b14877b07640dd80bb022e1964252803500a20d6403d87c1014e37bc05d845900a20d643e0807b0a6a01e44f0410d817601440ec810d031a4aac22d8538821b02ec05b805106b2076403d8535077a01dc6d38463004203241ac8b61109a0c3a05dc05100f61f0428685a3031a063c53c80bb021a4c4403c8b61244a1bdc21991dd0a9635a413081dd13e510ce79988610122112a086c0bb0a1a1f042d18051031a29e40be835306b2076445689db0f2e2184399829d026e0bec1e2810d0356489424b86f7085a10ca399c5a300a207640be88ad06b2366a05dc10300f614342d18051066a1f041ac80bb031a29e40c7835303b21b5439987ef04aa0a1c1378d37176d1cce09a81c1022a276c17d81aa8dab4b0c28d43a1801e006469443179da22f748ae429983b201ec05392bd10f907a61fe88331f0d01fe01c8cf680a301ec3e081d9014e2a7405680a504ca0144082818b0f520c540f487b080a301ec3e080510a1a1f042d98a7900f62a7405280ad014e076443e8265121e0e84063807f078e0f245b0922507ba1bd449686d480ff2a7403d80a7015a029413285b3121e143413981d910fa01dc015817b07420c5c3998191053201fc0d24317862e01ec3e0858107422a7405380ad014a09942d9890f018e48e4551826f04f6076443e80770056228c1878b650b2a2f645db46d580f62eda18bca9d00f6029c05680a504ca16cc48780c70f8207640bd86d5062e2d844e588d3176e27ce4f989f89547095c54e49f3895627ca54ec1d9153a4af43a84a9d83b201ec3e0825b020a041c2d1817900a2292e03d80a7062a091452543178a1214d418b86f524492a6e493814f0ea110ce2558b2b08662d1253cc0750c8102ee58e8b411672273405d8d78817301ec05381070246128a02bc1d900f6029c0e08057018202e2525c26503911636525858c837b06f447b495f822e0764251895f245d29d62df840117fd270e53a89c30f822bfa4e1c07b087e270a53ac7b1248e2c0403d89c308862bfa238c02b08ae238a017c471005e3f8c0004991932223420d5c1ab000229ae158800683570acc0d54471805e373400084711fc11a6652986988b1b16345c84a658816102477e458d8b1a382252ac2230462411a529c22304623bea525ca4b09d6105c34c4a4b844608c477d8417208d034e76c82271dd5002e00580d285bf002c16f48f7801623da516c00b1a49101e00584068b23002c2c847ef80161fba47cc00b11f1235e00588d6943f002c6e540ab801602aa424c00b1091069600581a485d7002c175478780161e1a3dec00b0f791d0e0058742893f002c24f4a1b801633c221bc00b086d285e0058e169413002c5ba49878016261a4edc00b13b527d60058a1a9333002c6f04997801636a2049c00b0125) (ReplayFast.packedGroup 6 0x3541fb905b219217242c3841d03ee13ac6a482590a7a07f43b987d30fba0eac1c884930976043486c41f797022fa207fc00521d5021606a84fb2a5a021c04480dd079207d41e2803f03ee08c407f8085000a45b207fc2b9007258140fe408581aa13eca968087011203741e281f704620f240458085000a41b2042c1f5057200e406a84fb0ad654b40458087011203741e482410ef649b407f877323b60f140fb823127f20214002917b14aa09646a4846108b909061e280d505c607dc1188005230507de214899b0f8207940819247115a2e04a4b41f581aa54b404380890c6a13ec0fa8fed07ee3f620fac0d52a5a037401f856b0112021c31a83c91186472c22d80010d1219ac24b40dd81aa54b404380890c6a15ac27d81f70cde03749a881f509060fcc7ee41f587e645a20b1c2e30906230a06ec25901aa4fe4a96807d010e022431a81f7185e13ec2b5866f218245140459069250e03747e6803921f614fc847862303ea090415382d3047e09740b18d3885a7476c3b984e5229e0f1c9bd8d388483500c5a441f5827607f415282410ee503767e6803905a644f407f80dd0eba07d48ed8223046208fc81a914f04ba240a337c2590a7a0ae437d8fcc8a7b230c15e90b283ef03542b581f709f62b520fbc0d52a5a021c0448635011601f42b584fb0a7a10240fb453d881220a20fbc0d52a5a021c044863509f600144a482590cde07dc15c82b70a7907de118857303ee1dd48e68d3c9053252412c91d30ae60e541fb82b720ca3f0c01c853f03fa42243b9877b23b649b4414823f01fe0c4412e912d25124c3c43b494987ee44ba37dc2b9056e1bea498d2cd0cb638d22dcc5b904b51b2e5588c8f1919046636286cb1232261c08c45cd8b9a17441d442e98a92154c10a82e8925716d4623461d8c3a16b248ec33526aa00a247dcd2d05c520ce4988adb1f9a12148a946458c0620ca02ec65500f6029ca68805d005502f605e8425014e1c1c17c86448f6f541405387b68d67214401586b323c1209e2a485550ca62d9a40fc0392a2d1f7e03d816d179d1ece2bf8619077d1cb62f585e70bd231fca7b448789d2121a2cbc9030b2e181a359c095039118960288e2486fb17ac2f494b4867f1c6c1be88fa86371a5c145833f0635167e0a1937e880f0b642034427884e1edc0728624835b2a0421486170c321ab2006c72d035a0c2c03d83c900860034081812d025e01dc2cf8191103e4e941de8bd28b3f010c03d859f025e049c4c4459f835a1a3403b812f024e04b408183c500f60f24021800d0e1a1ecc14386b30916096c015826904d6091c13688f50b3e144c6678cbd12391ece097812706160f243988883100a01dc03d800d04b6181ca4787b31256024c19795328f672844a8846b380ee010c096870d0b5206b4346812f02060f1403d800d050e122c12d938f005609ac07586b28c5b10ec5fe448b861223e412d440780ee04bc10c826f11ee284420341ad8fbe4fb403b812d078a01ec1e481ad0c5a122a35cc283061d18b63f68bd30eae112c16a938f050e0e241838af5240e209a0d6c4971802234c0d68757142a112c21f8bec891716a41788aab16ae4de43168c010f3a445488b90811026122c06d877b050627cc705462d96ae4de43ab844b0c5a25244698283038a1ecc8f986b88c5b48341c491f319d65634ac2879d0c5a1eca555cb0d1802234c0d68757038a112c16a87b3271e18b41439585060e08623efc12d078a01ec9b187c1248e1904143938f0fbe30044e547df8eae112c5db472d8792010c3969363020601443208925091a1f7c084472d80ee0f24021872d16ae573c8e5800d124a123409481230fbe00ac08480a51092096a396c07b07922aac49b83c500864e3c3964aab97e61802359c07b134a442c16a448d924a1a24246448b8d66122c5a047df81ca1f7a552c8c90d112a8e2d482b92a4d2a7609b800d182e00fc4724a8f80ce4fd253cc923258d299675884091d4529766e7925d1929288608a94769437078c2b48af119a9284603b8079117501c6038902c8eff07544558a5c8c931bd437e8705272a1d22133c0a70c92099a3a0c8ed25d9178e15e88c285c71dfc3a08f1721c20b8c1fb9305219505fe0bf825b030305dc0c081c888af178c24b43df87be31341f59135168e07220d3c457034d27ce315862f164d278e50d896681df03bca6649c5853e2f34151432183960c843a4449f893e24224cdca43122618024bec3890e7925a69ea8e76929b0af415f8000928f1bdc8f044e9857613a2496d38f13c51fae0008481111d15c63f5857083bf1cc430385e716ae523c90693a507aa0f4c8e5857f260623c40078011008e256c4a681df0c32284449a8d8b037206c40c9889c848f091c14340b981721c32464c3c9026d230e4a38edd125a3e847d688c327c22324000494788223eb2496c4091f59243e12e91d89193189c8cb857d1f5609647cf89090d6a2d045bf85ff1679230e46488c3000215fc8cb84111db9232646188c91f4a10347d480fb07ee3e8a464c46b1f4d230e2048fa0918319e445186390c761922450c677127620ca43cc6c30d92072a167c2f5059d1ea60f1830d18ba266a3c6ca8f1b622a5a3a1c1af12f91cee12a8d368e071c4412d456983c604546e2406f8ad208cc03742398b0e08e2108c58b0421)) (q (ReplayFast.packedGroup 6 0xdc0dc817f00f6029c0838037100e054c0a7817903ae008c01a84f326fa0d641418c0500a2095ca888c63266e156c12f936124b60264096838909f6047c3314099a33a11bc39285fb151643a400382c9208900de0eb8023006a13cc9be8c0506b2014431a82c512022fe4320919d0f3a304c310403580460d640eb8105020e0764664825b04f600d4657818d04a500d62a9821b060e184437a838a8047075c0ec807b014e00dc0118cc9006a026413482550a7a46d409c409983b2041c08281d7004600d404c817f0372048c08a8abf0f0e0f4a04cc1bb062a158c3848904806b00d40928023020a041c03d89e10d3a05fa01ac12d0046041408381d9006a06ec18a88b91a5500d603d8125025a075c0ec80a7039221f40bf814f00ce09a41d893370b5a0f4a011c023020a041c0ec807b014e026412d81751b7615bc01a80ef09be0f32077c02300f6026412d856f02ea0764053810504ee36ea04cc0ef006e0d7c04c81130b7e05dc4a18c430dce23c497941778b7e1cc40828177286a4d24a58894482ef1bfc43f411382ee075c01b8105013247ec077807b00a2029c0cb81df038a044c0fb824d286a1bf42e786a31b6624ac738424da536187c2ad854d0c3625042d68e7083ef231c6d24113820e01ec0538a1f0226231c5ef41df82ee075c01b8105013247ec077807b020e076405388b711ce4ae41878d430b62044c49e95a70dc9065e0bb81d7006e041404c91fb0046041c077855903b2077c0cb88b7061e48ba0cbc023020e0414077855902ee075c01b809923f6077c0cb835f00f6029c463929b099a186c2d6865a83bf04b422e81f6832f05dc01b809901de01ec05384d5286a173c35181899256523a089c177031204140ec807b014e235c41d4099820e0414077835f02ee062403d803700a2029c089809910a2220c3cb83ab0fb239c40e2865a8227137c227409981320fa41f5854b11ae4c241ea4099820e008c03d80a703120264089810501de075c0ec86071896065c096859f03bd065e09c83d50fca1dbc8ee41138046041c08280ef0ab2062403d80a70c06179c2f285e902260264126819684ef00d41e9419781de180c37f86f70e0a041c082835f02ee075c0ec8196849b1c1409684d32b9e077e17d8b24832f01ec05383d50272077c8ee876f04ed044e03d80a707e2006446b809112ee21f2077c07b050e008c0828107062a09e469b817f0be6048c089811700ca0f4c26f88ae80470414083805103b201ec05380ef149606e4403827f00ee008c49b40ef84aa095c0ec8037020e014403d8dbd032e46d42a5855b048e17440778c57051a0934096802323ba119c218424d83b200dc0cb81070e0201dc939418d9496212408a8904806f06340bc8105146e041c0ec807b014e096c5258037112e24143388115109100de03d8105146e06340ec8179020e096c525828703ae014405383990bca09342e8867104ca149c01a81c910a210dc01b890b26c100de2ad8e3504b6174403d82870bca507426e92bb006e15ac2f584f50b9a2b2c50a80cb170a3c1c9b684051bb917ae43f8acb038915ae25285cd27491296565879c806f0bc46cb878d198a302c2e6849713e600da21bc07b014e0414083817903b2063451b825b0732093413281c910a2292c349439980f6041451b818d03b205e4083825b14960a1c26e81d700a22aa41b382c5115a24046978025086e2f441cc8c1314b62eca21bc64110561944ae7439997a21e742df868883ef0bec17141d780f6029c082810702a20e64162885106a607dc66481d704b507de0c8807b094a15ac14381f707320c3c082810702a204940968353169a01440ec84370bd6190403d80a71256196c3ce81c51716556a32dc641181618862fd80368bd74dec3e88dac894b0d4c1cc83070cea0764083810502a22d342b582830bd60c9c02881910d42190409287d10dfa129403d80a7058a2144482812d1822001c01b879d038a0ab44bc40379d96461c01b90408bd70c1c03d80a7058a2144096832f1b3e1534a708389132115ae1a98151020a041c0ec83152a76215c45686a5153d0e661a981050db6096c33a83990ad5167e9c1886485db24c41764317862e462a2b5c105259a19244324023820a041c03d80a710a2008c251436d86da3c9a0b5c16b12d60b8a2acc5eb11310eee2748c18867b0cf42cf435788d2297210bc35f042d047e08f83ba81ab03542b542df83720b7a0fbc35703ed0ba62ac82e88a1b00f428645c98afe533a1c8c1bb0721007600d801c86fb0a141be432ba72a0544310832a8a7f01ec05341ef83de266229ec12d15d513ee8da886c89d713a46a744e594aa13aa066c1cd0199117608a865e886f196c41e44298902260a1d5c12b086d0e460d78a1685cb234417283208557000400382ab03550b5e0f58555043e156c30c8b0285a709fc9e841c1836207044b3414b89d2052a120cf67000610520fec1fd04821f0457442a786de2844939424180f610fc4df41fd95da01ec22089be83ef4e2c142808f187107d66a19214821b0c3c0f28e0281ff53ec590408b84020b5a044c1631635021601f80d52a5a4fe427d856b00fa022c04380890c6a03741e483c5085207d401c8241010a03fc2b6810d21a241542e385ff04b2003415e81fd0eee485cafe91cb21a504362b68039078a) (q (ReplayFast.packedGroup 6 0x35846228895041a106c248917122fa09742328d57039105e6096800102ee463c03d80a71ed6461c0bc8407000e0dac06d812d0002007c23f846d231a45f407d817d87f245c20bcd18722a60f2c3f5923b000d05de1e4852282eb05ac0b3c68903f905462b98e78829f1814366872f00f6053625e8286827b08c41178e54803f15b400f400380063d9a099ca011b8e269a090c0e500460422087c2d9189e116207fc1ab05760aaa068d39d0d95032690680c8815b0e5488283f321f502a601188688147008c433409d848a1c0a02ec07b014e099403b870f09450096012825704b2027403d80a7014a02b413280a900ee201c01584a306fa028c02e8b4d065606249ca405d80a22dc4011802504b2076403d80a7015a02a403b8807032a137404e827f00d627a457e80b300ba2ea404d8bab0d2e043c5c280ff0b52216c429875b0f5603440ce82b12765043e0288b2081ff2e1494540a9804a01ec05380a5015a0994045c0230a350176045805d0046014403d80a70b66027453a850e813b014403d89e908822e9a045c259004901760288b2102a6064401181d900a2017419a8a7f0a16065202ec15300460764028809d032a142c5cb8bab0c6202a402e93ab011502a6028819116e2008c0ec8abb01522f2c5af40a9858e0a2c17a90b51a1e41ba045c05103222dc4011815303b202740ca850b17561a5c5cb863109ba01ec4f482f1061601745af8abb0f420c6c40e81a30d7649f436f86e1174e09fc0458afc813b01440c88b71004a008c0ec818f013a0c2c5af828b0156140401181d9015601743d387f7061623340288b5f02a6009403d80a7024e00fc47c802b01e6069c2238b9f172e193c087849509320e940548007090a11f47cb40a980d21a0447883ca80bb0644012802303b20144178830b16be03fc5cf811718821c44099803f00b9027601280558046076403d80a70dd1009601181d900a2027419a8b9701522c8402a88090f6a00940c88b7102422e8c0a9844509ba142c5d5863102790486900938105124b8c5af402580aa20243da8051164202a404e8335004607640128193088a06ec0a8814f255e2e8c5b8920127020a245af92cd08ba0ba4109807911fd00960288ba900aa200c4298b21013a0cd426e9269004a2eac0ba928a804b01445cb8b210c5e0094291405580a2027402a835f175501560288b2101522e5c04e802303b21abc318812109ba05f402a813d829a1d7c0bb813d0d5e1d7c0288191172e2c8431880a9013a0cd40ec8b9f02ce2dc45908b5f1a1e0a2ca768f050f42104435f417780a202740be8b21156a07640b3c7e900be22b20a6c0511642008c22d802300a206445b88b2101522e5c0a68b5f0516001c82b83bd0c25053601181d9179501560288b210152027401181d917520d4c5b8805526ca2d7a09ec117026904860288b97164218c435780a9004607640c98445027a05445d1878305fa2aec2608b7110aa111c5cf89431752190418190e8815301445cb809d066a008c0ec8b2102ce2eac3188177032611140a6815117461e0c17e8b7101520004090830b175206fc42987ab05624802090c121164102a65d582f10c820c2c0548b5e82ef02740be817702ce19040c8830b1a1e01445af8b2116e20a2c0ec875f108605e2054cba3169202a20bcc05115760c2c5af802300ea09fc57e8201035105de0288b21172e059c5d58631004600040bb8a6a82eb1a5c0ba4177813a0d4c0bb816700a20c2c5d49463013a13745cb8b21175618c4178833516e2473c34b81bf10b2211c6d392d3030505de0288b971642059c5d5863100462d7c187819116e20a2c0039057077a21820bac35316e1059e1af809c82432d7ca77869a8153250c4228b9e813b01445908023124e054c0ec93a1033201ec02889e902c2059c5cb81750d5e009404e81211692023c0349361249a02a42d7831d082211dc10341218046249c0288b9702ea009443084cf18e204820bac051172e008c493815303b24e8497a8b850b5249d400684bf169251544a88b0e82cf008c49381d900a201ec0b3802500f601440ec8023124e059c97a8b85001a49d20b3cb9702a64e8497a816717562e143188f2516923cba0b3cb97029e054c9d0816718e22d24600416792c6023c034816726c20fba0b3cf25129e0abc787831d07fa3c2a07ccad701f1056e07283af03dd02f605e83c0827317545cd40f99ca635cc76740ef895a4e8c96487f8815701ec05383a08153253c48380db055e03e43b0834a806b09ec011835903b24af43a880ad006e03bc09385b302f607241418c05015604e41ac80230506014403d8bd302ce008c1ac81d9257a1d440778037024e16cc05580ad00f6029c03b802b02f607241838283180a014482b803504be012c1ee80a90a1d00d60bd80ad079616041d98421084a0ed401a815a82cf03bc1ac83070046076495e87510b660a0c0288025232e47f4287854b02ea02a615080a904ae059a0bac02300a201ec5e94139860e008c03d80a727c21b041ba872f011e1b0c1e586ad076610944cb411f80f62c32089c07b0c01041eabf82bd2b0500d6397803504ae4d1c0d241058a52276a077c02303b20d6404cd2bd153900de01181d902660a640568c9c806b1cbca9b402380f6029c0828107006a2144011828300a224da01ac02304f6) (ReplayFast.packedGroup 6 0x38d4274807b092e332c182874a815f07ac2a6854b10ea01ec2dd83f4803702bc00d8198815f15340a7804b04c602bc15242639272012c40d827d04d2096c99193f92bcd006e134827d04fe15340a795571272006c491825b0096015c2c882630b7a0432131c59117a506660a786d90a96240c00c825304b601ec1ed40638b760a1a00dc593009609ec61b89032526260400d8063070e4cc2057c0130042006c4818e0704fa02bc12d414f86aa066436c814f04ae0d5435086d906e2375a0ccc6a106aa1b4a0b8c285014e1fec1d34143a39e36ca005c1e5001503f65008441019902ce06680b30d1a1cd40cc835b04f600d45128a4d138629dc51c86970bc21c5c3d48a6d094e28c41678a4681671a3406680b306b6281c923844317dd02ce0668199020602cc5be844313b902ce13d89c3019a040c07e80b3039a1a5c0a185e10e2e1cd422187a917b6129c1b48b6281fb1a5c4e185e10e2e1cd44db89cd0f5227f425389d905ea4dda066c0cd248e098a066c26301fa01ec501828f14e607345cc8b3d068603bc17f83770f861db40f2829917e21c6c14e81cd06ee1f0c3b6809f019a27c207ec07b14060a3c53981cd17322cf41a180ef05fe0ddc3e1876d01fa2fc413181e5053103f603d8a03051601ec0778b99053a280c035828f14e6073459e834305fe0ddc3e1809f0eda05c407a80fd026d0a761478a7309ba13f42d18bea84c7098c5f54299851e29cc03d8a030a6e226c26e95ed17c90a3e03d8a0300a20a2e21f8bea84ef008c54d426380f610fc50140fd83ca03f4086424d91460d82106c2870702096a103c30b1b261d4a102c9f50ec90806161841283ef008c38641838956060a0f7c0230ab9077e014800c83af22ec19841d18c0a19120dfc10305a906e61218d368357045c04541a980f610c20d3c023192102e603b8079017106962fe86b10de1068e0f293c2833b09bc4568842829b089c73740bb8a7e24aa04cc02303b2026202bc05701760534923807b00a249242b780d50dee2bc4543414d807e01ec2c9805103ca23b44c440bb80ae491c03d80a7050e02ec12280bf00a2079492493630dee09e492f814d115a28441b0418da6c60d8205dc3c700ae491c03d8287271e0f24081825f07da3cca02bc07b126e0f1c9c780a7079201e403b805705e2049c0ce83dd04be282c47b80c1031a3ccc227946708461324250828707120c1c05d418d80f624dc02b83c7271e068c06a405780f601dc1e38937014e015c0c683c92b3601ec3008937078e4e3c98783c90cb1015e03d860100ee01e449b83c7271e4c3c05383c90046239401087d500ae566a0d1c035050d067603d8937078e4e3c1e4875300ee029c0cb959b031b30bc3ea415d935e10fc54b40ef81de28ac0288ae700f610fc4de40ef95a601ec4de81cd031a07f40778ab302ba2b9c27b885f101a1dac2ab8a9882bb03bc559819d15ba06340fe864b15a612ac0b092472ab205741789497022a068c57287f301ea4aca0d1c18d248e07f455e80ef156601ec4de8ad3089a2bbc28182630d2221720aec18d03fa491c55e872102c203bcaac8ab3033a2b743258ad3095601ec4de81cd06f6535c3e18aef0f7211341028ae481df067456e818d03fa192c56984ab00f626f40e68a990c5e03bc9238abd06860c0414740ef831a07f45698a990c5e03dc0ce8add095601ec4de81cd02c22b9c45f84f710be5294077880f157a0bdc3f88aa7091e153c223844902ba2b920c6ca99031a2b4c0ce8add02062b9c2548161034a2bbc29881a315ca111c0aec15d0d56146426b41a5831a2b4c0ce8add02062b9c25484f7183a069a0c6cad3033a2b740818ae7095213dc03d89bd039a2acc54c80f729b606343b58abd101a0c340e895ab15dd06760ce8103033a491c55e81fd034a0c0454c41a5835201ec4de819d248e2af40d28aef15a6140c1a393d30f861db4a6a41a995a603dc54c41a5a6c6067603d89bd039a2b4c57384f7033a2bbc54c81a5035207f445f885f0c5e5294407880d157a211c3b5872f03c6536c55983510a9e0e2c55382f128f906a657381a515321ea456984f7034f2af41a192b0833b067454c41a595ce2b4c08b807b095e06920cecae7022e01ec0ce81a583fa208c0cf41a383a21e6c64d419d95a603dc1a484f700f626f40e6885f101a1daca6a4149804605220ccc34d0d19065e011829c832b051404f93c915ee1da436e88030985063696c923125c10626007801904261e620c1c07b142a032c3168bbe82ff13fc54284a914f905e6601847480eb008c03a417783fa162454a401f82fe43bc0969187003e0f248a981770fd6412c4488006803f05fc877812d0002461c03c8077025e01ec053918f0306454c0bb904b02f2101c47c800706d600ac06d801f08da45f407591970a92017a0c1d18f02fe43bc096918700f6029c3f58adb000e060c203904a82ff05fc178818900ee116c00083c70792461c419813b22a618a4290888f2ac6088c06c800722fa412c3118d49253505fe178817f0313463c0b58689046207f20bfc3c90ade148a0bbc07b014e049c096812f00ee01e48c3800102fe454c41987eb192a001c3e487d30306463c1e3817722be1c4444a802b01e245f20c1c227163505fe8c3807b078a0f248af918f02a2089c0bf8773293505fe3e991c71bd2))))) (q (q (q (ReplayFast.packedGroup 6 0xf1402181410b6600343a9938f034a22ec42b41a5aa0629446608911088626820a0c07b00fa0424ae08255040e24da09fc07d01564f0c988810901da4b8cae0807b014e05042bf81cf0cfe0f4c55f875319ce242c38382790ba204fc1da8936828301f407695c100f606945e985b7021201ec053807d0afa1a0c47480ab028249d418680ed04c5069603e80ab028249d4084830d01da570403d8cad2b9222745e94097812e096a0a0c501034d0426084813700fa0f2403d8af12b820f1459a842d126d04260cb80490dda350c1e493030d1103b617e807b179603b42bf86190212541c66a8d0f1b3e00841338cc7121504260768619144204d2076caa5179601f41869057005e03b403e95c100f60a0416a40ed80fa570403d80fd019a1c8c82b8943119a029c54f89db0aaa15340c888eb03aa13bc31e8ccd088627fc50389e513b227f4997833f105e0d9432787c5034901f603e830b021203b40c883bc81db06dc084814100fa0c2c0de840105420a8c07686090ea506f60818518836f04240a082c88213050403e807b014e06dc0de8c4b021106f633c867f0afe21e4383828d0ebe04fa0a8c57702a1042608181b7028201ec0538109126e077407d8601161a06f41e9842d00861ab20dec3c502e504260818141195a01f4185830d00f60124011812d025604241e980e3157e06f4660819f038e13d4702889c837b01f4024802302560a0437641b7828252c42bf93e1036e1bdc0a0930927da472c03a9275002206f49248518837b100436792a103d906de03d80a70dee1c142af86ff0bca15fc25b85e902821bbcaa491ca831b0084008828a828301f41e185bf0d06492403d8bc105d201f206dd38f0ea501f603d80a700fa16fc2be83c30b6e0f240cb81030dc604dc9398049074601944c28c0701b64b8c4c684611519036e03e83c91a8604dc2be8049074649cc03d85bf0b6e040c0cb80a703de218c8c8897509b6087c289888b155901f634493030d124fb409b406780ce01f47e8848522b101f6236846b0001019e7e9915b08f2455a016c4730b51009e00a802726020f34412802d046601f40338683258e0e24086801b12f9019e10e8067123e2afc016823300fa218423d81cb0a3a131c0d185350616144c00d92c6805b0c7c75f8e61090a3ae200ac02708f6218426e802d00fa4c0446f805b123e036c2ce93d524762afc509805f05320c2c24b85a7104a06f400a8389164604bc47b8079021603ac508802b06562d440c6809c81b7009c01683ca80fb32cc2408a6880a721843ab8298805b014c24083c7005a55da029c3c7191200b602b847b00b6164c48f925f261e347c0a08605130d009e0ff822506b223ec430883306d2009cac08001007200b41e380db00a615142294053a256218423d81ff197237a42489295028201f2016c0010072451c4198861078e16fc06d802d00a612fc22b845309561dcc3e98cb880a70964291402d90c220cc23d88a907ee44da013c1ff044a0da400a883310c204ec11380531f8e3f2c02b8027078e00b406dc75706c500b630186050e1617e449585c3005a2c1420882591dc100b635a81d0804f181400a802d196207c41e388f90b7e16d42dd82830c6e01dc015825701e2009c252407d898a20c422f85cb07ba00843a983a90bea0fc2029c83310c211ec2428039058632cc1ba8461078e422c1c6912701b6183402983710ee61e4439f81b7052a01f42e185c70b8a0c44833912f283a13149e2437586ea0f1c89343758b16014c248837128fe1dca1b8c83326164c1c25f82591e6d0da675c956d1b450d662048832863f12046b842ef844639f20c0c1c903020c7c17743538aaa164ca1c435186c200a42d443498a320d221a5c2331ecd0d260688e76868f1694198c005293d0cae18a88070391021e984818b0a92146403d818b12ae35b49fc80872492002c4a383c0832b0f640ca43219022238a18ec04907590c6e210835312590bf6024812085f31bcc44e420d8046227a04ac07b014e025209cc67b07022fec41c8360812b09642be80490e8a01ec04a80e5075e095417b92511132083204ac381024a04ac0248db312821bf438280950746095409c42f78c06181419042f580f60832174c5bf0ea50b3e16c838707122f22164cc4b0f664e9215dc3810d190abe0228120855722a422742a5854a104420790e6854b3c742068f1883bf0d840ef429d85720aa47cd413d827a350214cc363090222f2147c5d312dd07864b281e08517091444c428795aa0234acd427d8c0649420ccd025204211a4811406580ca0662131c2551add08ae17190ab20de429c1ab90a880cb19dc33e85bf0b6e098c011807b014e15ec02b9303079a019449d88a10dfe107c8c884b7115d01963f09303079a040c011807b014e0114619894b27f20a1c8cc822b115e019428c893517ce4f72131c1cf026e06642df8056845718e40b682f882ff05fc44041eb8f82146204acb47109208ac04a859483a315cc60a41cf8d0206662bd837504a2190c9b0856103a102be0e981cf1355018e03d93908037006c057835b00f6018a057c01b015e0d6c2be854d0a9607ac43a830f05c209c43638259089d053e8c895e6815f053c057857d2b35053e12c801a815f006c1ad814f0b7601ec143936303d615342a588750b7602bc9c783c7026e) (ReplayFast.packedGroup 6 0x151c2da825505ce04b4092812b02b602541e686b901c2108425742e78bd2181c17381f587920f0c0fa42e78046096414188830bd2181c00e85bb0a8e34bc091864d05ce0becacd40e181c213fa177c2710f61074e0e982ee8a3b399c5d28fd48a370ab47c74163a33e2e3a03dc07b02c5144e29f8dec814f01ec053413f80f604fa057c07b015d0c8629f83208a1701ec5aa41398a7e04e2030c07b00c102ce03d80b2837f01ec0df415d80f60572099c07b0265109e29f8426835b14fc0d645098a7e295a27fc53f0d650a9e29f82a689fb01ec3bf44fb80f652d227bc53f1421091e03d824689eb01ec2c844f38a7e2302276c07b1b7d139e29f8dba89c314fc53a40a38a7e028a238c53f08e1136e29f87ac89ab01ec47044a38a7e128a127c07b049d134e03d88b4899f14fc45d41fb8a7e07ea266c53f1735131e29f8a1c85d714fc17544c38a7e1e7a260c07b0e1d12de03d85f6895f14fc2ca44ad8a7e23a2050c53f0141129e29f88ea894b01ec54844a180f6244224cc07b1bf5125603d89f8892301ec4c4448f8a7e2502243c53f1b91120629f885088fb01ec4ce43338a7e0cca23cc53f1b0511de03d89a288eb01ec521447380f62f52237c07b135911b603d886a88d301ec4fd44658a7e33ea22fc07b1981115e03d89ca88a701ec4d242d580f60b52226c07b16ed112603d8a48888f14fc2ea44458a7e2f1a21bc53f116510c629f892e885b01ec48644258a7e1aa20cfc07b033d108e29f88e4883f14fc47e44138a7e2292207c07b1095101e03d8956880b01ec45544018a7e256a1fec53f0f49005e29f801687f301ec5c043f580f6150a1f9c53f10010fc629f87fa87b714fc3fa43d98a7e1e2a1e0c07b29e10ef603d93f8875b14fc2f843ab80f630ba1d2c07b27950e8603d939a833714fc0cd42d18a7e0b42132c53f04c90e6e03d89cc873301ec4e3439780f6275a1cac07b13910e3e03d89ce871b01ec4e8402b8a7e00aa1bec07b13710dee03d89b286eb01ec4ef437180f626c21b4c07b13690d9603d8a0c86bb01ec4ec435980f628121a5c07b13c90cfe03d8a14865701ec4f5432580f6274a18fc07b13750c4603d899e860301ec4e042ef80f626a2174c07b13cd0b4e03d89e8859701ec4f642c980f627ba151c1850466057a14ecac714462b346148ab6820317fc0804295846643b2146d0cf0bfe4342145c0650d15006e032801a8413432410490ea850f39c4032956905de3a820b1c2e311860b2c23f81631a7256bc30b90bd0026008428488311aa90a1677384111fd90a0672884111d9109e629d887a84cf0a7449942639fe61044774422d89ce13842764217921621e42638516830b29947588185008e137c0af821714ca095c0c58e4a842f29947588e7f0b8e057c2b6840d08220fdc7568e4b1d4e03ec9f08ea91d663aac1c9860b08d6199c40c8e91042e556c35b8e72842f3ac42048ea31d62095c73f85c71d6615cc10b85a910261dcc3c8822d157e3a941c792711d52224c741860d0ee2161c8e28eae845b0b1c16c88731d05085e12b82171cfe3acc75881ef1d523aac235822d1d06037c13182c723c615c43c9879509261e143bc8ea508a6243c9ea42639d5607bc68d8ea9157e3a942498b36845b008c02391c8842f3acc15982c31d0616a44919308831710442b6800d1d6208cc11641858822392a0bdc06516ad032687782b320f10166064806500b1032602c8259124101663d783d500b20372047c2ff060207f202cc26302f606143958285011e029402c88f9009609fc06488f6811f1cac131818f02f6062c0c2828500960a0c13f821704ce09e4361808f0ec62d5c6d9427984c6063c02587ec84cf35dc3f64263872e09640328c30843b0d2c72b420780f64e220ebc12f11ee0c944b3417784d6090c4b3415fa23e057c20490f882bf447c03d815f1e56011c002840d0a8644640c580fb239616a488692712241057e04d815e82cf24940b3415fa23e104479540a7814e00fc12b81d6814b07640528023073502960528077050a029c03c880703b2008c57888ad05a502960f88077050a029c03c880702be081c3e0821d04c61cac29c82e302ee0a1c1e484e50822029434c426380ee081c3e08285014e14e40108287079248345218dbb0d321044272421d83b2008c57888ac840f081c0f8828305f5081e0ec802326c907c62df871882bf008c03b815e83db03a4320402593e200920e8c57f270d071e2df8804837b21c459f41b7804611120d7c0e505c9057e578895e827f0b549c880a70a82060a084caa301fb0adc2f140ed80f603f206dd303017a04ac03e8689078601ecae081af03b2301c2be80a70b6e23ac0d98985085a01240f784d709de33048e48486817b036c084813f03de250c096802300920c3407692e300fa570403d83d3157e057c2bf86790cfe1bb48c880bd076a205c3af8cbf134a33040cf8911034b0d0caad415f821203b497180db027e04b41e98abf03de008c186807d2b8201ec65695c902be33442778e770c01057e0af955b1cee14bc605415f9996202c1ae40db821204fc096804901da4b8c03e807b014e073c2be85b711d6057c08483c301b5057e01195c100f626940df8cc1033e27ec37686310a06263c6da4141858a03840af413f82120c34076807d2b8201ec05380ab027e)) (q (ReplayFast.packedGroup 6 0xa2c39482a701661be4549863b05160a9c48587290396194c034865502061b5c07482e3040618e494f919102660f6c2e183a7015a439483a90e721ae159c06f860f00823a6c11c90c715924834066843d01d90106171812900821bb416f90bd10fe036a16fc60f072632541ab87c9218e1dc44588a348267135c190804124e502b603482a7020604cc43f80ad0199080e034814505161ca4153890b02061b5c07488c305be0ac4101907485bf01a41458729054e242c0e586550e8604dc31c8e1909ae1ccc1108b8885af092c17342a78c7218ec1df83ad037d051614580b30c7218ec034872914720e6c58e8145066a0ce4588824b075a10d4594424b8df2072c196824b07b505160a2842d032b18e431d8171877e05c44464145828a2ce428395c0828b02cc58e839b00d228e431c863b097605141df817110422d3c0ca8b28828b01a451c814501662c741cd80cd26261f0c3b693c909ba5702145c6c305160a9cae08b3a854f0a2c1cd86ff088621fc066428b8d4202cc034828b05ce2962145c0b300d20b5c0ae828b0f561eec15380cd01da4c34221834a85af1b0cae0428b851602ce14180b285171a7c350868f00d20b7c16b828a85bf29645b58b9505be48042ba8b5c85af01a436195c10d3e1a8436281cf05ae0334076842d05ca0b9e19b834314990b960af82e50bfe446a172c44302650b7e19e938114dd0b5e0e7948e854f0fc4a47428b8dfa1ca414542a586224b6c1cc405d80f20172100c20101710816102897e8543008c2d942938046108a005c05100150a1601184f4836306c416f42818046249a115c01f1dad085607285da83430d040d0411b82360ffa100c12d0fdd07ee2a682d683bb4f449b441d59aa614aa0dac1cf00a2008c0da83c900ae074e00e82f10352005423a41b580461b540d9c1d900460c2c2df80bd0ea602ac42681b30a6a022c34288ae836716fc0ec80bd039e0bc40288023078e019c9c78027037d065e01186d48317008c09b415d880a05720b6c43906e905760ea81d309f9050e13882e481bb08543d840c192ba362433440ad888603b2050c1f1032d020630a8cd880ff05b43d84067a71e067a025c29f109e0a82012c475010a0d2200ec7c1015a220c141802500ce01fc0258081003a34bc050833f038a10fc36a81cf0a320344227847b04b229c458c4081822e4c4498d404b80fe16ec2da8067004a0a0c3e0888305a2012c2d68065258224e40408d2e803b01fc2dd88830bd200742a340a180ce00943e080a1006e146463d40a184b20a4a03fc067004a0f52033c0ad00ce0f1c90a8af1039e16ec2da82830f82220c2f4807f12421cac168835f095a072c040c30f04aa0284288407f804a019c1e385e900f2121c3e0807f0756038a03fc0ad00ce0f1c90a8af100f217a4060891311b616ec14187c11106007403f827703f60c6c18784c90a1e02842d6407f878e485406085bb0506220c12c89170992143c1f080bb0c3a123a033c5e9111a01e401287c1003a019c289848107ca283c21b83e311ee143c05280dc80cf17a44468079004a0a0c3e080ad11060074033807f23c2057404082591e65020608881b3026a523c5ab89170102095c6c59395028505762f4888d02b901fe08885e9111a01e401287c1003a01fc21084a302bb146406ec0dd089d01fe01283ca80cf09fc01293d507950096056815d078a485457882f101620f242f486070e2601e424380d90eb2223403581dd05061f04441841b0bf21bbc8e585490aca152c02f8d690316026c06a825704b217b40b09403001a137407d806700020094469807e80cf05840338025867e10fc012406791a6019c226843f15f5019e0338b1f125237a47f587db0efa19720c5c0792396036417883c900d606d4208801f0402207c1429183031640fa100c411067e071404f892903eb3fdc1138f7c836b000c0da833f038a10fc4f8957d01a612145cb41b5903e0a1477c8f610317089c100415d910602b414185e9003a07740c59311242a0f0c36a8825111a0ecc09b82f10f820d240ae81c508fa0a0421f8641019e1e3c7b0418b8a020fd2070ca3d08ed02b6056872b0e6e17a401181f5036a17a400e80ad0e6e1cac11582a50e7203840fa80230de6034426f818b0a16133c090832e83173ca40c5815e854b02b439b872b03ea008c2f4822b089e06d69f981b48457008c28c41f58046011402480e38a32113a070c0e10456095405687390e561bcc2f4801d01c6030450785e9003a02b4379872b0e72095439b888301c64fcc01180e111ae0f8c28a84ef1a5e07d49818b4b054a05d40fe841112d9038e01188f30056038ca7c422b8082012469740e1815a1ce439586f30bd20074011812502560d8407084ff099e039444e40e18092181497940ad910617a400e86070b6a16ec05682e7008a010402482831a5e09540ad86b92492008c0928547091e12bc1f08e1c815b17a430380650b7616d4441801d12420a0c2a380ad004607d41538d2f0082048c1e39215098e0ff4072802905da0bec11540ad8bd2181c2dd85b502b6007409688830a8e0a0c03289212492008c07080450092096c24785d30496142c05691e081c304ac09280230bd2181c2dd85b5003a04b41418065124213fc07080e306de00a498480ad879a108405642e7910617a4303801d0b76) (q (ReplayFast.packedGroup 6 0x28e01f812902461c4413f84c1086101be01280d5004a007447c827f00b90096141802504b201bc054801d00b206d43e080a3077a146423a80e104fe134458c40a980de16fc2da85bb004a1ae40da83f504b20a1412b83ab077a49d4301860504fe111c2cb85250e9236ca051c4dd01a208b40a980a8811b1f04043c01d08e901be04393a5011a0094141810d00b2065c28c80d104b2021c07085a9030a057c88e843300dd02361428024810f4f841ea402583e2096414180251a5e1f04051824f1ad6070a012cd2f238a0f4c13f93d51ce234bc09b805905c6021c9b881c50356007401240639de20ac476c4003866200141488002807704cc031403998022424093812f00721d5c31191cf2a4203c46cc8c710d5601c43f181d70fa24aec97a84d508421f0499240399802242401c848b0a2500e64a6890900760a6c8fb812f007201443e087b102ee0eac12d403b9212234c82b830f1b4e19944a685a9001a112c01c813b1b8614b401d839f288a12e2038d4410f6100e66008909007201c401c844b12120c2c6ec80410a3216a4600807d0276370c0b08191122a036414f40718082137403892ad122e0c2c0ec810480e31374277830b119900e6225803911a60cfc0658443003a033201cc8d308962f6c5dd85a91802377c48482c3221e124c87f803907860f1c5478dc300e2061201cc0390ae62fb419f815f0bfe19b4066801d05062ed4974846d016a561481684110b5627c202dd59b00ae029404240558212016cacd80550109016e084805b018a03041e4808d07ee4f845b4408d80860232060c0430792472c20880c08267060c16a40c580b60424062801d07922d5c9fd87c1074103160628133028201f424a414185c6168c03180db037e230c23f84111e3104ce1e2938f0f62491c0f180bd040d031602180c5011b1ccc0468292818b0f141fb83c9051a05040778133018a103424a807d219905061e487c116ae244c9fd83a08267405411390ce81f70b0c461405b82120f2487583c52192161c171805b21a215b403b93ed04561a240b5817509ca352409980fb21b211ac249928106ca1ff422095f482670b8c87385a3287d016e08483c905c60f5c1e290c9083a04cc272805b1a9203140a088c3028a052486c8493028d052602d83c51a9208820a2c2e302120f24115868902d612145dc4141878a016c6a490c905c60f24981868902d62f0c24981ef21b104ce1e4817526060f240ba857f078a432420e90eb05c60f5c02188c315e206b401c8133203a016c6a481fb158a124c86c846112aa2b0c13381e525a2529a099c56d18fa3112088c07d24d104260848e931d3e10341fb84551d363a549f080fb07ea101c7508e9702c2063c4618c530309042674f839d08123a4a080c2851e660404208810102124fdc984854902220a440f287c1017a012409680510cce07f441a805f0dd90446981817c82030424080811127ee0a149818f6b03ca1f0405e812d0006199c10e81fc82230a147994101850a3ccc9fb81e50f8202f49818109050a0014984810107ee15340668f5108d6199c7a38495016e4a7a084c28504c103f6379924881db005c34440df83721ec2059c09111ed01fe03f8b2308820e5203fc7c1074901ee011814906e608040d340698942114c6d8833902d9010600b8aad1272381200bc065002e0c3403f8041026d005e03d95c101660654020807b0c7601a439480170dae037c88183d281bf067c229845f034a128200bc0b3032a1ca436280ed102e005c06f8c59048e34fc3d840ed80820f4a059c3d900fe0104059890b026d02ce020863b05a20ed41e9407f832a01ec0348729016604ac18580df102a1b5c03f86a10d3e1d4c0c680ed018e0502076c0690166065403d80df01b6010439486d70d3e05bc4a19191115d037e186819509e61ec2059c07b0e5249fc36b835b00d2464493f872900f61b5c07492e3123201040ca8d43166a22243d8407fa322086425e826f14110106020807f008218e431d83bf0fbd02b609780bc80834fb403280ad121604b403d804107e618cc1bf8c7a815b223403d95c10bba18ec31c807b16ce49fc62c8827015a0f6c32b92a9268603a41f2851300ee02cc0998ce12a3e1ec2059c111150502b61ed89931a7256bc00983e12396316a03dc6390c7605c403d407f80ca2cd203dc6c30d9e1ca403f806500f61b3c2d48041082601f4332815f07962afc0599057015a120c810842f106d02b60569114816716a44a88319015b102487a407f80fa1a3403283cb07aa4bcc094883f06ce25cc3d8407b8d9e1a3431c863b00f60efc03f407b8d9e1a3431d86c30e521b3c12581030d861ca40e5865500f601a451d83a70082294425483a5008201a41528443111a2c5a03dc63b0d861ca40e583db0caa194c1d3890b0df21b3c020806901660cdc1a1824b149e291417982e30952294403e83d5015a01ea059c6c3121603f4361890b00d2010439486f90c761b3c12581cb0ca6195427c807d07b60e9c1ea80ad82520d9c5a382b705c612a452884b7131e163421540418c7601a439480b30516051415380410d9e02b416b824b14b102b602086cf0c760a2c39482a7039602cc32983a712161be40a2863900d202b45e28108815b195454982e30cca085494f919120de42ac22890a9159248348cd80cc8083) (ReplayFast.packedGroup 6 0x21c9348f6082eb03bc220837a82e312f4025416da33a01fa064c4e90191047e15c85a88227116c07d90ee818303fc03f40bb814a0e241c3849f00fd02a61fc80ee805b253401640a5921201fa043c243181d01fe08f807f023e05b4054811f010e044c05280b7086a02ea043c64b0cca05c408f93630226021c06680c10956535c61e80ee8153044c054417180a2047a0b7d27f00ca301a089c113092e040c08f416d8206125a089c44102260e3c08f9363072e17641cd8665297a12aca754113823e02dc089407fa48e01fa0b5cd37028d059639d804a81470b2c22080a282c311cc066406d80da3f2a038c071035105762e680e882a706d40c5409784e209bc9548653064501c60858503024501be08180f080bb019436486cf02ba488402e93e10e660f5202ec01702ba132c367805d25421864321857f0c121b243618065012e01bc0de83cb0c324d841f681530766198c6e08c990a2501be30c86430afe0f5202ec0170d9e1b24361807102ba4884032809704b64d841f684cb125a094c554815304d209ec43c8707033615fc1d98663115a0f54097806f00b9057600b93610d9e493490e807105021442038c507002e01c49b0921c80e3141c36785b88027004c03840df8026037a056c0130159056e00982ee80d3004c03440dd80260372033c01300cd036e00980da817b004c05e413f802604fa057c013015d054e00981e0819b004c0664149802606fa02bc01300ad051e00982f481df004c077403b802600ea0a2c01310dd0506009897c827b004c12341398026154203ac01300e904ce00984988253004c1c1411f8026047a091c01308d1047600985dc8227004c22b410b8026114a082c01307b903c6009811281d3004c12f40e780262a22070c013040d035600992c68197004c2e040c580261cf2060c013147d02ee0098b30816b004c5c640b380260caa054c0130649029e0098a5e814b004c5a240a380262eb2048c013174d02360098b72810f004c5ac408180262e8203dc013175d01be2c681c480bb2364215836c8097004c3d8402f802629e2014c0130ea5009e16c804a804b1edc0738426800f0ab4003401d8b0a428200cc8c51845004e00e802f0052009400b93ed0b921ae4009801907a622340b287b302390096013802f0506009402e800d0f8209dc070405d804e0a0c00980370f82023407082a2804f00a413f8255003a00bc2bf80130032009c00b80e90d72045422384af11464f545c383d2804f0094014801d005e044403d87c104fe09542bf930305060d8402e806f004e13dc93c840080df00a4141801d005e4c0c2bf827f04aa0094088807b06c2017418587310102302202ec5d7168618fc681848f14c22cfc93a402f80320094799401d8f82021c009801d00ba20941e9401d802600743e093a5074200bc0098019004a000c333801f08220fdc7a8402f80320094130402780261cc4906834908e9004e3e085bf002600a40928023025a1ae401393f70c0a180c00e85bb0b6a0f340f582d102b646442d6891f1c3d009e00993f7004e004c30286030052073c00e81a908ce1c2c05d92ab0d4e16b424d812d0799009e00986050c0600a40e7801d0352138c233401380de181430180290032009c26f8013005e02444a2828324ea06d43e34091805216fc01383c326f61ae2017c027003a06a42be806f0c0a180c01481cf003200bc38587bd01761a9c93a84d8804f00a40e782f1003a11d401381a880df00a40e783c903a500a6141801d0032009459281f10051006600e801880c306ec44e405d804a09e202dc07900ee119447b84fb00dd00862cd8b3e8033016c00c805d00421cb473887c108e9017602d8b570032017cae7805c80bf01ac02a405b803216fc02e805f0792016a02fc0190b7e1f2c02ec28300531f041274021804a312c30387390e6e093c23a810904fe39c409e93d50822033c104401984fe0a0c02f86b9022a00640da923703b20724048806107820fb402e854b07460f3a00cc0a307d20fac626854b0022006404888f70042477445740218506017c35c811501460fa42a9854b07be079462683eb012223dc010802523ca096c0148da7116e19849bd84b301a2298c17b896908e9028e02f8283004a479412d802905e2028c1aa87c102ba0e84224847514661efc42380a7098a369c05240a78d3e1d345eb817b1b65029639084dd0352042c269864b095619cc3178b2f0719028e141805f0d7200948f2825b00520d8468588d5052e0b7417b87c108ea0d24037c0b30a25017e141802523ca096c185805f00de13841b08d0b03d62332037c02523ca096c02f81390e6244d4303405f804a479412d81b306be48dc028802303b2064c03e93ef1286143c3988d8f0a120f9c02e83d480b338540c24029a3ca009412d828304fe32041d881b100520b6452080590aa6100c02f8361030e06da02cc27f1902479401482d914820a0c012825b0e5a0fb400880190122240c26d888d06c100a610d8c6104310096012803f003a00a40e385bf16ae01dcae784ed025e049c251849080530964141802500ee029c2da85bb079201bc05287c1003a016430180650c0a095c05187431212149403f84a5005230f425f8de28147028c01240a784b201bc0548283004a01dc0528059291e029c0148641091902a60128077003a)))) (q (q (ReplayFast.packedGroup 6 0x89c375404380fe008401c8065003e012c093801d006a08dc12d803b02ca22dc9d88c5a807701dc08c826f11ee080427b8360807304bc0968bcb03e6007c025825d006a0074658812705e2000c0358039129a00541b1836b04aa0e7c11d87c90f9a171c8ed91c70ffa475c11f808300ee00ec1bc87bf0f02010c0ff805b0199010e163825d00c6006c1088f90807722f425c872713e20d62010c07f03e6007c025825d006a00740968cb105e2000c1878021007200541b1836b117a095411d85c70cca01ac1cf87c90f9a476c3fe91d7047a08fc25c84b501061c9c90289f10f7e1e8ca76835c8043007c187804b024e04bc01a80170042096c04e813d04d6090c136851311ea25ea010c30f00ea005c33f804b024e04bc12a8361012e037c5208489025e56f408e401f80fe01ac00f805504620aa415c802108b6019450d8f98804300d400e807f003e01ac02a823104460adc01d82a900f2008409082a909d201948054021870a237c01081af211a102c786402184f64c3a00fc3810042007c01dc05702bd007e00e81e300fe0c1c1c0830d0712007c010812d006a0af44a68065020e034c20b8ff6804300d400e807f025a0e040f18307061a0e2400f85a104f6051c184851301b20084093807700f200ec15e82ad007e024c6538d0f09f61d1c193849d039616641e5403b80fe00742d08381025a078c183830d0712007c0838035018100864a684bf2b0a564c0f3882d0b51007e09688df27a24aa41378251093d007603f801d03c602f40109247070201ac02a830301c1007602580030042009401a806b04ba00ec12a804300aa04b409380ad00fe007400f807105861044abe40718822034a00fc57f019d007601281f505860ac400f81d1003901a67fe8227209d010e17882ff14a6295492a80a280770f149c7825d0006009401a806b04d200ec056807d01da040c02a80a104620bfc038906b1ec649548c4403b800630f413788df006a00841e2938f00ee35240358055025a23dc100891f09ee093403f8027117a077c9b1803a804300d40218171097a00840ee83072646021c2b4404380d2078c01a8043078a09ec12d808d09ee09241328513039213ec05c88dd15ea09d4096805d0afe06b205cc025078a00d40349247001a09dc34686ef0afe051406880e10a321f5cabd82270d6a51d2046c25b248e24b408e4069801a0f1401a804b04b6090c122826b01020bc4096812f015a4e3c05c851301d631b40469363007601a4085408d800611bc073843b01190206001806b01020152060d593082e079a055c0ab057a10ba055c51b0b5100fe0558ca0806b03040358055007e01dc093803481ab0ac480340cf97c20c3a01ac085006a0144251804b018e0472057c377286202ba060c0c1046209640af82b700fd0306178806500be0414060827b04b2027c533807e818330f400140bb809602de92380f0816b2ae403f40b39ef6089473440ab844e3dba053c07f1802415c01640a38d7a08c41119002813f04540f1813524061174043c0350c99017e02f8057010d02365bd833a80bf027c346808d00ae0194025804100be12f448e834500dd027e02b818a811b015c09b405380a60582043c025079a350c04381030239021e032898502de09642db85bd004a0edc8f080870e52577420f893f051e012a043c0a10206038a012c57d013e032c06a810504fa021c01283c900ca096403f80a3014e0d3404680c103aa052c1dd81ef019e0ee419f40a787920f0c012809f0afa09f406a80a300fe03a4001804b011e4e3c09f82e2813f00941e4809e810f0f240128087013f036c09b40878afa0354032802507860f2404f80491a86262c04388f302d9021e1e480250afa035413e8d4301d211e40828065010e078c1c591a5145a05b2051d247010e130a04fc8c9004b073c2be83c9004a027c1c082bb04fa4c4405d409f804a47141e181cf0afa0f24025938f013e49d40a980a30486182412d807f014e040c03e810b02464d9c0b040a781aa09f4444406982d201a2051c09f0786012c9c78025039e15f41e4807f0146035413e80911596222401d88d2814701fc1e481530afa16dc081807d0216129c0b080f706a1027e01283c9262100962be8025248e0bf406d809581aa03a42474025a38a025412d81310049025606d857d01aa0252012c07f009247141e181cf0afa096c6cb809f271e32a4012409f83de0f0c2be91c504b6057417580db00750246923810c811b163c0e08352810f0634025408185fe01fa03dc25709ce2714324818880bf0964022812102d9016e1828234805708ac1618e6a803734dc70f400b80360352001c00b000604cc048400b8266000c22082d280074d8c3128081022e000c0158086800b105411980f8800705d404081030146016c00180b700a2015c096800b000a169c05984350169016e0f2922f00be0c0c03f40038102000c015c02b098a168a015c76724f5002e08b80fd03ca02dc9b181a30156016c03c87e7005611c44a9811a8007020408180a30016045c9b18175010e015c00185a700f603343158641003d020604081030145021e6e9810125d902060409363088205d42d382c905d20d2c2ec84ab0c56460c032918681034d8c03d8051014e1414059809f039a0204066810301461c54255862b03420234025801304b2) (q (ReplayFast.packedGroup 6 0x860068009006e003c13d80112ac20b1c16c830b03fa008430c802901ca00f60958177005b465412d4029801a002401b807f001e49d40148d9d0c82010c304842a8053003428681f90ee6471c58d803d007500860068009006e01fcab0800f00aa008431780e51b3a465401f9553082e0b32010c07f001e00240298d9d00590046007800904f60084072801128ae090c12d807b2329004603f8003001a1a240478109002230ac15f82948023059c04c927308561824189400f80120044014804b001e019402d8131024201140a3400f8022012c02e8619145e00240088029001e01fc0068063057a015c05d406380960034aad80b680bb004402580090052003c03f800d00ba2e2c05b405d801200a400681792406415a02dc307014d015602d803a80530044006804b00aa017401481052406191a02ec01100aa012c167807f0012558401d805b0c3228ba02dc2bf001a2e2c58d8ebf282a40da02ac01100960b3c03f8009001a0154032894d110e16a458d884112f10156008804b059e01fc004800d2ac200ec15e80551636015e0598233058101560068f75282a398201dc00d030a556c58d803a80a700344a688872ab62c6a007c07f11260b640ed8051005a0394090800f02c501469c380412875010e2d4895101ee43d448d9108807f00348a88ebf0d2a40da01ec2bd1f963dd41078e6080230044004804b007a1a34082809f0c8d00f60068c3b016d00e603f8039007a04ec05a800d03f21dec01f82b7057e0424a0a901e807f1f3c3aa8185006640b411490b480775054810403998d225c487e402b882e448a008c00900220034052804b0c4e4abc0f18905050e02da010c00d00fe008446182bd214e30ac0444011801a13c4025400980120394006802b075e05541c0804b0022191c82b94ef061e155493d82c5247a09cc1d483d080230024090801100560e0402582d90e7604ac1858013020a03a471a89e306aa09cc102814107da0402015c009005600d61a6827b013e4df2015c00900fe000c01591b70c8e415c2aa854d006a017c06540358276003434488a7011e39c457980348057012c004800d01ca00ac0a180dd0e82004c02f800b018900ae0068d43005500d6006810916365054809402b91121c144324013801a0f52004c009002600340e783d48027003409b400984b200d4004807f070200e4025802b00260894087803a8073002401a807f001a0f4491d802b002608cc1128038807733bc161840b1dfd00e6006801910823dea015c00d0056105c50c4035801201fc01a813b007600fc15a9415009a4fd401c403f80fe00d400683d100da48ec34a803880770e0403f803504660894025806d021e00e681b82c31ee900d60068e6105863afa004c03b006a00e4006874f26a21dec01f87cf045e2e2400488a90c2500e622d88c3058600e2009c013163500d62bc800d0a1a07e458d877b0f9e002415580348013253c004834e807f03e45f188a91cc500ee03f845b01f62ef201cc40b1e3d00d620589628037172400b88f0802b0b0c53540138852105c419400d80fe005401f80ef025a006c0098025001a0af4156894d006a32842ff8f9a806b15fc05693868027005405d827b00fe00fc00a812d003600d400980ab007202ec12e8b0f0076095c5838b1b0ee6120c04291db0c8216a40f482a100ba0ab47c9403b807e005405d801b025a01fc01a8013161e0194ab0807700f207dc12d8cb1048607e4215877b0b521f3ca36842e8073006c01f8015025a01fc01a8013161e0c3400b8075062616a4442842e8027189c0968619002602ec01d85690072343c3438640807703bc0fe871d017601dc03c8127025e0bc403f806b00060c3c8f9809d02ee0b7469b8513088a096c14b8b650162026c4f8837106fa0da419b864b1842177ca18831f0f764d8c039830080271864093812f01de0c2c014830d002e01d433f86790072343c194825b0026026c924840f053900d600d803f002a04b403f801d929a221c25f8b1a803700fc0968079070209640258255003602b400e857f007607442e4848f0bde23ba00ec01b004a00fc00a812d01de01fc00e871f06d5007601f8381002a006c056830f078a0954025807923e6019c9b180512492077c37b82971131006e01f83810096095412c8077024e0074032803b006a0c3c0f6801b079500d601f825907020954025801d007605ac0968079024e0c2c00b80750cfe19e41b084f711ee02fc18a82731216431462788cf01e6085c1fd401d807e096400a812d19620e04025825d04aa01fc09d81f90ee6471c01a8043061e47cc163816b003a0f1c029404381de0cd41788381000650c43df87a3025a0c2c0214035807e0054096803500fd010e144905712862184550936f159d00fe035805500fe005401f801500dd00fe05d808f04f6000a01ac29916360d8a010c2b7023d007e4658958803b118c105851e802b007c040801f009604bc00e8035004201e403b803f061e47cc16e801504d60c2422240158042007c01a801d04b6012c01f91f31a6e07b409682f1002a058201fc04b025a0bc4185803904b653bc62788f704e6031c4858015029100e6135839111ed008603f80210072019400f804b025a00d4021803f007612f201fc05704aa3284113803f057a035201fc5a9055a00fa02bcc9f00d2) (ReplayFast.packedGroup 5 0x241c08255009600ec971804e8077004c0e78015050a00940fe803b163618bc2914013807e004a026cd0b096100fe00a812b0176012401180a9018e1bb200ac04d039e01fc000c009180200541b5825900020acc01f404d801a01341ea404f9b2602a2026c04d00fa5704078404d801a0244078401d8012300400e81cf04663282007c00f0095011e0948322807300240068d91046600e201ec009001a05ca01dc1cf0076104401e4029845e00a2007c00d24e6078c0074045801a08c4119810880830104021814d1d15010e00494150466402a020c04b0ffe2d0c10d4035801200345c98233006900fe2088eda807b002467f403b8012340201cc009211a0acc8a840378012384201ac0091c1d007e00480ff00ca007a017c00d030a0adc084402d8012052c064841709d500a61569076804f00242748cde80434d8c17c8532803b00240068185057a0ab472e400780120afc00340198dea1bdc02784cc802300240068e131ac610640ab40098012004400c857f04b2014200cc0090022011c03f802504b204844a6815f00622eec2ff80ee8023007400480110042002417e8009004a0544008807f001a25340c2815f0b520b0ca0a8bdd205a48ec87f4011803201fc1c080350021006600c801d8c32002441580172689006600480250032012c25e82fd00fe00344a685a9030a057c16186952059006600e80090096095401382dd05b60b6400c804901ca0c7418a88991e9604ac0c04019803a0954025802705b205ac0048025001a00a400c802c8053003400e82550096009c16c816b00fe002401282c3005200b6185810d08e9009e03f8009004a003482b830f29de313c05e94b101b64c4403e84d703b2079444495c909de48ec18b82c304c5008617e80a4803b01fc00482fd0023044c22d88c30586104478f400fa4062412004c07f002201940078009001a00740108105004e09a40178593014a008c633940300161d0428a84ef14f5009e008801d00fe019400480268043004400780090d1a00b4010805f002100b6004801100fe0194013c027005a04c4157825a805b00344a685a9058625e2013c00d068a0afc143401d80fe0044032800f00120034037810514420074134802f014a49cc0118c6725da1824a018a270a2e29ea00ec01100de04145108065001201fc006803901160074072813100590086013842508b10046008800d004248ec1e84031801a0a8a010c011001e008403f8009001a556c15e8b8b005218640728023007900a600680568043003c13d80112ac20024006803700420c3c82b866500820c4c0c2815f0062505415a8cdb009a160c10f81990075))) (q (ReplayFast.packedGroup 4 0x53c00893632b7a013410640118e760472005c12502560e040da804b04aa002418780e9012a1524005936306c2342c008819d02b20fbc080401186c24ccc4ca806080170e04187802500960954008826f02b6002c170804680230024006873b116e4ccc06188ae800b005400880010702012c12c8013001200340958125000a005c33f8679041a0d1c68587e712c1001612c92690009005600080230026004401c8381009609640068347000a005413782c5099612c200ac00d106a105c43d40118002004c981803503de03d41c0804b0006096419a82f10012008c06d8da7015e0c3c3e1876d002a004426e817f29aa0cfa008c009002208cc01b8e0d0832090200ac02300924d8c1b08d0b09624d8c1b085330042006410984ce800300540e78000802b0054009803d0012003498892750036005c97180750702012c004800d113a1bfc4ea88888037003412a8013007a4c441c0804b00120c3c08a933302b60b843684005801a001200ac01304aa00f400d857f0702012c12c81f300120034088931124ea069c0108789002a0c3c00b836109de0ccc73b8ff10b3a08cc28e82b11d1100561c081152666056c06e82e106660932009c07f0026073c00380250276003400a828518a200240fc877b0f9e00ec4fb80591b2e3c1c019802a8077) (q (ReplayFast.packedGroup 3 0x94032919d04b200b2001c001001a04dc0c5800307564652001c0030002003409b800726065584002807f0002002400681090552035a003c00100fe002406484110295000e03f8001001201140018259005e00a40af40038002003403f8045004e007c9818e71001e09ec00182ff2a25001607784412859000603f801300120034000801d050a096c00281cf000e01641128a2904d205c49019292800b00740188007055a0a1412d81f300120034011800504f61a341838040800b00c4156800704b607cc004800d0006012c48e8337068612f412180170272010c7454001800200141c0804b001206d4095800b25c6) (ReplayFast.packedGroup 0 0x1fc00080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34488 : (runProg 6 (evenMask 217) (s34488,get4 s34488 0) p34488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,Z7296,(R u1 Z3 1)⟩,⟨Z922,(R Z4885 u106 106),Z922,Z922⟩,⟨(R u38 Z1932 38),Z5859,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),(R Z6666 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z4026,(R Z7583 u108 108),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5186,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2150,Z6071,Z2150,Z2150⟩,⟨Z3112,Z6806,Z3112,Z3112⟩⟩,⟨⟨Z484,(R Z4410 u90 90),(R Z7707 u108 108),Z484⟩,⟨Z1407,(R Z5491 u106 106),Z1407,Z1407⟩,⟨(R u38 Z2366 38),(R Z6275 u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3255 127),Z6935,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z709,Z4692,(R Z7845 u108 108),Z709⟩,⟨(R u88 Z1643 88),Z5694,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6514 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3510,Z7069,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,Z7343,(R u65 Z28 65)⟩,⟨Z969,(R Z5062 u84 84),Z969,Z969⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6688 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4147,(R Z7630 u118 118),Z275⟩,⟨(R Z1283 u90 90),(R (R Z5240 u84 84) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z6100,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),Z6828,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4466,Z7731,(R u79 Z557 79)⟩,⟨Z1480,(R Z5538 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6320,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6982,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4756,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1754 100),Z5740,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3574,Z7108,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R Z7391 u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5113 u90 90),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5998,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6712 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4226 u84 84) u106 106),(R Z7650 u118 118),(R u79 Z341 79)⟩,⟨Z1307,(R Z5267 u84 84),Z1307,Z1307⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨Z3203,(R Z6861 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z620 15),Z4538,(R Z7759 u108 108),(R u15 Z620 15)⟩,⟨Z1510,(R (R Z5571 u90 90) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6430 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7001,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4783 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6567,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3617,Z7127,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7441,(R u65 Z127 65)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨(R Z2133 u106 106),Z6030,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R (R Z7680 u108 108) u118 118),(R u65 Z434 65)⟩,⟨Z1376,(R Z5302 u84 84),Z1376,Z1376⟩,⟨(R u38 Z2350 38),Z6168,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3234 63),Z6891,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z7805,Z671⟩,⟨(R Z1549 u90 90),Z5606,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),(R Z6474 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,(R Z7030 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4848,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,(R Z5842 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3694,(R Z7158 u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,Z7328,(R u1 Z9 1)⟩,⟨Z935,Z4890,Z935,Z935⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5863,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2912,Z6671,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z4034,Z7589,(R u65 Z225 65)⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨Z2154,(R Z6083 u108 108),Z2154,Z2154⟩,⟨(R Z3121 u108 108),Z6814,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4420 u90 90),(R Z7718 u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨Z1427,(R Z5510 u90 90),Z1427,Z1427⟩,⟨Z2378,Z6282,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6961,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4708,(R Z7849 u118 118),Z714⟩,⟨(R u88 Z1650 88),(R Z5725 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),Z6523,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,Z7081,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,Z7350,(R u65 Z32 65)⟩,⟨Z978,(R Z5069 u84 84),Z978,Z978⟩,⟨(R Z2025 u104 104),Z5970,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2968,(R Z6695 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u86 Z285 86),Z4175,Z7634,(R u86 Z285 86)⟩,⟨(R u18 Z1290 18),(R Z5245 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2243,Z6112,Z2243,Z2243⟩,⟨(R u127 Z3165 127),Z6833,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4488 u106 106),(R Z7739 u118 118),(R u76 Z602 76)⟩,⟨Z1492,(R (R Z5559 u90 90) u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6402,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z6988,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4764,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,Z5748,Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R Z6551 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,Z7114,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7396,(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),Z5127,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2084,Z6008,Z2084,Z2084⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4238 u84 84),(R Z7658 u118 118),Z349⟩,⟨Z1343,(R Z5288 u84 84),Z1343,Z1343⟩,⟨Z2329,(R Z6150 u108 108),Z2329,Z2329⟩,⟨Z3215,(R (R Z6876 u108 108) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z632 15),Z4543,Z7763,(R u15 Z632 15)⟩,⟨Z1519,(R Z5576 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R Z6443 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z7011 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z4815 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1860 100),Z5830,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2719 49),(R Z6584 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z7133,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3978,(R Z7451 u118 118),Z139⟩,⟨(R u88 Z1156 88),Z5170,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨Z3086,Z6745,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4366,Z7684,(R u65 Z446 65)⟩,⟨Z1389,(R Z5308 u84 84),Z1389,Z1389⟩,⟨Z2354,Z6246,Z2354,Z2354⟩,⟨(R u63 Z3239 63),Z6897,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R Z4660 u106 106),(R (R Z7810 u108 108) u118 118),Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5643,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6487 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7035,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1918 u102 102),(R Z5846 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6620,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7163 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7332,(R u65 Z20 65)⟩,⟨(R Z943 u17 17),Z4894,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5870,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2935,(R Z6678 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z233 65),Z4046,Z7596,(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5227 u84 84) u90 90),Z1254,Z1254⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6818,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4442 u106 106),(R Z7723 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R (R Z5525 u90 90) u106 106),Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6287 u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3263 127),Z6970,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z718,Z4716,Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6530,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7098,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3829,(R Z7357 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z985 18),(R Z5095 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5986,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2984,(R Z6702 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z300,Z4186,Z7640,Z300⟩,⟨(R u18 Z1296 18),(R Z5254 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2263 u36 36),Z6127,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3182,(R Z6837 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z612 76),Z4506,Z7744,(R u76 Z612 76)⟩,⟨Z1497,(R Z5563 u90 90),Z1497,Z1497⟩,⟨Z2477,Z6408,Z2477,Z2477⟩,⟨(R u127 Z3295 127),Z6992,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4772 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R Z5817 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2673 u36 36),Z6556,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3594,Z7118,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7422,(R u1 Z92 1)⟩,⟨Z1064,Z5134,Z1064,Z1064⟩,⟨Z2107,Z6018,Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z6726 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4250 u84 84),(R Z7665 u118 118),(R Z374 u24 24)⟩,⟨Z1362,(R (R Z5294 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2340,Z6156,Z2340,Z2340⟩,⟨(R Z3224 u118 118),Z6880,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4624 u106 106),Z7767,(R u79 Z647 79)⟩,⟨Z1530,(R Z5581 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6450,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R Z4822 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5834,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2744 113),(R Z6594 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7139,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z3996 u90 90),Z7568,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R Z5174 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,Z6052,Z2142,Z2142⟩,⟨Z3093,Z6767,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R Z4378 u90 90),Z7689,(R u65 Z452 65)⟩,⟨Z1394,(R Z5312 u84 84),Z1394,Z1394⟩,⟨Z2358,Z6254,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6919,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R Z4672 u106 106),(R Z7817 u118 118),Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5659,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6494,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7056,Z3465,Z3465⟩⟩,⟨⟨(R u18 Z878 18),(R Z4876 u106 106),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1923,(R Z5851 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6627,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3710,Z7167,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7339,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z4901,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1944 38),Z5915,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2947 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R Z4134 u90 90),(R Z7624 u108 108),Z244⟩,⟨Z1274,(R (R Z5232 u84 84) u90 90),Z1274,Z1274⟩,⟨Z2215,(R Z6095 u118 118),Z2215,Z2215⟩,⟨(R u63 Z3140 63),(R Z6824 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,Z7727,(R u79 Z550 79)⟩,⟨Z1469,(R Z5530 u90 90),Z1469,Z1469⟩,⟨(R (R Z2400 u102 102) u106 106),Z6310,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),Z6978,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6536,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,Z7104,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,(R Z7383 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1037,(R (R Z5108 u90 90) u106 106),Z1037,Z1037⟩,⟨(R u40 Z2039 40),Z5991,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2992,Z6707,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R Z4202 u84 84),Z7646,(R u79 Z328 79)⟩,⟨(R u18 Z1302 18),(R (R Z5261 u84 84) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6132,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3199,(R Z6843 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4524,(R Z7754 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1503,(R (R Z5567 u90 90) u106 106),Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6414,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3299 127),Z6997,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4778 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R Z5821 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2684,(R Z6562 u118 118),Z2684,Z2684⟩,⟨Z3613,(R Z7123 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,Z7431,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5141 u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2125,(R Z6024 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6730,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4326,(R Z7676 u118 118),Z406⟩,⟨Z1369,(R Z5298 u84 84),Z1369,Z1369⟩,⟨Z2345,(R Z6163 u118 118),Z2345,Z2345⟩,⟨(R Z3228 u118 118),Z6885,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,Z7786,(R u79 Z658 79)⟩,⟨(R u86 Z1540 86),(R Z5585 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2533 113),Z6456,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,Z7026,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4831 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1873 38),(R Z5838 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z6600,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3649,(R Z7147 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4008,(R Z7576 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z2146,Z6063,Z2146,Z2146⟩,⟨Z3101,Z6776,Z3101,Z3101⟩⟩,⟨⟨(R Z480 u12 12),(R Z4400 u90 90),Z7694,(R Z480 u12 12)⟩,⟨Z1399,(R (R Z5424 u90 90) u106 106),Z1399,Z1399⟩,⟨(R u38 Z2362 38),Z6264,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z6927 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,Z4684,Z7839,Z704⟩,⟨(R Z1628 u24 24),Z5684,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6503,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3493,Z7064,Z3493,Z3493⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4881,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5855,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2859,(R Z6656 u108 108),Z2859,Z2859⟩,⟨Z3725,Z7171,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7304,(R u1 Z4 1)⟩,⟨Z923,(R Z4886 u106 106),Z923,Z923⟩,⟨(R u38 Z1933 38),Z5860,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2892 88),(R Z6667 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z206 1),Z4028,Z7584,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5187,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2151,Z6078,Z2151,Z2151⟩,⟨Z3115,Z6807,Z3115,Z3115⟩⟩,⟨⟨(R Z485 u12 12),(R Z4415 u90 90),Z7708,(R Z485 u12 12)⟩,⟨Z1409,Z5495,Z1409,Z1409⟩,⟨Z2367,(R Z6276 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3256 127),Z6943,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,Z4696,(R (R Z7846 u108 108) u118 118),Z710⟩,⟨Z1645,Z5702,Z1645,Z1645⟩,⟨Z2594,(R Z6515 u108 108),Z2594,Z2594⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,Z7347,(R u65 Z29 65)⟩,⟨(R u18 Z972 18),(R Z5065 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2019,Z5960,Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6691,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4162 u106 106),Z7631,(R u86 Z276 86)⟩,⟨(R Z1285 u90 90),(R Z5241 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z6106,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6829,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4470,(R Z7732 u118 118),(R u76 Z593 76)⟩,⟨Z1483,(R Z5539 u90 90),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z6984,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4757,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5743,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2654,Z6547,Z2654,Z2654⟩,⟨Z3575,Z7110,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7392,(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),(R Z5114 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2050 40),Z5999,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6713,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4230 u84 84),Z7651,(R u79 Z343 79)⟩,⟨(R u18 Z1308 18),(R (R Z5285 u84 84) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨Z3209,Z6870,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4539,(R Z7760 u108 108),(R u15 Z621 15)⟩,⟨Z1512,(R Z5573 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z6432 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z7006,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R Z4806 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),Z5826,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2700,Z6568,Z2700,Z2700⟩,⟨Z3618,Z7129,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7443,(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R Z5165 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z6031,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6742,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4356,(R Z7681 u108 108),(R u65 Z437 65)⟩,⟨Z1381,(R Z5303 u84 84),Z1381,Z1381⟩,⟨Z2351,Z6234,Z2351,Z2351⟩,⟨(R u63 Z3235 63),Z6893,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R Z4654 u106 106),(R Z7806 u118 118),Z676⟩,⟨Z1553,(R Z5634 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R Z6476 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z7031,Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4851,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1912,(R Z5843 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3696,Z7159,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7329,(R u1 Z16 1)⟩,⟨(R Z939 u17 17),Z4891,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5864,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2920 49),Z6672,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4036,(R Z7592 u108 108),(R u65 Z226 65)⟩,⟨Z1236,(R (R Z5222 u84 84) u90 90),Z1236,Z1236⟩,⟨Z2155,(R Z6084 u108 108),Z2155,Z2155⟩,⟨(R Z3122 u108 108),Z6815,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,Z4422,Z7719,Z512⟩,⟨(R u76 Z1430 76),(R (R Z5514 u90 90) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2384,Z6283,Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z6963,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,Z4710,Z7850,Z715⟩,⟨Z1655,Z5728,Z1655,Z1655⟩,⟨(R u49 Z2610 49),(R Z6526 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z7095,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7351 u118 118),(R u65 Z34 65)⟩,⟨Z979,(R Z5070 u84 84),Z979,Z979⟩,⟨(R Z2027 u104 104),Z5978,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,(R Z6696 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z287 86),Z4176,Z7637,(R u86 Z287 86)⟩,⟨Z1291,(R Z5247 u84 84),Z1291,Z1291⟩,⟨Z2245,Z6118,Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R Z6834 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4498,Z7740,(R u76 Z603 76)⟩,⟨Z1494,(R Z5560 u90 90),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z6989,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4765,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),Z5749,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6552 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3589,Z7115,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3863,(R Z7397 u118 118),(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),Z5130,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2086,(R Z6011 u108 108),Z2086,Z2086⟩,⟨(R u63 Z3024 63),Z6720,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4240 u84 84),(R Z7662 u108 108),Z353⟩,⟨Z1355,(R Z5289 u84 84),Z1355,Z1355⟩,⟨Z2330,(R Z6151 u108 108),Z2330,Z2330⟩,⟨Z3216,(R Z6877 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),Z4544,(R Z7764 u118 118),(R u15 Z634 15)⟩,⟨(R Z1526 u22 22),(R Z5577 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2526 113),(R Z6444 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z4818 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5831,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z7134,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3982 u84 84),Z7483,Z141⟩,⟨(R u88 Z1158 88),Z5171,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,Z6042,Z2139,Z2139⟩,⟨Z3087,(R Z6746 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),(R Z4370 u90 90),(R Z7685 u118 118),(R u65 Z447 65)⟩,⟨Z1390,(R Z5309 u84 84),Z1390,Z1390⟩,⟨Z2355,Z6248,Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z6898,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R Z4664 u106 106),Z7812,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6488 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7036 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4856,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5847 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6622 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,(R Z7164 u108 108),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7333,(R u65 Z21 65)⟩,⟨Z960,Z4898,Z960,Z960⟩,⟨(R u38 Z1941 38),Z5883,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2940 113),(R Z6679 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,Z7604,(R u65 Z237 65)⟩,⟨(R Z1259 u17 17),(R (R (R Z5228 u84 84) u90 90) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,Z6091,Z2191,Z2191⟩,⟨(R u63 Z3126 63),Z6819,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4444 u106 106),(R Z7724 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5526 u90 90),Z1452,Z1452⟩,⟨(R Z2397 u106 106),(R Z6288 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,Z6972,Z3264,Z3264⟩⟩,⟨⟨Z719,Z4718,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6532,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,Z7099,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7359,(R u1 Z39 1)⟩,⟨(R u18 Z986 18),(R Z5102 u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5987,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2987,(R Z6703 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),(R Z4194 u84 84),(R Z7641 u118 118),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),(R Z5255 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6128,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3194,Z6838,Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4510,Z7745,(R (R u76 Z613 76) u108 108)⟩,⟨Z1499,(R Z5564 u90 90),Z1499,Z1499⟩,⟨(R (R Z2501 u104 104) u108 108),Z6410,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),Z6993,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4773 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R Z5818 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2678,Z6558,Z2678,Z2678⟩,⟨Z3595,Z7119,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,Z7423,(R u1 Z104 1)⟩,⟨Z1075,Z5135,Z1075,Z1075⟩,⟨Z2108,Z6019,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6727,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4314 u90 90),Z7666,(R u88 Z382 88)⟩,⟨Z1363,(R (R Z5295 u84 84) u106 106),Z1363,Z1363⟩,⟨Z2342,Z6159,Z2342,Z2342⟩,⟨(R Z3225 u118 118),(R Z6881 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R Z7768 u118 118),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),(R Z5582 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6452,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7022 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R Z4823 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5835,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6595 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7140 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3998,(R Z7573 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1165 88),(R Z5175 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2143,Z6059,Z2143,Z2143⟩,⟨Z3094,Z6768,Z3094,Z3094⟩⟩,⟨⟨Z455,(R Z4390 u90 90),Z7691,Z455⟩,⟨Z1395,(R Z5418 u90 90),Z1395,Z1395⟩,⟨(R u38 Z2359 38),Z6255,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4676,(R Z7833 u108 108),Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5660,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6495,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3488,Z7057,Z3488,Z3488⟩⟩,⟨⟨(R u18 Z879 18),Z4877,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5852 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2850 127),Z6628,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,(R Z7168 u118 118),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7340,(R u65 Z25 65)⟩,⟨(R Z965 u84 84),Z4902,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,(R Z5947 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4138,(R Z7626 u108 108),Z247⟩,⟨Z1277,(R (R Z5233 u84 84) u90 90),Z1277,Z1277⟩,⟨Z2229,(R Z6096 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R Z7728 u118 118),(R u79 Z551 79)⟩,⟨Z1470,(R Z5531 u90 90),Z1470,Z1470⟩,⟨Z2401,Z6312,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z6979,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z723,Z4732,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6538,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,(R Z7105 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,Z7384,(R u1 Z44 1)⟩,⟨Z1038,(R Z5109 u90 90),Z1038,Z1038⟩,⟨(R u40 Z2040 40),Z5992,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3002,Z6708,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),(R Z4206 u84 84),(R Z7647 u108 108),(R u79 Z331 79)⟩,⟨(R u18 Z1303 18),(R Z5264 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨Z3200,Z6844,Z3200,Z3200⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4526 u106 106),Z7755,(R (R u76 Z617 76) u108 108)⟩,⟨Z1504,(R (R Z5568 u90 90) u106 106),Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),Z6416,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),Z6998,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4780 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R Z5822 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2685 100),(R Z6563 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3614,Z7124,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7432 u118 118),(R u65 Z117 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5142,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2128,Z6026,Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6732,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4342 u106 106),Z7677,(R u1 Z414 1)⟩,⟨Z1370,(R Z5299 u84 84),Z1370,Z1370⟩,⟨Z2347,(R Z6164 u118 118),Z2347,Z2347⟩,⟨(R Z3229 u118 118),Z6888,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R Z7790 u108 108),(R u79 Z659 79)⟩,⟨(R u86 Z1541 86),(R Z5586 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),Z6460,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7027 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),Z4838,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),(R Z5839 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2775 u22 22),Z6608,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,Z7149,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4018,Z7577,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5179,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2147,Z6064,Z2147,Z2147⟩,⟨Z3106,(R Z6777 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z481 u12 12),(R Z4404 u90 90),(R Z7695 u118 118),(R Z481 u12 12)⟩,⟨Z1401,(R Z5430 u90 90),Z1401,Z1401⟩,⟨(R u38 Z2363 38),Z6270,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),Z6929,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z706,Z4686,(R Z7840 u118 118),Z706⟩,⟨Z1629,Z5686,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6504,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,Z7065,Z3495,Z3495⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4882,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u38 Z1929 38),Z5856,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2860,Z6659,Z2860,Z2860⟩,⟨Z3726,(R Z7172 u118 118),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7320,(R u1 Z5 1)⟩,⟨Z924,(R Z4887 u106 106),Z924,Z924⟩,⟨(R u38 Z1934 38),Z5861,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2903 88),(R Z6668 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z213 1),Z4030,Z7585,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5188,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨(R Z3118 u108 108),Z6808,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4418 u90 90),(R Z7710 u118 118),(R u76 Z486 76)⟩,⟨Z1412,Z5499,Z1412,Z1412⟩,⟨(R u38 Z2368 38),Z6278,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3257 127),Z6959,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4704,(R Z7847 u108 108),Z712⟩,⟨(R u88 Z1647 88),Z5704,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2595 49),(R Z6516 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,Z7079,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7348 u108 108),(R u65 Z30 65)⟩,⟨(R u18 Z973 18),(R (R Z5066 u84 84) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2022,Z5966,Z2022,Z2022⟩,⟨Z2961,Z6692,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z281 86),(R Z4164 u106 106),(R Z7632 u118 118),(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R Z5243 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z6108,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),Z6830,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4482,Z7733,(R u76 Z594 76)⟩,⟨Z1490,(R Z5540 u90 90),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z6986,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4760,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨Z2660,Z6548,Z2660,Z2660⟩,⟨Z3577,Z7112,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7394,(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),Z5115,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6000,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6715,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4232 u84 84),(R Z7655 u108 108),(R u79 Z344 79)⟩,⟨Z1311,(R Z5286 u84 84),Z1311,Z1311⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨Z3210,Z6873,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4540,(R (R Z7761 u108 108) u118 118),(R u15 Z622 15)⟩,⟨Z1513,(R Z5574 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z6438,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z7007 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z753 79),(R Z4813 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z5827,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2706 49),Z6572,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z7131,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,Z7445,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6032,Z2135,Z2135⟩,⟨Z3071,(R Z6743 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4358,Z7682,(R u65 Z440 65)⟩,⟨Z1382,(R Z5304 u84 84),Z1382,Z1382⟩,⟨Z2352,Z6242,Z2352,Z2352⟩,⟨(R u63 Z3237 63),Z6895,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,(R Z4656 u106 106),(R Z7808 u108 108),Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5638,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6478,Z2541,Z2541⟩,⟨Z3418,(R Z7032 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4852 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1913,(R Z5844 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2834 127),Z6618,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7161 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3759,(R Z7330 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z940 u17 17),Z4892,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5865,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2921 49),(R Z6674 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4038,Z7594,(R u65 Z227 65)⟩,⟨Z1247,(R (R Z5223 u84 84) u90 90),Z1247,Z1247⟩,⟨Z2156,Z6087,Z2156,Z2156⟩,⟨(R Z3123 u108 108),(R Z6816 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4426,Z7720,(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R Z5520 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2390,Z6284,Z2390,Z2390⟩,⟨(R u127 Z3261 127),Z6968,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,Z4712,(R Z7851 u118 118),Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5729,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6527 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3539,Z7096,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3814,Z7352,Z35⟩,⟨Z980,(R Z5072 u84 84),Z980,Z980⟩,⟨(R Z2028 u104 104),Z5980,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6698,Z2978,Z2978⟩⟩,⟨⟨(R u86 Z290 86),Z4178,(R Z7638 u108 108),(R u86 Z290 86)⟩,⟨(R u18 Z1293 18),(R (R Z5251 u84 84) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2248,Z6120,Z2248,Z2248⟩,⟨Z3175,Z6835,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z605 76),Z4500,Z7742,(R u76 Z605 76)⟩,⟨Z1495,(R Z5561 u90 90),Z1495,Z1495⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z6990 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5750,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z6554,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3591,(R Z7116 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7412,Z88⟩,⟨(R u86 Z1059 86),(R Z5131 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2104,(R Z6012 u108 108),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6721,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4242 u84 84),Z7663,(R u40 Z357 40)⟩,⟨Z1356,(R Z5291 u84 84),Z1356,Z1356⟩,⟨Z2338,(R Z6152 u108 108),Z2338,Z2338⟩,⟨Z3219,Z6878,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z645 79),Z4546,Z7765,(R u79 Z645 79)⟩,⟨(R u86 Z1528 86),(R Z5579 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),Z6446,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7013,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4819 u90 90) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5832,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),Z6591,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7135 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3990,(R Z7486 u118 118),(R Z162 u12 12)⟩,⟨(R u88 Z1159 88),(R Z5172 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,Z6050,Z2140,Z2140⟩,⟨Z3088,Z6747,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z449 65),(R Z4371 u90 90),Z7686,(R u65 Z449 65)⟩,⟨Z1392,(R Z5310 u84 84),Z1392,Z1392⟩,⟨(R u38 Z2356 38),Z6250,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3242 63),(R Z6899 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,(R Z4666 u106 106),(R Z7815 u118 118),Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5657,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6490,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3456,Z7053,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4857,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5848 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6623 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R (R Z7165 u108 108) u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7335,(R u65 Z22 65)⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨(R u38 Z1942 38),Z5903,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2943 113),(R Z6680 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4122 u84 84),Z7611,(R u65 Z238 65)⟩,⟨(R Z1260 u17 17),(R (R Z5229 u84 84) u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨(R u63 Z3127 63),Z6821,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4448,(R (R Z7725 u108 108) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1464,(R Z5528 u90 90),Z1464,Z1464⟩,⟨(R Z2398 u102 102),Z6290,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),Z6974,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z720,Z4720,Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6534,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R Z7102 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7360 u118 118),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R Z5103 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5988,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2989,(R Z6704 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4198 u84 84) u90 90),Z7642,(R u15 Z309 15)⟩,⟨Z1298,(R Z5257 u84 84),Z1298,Z1298⟩,⟨(R (R Z2266 u12 12) u36 36),Z6130,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4511,(R Z7746 u118 118),(R (R u76 Z614 76) u108 108)⟩,⟨Z1500,(R Z5565 u90 90),Z1500,Z1500⟩,⟨(R (R Z2502 u104 104) u108 108),Z6411,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),Z6995,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4776 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R Z5819 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2679 100),Z6559,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3596,Z7120,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z113,Z3874,Z7426,Z113⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5136,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2121,(R Z6022 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6728,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4318,(R Z7673 u108 108),(R u88 Z391 88)⟩,⟨Z1364,(R (R Z5296 u84 84) u106 106),Z1364,Z1364⟩,⟨Z2343,Z6160,Z2343,Z2343⟩,⟨Z3226,Z6882,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R Z7774 u118 118),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),(R Z5583 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6454,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7024,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),(R Z4824 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5836,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2750 u118 118),(R Z6596 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,Z7141,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4002,Z7574,(R (R Z167 u12 12) u36 36)⟩,⟨Z1167,(R Z5176 u106 106),Z1167,Z1167⟩,⟨Z2144,Z6060,Z2144,Z2144⟩,⟨Z3096,(R Z6774 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z459,(R (R Z4396 u90 90) u106 106),(R Z7692 u108 108),Z459⟩,⟨Z1396,(R Z5419 u90 90),Z1396,Z1396⟩,⟨Z2360,Z6256,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z6921,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4678,(R (R Z7835 u108 108) u118 118),Z702⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6496,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,Z7058,Z3489,Z3489⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4879,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5853,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2852 127),(R Z6654 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,Z7169,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7341 u118 118),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5059 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1978 40),Z5955,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),(R Z6686 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4142,Z7627,(R u38 Z260 38)⟩,⟨Z1280,(R (R Z5234 u84 84) u90 90),Z1280,Z1280⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4458,Z7729,(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5535 u90 90) u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6316,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6980 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4751 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6539,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7106,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3847,(R Z7389 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5111 u90 90),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5994,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z3012 u106 106),(R Z6710 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4210 u84 84),Z7648,(R u79 Z335 79)⟩,⟨(R u18 Z1305 18),(R Z5265 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2300,Z6138,Z2300,Z2300⟩,⟨Z3201,(R Z6846 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4528 u106 106),(R Z7757 u118 118),Z618⟩,⟨Z1506,(R (R Z5569 u90 90) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6420,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3316,(R Z6999 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z749 79),(R Z4781 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5823,Z1808,Z1808⟩,⟨(R u100 Z2687 100),(R Z6564 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3615,Z7125,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7434,(R u65 Z118 65)⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6027,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4346,(R Z7678 u108 108),(R u1 Z415 1)⟩,⟨Z1371,(R Z5300 u84 84),Z1371,Z1371⟩,⟨Z2348,Z6166,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4646,Z7793,(R u79 Z660 79)⟩,⟨Z1542,(R Z5601 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z6464,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7028 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z787 79),(R Z4842 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1887,(R Z5840 u106 106),Z1887,Z1887⟩,⟨Z2806,(R Z6611 u108 108),Z2806,Z2806⟩,⟨Z3661,(R Z7150 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u106 106),Z7578,Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5181,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2148,Z6067,Z2148,Z2148⟩,⟨Z3108,Z6778,Z3108,Z3108⟩⟩,⟨⟨(R Z482 u12 12),(R Z4406 u90 90),Z7696,(R Z482 u12 12)⟩,⟨Z1403,Z5460,Z1403,Z1403⟩,⟨Z2364,Z6272,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z6930 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,Z4688,(R Z7842 u118 118),Z707⟩,⟨(R Z1630 u24 24),(R Z5689 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6511,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z7066 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4883 u106 106),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u38 Z1930 38),Z5857,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u40 Z2862 40),Z6663,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3729,Z7294,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7321,(R u1 Z8 1)⟩,⟨Z934,(R Z4888 u106 106),Z934,Z934⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5862,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6670,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4032,Z7587,(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5189,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2153,(R Z6082 u108 108),Z2153,Z2153⟩,⟨(R Z3120 u108 108),(R Z6813 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4419 u90 90),Z7711,(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R Z5509 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2377,Z6280,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6960,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z713,Z4706,(R (R Z7848 u108 108) u118 118),Z713⟩,⟨(R u88 Z1649 88),Z5706,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6519,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3522,(R Z7080 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7349,(R u65 Z31 65)⟩,⟨(R u18 Z974 18),(R Z5068 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6694 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z284,Z4174,Z7633,Z284⟩,⟨Z1287,(R Z5244 u84 84),Z1287,Z1287⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6831,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4486 u106 106),(R Z7736 u108 108),(R u76 Z599 76)⟩,⟨Z1491,(R Z5541 u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6987 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4761 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z5747,Z1782,Z1782⟩,⟨Z2665,(R Z6550 u108 108),Z2665,Z2665⟩,⟨Z3578,(R Z7113 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7395 u118 118),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R Z5120 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R (R Z3017 u90 90) u106 106),Z6718,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4234 u84 84),Z7656,(R u79 Z346 79)⟩,⟨Z1341,(R Z5287 u84 84),Z1341,Z1341⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨Z3213,(R Z6875 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z630 15),Z4542,(R Z7762 u108 108),(R u15 Z630 15)⟩,⟨Z1516,(R Z5575 u90 90),Z1516,Z1516⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6439,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3324,Z7010,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4814 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),Z5828,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),Z6580,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z7132 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R Z7448 u108 108),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z6038,Z2137,Z2137⟩,⟨Z3085,Z6744,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R Z7683 u118 118),(R u65 Z441 65)⟩,⟨Z1388,(R Z5307 u84 84),Z1388,Z1388⟩,⟨(R u38 Z2353 38),Z6244,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3238 63),(R Z6896 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R Z4658 u106 106),(R Z7809 u108 108),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5639,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6486 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7034 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),Z4853,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,(R Z5845 u106 106),Z1917,Z1917⟩,⟨(R u127 Z2837 127),Z6619,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7162,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7331,(R u65 Z19 65)⟩,⟨(R Z941 u17 17),Z4893,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5869,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2932 49),(R Z6675 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4042,(R Z7595 u118 118),(R u65 Z232 65)⟩,⟨Z1248,(R (R Z5224 u84 84) u90 90),Z1248,Z1248⟩,⟨Z2159,Z6088,Z2159,Z2159⟩,⟨Z3124,Z6817,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4438,Z7722,(R u15 Z531 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5521 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6286 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3262 127),(R Z6969 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z717,Z4714,(R Z7852 u118 118),Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6528 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3540,Z7097,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7356,(R u1 Z37 1)⟩,⟨(R u18 Z984 18),(R Z5088 u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨Z2981,Z6699,Z2981,Z2981⟩⟩,⟨⟨(R Z295 u102 102),Z4182,Z7639,(R Z295 u102 102)⟩,⟨Z1294,(R Z5252 u84 84),Z1294,Z1294⟩,⟨Z2254,Z6124,Z2254,Z2254⟩,⟨Z3177,Z6836,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z608 76),Z4502,(R Z7743 u108 108),(R u76 Z608 76)⟩,⟨Z1496,(R Z5562 u90 90),Z1496,Z1496⟩,⟨(R u40 Z2465 40),Z6407,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3294 127),Z6991,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4770 u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5751,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),Z6555,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3593,Z7117,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7420,(R u1 Z91 1)⟩,⟨Z1063,Z5132,Z1063,Z1063⟩,⟨Z2105,Z6014,Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6723,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4246 u84 84),Z7664,(R u40 Z366 40)⟩,⟨Z1361,(R (R Z5292 u84 84) u106 106),Z1361,Z1361⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨Z3222,(R Z6879 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R Z7766 u118 118),(R u79 Z646 79)⟩,⟨Z1529,(R Z5580 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R Z7014 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z761 15),(R Z4820 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5833,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7136,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3994 u90 90),Z7567,(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5173 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,Z6051,Z2141,Z2141⟩,⟨Z3091,Z6766,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),(R Z4374 u90 90),(R Z7687 u118 118),(R u65 Z450 65)⟩,⟨Z1393,(R Z5311 u84 84),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6252,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3244 63),Z6900,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R Z4668 u106 106),Z7816,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5658,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6492,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4858,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5849 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6624 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3708,(R Z7166 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R Z7338 u108 108),(R u65 Z23 65)⟩,⟨Z962,Z4900,Z962,Z962⟩,⟨(R u38 Z1943 38),Z5911,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2946 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4130,Z7622,(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5231 u84 84) u90 90),Z1273,Z1273⟩,⟨Z2214,(R Z6094 u118 118),Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6823,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4450,(R Z7726 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,(R Z5529 u90 90),Z1465,Z1465⟩,⟨(R (R Z2399 u102 102) u106 106),Z6292,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z6977 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6535,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,Z7103,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3841,Z7361,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,(R Z5104 u90 90),Z1023,Z1023⟩,⟨(R u40 Z2038 40),Z5990,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2990,Z6706,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4199 u84 84) u90 90),Z7644,(R u15 Z320 15)⟩,⟨(R u18 Z1299 18),(R Z5260 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6131,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3196,Z6842,Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4522,Z7747,(R (R u76 Z615 76) u108 108)⟩,⟨Z1501,(R (R Z5566 u90 90) u106 106),Z1501,Z1501⟩,⟨(R Z2503 u108 108),Z6412,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3298 127),(R Z6996 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4777 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R Z5820 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2681 100),Z6560,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3601,Z7122,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7429 u108 108),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5137,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2122,(R Z6023 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z6729 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4322,Z7674,(R Z401 u104 104)⟩,⟨Z1366,(R (R Z5297 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2344,(R Z6162 u118 118),Z2344,Z2344⟩,⟨(R Z3227 u118 118),(R Z6883 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R Z7782 u108 108),(R u79 Z657 79)⟩,⟨Z1536,(R Z5584 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6455,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z7025 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z4825 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u38 Z2756 38),Z6599,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3647,Z7144,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4006,Z7575,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1174,(R Z5177 u106 106),Z1174,Z1174⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,⟨Z3099,Z6775,Z3099,Z3099⟩⟩,⟨⟨Z478,(R Z4398 u90 90),Z7693,Z478⟩,⟨Z1398,(R Z5420 u90 90),Z1398,Z1398⟩,⟨Z2361,Z6260,Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z6922,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,Z4680,(R Z7836 u108 108),Z703⟩,⟨(R Z1627 u24 24),Z5683,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6500,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3491,(R Z7063 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4880,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5854,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2855,(R Z6655 u108 108),Z2855,Z2855⟩,⟨Z3722,(R Z7170 u118 118),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,Z7342,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5061 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6687 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4146,Z7629,(R u38 Z262 38)⟩,⟨(R Z1282 u90 90),(R Z5236 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),Z6099,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6827 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4462,(R Z7730 u118 118),(R u79 Z556 79)⟩,⟨Z1479,(R Z5536 u90 90),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6319,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z6981,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4754 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5739,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6540,Z2645,Z2645⟩,⟨Z3572,Z7107,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R (R Z7390 u108 108) u118 118),(R u65 Z62 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5112 u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5996,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R Z3013 u90 90),(R Z6711 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4222 u84 84),Z7649,(R u79 Z340 79)⟩,⟨(R u18 Z1306 18),(R Z5266 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2316,Z6139,Z2316,Z2316⟩,⟨Z3202,Z6847,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z619 15),Z4530,Z7758,(R u15 Z619 15)⟩,⟨Z1507,(R (R Z5570 u90 90) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7000,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4782 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z5824,Z1810,Z1810⟩,⟨(R u100 Z2690 100),Z6566,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3616,(R Z7126 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7439 u108 108),(R u65 Z126 65)⟩,⟨Z1141,Z5145,Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6737,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4350,(R Z7679 u108 108),(R u1 Z426 1)⟩,⟨Z1375,(R Z5301 u84 84),Z1375,Z1375⟩,⟨Z2349,Z6167,Z2349,Z2349⟩,⟨(R u63 Z3233 63),Z6890,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4650 u106 106),(R Z7796 u118 118),Z669⟩,⟨(R u86 Z1546 86),Z5604,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),Z6470,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,(R (R Z7029 u108 108) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z788 79),Z4845,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,(R Z5841 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6612 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3690,Z7151,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4024 u106 106),Z7580,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5183,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2149,Z6068,Z2149,Z2149⟩,⟨Z3110,Z6782,Z3110,Z3110⟩⟩,⟨⟨(R Z483 u12 12),(R Z4408 u90 90),Z7704,(R Z483 u12 12)⟩,⟨Z1405,(R Z5490 u106 106),Z1405,Z1405⟩,⟨(R u38 Z2365 38),(R Z6274 u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3254 127),Z6931,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4690,(R (R Z7844 u108 108) u118 118),Z708⟩,⟨(R Z1631 u24 24),Z5693,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6512,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩,⟨⟨Z917,(R Z4884 u106 106),Z917,Z917⟩,⟨(R u38 Z1931 38),Z5858,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2871 40),Z6664,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3730,Z7295,Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34488 ok34488)
