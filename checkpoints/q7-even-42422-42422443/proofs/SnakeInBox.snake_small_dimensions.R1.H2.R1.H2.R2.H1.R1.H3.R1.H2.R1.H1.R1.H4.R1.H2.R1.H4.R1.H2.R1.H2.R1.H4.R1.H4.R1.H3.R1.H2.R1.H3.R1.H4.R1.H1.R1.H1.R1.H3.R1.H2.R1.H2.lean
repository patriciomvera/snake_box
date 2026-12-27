import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 8560280116893024223240) (lf 57349)) (node (lf 86322065875085) (lf 16913031292) (lf 990907374527807570) (lf 86322065875085)) (node (lf 516151) (lf 12885590080) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1044940126306500620) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143287027277830) (lf 3244331) (lf 6272631656766815633428) (lf 9740205143287027277830)) (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 837769592691966006) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 105014367256612) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3375457) (lf 6936777502612443775012) (lf 18143082815497)) (node (lf 1581231) (lf 95667712540696) (lf 1581231) (lf 1581231)) (node (lf 981902380672499858) (lf 109957605916744) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 105015709433912) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893331) (lf 702645107102547992) (lf 828760195756130354) (lf 10268893331)) (node (lf 1515577) (lf 10469769244) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 860277697908342792) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 1062977070374420584) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 3285391) (lf 6125057699778824273932) (lf 1335435)) (node (lf 6936696433977169445004) (lf 1116992774085738550) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526433) (lf 14362001484) (lf 12953526433) (lf 12953526433)) (node (lf 129757943210148) (lf 1004400583371014164) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 2885902347) (lf 3375425) (lf 6936741465019331723284) (lf 2885902347)) (node (lf 10847144912192639614982) (lf 9297861653864642740240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 963870382258569270) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 122606687518758) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715081) (lf 3195245) (lf 846766897684250660) (lf 10805715081)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 117654187327564) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389332) (lf 909835989198389318) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 8117414170323392626744) (lf 10330320810210796666888)) (node (lf 136901614297241) (lf 8043681221830785957916) (lf 136901614297241) (lf 136901614297241)) (node (lf 51132995575837) (lf 1004411577682149384) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419804) (lf 630578722407284744) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 8707664920497642422284) (lf 9463472261)) (node (lf 1319067) (lf 117660831105100) (lf 1319067) (lf 1319067)) (node (lf 56630151028807) (lf 131955757547606) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 1044957719029415956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626565) (lf 3293511) (lf 828743703081713684) (lf 42332338626565)) (node (lf 1351817) (lf 7084369458605781860368) (lf 1351817) (lf 1351817)) (node (lf 12322920488879339913230) (lf 900825485033406528) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 122606955954218) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3375481) (lf 6789167522324991524902) (lf 12013723795)) (node (lf 4094107685) (lf 864774697781821464) (lf 4094107685) (lf 4094107685)) (node (lf 16644751560) (lf 119853210615892) (lf 16644751560) (lf 16644751560)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458905) (lf 12215148598) (lf 8707908139066776682552) (lf 12416458905)) (node (lf 102816351084699) (lf 11677564974) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 74774576095240) (lf 778331) (lf 778331)) (node (lf 1139548160517701820) (lf 8707601867903835865096) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 891789699818504204) (lf 11208351879)) (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 7600923345159537033262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081641) (lf 891817740586237988) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154255887) (lf 3227987) (lf 8560235087493820203028) (lf 3154255887)) (node (lf 1053937981793255562) (lf 1116971880478834704) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16107815056) (lf 1135012667535818816) (lf 16107815056) (lf 16107815056)) (node (lf 132507192107241) (lf 860290895269298232) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657363) (lf 3441023) (lf 6936777505910978658346) (lf 86321931657363)) (node (lf 65424633258023) (lf 981868288093667352) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 105014367084580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 1044957723190165586) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 688163) (lf 1044938475428446268) (lf 12550627467)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 828739303625916428) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 8117396129536604045320) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155659) (lf 17249050873) (lf 1062924286635638792) (lf 155659)) (node (lf 121506572230797) (lf 107214061338670) (lf 1044956067614490716) (lf 121506572230797)) (node (lf 1564855) (lf 131954281152576) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1062926485121916940) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004103) (lf 3440943) (lf 7305649324896429572116) (lf 13490004103)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 7896071254737473241142) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 1004400584578973734) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784712) (lf 3490145) (lf 8707664933691781955620) (lf 1224996691971784712)) (node (lf 1974465) (lf 109961363914776) (lf 1974465) (lf 1974465)) (node (lf 6241820755) (lf 981894676372734024) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 1004411581171810364) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 13087473688) (lf 846774594265645106) (lf 12282159251)) (node (lf 35737953558553) (lf 819740899725983772) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 1004393985495842824) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 129755190820972) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7453223273088327909388) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 1135014320964337722) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 16643981388) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1004406080929234964) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3506497) (lf 7305712375291212873748) (lf 11476770955)) (node (lf 12282290311) (lf 105562780467216) (lf 12282290311) (lf 12282290311)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168874) (lf 860290894329774122) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1543675923) (lf 3285391) (lf 8117477209723059650596) (lf 1543675923)) (node (lf 1089973376418857106) (lf 8043600154838469885976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16577650899) (lf 136347495694412) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 85767007526940) (lf 7748524324844804292664) (lf 10330428900450345582600)) (node (lf 16711622809) (lf 981870486714155036) (lf 16711622809) (lf 16711622809)) (node (lf 105180088500219139439820828) (lf 945860934235734024) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792886373586534460) (lf 6936642379230459625480) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 7453313345080875483148) (lf 11074183301)) (node (lf 1826977) (lf 10939531340) (lf 1826977) (lf 1826977)) (node (lf 12027736546106405347334) (lf 136354072559706) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642313) (lf 105013293514772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3244363) (lf 8117414150532183326740) (lf 9887797105876965343236)) (node (lf 1908873) (lf 7379562399781945344016) (lf 1908873) (lf 1908873)) (node (lf 16040714439) (lf 105559559340096) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1004406082942500914) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3539321) (lf 801732000922091558) (lf 14161436819)) (node (lf 7852204069) (lf 900803493995544600) (lf 7852204069) (lf 7852204069)) (node (lf 136353804779672) (lf 136347495694420) (lf 136353804779672) (lf 136353804779672)) (node (lf 70926621122665) (lf 1044946177043005514) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946378259) (lf 13087752250) (lf 8560181066288524214332) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 11677728814) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 7305676339897124077576) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 8707773006888699510796) (lf 13356032135)) (node (lf 4362346521) (lf 131954482479188) (lf 4362346521) (lf 4362346521)) (node (lf 4899528713) (lf 9298023799943902789678) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 909817291058266148) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3359063) (lf 8707908119275567382548) (lf 5301985295)) (node (lf 25841409253391) (lf 1134986279256850448) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 9298140903429819285568) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 909832140437930040) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85772108734610) (lf 878287698908119056) (lf 8117396148228301717546) (lf 85772108734610)) (node (lf 101717107957911) (lf 1134990677303361560) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 122609103093823) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615731) (lf 115456506323026) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 14362894422) (lf 8707908146763358076998) (lf 1286173)) (node (lf 106115557187741) (lf 12482871354) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 1004406080392364044) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 7305757404690416893960) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 6789068428839538032652) (lf 1204357)) (node (lf 121506840682645) (lf 1080971124630487086) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 13422461000) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 893029) (lf 122604942688268) (lf 893029) (lf 893029))) (node (node (lf 10268844169) (lf 3424565) (lf 738671710534139924) (lf 10268844169)) (node (lf 1466531) (lf 684626313834856464) (lf 1466531) (lf 1466531)) (node (lf 12175328519691929477130) (lf 9150449851752004452406) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 68727060930637) (lf 1004406082137194534) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956873) (lf 3228003) (lf 8117396144929766834212) (lf 9731956873)) (node (lf 1466419) (lf 119856968712216) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 1135017065582428232) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 1004423675799896124) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429905047) (lf 864780748853870616) (lf 945853786067976242) (lf 14429905047)) (node (lf 8120705081) (lf 864776895999770652) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 1004400582565707784) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 6051162634893771505672) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 738667312487628812) (lf 2483101701)) (node (lf 270351) (lf 109962102308936) (lf 270351) (lf 270351)) (node (lf 5704884229) (lf 136353267253326) (lf 5704884229) (lf 5704884229)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3195205) (lf 801722105317441556) (lf 11476885643)) (node (lf 12416508069) (lf 9664364560) (lf 12416508069) (lf 12416508069)) (node (lf 6241755149) (lf 8043645209526441345082) (lf 6241755149) (lf 6241755149)) (node (lf 7584211051) (lf 909832139498405930) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570224147) (lf 3457393) (lf 8117513238520078680100) (lf 5570224147)) (node (lf 3825623061) (lf 7084387477402337886232) (lf 3825623061) (lf 3825623061)) (node (lf 16577650839) (lf 113256140800078) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 8117477220718175928376) (lf 10268893321)) (node (lf 67623924949035) (lf 85768350105628) (lf 67623924949035) (lf 67623924949035)) (node (lf 16913244378) (lf 990866691188293640) (lf 16913244378) (lf 16913244378)) (node (lf 141304224653533) (lf 8707529810309797806088) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3473689) (lf 8707691942095406694412) (lf 1543577607)) (node (lf 1826971) (lf 138546787221539) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 16912449632) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 860280998322323492) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 702640716170477700) (lf 3359055) (lf 8560181044298291658772) (lf 702640716170477700)) (node (lf 58827831894059) (lf 8043645186436697161744) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 927847081992372288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1044932977064927282) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 3391869) (lf 8117414160427787976742) (lf 46730922074131)) (node (lf 7852236821) (lf 1116976278525280280) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278171) (lf 1135024762163822678) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164280) (lf 1062960569982378058) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644179) (lf 13422362659) (lf 909830486607085628) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 747674510333100044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 6936777487219280986120) (lf 909407) (lf 909407)))) (node (node (node (lf 40133852209159) (lf 3326245) (lf 945832895347048460) (lf 40133852209159)) (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 15638012103) (lf 8043708253324154880046) (lf 15638012103) (lf 15638012103)) (node (lf 7449960491) (lf 1004418176631062564) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222795) (lf 3539287) (lf 6567806592340562624548) (lf 11745222795)) (node (lf 11745452199) (lf 6715317487938654404632) (lf 11745452199) (lf 11745452199)) (node (lf 50033618214931) (lf 9298276011418640646208) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 990896933730746424) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 878297594512916496) (lf 8560181056392919564330) (lf 1237015)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 129757338239039) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332443) (lf 1044957723861254236) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 1335392) (lf 8707809069770579001418) (lf 33537050976269)) (node (lf 105565801365660) (lf 119859250413626) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925351) (lf 909832137485139980) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 8707709954294892953608) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 8117234002149041668108) (lf 1204359)) (node (lf 103914386137229) (lf 107214598144054) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 136352864600136) (lf 12953559225) (lf 12953559225)) (node (lf 827429) (lf 1004393986301149204) (lf 827429) (lf 827429))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 8707610881700160389140) (lf 7379382255801213173892)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 927841585239539766) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408012) (lf 1004423674323501094) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731940489) (lf 3211625) (lf 7453331372673524531236) (lf 9731940489)) (node (lf 32439284424723) (lf 138548666662936) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433429) (lf 119852807913548) (lf 7852433429) (lf 7852433429)) (node (lf 8389599349) (lf 1062954528037240892) (lf 8389599349) (lf 8389599349))) (node (node (lf 31337759301641) (lf 1116982327987077144) (lf 1044932977870307378) (lf 31337759301641)) (node (lf 106115288719513) (lf 9150449837458353291292) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057741) (lf 860290892048072712) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366109) (lf 7453115184498247565320) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 106501) (lf 3195149) (lf 765688910251900940) (lf 106501)) (node (lf 188431) (lf 113254932774947) (lf 188431) (lf 188431)) (node (lf 1459221260487163908) (lf 16107044948) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040911015) (lf 990873288258060308) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3342661) (lf 7748461254658811691028) (lf 1155085)) (node (lf 1368201) (lf 131951059927056) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 1135009369000935482) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 1062954526829281322) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 3178869) (lf 990882085760368676) (lf 10134659219)) (node (lf 7852236851) (lf 7600923333064909127704) (lf 7852236851) (lf 7852236851)) (node (lf 16711868617) (lf 1117005965339394126) (lf 16711868617) (lf 16711868617)) (node (lf 16577880247) (lf 108864469893190) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 1135014318951071772) (lf 945857084602859576) (lf 10805780629)) (node (lf 103916399648923) (lf 100067235512366) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 1062954524547579912) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606910172) (lf 6936714436824497684488) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 8560136003903971360780) (lf 9597689991)) (node (lf 1564815) (lf 963883583041880142) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 7600878309163263246382) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 860288694903832612) (lf 16712016103) (lf 16712016103))) (node (node (lf 85771370446980) (lf 3490127) (lf 8560199058696801173524) (lf 85771370446980)) (node (lf 10994736881380117200906) (lf 900799095412162576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174882961) (lf 981890277923520576) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662171752) (lf 97864320016434) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46731190542357) (lf 3539325) (lf 945847188998209574) (lf 46731190542357)) (node (lf 1499191) (lf 83569326850072) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1117024657037197408) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 122609103437898) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 1335372) (lf 8560280145480326545468) (lf 12550643867)) (node (lf 68723839311931) (lf 12214501430) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 860285394758287372) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 6936804508817045258248) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 8707908114877520871436) (lf 9739988966106397196292)) (node (lf 10805780625) (lf 1135026965952036954) (lf 10805780625) (lf 10805780625)) (node (lf 1908937) (lf 9298276001523035996206) (lf 1908937) (lf 1908937)) (node (lf 16040960235) (lf 1044940127917113380) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892968591) (lf 3490139) (lf 8117333094534983532580) (lf 13892968591)) (node (lf 16040452263) (lf 7600761203478323494936) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668838203410) (lf 109957605851208) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1990771) (lf 1044957721445335096) (lf 1990771) (lf 1990771))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 8707908131370195288106) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 113260167282716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1004379691844468744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 120954064461916) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 16644333688) (lf 990902976481296458) (lf 85837127663781805736280084)) (node (lf 138551351550108) (lf 138550948364346) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 891787500795248648) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 990866692597579784) (lf 90117)) (node (lf 103914386186389) (lf 878301994572759086) (lf 1044950570056351826) (lf 103914386186389)) (node (lf 516143) (lf 117660629778496) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277828) (lf 3309867) (lf 6567779561946705330196) (lf 9740205143287027277828)) (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 864791189114060854) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 90167738884132) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3408225) (lf 7305712384087305895972) (lf 10035172900632860393480)) (node (lf 1433745) (lf 100065759117336) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 1117002666804412488) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 101162855161912) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 7453331380370105925682) (lf 10268893319)) (node (lf 4362543159) (lf 131951865233436) (lf 4362543159) (lf 4362543159)) (node (lf 53332555817037) (lf 738665112055087112) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 127556167565416) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3293443) (lf 6567779557548658819084) (lf 1597579)) (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 14630469708) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 828743699524943892) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3408193) (lf 765693308298412052) (lf 5033517067)) (node (lf 12282355879) (lf 95667175669776) (lf 12282355879) (lf 12282355879)) (node (lf 6241755211) (lf 8855401025763917086774) (lf 6241755211) (lf 6241755211)) (node (lf 1135039063399416036) (lf 860285396771553322) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187977) (lf 3244397) (lf 8117459195324550135844) (lf 1187977)) (node (lf 837769598262853778) (lf 7379517368183718068248) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248672278) (lf 119853210615884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598996) (lf 878297595318222876) (lf 8560136028093227171896) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 900805693824106524) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 909832137216704520) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 6051198663690790535176) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000343173) (lf 3440913) (lf 801717707270930444) (lf 10000343173)) (node (lf 1319063) (lf 119857706909772) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 138552827412566) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 1062954525352886292) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3342663) (lf 7305757411287486660628) (lf 42333143965709)) (node (lf 1908901) (lf 7896026197850478526480) (lf 1908901) (lf 1908901)) (node (lf 13893198023) (lf 9150485886046581620800) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 860288695843356722) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3424633) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 4094107669) (lf 8855301930079440338968) (lf 4094107669) (lf 4094107669)) (node (lf 14362935448) (lf 1117012562409111636) (lf 14362935448) (lf 14362935448)) (node (lf 2039929) (lf 990902981514461258) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 13087719478) (lf 1044936276405190712) (lf 12416393353)) (node (lf 138001260109995) (lf 113261375242286) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 122604674252808) (lf 778327) (lf 778327)) (node (lf 1153060608667254972) (lf 738665113464373256) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 7748542315054057996300) (lf 13355835527)) (node (lf 4362346525) (lf 119859854393428) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 864786791604420654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145161) (lf 891802892548751396) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301739535) (lf 3277139) (lf 945837293393559572) (lf 5301739535)) (node (lf 1053944578863022218) (lf 1134986279256752144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131955221397648) (lf 963875879816708160) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194349) (lf 1004406083345154104) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321931657349) (lf 3473791) (lf 801734199945347114) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 8855419023669752184856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 122606687084582) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712016057) (lf 1062964968028889170) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111115) (lf 1335380) (lf 1062952873937961020) (lf 14698111115)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 876579) (lf 1004403881369075724) (lf 876579) (lf 876579)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 9518673074317735018500) (lf 17249050865) (lf 6051198665889813790732) (lf 9518673074317735018500)) (node (lf 121508719730843) (lf 963877534318641198) (lf 1062970466124005468) (lf 121508719730843)) (node (lf 1564847) (lf 136352327729216) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 1062972117002059788) (lf 860261) (lf 860261))) (node (node (lf 84122371432581) (lf 3457327) (lf 7748371182666264117268) (lf 84122371432581)) (node (lf 1351843) (lf 6715299469142098378768) (lf 1351843) (lf 1351843)) (node (lf 12175328519692063703115) (lf 8043645207327418089526) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9224444023324234301610) (lf 860288695038050342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971768328) (lf 3514795) (lf 801730901410463780) (lf 1224996691971768328)) (node (lf 1974417) (lf 10201169944) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 9150566955237920948296) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 909832140706365500) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 8117459203021131530290) (lf 14429642899)) (node (lf 66524816023607) (lf 8855274910680699322396) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 860280996443275272) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 129750157590623) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8117306059743079727116) (lf 1089541)) (node (lf 8117414157133615890572) (lf 900825489529700416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 16912449612) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3522881) (lf 7748434233061047418900) (lf 13624254603)) (node (lf 15503646887) (lf 109960827043856) (lf 15503646887) (lf 15503646887)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817700) (lf 1004406082405629994) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1812111379) (lf 3375473) (lf 8560199067492894195748) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 819738701508034584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 138546787385420) (lf 14430134423) (lf 14430134423)) (node (lf 7986896951) (lf 990900782491205702) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 107212853313564) (lf 8117459206319666413624) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 85768350040092) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 105181121531399715726983196) (lf 945830694914506760) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067180253) (lf 7305577260705321746440) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 738671712145571973) (lf 3326229) (lf 7748461250260765179916) (lf 738671712145571973)) (node (lf 1269911) (lf 13087014988) (lf 1269911) (lf 1269911)) (node (lf 12027736550504451858438) (lf 138553095848026) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751488355205487820872) (lf 122605479559188) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797112474035109892) (lf 3293515) (lf 8560136008302017871892) (lf 9887797112474035109892)) (node (lf 1044936279761125512) (lf 7600923328666862616592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893165199) (lf 1080969471202000960) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1004411580500721714) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 6936804525309719674918) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 83568521478168) (lf 7852204053) (lf 7852204053)) (node (lf 16644636824) (lf 138546787385428) (lf 16644636824) (lf 16644636824)) (node (lf 66528306077753) (lf 1044946171204460618) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378251) (lf 12885426211) (lf 8117477222917199183932) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 131953073193006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 860277698176778252) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 7453250292487068925960) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 909804098328018956) (lf 7305658333200028598407)) (node (lf 6509830169) (lf 136352529055828) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 900815588086579246) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1004413778584485924) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3408215) (lf 1044916485195890708) (lf 9731956875)) (node (lf 61026049810471) (lf 9298275985030361579536) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757764691) (lf 1080969471202164800) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175177961) (lf 1004413779926663224) (lf 16175177961) (lf 16175177961))) (node (node (lf 83572884127876) (lf 9663963152) (lf 8560118005998136262698) (lf 83572884127876)) (node (lf 135802102669491) (lf 9298239960631389061144) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 122609640030271) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615723) (lf 122609640308818) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537051025421) (lf 14631067738) (lf 1044943972986585158) (lf 33537051025421)) (node (lf 139101174472891) (lf 113262180548666) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 891817738975625228) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 7453331357280361742344) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335429) (lf 17248952513) (lf 6936642381429482881036) (lf 1335429)) (node (lf 103914654638221) (lf 1135014320159031342) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 119860189937736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 860277698713649172) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 3359031) (lf 6789149498030877360148) (lf 110511187435657)) (node (lf 1351717) (lf 8043465042451602014224) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694858) (lf 9298023804341949300790) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110016824881924623630630988) (lf 1004411579695415334) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187983) (lf 3309923) (lf 8560118002699601379364) (lf 1187983)) (node (lf 3959873587) (lf 10201333784) (lf 3959873587) (lf 3959873587)) (node (lf 7852499029) (lf 9298276015816687157320) (lf 7852499029) (lf 7852499029)) (node (lf 68727329415253) (lf 1044938474622804028) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026202252887867526) (lf 89620398997528) (lf 8560280139982768406578) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 8043645193033766928412) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767885) (lf 828737102455177224) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889558109) (lf 6789032397843495747592) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 73733) (lf 3293449) (lf 6789149493632830849036) (lf 73733)) (node (lf 778273) (lf 109964249792584) (lf 778273) (lf 778273)) (node (lf 1459221260487196744) (lf 14362001492) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15638257863) (lf 945860935041040404) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3227973) (lf 6936804515414115024916) (lf 13624369291)) (node (lf 11208532105) (lf 117657408552976) (lf 11208532105) (lf 11208532105)) (node (lf 7315496973) (lf 864793389479493690) (lf 7315496973) (lf 7315496973)) (node (lf 7584211047) (lf 1004418177033715754) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 3482023) (lf 945846089486581796) (lf 3422773267)) (node (lf 7852204083) (lf 837753100017549336) (lf 7852204083) (lf 7852204083)) (node (lf 135804116164759) (lf 1117005965339295822) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 1062958376529264710) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 107212853477404) (lf 8560199078488010473528) (lf 12416393367)) (node (lf 67623924883483) (lf 1080949679992766492) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832844956) (lf 1004423672310235144) (lf 14832844956) (lf 14832844956)) (node (lf 141304224653501) (lf 666607519426314248) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 828739305035202572) (lf 2617319431)) (node (lf 1237135) (lf 138549404860492) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 136355548954736) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860028488) (lf 1004396186398179364) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 702640716170477700) (lf 3408207) (lf 891794097865015316) (lf 702640716170477700)) (node (lf 58827026554891) (lf 864770299735310352) (lf 58827026554891) (lf 58827026554891)) (node (lf 16174932169) (lf 927847082797678656) (lf 16174932169) (lf 16174932169)) (node (lf 62129856946281) (lf 1044957721042681906) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946329107) (lf 3416479) (lf 8560136018197622521894) (lf 1946329107)) (node (lf 7852040213) (lf 927825091759816728) (lf 7852040213) (lf 7852040213)) (node (lf 67626206978123) (lf 9150666042126304673878) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 1062972121162809418) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 13423108168) (lf 8117513251714218213436) (lf 6107389979)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 1004393985764278284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 8117369107938839773192) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271621) (lf 3162407) (lf 8560280119092047478796) (lf 13745036271621)) (node (lf 10805813401) (lf 1135024766928781398) (lf 10805813401) (lf 10805813401)) (node (lf 13490512009) (lf 927837187193028654) (lf 13490512009) (lf 13490512009)) (node (lf 8255266891) (lf 990896932388569124) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706443) (lf 3359067) (lf 6789167521225479897124) (lf 13892706443)) (node (lf 11745452175) (lf 7084252369413516525592) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972429395) (lf 927851479636213832) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1974509) (lf 990893079467360312) (lf 1974509) (lf 1974509))) (node (node (lf 1677910035) (lf 878301992559493136) (lf 8560199070791429079082) (lf 1677910035)) (node (lf 135801968418967) (lf 105563585773596) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 129755190755423) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332411) (lf 1062970465587028060) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 1597536) (lf 945866980207509578) (lf 51129237020685)) (node (lf 138551351550138) (lf 12483035194) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 846751504521461768) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 8559955859918876213260) (lf 1335431)) (node (lf 121506572181645) (lf 927848737836482614) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 138551887888456) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 860280997248581652) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3391803) (lf 747678909788897300) (lf 1138699)) (node (lf 30239724199943) (lf 7084252365015470014480) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 963870381587464246) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788191944845590604) (lf 1062972118746890278) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10805715085) (lf 3309929) (lf 8117414159328276348964) (lf 10805715085)) (node (lf 63225878437907) (lf 7084333434206809341976) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544308438262509879316) (lf 6443139148) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 1062972120223285308) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143619751945) (lf 1134990677302861848) (lf 1062947376379822130) (lf 18143619751945)) (node (lf 136902151184567) (lf 9298023790048298139676) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555702301) (lf 1004406080123928584) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366077) (lf 8117197971152999383048) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 6789203536828359393292) (lf 2483200005)) (node (lf 778263) (lf 113262784528460) (lf 778263) (lf 778263)) (node (lf 1459221260487196676) (lf 16643981396) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16577781959) (lf 1004423673115541524) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3162439) (lf 8117396136133673811988) (lf 15944059559947)) (node (lf 1908903) (lf 136349106503696) (lf 1908903) (lf 1908903)) (node (lf 61028197556295) (lf 981886979791339578) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1062972119015325738) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3277173) (lf 8707908128071660404772) (lf 10403094675)) (node (lf 3422855189) (lf 864774696976515096) (lf 3422855189) (lf 3422855189)) (node (lf 14430052505) (lf 9298276019115222040654) (lf 14430052505) (lf 14430052505)) (node (lf 16577781975) (lf 108859436556358) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 11677319203) (lf 8560280143281303289912) (lf 10268876937)) (node (lf 138001394393267) (lf 102266258800686) (lf 138001394393267) (lf 138001394393267)) (node (lf 16913244316) (lf 1062924286098661384) (lf 16913244316) (lf 16913244316)) (node (lf 1153060609606910140) (lf 7305649318299359805448) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 8707709956493916209164) (lf 10134560903)) (node (lf 8191210140627507527822) (lf 981897981551394894) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 819750796135940142) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 1004403882979688484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 85771571798148) (lf 3539279) (lf 8707773011286746021908) (lf 85771571798148)) (node (lf 102816082649227) (lf 900799096754339856) (lf 102816082649227) (lf 102816082649227)) (node (lf 16107815112) (lf 105559559405632) (lf 16107815112) (lf 16107815112)) (node (lf 1657395039200723052) (lf 105015306780722) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5704458261) (lf 3359103) (lf 990883185271996454) (lf 5704458261)) (node (lf 31339772796967) (lf 1080947480969510936) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 1135043453861691488) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 990907373118521426) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 1597516) (lf 8707854098070271393852) (lf 14698127515)) (node (lf 4094124061) (lf 117659958689846) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 801717705861644300) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 7305739390291907379208) (lf 2105567) (lf 2105567)))) (node (node (node (lf 79791760533807327459983364) (lf 3326247) (lf 1044912087149379596) (lf 79791760533807327459983364)) (node (lf 12953329817) (lf 131954482479200) (lf 12953329817) (lf 12953329817)) (node (lf 1646729) (lf 7084387493895012302902) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 1044957720103157796) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 8560054952304818077732) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 702645111196188696) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421138) (lf 1117002666804346952) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7852679251) (lf 1062954527768805432) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 981891930814890000) (lf 6936804531906789441586) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 10469670940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 860268901815189512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 122610311397468) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 16644595832) (lf 8707908148962381332554) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 8707773004689676255240) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 8707908112678497615880) (lf 155653)) (node (lf 121506572230805) (lf 107214061273134) (lf 1062964968565866578) (lf 121506572230805)) (node (lf 1581247) (lf 119859653066816) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1044957718492545036) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3326251) (lf 6789140490831622602772) (lf 84122371432583)) (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 7600923349557583544374) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 122606553301028) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224988445433233416) (lf 3440993) (lf 8117369123332002562084) (lf 1224988445433233416)) (node (lf 1974447) (lf 102264782405656) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 1135017065582329928) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 122607895478328) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 10200834072) (lf 8117414167024857743410) (lf 12282175639)) (node (lf 3825655833) (lf 136349911810076) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 1004392885984198664) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 127551134302303) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335443) (lf 3318163) (lf 6789140486433576091660) (lf 1335443)) (node (lf 8117414157133615939732) (lf 927848738104918074) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 786508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449944167) (lf 860288693830090772) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3440961) (lf 6789203541226405904404) (lf 9597722763)) (node (lf 11745419399) (lf 100065222246416) (lf 11745419399) (lf 11745419399)) (node (lf 7315497035) (lf 981884780768084022) (lf 7315497035) (lf 7315497035)) (node (lf 1135039063399416036) (lf 860288695306485802) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1319057) (lf 3309933) (lf 8560181053094384680996) (lf 1319057)) (node (lf 1089973376620322978) (lf 819738700702728216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248573974) (lf 1135026961187029068) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147507) (lf 1004413780866187334) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428896601853558792) (lf 878301993364799516) (lf 8707709980683172020280) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 9298059818845317169180) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 909801897895477256) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 6567707497755597504520) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 6936804511016068513804) (lf 10000375941)) (node (lf 1319055) (lf 119859854393420) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854519879) (lf 14630518874) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 66528037642343) (lf 1062930883168428052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887580933094851559428) (lf 3162443) (lf 7453331363877431509012) (lf 9887580933094851559428)) (node (lf 1515657) (lf 9150404794865009737744) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 9298059838636526469184) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 1004403883919212594) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3449251) (lf 6789203551122010554406) (lf 12013756563)) (node (lf 7852236857) (lf 9150449835259330035736) (lf 7852236857) (lf 7852236857)) (node (lf 16644751512) (lf 1135026961187029076) (lf 16644751512) (lf 16644751512)) (node (lf 66528440393833) (lf 990902975072010314) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6789122479188201341064) (lf 12482723875) (lf 1062950674914705464) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 11677630510) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 860268902083624972) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 6789149491433807593480) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 8117477196528920117260) (lf 11208417415)) (node (lf 6509830173) (lf 10939531348) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 864786792409727022) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 1004411579561197604) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301723147) (lf 3293523) (lf 8707854076080038838292) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 981863890047156240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107765904) (lf 9298122889031309770816) (lf 16107765904) (lf 16107765904)) (node (lf 16175194349) (lf 891817741928415288) (lf 16175194349) (lf 16175194349))) (node (node (lf 702645114753925252) (lf 3506559) (lf 6936804527508742930474) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 9298140881439586730008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 122607895044152) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 1062972121699680338) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698373275) (lf 1597524) (lf 8560280150977884684358) (lf 14698373275)) (node (lf 68723839311901) (lf 105565599039546) (lf 68723839311901) (lf 68723839311901)) (node (lf 13060808272824844976162) (lf 860290892316508172) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2056383) (lf 8707691939896383438856) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1106053) (lf 17249050817) (lf 6124985642184786214924) (lf 1106053)) (node (lf 88521223348365) (lf 981891932828155950) (lf 1062977063193772136) (lf 88521223348365)) (node (lf 1581121) (lf 138551351017536) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 105012756643852) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 3506479) (lf 8560027921910960783380) (lf 10268778629)) (node (lf 1368227) (lf 6862873421732043227152) (lf 1368227) (lf 1368227)) (node (lf 12175256455500821782538) (lf 864791190456238134) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941613) (lf 1004403883113906214) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3539297) (lf 6936804524210208047140) (lf 79724190736521)) (node (lf 16174817425) (lf 113259898847256) (lf 16174817425) (lf 16174817425)) (node (lf 7852433491) (lf 1080973869248675912) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 909830485197799484) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 819744752580083736) (lf 891810590539431986) (lf 12282159239)) (node (lf 66524279136281) (lf 7379562406379015110684) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1004396184519131144) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 129757338304620) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3178761) (lf 8560027917512914272268) (lf 872488965)) (node (lf 270363) (lf 105564055797824) (lf 270363) (lf 270363)) (node (lf 5704884297) (lf 13825114190) (lf 5704884297) (lf 5704884297)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3547567) (lf 8560090972305744085012) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 9664299024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 7379562422871689527354) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168868) (lf 891817740988891178) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3422724115) (lf 3408241) (lf 8707773020082839044132) (lf 3422724115)) (node (lf 4094107699) (lf 8855256894083166552088) (lf 4094107699) (lf 4094107699)) (node (lf 16577650887) (lf 1135043453861691468) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 927848736091652124) (lf 8560181064089500958776) (lf 101715094462613)) (node (lf 1531963) (lf 1134992876326453276) (lf 1531963) (lf 1531963)) (node (lf 105181121517887267174711324) (lf 1004418174752014344) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067180221) (lf 7748299118475156291592) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1105927) (lf 3375385) (lf 8117396131735627300876) (lf 1105927)) (node (lf 1269903) (lf 131954482479180) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511622) (lf 16107044960) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282160193960349040712) (lf 860278799299035172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321394720907) (lf 3342667) (lf 8707709960891962720276) (lf 86321394720907)) (node (lf 1400875) (lf 864770298930003984) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 1116998268757835840) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3219847) (lf 8707691956389057855526) (lf 1220629)) (node (lf 4093943829) (lf 981868287690899480) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 1135039055815114836) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 1044957722653294666) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959660571) (lf 12886237248) (lf 8560199080687033729084) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 136351119769646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337444088922204) (lf 738667311078342668) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007727) (lf 8560054936911655288840) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1122313) (lf 3227941) (lf 8117513225325939146764) (lf 1122313)) (node (lf 4362346513) (lf 138551552344148) (lf 4362346513) (lf 4362346513)) (node (lf 7047028745) (lf 95663954690094) (lf 7047028745) (lf 7047028745)) (node (lf 7315742763) (lf 945860936114782244) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3424599) (lf 1062930883705405460) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 85772107743256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 1135012667535917120) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175177961) (lf 945860937456959544) (lf 16175177961) (lf 16175177961))) (node (node (lf 85771907383428) (lf 10939924496) (lf 828755797709619242) (lf 85771907383428)) (node (lf 135802102669463) (lf 95667980976156) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 122610311200831) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 1044956072647655516) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 14631329882) (lf 1062958371496099910) (lf 51129237069837)) (node (lf 139100906021021) (lf 12482936890) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 891789698409218060) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 8117414143935113560072) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597573) (lf 1157563659344281792) (lf 7453151215494289850380) (lf 1597573)) (node (lf 121506840682637) (lf 864791194952532022) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 13422559304) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 958565) (lf 1004392886789505044) (lf 958565) (lf 958565))) (node (node (lf 13490069641) (lf 3424567) (lf 6936723450620822208532) (lf 13490069641)) (node (lf 1315106069256880132) (lf 684626314640162832) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 100061195894838) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1004413778718703654) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88520417976457) (lf 3342691) (lf 8707691955289546227748) (lf 88520417976457)) (node (lf 7717969971) (lf 131951596797976) (lf 7717969971) (lf 7717969971)) (node (lf 6241820693) (lf 113255335444556) (lf 6241820693) (lf 6241820693)) (node (lf 8389566579) (lf 1044940129527726140) (lf 8389566579) (lf 8389566579))) (node (node (lf 1253401) (lf 107212585041944) (lf 8707854092572713254962) (lf 1253401)) (node (lf 66524816023577) (lf 864776896805077020) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 860288693024784392) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 6936606350433440595976) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 6936723446222775697420) (lf 1409392645)) (node (lf 221207) (lf 1080973874818842696) (lf 221207) (lf 221207)) (node (lf 1459212463857270788) (lf 14630469716) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 15638257831) (lf 945837291984273428) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3260741) (lf 7305739396888977145876) (lf 13624500363)) (node (lf 15637733541) (lf 119856431841296) (lf 15637733541) (lf 15637733541)) (node (lf 59929625468941) (lf 8855301948771138011194) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3506545) (lf 8560280132286187012132) (lf 5570256915)) (node (lf 4094058533) (lf 8855274908481676066840) (lf 4094058533) (lf 4094058533)) (node (lf 135804116066455) (lf 963883576398102606) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 1080971123422527516) (lf 8707773031077955321912) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 981870487116922908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 1044940126038065160) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224522429) (lf 6567779555349635563528) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 7453331359479384997900) (lf 4764803079)) (node (lf 1564823) (lf 138551552344140) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 860285396368900132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174300680324) (lf 3440975) (lf 7748542319452104507412) (lf 79174300680324)) (node (lf 10994736881380318601250) (lf 9150449830861283524624) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893181585) (lf 9298086860234290741312) (lf 13893181585) (lf 13893181585)) (node (lf 70926084186217) (lf 1062954527366152242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190509587) (lf 3441021) (lf 8707709970787567370278) (lf 46731190509587)) (node (lf 11363716797751540088852) (lf 8043708241229526974488) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 51133398212635) (lf 1080983764853325914) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 111063493148746) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361555) (lf 13423370312) (lf 8560235109484052758588) (lf 10537361555)) (node (lf 4362575931) (lf 12214435894) (lf 4362575931) (lf 4362575931)) (node (lf 1585337444088922144) (lf 860280996711710732) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 8707664918298619166728) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40133852209157) (lf 3211559) (lf 8707854071681992327180) (lf 40133852209157)) (node (lf 10805813393) (lf 119859854442586) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 9150512897748741242926) (lf 15638012103) (lf 15638012103)) (node (lf 8255266859) (lf 990882084351082532) (lf 8255266859) (lf 8255266859))) (node (node (lf 11745222791) (lf 3391835) (lf 6936741473815424745508) (lf 11745222791)) (node (lf 16040452267) (lf 7379400274593406222360) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078758055954) (lf 109956800544840) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1974505) (lf 1004423675531460664) (lf 1974505) (lf 1974505))) (node (node (lf 1677910023) (lf 107212048007184) (lf 909820591002435626) (lf 1677910023)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 860264503768612872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 1062972122370768988) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 16107462768) (lf 8560280153176907939914) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 131953878499386) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 8117459179931387346952) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8707529812508821061644) (lf 1597575)) (node (lf 121508719730837) (lf 107214598307894) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559201) (lf 13825065036) (lf 12953559201) (lf 12953559201)) (node (lf 15638241445) (lf 1004396185324437524) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3506491) (lf 6567806583544469602324) (lf 2885787659)) (node (lf 56628540203047) (lf 702640712344371216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 100062001266742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314358860) (lf 105014501474342) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10805715085) (lf 3342697) (lf 8560136017098110894116) (lf 10805715085)) (node (lf 92487031319406406267060242) (lf 9150368770466037219352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 136347495596108) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 105015977869372) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759285257) (lf 10469269532) (lf 7453331383668640809016) (lf 31337759285257)) (node (lf 12416639129) (lf 900805692481929244) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 8559919828922833928200) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 172037) (lf 3293453) (lf 6936777489418304241676) (lf 172037)) (node (lf 778255) (lf 5637767203) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 16912449620) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 3211591) (lf 8560117993903508357140) (lf 42332338626571)) (node (lf 12416508041) (lf 138548129792016) (lf 12416508041) (lf 12416508041)) (node (lf 43435743043599) (lf 900825483691229248) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 105014769909802) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3309941) (lf 1044925281288912932) (lf 12013707411)) (node (lf 7852154917) (lf 7896071238244798824472) (lf 7852154917) (lf 7852154917)) (node (lf 16711868569) (lf 981902372551442516) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 122608835002438) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 11678277678) (lf 8707854095871248138296) (lf 12416393365)) (node (lf 103916399583387) (lf 105564793733166) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1062972116733624328) (lf 1826911) (lf 1826911)) (node (lf 1153060609606779068) (lf 8117306057544056471560) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 846753703544717324) (lf 11208302727)) (node (lf 1318945) (lf 113262784675918) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 7600896323561772761134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 860290893927120932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3162451) (lf 909808496374530068) (lf 1171471)) (node (lf 837765199679471754) (lf 79170474967056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13826064528) (lf 1080969471202066496) (lf 13826064528) (lf 13826064528)) (node (lf 1657395039200723048) (lf 97864320278578) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5704491029) (lf 3383707) (lf 8707908129171172032550) (lf 5704491029)) (node (lf 31339772698647) (lf 963853889584152600) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961290) (lf 122605479125012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018089) (lf 1004423677276291154) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627475) (lf 13825761358) (lf 990895279899902012) (lf 12550627475)) (node (lf 8389107771) (lf 12214599734) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 7453313342881852227592) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740205138888510980100) (lf 3162411) (lf 1062926485658894348) (lf 9740205138888510980100)) (node (lf 12953329809) (lf 136352529055840) (lf 12953329809) (lf 12953329809)) (node (lf 15638012041) (lf 837769591349788726) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 1062954526426628132) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3277149) (lf 765702104391434276) (lf 1187857)) (node (lf 131403384971407) (lf 8855139800492854706200) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 8043708267617806041160) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 1062950674377728056) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838659603) (lf 107212048171024) (lf 8117396152626348228658) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 666607518017028104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 16912449571) (lf 1044946172009840714) (lf 85837127663780156267462668)) (node (lf 532543) (lf 12885524544) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 990868890211549196) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 8117513223126915891208) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 155655) (lf 8657838145) (lf 1044909888126124040) (lf 155655)) (node (lf 103914386186381) (lf 927848737299611694) (lf 8707908158857985982556) (lf 103914386186381)) (node (lf 1564859) (lf 12885688384) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1062954524816015372) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778631) (lf 3359023) (lf 6936714443421567451156) (lf 10268778631)) (node (lf 352291) (lf 5756068777307456864272) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 864791189650931766) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 860285396503117862) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784716) (lf 3473761) (lf 8560090981101837107236) (lf 1224996691971784716)) (node (lf 1581201) (lf 105563317338136) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 963880277863219272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 891816086688284732) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 10939990040) (lf 8560136024794692288562) (lf 14429659287)) (node (lf 8120639543) (lf 138548935098396) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 747672311309844488) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 127558315049064) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6936714439023520940044) (lf 1597587)) (node (lf 8117414157133615939724) (lf 1080971125435793466) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 16107044940) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1004403881905946644) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3473729) (lf 6936777493816350752788) (lf 10403029131)) (node (lf 15503581351) (lf 102264245534736) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 9298140897932261146678) (lf 5167996941) (lf 5167996941)) (node (lf 131957302051044) (lf 1004403883382341674) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 3342701) (lf 891802893958037540) (lf 1204243)) (node (lf 1089971177395601554) (lf 7896026202248525037592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430134471) (lf 131948912312396) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 846777892800528440) (lf 10330428900450345598984)) (node (lf 136902151184537) (lf 85767544733724) (lf 136902151184537) (lf 136902151184537)) (node (lf 105181121531399715726983244) (lf 1004413776705437704) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672121417788) (lf 6789068426640514777096) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 7305739392490930634764) (lf 11074117765)) (node (lf 1564833) (lf 6443073571) (lf 1564833) (lf 1564833)) (node (lf 12027664488512367419398) (lf 131956025983066) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642341) (lf 1062972117538930708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 7748479269057321205780) (lf 81000833945388945089052676)) (node (lf 1908921) (lf 7084387473004291375120) (lf 1908921) (lf 1908921)) (node (lf 13893197967) (lf 105558754033728) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 860290894866645042) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3506553) (lf 6936777503711955402790) (lf 14161240211)) (node (lf 3825508373) (lf 9298023787849274884120) (lf 3825508373) (lf 3825508373)) (node (lf 136353804779672) (lf 131948912312404) (lf 136353804779672) (lf 136353804779672)) (node (lf 66528440295481) (lf 1004423676739420234) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 12483584058) (lf 8117459208518689669180) (lf 1269787)) (node (lf 138001260044443) (lf 117659421818926) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 6789167505832317108232) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 8560199054298754662412) (lf 13355901063)) (node (lf 2214797329) (lf 13087014996) (lf 2214797329) (lf 2214797329)) (node (lf 7047028807) (lf 9150449847353957941294) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 909832139095752740) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723143) (lf 3424597) (lf 990873289667346452) (lf 5301723143)) (node (lf 1433647) (lf 1116971880478933008) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 981890278326222912) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 1004411580903374904) (lf 1974511) (lf 1974511))) (node (node (lf 702645114753925252) (lf 107212852977692) (lf 7453313361573549899818) (lf 702645114753925252)) (node (lf 101717107957927) (lf 1080947480969609240) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 122608834625599) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 115461539659858) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 14362632278) (lf 990900777458040902) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 109963645616186) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 846753702135431180) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 828737106011947016) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 6567707499954620760076) (lf 1138821)) (node (lf 103914654638229) (lf 107214061436974) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 13422395464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 76973599350796) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3162419) (lf 8707601874500905631764) (lf 13490004101)) (node (lf 1400995) (lf 7084234350616960499728) (lf 1400995) (lf 1400995)) (node (lf 12175328513094859710474) (lf 8855301946572114755638) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68727060930667) (lf 860290894061338662) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956877) (lf 3162467) (lf 7305739405685070168100) (lf 9731956877)) (node (lf 131954281660560) (lf 10201235480) (lf 131954281660560) (lf 131954281660560)) (node (lf 5704933397) (lf 1117002666804510792) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867123) (lf 990895278490615868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 837753097467224088) (lf 909824989048946738) (lf 14429642887)) (node (lf 4362543129) (lf 864776895462899740) (lf 4362543129) (lf 4362543129)) (node (lf 51133398229021) (lf 860285394489851912) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 5460866824533992112136) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 270359) (lf 1116998271643877440) (lf 270359) (lf 270359)) (node (lf 6778691661) (lf 13825212494) (lf 6778691661) (lf 6778691661)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3178821) (lf 8707664924895688933396) (lf 13624270987)) (node (lf 1368229) (lf 113259361976336) (lf 1368229) (lf 1368229)) (node (lf 7315628109) (lf 864793388674187322) (lf 7315628109) (lf 7315628109)) (node (lf 1957999) (lf 1004411579963850794) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3441009) (lf 909817292467552292) (lf 5570207763)) (node (lf 3825623077) (lf 9150404799263056248856) (lf 3825623077) (lf 3825623077)) (node (lf 14430036119) (lf 963883575726997582) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 1004423676470984774) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893333) (lf 107212853379100) (lf 891813889074315320) (lf 10268893333)) (node (lf 33539064487979) (lf 981870486714220572) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 990896930509520904) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 8559955857719852957704) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 8560117989505461846028) (lf 1006706695)) (node (lf 1564827) (lf 136347495530531) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 16643981408) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 1004393987374891044) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 86321394720901) (lf 3391821) (lf 846758101591228436) (lf 86321394720901)) (node (lf 32438747488267) (lf 7896071233846752313360) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 1135012667535753280) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1044940128856637490) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677893651) (lf 3375485) (lf 828753598686363686) (lf 1677893651)) (node (lf 7852236837) (lf 83569326784536) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 1135043453861691476) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 1062960575552520266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107144219) (lf 13087801408) (lf 8707773033276978577468) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 138550143057966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348640) (lf 1004392886252634124) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974959) (lf 6789203534629336137736) (lf 974959) (lf 974959)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 8560235083095773691916) (lf 13745036271623)) (node (lf 6509830161) (lf 117660831187030) (lf 6509830161) (lf 6509830161)) (node (lf 1646791) (lf 7896134300734210031662) (lf 1646791) (lf 1646791)) (node (lf 7449960523) (lf 945846088077295652) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892722831) (lf 3490135) (lf 6936723459416915230756) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 6420169582758764707864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 9150666030031676768320) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 1004418177973239864) (lf 17248952557) (lf 17248952557))) (node (node (lf 85772108734596) (lf 13087408144) (lf 8560136020396645777450) (lf 85772108734596)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 127556167467103) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 1044956066809110620) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 786467) (lf 8117513259410799607882) (lf 51129505521677)) (node (lf 139101174472861) (lf 117660227125306) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8560136001704948105224) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 7748299120674179547148) (lf 1138823)) (node (lf 121508719763613) (lf 900819991971561526) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705568800) (lf 131954818023496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 860278798225293332) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490135177) (lf 3506487) (lf 7748380189865518874644) (lf 13490135177)) (node (lf 125355399856260) (lf 9297843639466133225488) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439435) (lf 100062001201206) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144652) (lf 1004418176765280294) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731940489) (lf 3178857) (lf 828752499174735908) (lf 9731940489)) (node (lf 7718002739) (lf 136349643374616) (lf 7718002739) (lf 7718002739)) (node (lf 64327672045589) (lf 117653516222540) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1044957721713770556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 1080971123154092056) (lf 990889782341763122) (lf 13745439023113)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1004403881100640264) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 7305541231908302716936) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 8560054939110678544396) (lf 2483134469)) (node (lf 221199) (lf 1135017070347386952) (lf 221199) (lf 221199)) (node (lf 1459221259950292996) (lf 786516) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453313349478921994260) (lf 7453250302387237781643)) (node (lf 1515687) (lf 9664462864) (lf 1515687) (lf 1515687)) (node (lf 12249124504285601153036) (lf 102260219150394) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 1044940128319766570) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3539313) (lf 8707854084876131860516) (lf 5570453523)) (node (lf 4094058517) (lf 864774696439644184) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 981897974907617358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349909) (lf 1116982328255512604) (lf 8117513249515194957880) (lf 101715631349909)) (node (lf 103916399648939) (lf 9298275991627431346204) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 1044909887320743944) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104127525053) (lf 6789140484234552836104) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 8117414146134136815628) (lf 4765048839)) (node (lf 1826967) (lf 113262784577614) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 138555109113976) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 1004400584444756004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85771571798154) (lf 3457359) (lf 8117477200926966628372) (lf 85771571798154)) (node (lf 10994736874783047434250) (lf 9298023783451228373008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174932113) (lf 963875879145603136) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946361877) (lf 3506557) (lf 846767997195878438) (lf 1946361877)) (node (lf 11363716799950563344404) (lf 981868287690965016) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 67626072694859) (lf 9298276025712291807322) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 111058459811914) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361547) (lf 622627) (lf 945859283626115132) (lf 10537361547)) (node (lf 35738222026781) (lf 113261912113206) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 801715508247674888) (lf 2105591) (lf 2105591)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 990868891620835340) (lf 40133852274697)) (node (lf 12953329821) (lf 1080983770423492698) (lf 12953329821) (lf 12953329821)) (node (lf 13490512009) (lf 9298086850338686091310) (lf 13490512009) (lf 13490512009)) (node (lf 7181262891) (lf 1004423674189283364) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3473755) (lf 7453250307880231714852) (lf 13892706439)) (node (lf 11745419407) (lf 702645109854011416) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469814947858) (lf 981894675969966152) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 2105585) (lf 1044940129259290680) (lf 2105585) (lf 2105585))) (node (node (lf 3691192343) (lf 107212048072720) (lf 990885384295252010) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 10469605404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 630578720997998600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 120959097798748) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 16107724912) (lf 8707854105766852788298) (lf 85837127537679366701088780)) (node (lf 138551150198940) (lf 136351925076026) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 8707754990291166740488) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 666609718449569804) (lf 1204363)) (node (lf 121508719730829) (lf 1080971125167358006) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559293) (lf 688204) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 860285395295158292) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3350935) (lf 6789167512429386874900) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 702640713149677584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 1116992771199762486) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 91267250511910) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187981) (lf 3178861) (lf 8707709969688055742500) (lf 1187981)) (node (lf 102816619585683) (lf 9297942723055982067736) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 138546787287116) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566549) (lf 122608163913788) (lf 8389566549) (lf 8389566549))) (node (node (lf 31338296188937) (lf 10940022812) (lf 7748479288848530505784) (lf 31338296188937)) (node (lf 16711622839) (lf 900805693018800156) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 891787499385962504) (lf 68725718556749) (lf 68725718556749)) (node (lf 68726792364093) (lf 8707493781512778776584) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 303109) (lf 3326221) (lf 8117369110137863028748) (lf 303109)) (node (lf 86441664369572614215221262) (lf 13086916684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 14362083414) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3227975) (lf 8707691946493453205524) (lf 15944059559941)) (node (lf 1515685) (lf 7084333429808762830864) (lf 1515685) (lf 1515685)) (node (lf 12322920488879339945998) (lf 900825484228100160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 93466273767466) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3252619) (lf 1062939679798427684) (lf 14161191059)) (node (lf 7852154901) (lf 8043645190834743672856) (lf 7852154901) (lf 7852154901)) (node (lf 16711753881) (lf 117654187327572) (lf 16711753881) (lf 16711753881)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780617) (lf 13087653934) (lf 990893080876646456) (lf 10805780617)) (node (lf 138001394393259) (lf 109962840309806) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 105012488208392) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 8560027915313891016712) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 8560181039900245147660) (lf 13355786375)) (node (lf 2214830105) (lf 1080977173353726030) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 7379562416274619760686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 1004406082002976804) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140973579) (lf 3195219) (lf 8117513229723985657876) (lf 1140973579)) (node (lf 1053944579064422562) (lf 79171280338960) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131955221397648) (lf 1116998268757901376) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200706664) (lf 122607492825138) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 6789203553321033809962) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 9150548914451132366872) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 122606552866852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1044950569250971730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 13826023502) (lf 8707908141265799938108) (lf 14698111123)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 860288693293219852) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 7748461248061741924360) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740205143286557491204) (lf 3195179) (lf 6125057704176870785044) (lf 9740205143286557491204)) (node (lf 864779649611399312) (lf 138551552344160) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15638012041) (lf 837769591886659638) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 1062972118612672548) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 3318163) (lf 6789203550022498926628) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 9150287705672744402968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 981894675970031688) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 1062972119954849848) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 8707691962986127622194) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 119857237147676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1004384089891045384) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 16912769148) (lf 1062960570519355466) (lf 85837127663781805736230924)) (node (lf 516155) (lf 113262583201856) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 945830696323792904) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p38990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e3be85af0f79140e2158502a12f143428c9096a6b3165c9a55357839a07e29aac1e301d6096a9a9c7ff0b864d2427488f311ea25744a9890111d617441178522a6a31ffc9a7c597267a4d36132890d03f22176456885ca69709c4997534983a61ddc274855e8127024c9a3c27903894d163bf83ca8bab16fc2ea53438b9215029a0c409030a0dda99fc905128725144a1533d8b7e09942cb85d0a6770bc416f5339894a12cc8355337a1ce143c90053358fae1f7c3dc45038e1a140a996d32d1709456684d850f22b14cce725850f1ed54cc6867850f23ad140e0a48502a65f16fc40385d125761052996cc0b07ae2fda995c04524d50f3620383cca653090412581c4a64f14ec27f4885913e2212992c24904ae0712991d31904e6092c1125321827e141298fc5c90a894c762e385c909fd4c6e31e86390fe54c6613981c4a62f10ac09f8502a62b1dfc1e646bd90161af2989c80d08494c462158502a61f18a402a864f261b01fc985c91b106723fc419522d8fd61fa49165263884e11d4319845e910f498c443530981c20bba1e7c407079d4c1e203877f079d4c160ec8226a6071a2405a82e2a5fb027433680c525fa41d2980c60b0c9d1b1e36586c70c0541d6143809d05b141968329301094a41d2980c4a320c94bfe236860b087141a626284a0a0cb41a42579064a5fb497441b52fb8092059297cc7f70f494bde01c92f2a5eb0a1c05182d8852f0a2c14b52f38c2210ea43ec4b30c2219b4143809d00720b6443e843a916f23fc45b4297808e0a5a978c8b91097227c4254ffd9ffa143480152ef8be217cc3c5488182ba07e2422c80d0f7d1cae13788030b7e1adc20180e1075a2404483895d1266217c443895b108a24c497682ef020e042436d86dd059a18ac029809d005a19b430382d91106220447f893f1046244443b800b0bca0a840bd872b047e1f4c0e38767079d4bb635b840301c20bb2496c95112a624b2975c7fb08254ba62df88030ba54b9e307879b0d354b9696488090fe54b8e21385cb0b92118a970c0a305ad223e4a5888ea5bf30943488c50a5bb0524283436388020d8a96dc82f11614ae61fe92b8a5b300cc21b52d78156126a96ac5c9031600a40ea825aa5a7257444352d18b7e174c0fb92cf92064b364a98856a597498c46852c98ef61de430140db8d021b3a06bc0d7001e036a963c0ab09394b1611b8106a5871df42d787bea5831adc36e52bf8156127a95ec61b0cfa1a9a95dc8a91213242c48452b984e2105a95bc77703a60ed295ac4070f0e1af635e87f2a567171c20387890fe508ae3868149064d08a6114824104554a462f292910d354ac6316805708954abe91092ad80fa2536435882f929a20ba955c13d2553011410c816ca54f07a42dc52a5823e0352951c8af122e10e438d864ea5431dfc3f9529f90161ee294ec92310d94a6e474895d10994a663cc84b50d354a5e40c88aea52b1bcc949c7b70d514a4648f894b121d4a3e3358696a50b0104942528d8cda1a5a945c0d10402083412d5289886e1a6c943c8b3124724fc4915285822e035293ec5ef0bd20b8243ed27d10f9209645b8825250721bc91052818e7e06441bd5279814e49e293fc86924412316462927d929622ba93dc8c5129621a214ac039050e186414a5279802e003c0528119013206d40d5825aa4ef185401e851908751ba637486e10fe549d63858789065149ce132823f0ba2217c4ae8900a4e304bc27c526f918a252c41b526d90a6242c4a3416f8efa15e20b4c16f002205a2935c0a901a149a623c866724cf1d5c3ae87f28d3b10a493346998d3a176434c44a98cd612a434d52678d1202d424e526581520bc4170525f827604e412d487b8c9e21ce92f88728f87172c36684d08f831f043ea87c2904f209c43d48c191fe2302928d25110f9498e4ae892a9177252c4624819903222ea930c8bb24bf252c48b525d929621f292dc01f02d9496645e88c691c7061c12d48219042238a48cc6290891207640e8918a4af193c2ee8720917b207445e52558d36494e46292519296247a927c7f70db9493609e816c91972094465487590ea253443f524b837a0592924c94b10e5491e49f8880a48b0a2c14b5243827e05b2920c9070d5b24cc422418b8316063c01446a98d5a17a4354523f831a0624014523d83060604014523b8efa076c2bc482b81c2042220ac3fd082920a635b88030b82038413785d31202241c415882911e621144988561020e12b436d4c91827a0c9a5a2d23b168a0e4c1c38b20968b48ec6488385168948ee1c88383071e2cba5f8d23907aa2fc45f9858117d948e66008c050b02301a91bc2430496089a91ac4b1094e46c2919c1d703b6127a918c4a7096646d2917c7dd0fb648b6102821104b548ae146801d0bea0ab2914c245049a089a913d1bf069e4442912c5130a1246e282bd05720b612c48ed5057896612bc82b522386ce0eaa910c2830529486e14685f306420ab290bd2192436485a90fd03d204e0cf482e521ba43644841979188a43348641a2832d0682442a90ec7dd0faa07641e6521b86660d248805217a42e486690c8339069e43fa90cd117066a460290bd10d22f60cf48d3521580c2019412d5213808a05b2908d211242600b4018900aa42748447d180371f1d4846017803500763e42907c2710825) (q (ReplayFast.packedGroup 6 0x510e31d8460a8830c0c170543f837605a2a1ec30b0d5150ee30f9244a87323b44825401a80212faa1bc3090d5150d647a8902a8674ea495c543181c6041aa17c8e9285b24042ea542b83aa075c014542982ee069aa13c36f064d21863568860a84b0a641be48d391ea234aa11c92b0db550860ec9306a83f09bc2ea482983a61ddc414541d8fae1f7c3df541b81961a6ca0cc83f124d505e39b87f2a82b120ca09c6bb097d504638387f2a81f1aec176540d84ee4c12a05c0492489502640e886aa80f48cc26848cb9196218aa02c0390195500e07086b725c14ede1f293b6a8034e1408353ff81c2041a9fec7e705fd4fee3fc937aa7a70f949e953f98cfe0b7a471c5c911c54fde49d88a2a7eb058c0b08028a7e7236448953f191da14929f7c04905954fb603b8108a7d7207441c53e984e20f4c997538fa71e1b6a9f3c26f00ee4f962ea9373034d248640e8920a7c7213c42153e180ee042c9efd2410ba94f769698840a7b7094c0e253d98eee120c2b053d7a47e0df29eac0e909814f4e131859d265d4f463c4857ca79f05640d153cd839207e29e5c72d02fe14929e4c18506f54f1e2f58326a78b03849e053c3808a034a9e0c4152752041a4acd3910db5217642e8958a77f074c2b053bd863e0dda9ddc18506f94ee696281faa76f1fec20a53b583b615ea9d9c63f08c14ec694e869aa75f4b4c17646df83ca1e242bd46d98dbe1f1c36c53ad84c64eae4028414a753211c45453a784e24e964038415274722a49d0c9090ba94e7e4038414a73b2424446539b8d5a04229ccc9310db94e5e05580d8a72b07ec9c9d2cf26f54e464558936a71f4e1c2ea538d90a622a29c5c1cf0eda13a42af5389a6f64e1e484893490932124084538591a221029c1c6bb05dd4e063568858a6ff208445a5355a6f61e9c9a9c93b12054d269bc933ba4820422993c8b710c522164428864a61f243c48053099046240297fc05900b6096a97bc00b10c54bae11f8912a5c3041c36d8849909224da968c0e302114abe3fc859d26f54a8e0a4870d06514a66006801902d91cae203872aa51718549515273808a4a2a834c42920d149962159326a4af16fc939520f8c12495a414c58310512596393935292c711ac987496184ca4b424afc031255d17463ff85d092bb183c94c495b8b8e4d524a9c5c12691254625992f6929700cc97f46bd8ef61af24a2c28d267524fe201930892670ff4975490b8cee4b8247fc28f24c9105e1fe841685db100c17642d5850e0b5216cc28705b10b5e14382d691f309b4415436588020d92150c28505410a7e142829e85df100c177431d85120c72456c3fd241d104e1fe841288230ff4208440f87fa103a2b0c5c10ac112fe2e284be8abb17042ae485f915a217a455c8ad115521264568848847f242c11f485b9216216a46cc90b11b1227e48588f8908f242c42348539216214a438c89f10e120fe44f883e906b227c41a400b91fe002a41ec8ff1079239647f88e4926324cc49848d79266235a445c9331115239e4a288e69123251444848ed928a23b249dc95312a123d64a988f4919f254c467489b92a6226a487c95d121d208e4ae882291e7257447948e992ba23a2468c95d11a122664ae8898912725744494929925224ea47ec92911f923ee49f88fa919324fc464483b927e20ea433c94b10cd205e4a5881691bb252c46e47d392c61f4a48ac95f0fa5244e4b287d2922325843e9490f92b61f4a2f2c9110bc9219e48785e490cb24542f248639226179211fc865047d2186431823e90bf219c11f485790c208fa411c85f047d002e411800a903f207c005481b9036002a40bc8170015174e13285bf0ba6240c4a98857039a07e44a8876f0f4a24044ae8899067e0ed29bec4c309410ed61ff83b48abf17042af45238b86148a292c5c30a4913062e284c0a6f716fc2e845cd8b7e17322e7c5bf0b9d4da61479368a6cb171c9b2535f84e24d7a9a2c407268905be2e3816ea62710149895315880e4c52990c42b26414de613792e8a573201c95c52f58cee4bd296bc42925ad4b7638692dca57f10a495f5275852249d295bc3ff256d4b1e21492c6a47716bc91d42ff88160bfa268c5cb09a10b7614782dc85c30a3c17042df851e0b7a2bac5c70ae9128621484a0893710a424d449988521262648c29119210de6204837886fb10241be437f88120dfa27fc42b09fd0f4620383d08797101c1e543c9880e0f22156c28d05590b8e14782e286470a44191432785220c9a283c42b0a0d1406215850088c3109c23045378b9214da1bbc40906ed0dee204837a86570a44195432585220c92194c29106510b9614782e488c7109c231445f884e117a22dc42708b51176213845c893b10a424e449f8852127a282c42b0a09109620284248afb171c2be45798b8e15e22bbc5c70aed15ee2e3857aa46710a49195363884e4d8a9b0c3a126c14c76215931ca6070a3c981422b852208aa940c40925014dde10e8168a6eb068c9b9c905109f251442753718b2a4d2a9b7c20304b54db601e843891df242c4774895928a22529b5c06104b545660ec8220927b22dc49e5097a12e45629b4c2f3015a0b8231ac63d0c6a1d929b3c69f0d42180a9b2c1e302dd4d8e034863f08c503c607a80f100514d862048735030a0dea9afc5bf100e17429aec3d726b1) (ReplayFast.packedGroup 6 0xc5473c82b70dff0cbc77b4317813a032218ac6ff1bd60c5415c8db8862b0c546ce952b062e19b46c54317862a367418b86f90e0621926cec2b91b4531f640e864c90cb00fca8b840908160ae46ce8da908ce488443788b7086e12bc2598daf2a6235d218bc03f062e0a244324315807e0c5c14484a50cd60c54432ce4d10c90c5ea8b84090816188c31482ad00ba367218ac40708120c5c18a8c7c9b170ae46c54deb8dfe0ae46c046ffaa2e1bfc7308f33007e11b46f58f21094a3cae41284369c9b21c49104deb88da00fca8b840b080a4884437886d10d620cc45b8923103a4b6425784b31e5637ac72686d12a113936a8b952b1d5a19b412a84090fd6102c32686530d2a188c3a1878d055a013403f81950a8a16c42b185368dff0fec7268d611cfa1c0437f8e668e0300cc314846b00aa0a24252866b086e22bc45c88b11032219c41a95228dff00cc6b0862908d6015414483fb2a56394433695131236218c326864f0df21c0c38086ff0ffa1b4c736891311de54cc21b88af1172206441a844b296601faa99c409081612bc2598e731b9654c62b180ab0a0a127c00c952d8be20ab2a89d52b1ca219b4019862908d6015414488c1106622dc48c844b00fe4b6425c851d032a12bca898e730ac639b42a287030e86219c48b94e2a80300cc235886f116e4b6425984a52801549e07e86d109c13936a93846b1c9a4b62a93c0310c5211ac02a840b080a22e44588835103a01f432680fd0da20c3a726c0312a4e393425984a524425006314846b00aa21a4437886b103220cc40e891900fe01f4326826701c61b4ca004e4d806218a423580551d7254b440c844b0a3a3934437886b1066207403f864f2a5f06543a185449c9b101c202829506760cd47038e431c9a3c62a96c0310c5211ac02a8409080a20b448b807f0c9e06541c9874307563beaa93d5272a563d3c2538e8b1c0d54ae203840b2a531a2405a82e4aa4f12cc2529527015202d46f85527880e102c16e55258812101445c88b1106a207403f864f032a0e4c3a183ab1e01548e40e891908961c0c38086ff00fe193432786b529661ff4a90c8ef1225547ea04864caa3b19b4433551b8cee123a9d0c5f10939225e9d08896929b25349105519897203f436884deaa2f102420595158c7e01a415655138812102c24c849b2a2317c400b82acaa1f19f495f550d8132005c069550b881610143799509823e0c3aa83c09f10de20f4065550589861a72222c6290889540e2b192beaa03017c23054ff813e032aa7ec6ed0d51214e44b8853034553ee4468847021153e6203840929ef0524386832aa9eb19f435154f392461a6aa78c9230d293a7637a830e9d17101c20594e89d0f101c20593f89c9b08641f84e179d0e385c72682550fba091c20487eb080a0b0c16082bf038a3a2c3b28b449d1f187c14b4e879d3a102420394611d0e3a3ca788407080a0fc2a78c409080e51847438e171c9a01243f287dd080a491430f94f1043a1ee41f954f19d3a3a3e19c8e8ea9df02740654e179c2e3a1c19e8e9ca9db086c90954eb880e10141f954e981520b72a73c74307555396235862900aa112aa71c4670c524c02a70c40b080a0c3aa6fc527262d5376293847529b718cc23054d9827e05aaa6bc1230131385e203840928c2385c1a98e9ca9ab4904a0f54d38d6e1b6aa68c3e31265533e1ff876f121d533640293c184da4f02a08c70b28211e9e3b787a6a9971c9c3a654c981d2504aa33c26f01c6519c2ea443580a600cc03f92db0869531e0bc87ff298b09aca61c1a3109e24142ea54c183ca1e242bc545f8ff2517a045c0eb01da00a2042c1d703aa022c0428028a97f4ea420b54bd839a52ee3b783b4a85b201c468942ca973201ca0f54b784de50c21b2c72d02fe0d92a5ac59d03f552ce0bc87270a45226e44d8914a96321c443254af8c3210e242cc93110b14b7e96f8c4ca95b0e340bb872906c952ae39394a7128e242447785d5045e148aa54c1910a6d529e393874e97b705dc0bc8bdaa94b075411051f7a0ca129c25991f68287051c0a1825aa9471a4462b54a196321a4458a549f89a2136aa4ec7ff27cb09ac9f2549b84d20f8c3fd838f0825526620381d904b5525e0ec83cea92b01dca145427a436509aa49c2a305fd24f649e8720a923199c165548f841e497aa46d461242d522e05494898cfe0b82a10c3ed28414e7e138939ea90f076498a4ac587062b12a42c1cf0b1a2202a41c24d26d20f3aa11c90f28454ee6130884710b64ee2957c0c3255d520607192af84c24abca3fd241020d21864308106a8fb09bc9ef8108a8f7010406853098b7e05e498485d4a8f3014c150547780ee069aa3ac68705c551ce0ab825f03f151c613292aea8b7516c0fc546f865249d43868578a8db1f7c93a837aa8d7010c04c546983120ddaa33c4bf28cb235c48352b786264adaa31c59504d6517aa30c13d0645517e9bd9353a6a61e9263ac0e301c231d29aac7f926a9517621584290aed4fc600c816491ab4fc446a48db90be236a9c0c109270207e2a2dc85b1139516614c893ea8af213c42b5455837a05a22e9c59d0ba5514e26084bf0c52232e4658490a8a307441da544f8192513641f88b8a79b0b64029800b1105054e0a993cca8970e149f35449903a22c2a23d35326f5511642788a5082d))) (q (ReplayFast.packedGroup 6 0x3d82697c5c70b612d5e5ab8d2f0b92171cb0c8b4d169613a47b0961d8a06586eafc8ed31c820cfc7c356199f02585eb0184a51e99039607280e7102d2d5eb0c85c72c2e3e1cafc8b570a1a3d82b0bd5ed1e9a586469785cb2bf2585c2748f60ac333904af68f4d0b8e172c7c3851916ae585e5a5848316a558561db83f2ac271d0c98f56118b92171cafa560f8b92171c2e5845b08ba17c400b84a0ac1b0edc1f85583807e560ab05d5ef0f715826258843aac0f04f40b5540f8eca4c7a69ec0e9281d11de23b95e49a5f34bcb0395f91ec214347c34d2f9a5e3d342e496031a2d34be2e385c91a7a172c69784831a2d581eb038e40abf700fcafd52f1a5e2057ab01c5c70b96580ab03c5191f0d581641d8830ac074b5caf68e0509663e02b00d399082d57fe40193792bfb4e1c36e489b8eee226c95b55fb857e39ea9ccd399114d4fde9fb87a4abf317242e395f7827e1402afac42b25b957ce3db95f1843a16d26f7cdef26c6374aaf7c61f281557b62e385cb2bd719f424c55e98b8e1edc2d855e78b92172c232846d08ce35e46f795e580be11723d4c7f90f51578e3c481e5079d4ece03493b2abc316fc2ca87170ba2577e99f874ea543202c95055dd873a0df2aedd4490c99576602b829eaaaf027c2559556abaf575c19e833f1f45575e7d283531f6957561d695a4aba718cc22f55d1865217e41715283907a4a0aa8bc67f2a2d5736273857f2b99573e3be8574ab9b15d42a784ab1a31572e33f86a6ab930bc4a445517aa2e1932ae3c60d2441571637986a6ab8719f424e55c18d12127aa8cc66b095a566ca8c95bcab7f12e4acd55bd813e12b406455bb8a9656bc40787f2ab7307040d9825aab6f16c40ed85baab6b16c42dd95b383b615f2ad8c531187d56be2a587330a855466a8c8696ab5b18ac029829eab571e342d8559b813e19acacd55a98f1a4a9aad3c62908d6015422455a58cda41d2ad1c77f0f7556863159478ab3f18a4235864eab3b06542a1559b895a123aaccc4b3086d52a639f94a8ab2f17a42f384c308be565600b849ca4ab027c33584ad24aa123aac9c80108265646abd874e9c3f37143f88e1eab1f1294703558b823e035a70fd58b1c3d542620584050dea542270fce1f06a63b6aac6c6ed2579562e19e833b1c91562645c958790e25612ac0c1372b01561630c803f2441560e412843aab031c0c27c557f894a19ac34d557d88da01faabdc8ab129137163f88dc51cba395419c8e80aaf320043a79577929222ac20b55719002105a6e2c7f11caa372c203840507e20864709833f1d01209e41388b88fe33714ab887f11b9555d610d80d8aae7130c26f47f1a9f2101c204840528c255cc1f98e6d1c26143c3f284070fe21f7420283f1043e48ec73987b92a1e399c2a78c34aae73a0470983511cb955c620384092adf0c8c19280112acb17ac9225545a4920a7a6e2c6192ac23714aa295652adb0d4c7c15565858e0d4cab2556b802e0352a86c0412a1955a60089567803e034aab2c3471e01551671e9545058e3892ab1c01f00220352aa2c3812a8a3922ab0c407081251826f5c5eb1bd5556e18a829905953d5637a86669c67014c03f4dc5880e1024a3094f91eaa38cc6e2955b0a1a3922aadc03f062a18ac20484052ab635ec029846d129622bc45c88b1249220d440e82a100fe4c041c381950e860eac712555b9c9200fc18a862b080e1024aa283230032558421c88b1103a556c32655618082119408c81c30131557e08c955d88f613927b3c011003e047c0694f55807e0c5431594f9080e1024205835306460c94093801f0df217e41728e0d1d7a3d9c2879221062a0a1443488dd10ce13e433686770a9a3e24a878f54aab71b442058405022e0c3aaacc11f29c12576336895caaaf153c248555588da10da94ed29d0d2d554e34b8e4d124d554603e930b0c99553e3098031244154ae336866b1d6e54ac7a4554d806600e46ba554b9baa54ac6f855498c52193202ec05d24d9551e441883d29dd55161a483531c49385e1c48aa4862b385c15d8314aa8717e417255418436034aa9fc03308724b6c03e43159c2e0abc18a553d9182218a97ac677110a4bd2a9dc033117222c441a881d00fe0e3498055398e862d12a9bc38d072a2f42a9ac4070812102ca88c2df2a220b7218ac3152a67182c30c8e78862b0c5470b5531912a215aa92c5f10d45548e2369300aa2f1b4435355138bce17c435354eb823249b602181bb08f602627bbc179294e3ce693681a29e4319f49634deb8bf21aaa380c6f309c10c5638083149b3b015403f4d8b832a1512380cd8b2a2e102420287011cf2398472a84671b3a396415e8d810066015474086fd06723974a75878d0f6e39cc2898439117222d441a892900fe1c846d4c19529cd36761998e808e033674380833506760cbc6d44daf801a00640b54da9807e545c79c8f831e3a3924780862908ce0af46df80552a4a10dca2a821d04323ddc2588e0c8e03362c76d4315862a362c3808e79067a3b3a380cd8b2a2e36747308e7d1caa1bf43804d9d9b160cf41a482b71d851c0615c8d811ac218a414483fb0e02399ca958e510cda544c4314315862a36747c14da380aa067403f4d9daa2e3ce46c58e551daa00fc91094010572363a6c5c4070812102c19283230be6219600c82ac862b) (q (ReplayFast.packedGroup 6 0x1d143a49521296504c62588513001200e4305843b117220fc0f7846d116220746b585bd018e07b4a91953f0e8a1d2402892ea801311b4305804f1699001e2f08443096200e401a860b0b7a142421d88af1172206446e883f0f2635a47ac884d1b4e11b42a884f90012001c09881350eea1ae40f788db169b03fca9f48db91b612fa0f7c4b1007207bc08080c68eeb171c2e595a716aa33f22a8c46d1ad212c401c860b0a1210ec458881d115e492440c85db0b9216f42e587750aa22d34ad38f2526c63a5402995a1053e10d4327953f0c9a1ca435b81770e9203fc08092ea969b35a425885090b7a2d3468d4b5588de3c925a6c6b90eea12c401c860b0a1210ec45a89290bc2161439087450e92243c4898901169a08c42ea484d8f263d6422184b1007200d43058509087622d449485e10b9206ec4268d1b0b0a58843904b4d91b212fa474c47b03761f6c2e487e90a920af43b244778b92172c23b484d837601b425880390c16142421d88b511fa24a445c883f115e23742e385cb09e613e4004812702fa4bec69b8b5504d6068423d884d109e33f4474890508ce17543e285248f27110c2588039006a182c284843b115e237492485e10bb602e43ed85c9049209443f4809f0cee153cac084f309f2001c09387931d823b7c5a68dc3008606ec23d85490eca0af40b28ea1044e0a841db835906452d36458881d117220d425880390c1611b4a91864d1c0a01fc3fe83931eed1e4e2f084430a1212c401c80350c1610ec45788dd0a9e13e42798127000e22ec04f848d2b0219dc458881d116a23f449488b9107e19a42ed8d5f2c4e2d34390879d0692342ca918d911b3636343c983b7001e0b8a685c0350fb61fa42e381bd1a861d946cb846d1a152d36305843b117220d43a58b4d032a06f4abe8d96969b1d2c2e38d23298e2d32b13c09f25f717240368043037658843c9c7210f2605940f480c70b5235c6071947c9abf17842218509096200e401a860b087622bc46e854f09f204d4279817d024e22ec04f848d0cd622d447e8929117220fc2de92fb008606ecb1387210f2605940f480c70b52038c13785d51202208c6af95ef1ae1589e0dd85c92c431d0c23d8548a5f7110c28480350a9e19ac2e392fb2c4211b467f56219b7a57bc6c252fb888614242588039006a182c21d88af11ba22c440e88b511fa176c23292fb0c9d350e29f8d42a5f719ac01a874b25f606f477f95ef1cb54bee01a87490e8a17842a784f9024e4bec6af96211b094bee97d81e90e3216b2b10c66f0b7a19cc48988ef121211942a784ab013e171c2e584f309f2001c0be81350a4a38142ea84bd1a6d38160f781011c0a031a2aac5550aa64baa7c3c5c90b963a849b18f3c9a2b1724232846d0a9206ec6d9444380723decafc8f5d0df600d43048f47013e3e1cb10850d094e17242e385cb1a2e346468a843b09e2121c22188ae9f0f027c7bd80351eea12b4afc8f5d0c1217242e396131b66143423692d91a2e346451e8f87115d588614195ef1ced587e2e485cb0c5618a4b0bce9926c63cba7c3c4f1102e013479780552c2636ca026c04d0b92172c9b1845d1d3211cc0298db2888722ec247881710ce01342218f86ac2717240dd847b0a854e3e401938ea70f4e1c36d5603806e4882ac0c54f2b0157ee40e864a9f0f188c9718f2e9f0304f41944f71a9de51349794f4d8b8e172c96b4e7b8e9a250c4884e05ac0a01f2410c0570c5a112201ac5c71f0e00d4b0196171e9a3e0425184a71ee239ec702481f9042207aa07c5c90b8e140498e80190be64b8a77cc4dd1c830c2c26d40359f0e390401a940f2bf63be27b0c26b0ffe4dec769d33f0ea500d601a81952c263e1c76986fb0a42185421d88b512521c847b0878d1a5e3dc27b0c54f0f3258847a64ed39f0e17242e38f6108564b74769833f2c4d58764768856a81f00d40ca87db0fd20e04a07541b82f209ac3fc8b57a6ea4dea290c5c71a3100d62908f4d006a19ac2528b571ee2506c7b0854f0a12586c7c386fb09f200240028491118a4bcab0dc4a50cd6238441088c9116a124400192f2a8371724b0e4f1780be4b8a720c5190a1a587c7204b57806a1a343f187db0b8e16c42d98b571c0a087c3dd4b578b8e16cc2d880350c2214847a6866b0d1a027c01c941a806b17242e380351ec210ac96e961a806b00d47028f810b8e3e1c5ab8f711cf716ccaf4821b1e2e0d447204b579f0e14847a6854f0a1614847a685c70946346201acf8116ae3e1c01a8f712b9a39ec0de8ef8ac53129c21d4e7b869239eaae6c0b90a2f092412885c70b6657a411040358a2e00d4ae68e408a2f3e1c28b95cd8a423e1cafc8f610a163d343f195cc8a2f390428b81f30a423d34255833f24ee3b4c45c961110963d84097815eac4f57e472056198b92171c2e5849b0932007c2fc85068a4317242e385211ec2172cb0c84a1003e1402b0cc5211ec217e498e45218b8e172c29092d71c091486af68f810a423dc4b0c8f870f32142c61e5619abda14843f187db0f7114862908e412bda171cb128d2f0fc61f6c3dd541b8f1a3e040f496192835589610e85b2ac47171c2e580b50d12128273dd5ef1cf514862909621abda3e02290c52125e300d4097850f25e22542290c1f31ee207a428fc5c70b6512f6290851f097a12ec975561fabf2) (ReplayFast.packedGroup 6 0x1194233846d2c1e368225dc66d013a12cc01c84ba9a2b181c68a8ec09a5f51249804d15abf23acc2e3850d12a222d449487210f1a1e6c2da821d1d551e5601a86072c461e5468a8eb52bf23acc2848951116a22c4494881d1a861bec6974d43ac4600d46a1930129c61194b078eae9a5f1e643904d15806a57e468a8d430c0e3dec69786f91ed61424381887d1dbe0eb47c04d43806a18ac3148f869a5f12cc01c866d050e17944339291107622bca7785a312a1345633682870c0e2574b0f8f5d0a1a1bec99389508f2b00d43a19623090234bc3ca8ec10e96350a3cacd150f2a3dea697c5c908ca119c236960f0a9206ec6d047958cda027425980390c0e16f42e385cb251234bc21b87950f221c9445788b91166497441f89232b4a0b5ca7783170d2e0ffc2c8859d01c21b4c69b93f32825345625980392bf21d0c4ae8f5d1a2a1bec697495d8a26257494389509a870afc7534d2f8cda0a1c3038437115e22cc43389230c8a1a5a5aac0071c8e1ae473f85c70b961264528c5e928151ae600380350d722944723891916aa57e47b249198b92172c315862912312d562e385cb050618346978b550cd21262697c0370c1a49fa685c01f02c92d5643386fb1f19257e029895e83db07b42338e2c94a3294401b80350c1a12cc5aa922099fb22e441f831696ab19b42e5886f10da20f449183172a4e1a5a528c0070d72588c75d80350c1a0a0c2e385cb2c32126c24c8eb3002e19a42f892e31d5e18a4528886910ce1bec7604b4d861e0adc17f4a51806e2d5235cd5ed000d12ee2e38b4c888757ec458400984c24e02003c0070b8e002425d86b9088629442568039013e19ac01a860719fa1e3434d8925107a032c0f485b299fb34bc0034b558c0e4882528c039006a1ae43038e6b244200d452896131b4d294643788b70c0e12cc474c46d25b1110e52888e9000e002425d86b90cd6027cafc84b3007200d430385c708862d3645c88b3107e248c06595a90d35294600484bb00721ae401a8a51006a001c00484bb0d7212b4335809f0072181c2e3846d25b24a2445c878d107e4a9c0654a518c0e04c4259846d25b222e44588835103a4c043a1931f055e06547198e9491d30b046d346b98d7200b401b8dbd058239fa35cc8e91b7a29447a9809f006a1ae445788b9106a20fc43895c71cfe01245aa8127027a205c1448ed68d7323a46de8f53006a294404f82570fd21ae49248b4d1cfe012415f82af1dfe0df474d82852b42205c1ad81271dae55941934b4d8c1a129caaa46b990d22d345288049057e0abc77f8e9b050a33f4093813d00163b5c43c86b899fb20dc4168b5594a2172c0b6816b03d20654062807f01fa119426e4b4dab8e39fa474c2c5058223a473f4a518b92172c02a805312333cdc9b18e9a91d33bfc1a48f8c919711b4a9d484d8e52243a3c9c5c72c491dd6b128e5e8d730d6cad0466f8c561932277c5c72be512ee00484bb2bde57e427745e39ed61d2c77745538cfe0b8a25dd5f9097515463068e4c897700dc01a860d104a110e01a844309763d042868f5889771f6c2e487e9094e12ec21b876508ca06f42a144438b9658a421c844308ca048c26e45218c5618a428bce4f26c63992277ce851ce239ac28684a7183d12ee2538437091f11949a144439e82369c7ac850d129510d61388807082e4aec9af40c7a89a10da004c0071c62002401c80350c16129c23384371166248c45c883f013e02e42e385cb0b6616c428b81e90f1a391c063866b2a4e1a4a073c5c908f6070c2a44009800e38c400485cb0b9238b49b18e19050a00d409a860b0072129c0f68437116e5734723866b10c61be498e8e3709de001c71880090b96172471693631c320a1401a8135094e00e4305843b116e218c3b880e703db17242e5846508da117402f8d7e81cf172c2e48e2d26c638641428135094e00e4305843b116e218c45788bb013e123c458881d0c9a172c2e48e2d26c6386409a8d5d0b7a1b4c36a88b1103a22bc924864f0e4a244c46c84c101ce03a414f40099c5a092412880b90a3e08842e585c926c63864142809f006a04d4a078e372bd2391c72586070cd612b437d88ca800f001c7188e4b1c7600247258e3b0a2612ac29040098b92171c2a78e3708564b740048e20826b17242e5862b0c5238649b18e2c80130ccc19e8e27057e3852003c443006a1f8c3ed95f90c1600e4258800700123d047ac85090df610ec457813110ce0a0c73595ef0f723d4c3cc8a50826317242e5862b0c523a549b18f24801312c401c80350c1657e42e485bd0b96027c0f68d6b1ed604c4289846d1296002445788b91162206492488bb106a20fc40e8491091e07bc2a981351e524d8c74b862b00a6568414f84350c9e193439486b702ee1d242aa41358c52015425d813483db12c401c85092aae231421d4131806a182cafc85c91ed636b428981bb08ee10ec79488b1103a11ec2a4874329c5001e22184b1007200d430595f90bb6001c7a08f6b013e19ac33786730a263d9421d88af117222d441f892911fa04c46d684771e52119c0f6805711d23a5a0f6d5f908ee3ca440c8f41013e3dac2f185e1102e246409384872c4d04c625880390c16144c21d88b1103a22e441a88af103257e46b585bd0b9611b409880fd0de6138c2378f2900aa04d6225864f00fe)))) (q (q (ReplayFast.packedGroup 6 0x1092655c953286a173a64fc26503f124663ff94a691e31ffc135942f296520961a9833f1cad188e233936c8bbf086499545dd807e209421c448f891e04d40038dd30492393c0228ea1067a0d3c1a48e891d223a3409e82192495123e75083530696393c15f8e8c832f362c6ce4127824e05342e485c70a324ccc21592dd06763b7a093c643024e14647424127824e14641588ea0824f053428c8ea10566049a0a7c02f1b45049e3ed85c90fd24c9469d40df8c16037c7498127055e145a06fcf87281e357432181270a2e0924288940f1aba109c0a78643024e145c12480df032e350c0178d630b9216f424787430e8a4c7c2a0819508ca36344a5448f832e350c02787db0fd2190c24787650bbe177432745df8b9211941d48542891f013c2ef848f0c9d177e0cb8d430bbb177448d45178b92172c28b45dd916e252a2adc3ed0f791486457894a824f148409381971a8600c464f894a824f190c0038cab026a17242e385cb2bf2357409393630a1235a479741278c8604d4afc8d5d000e32ac2e385091ad23a6206fc12f025a049c6ae870d01bd14861a98f86857b00c4ae3419788ee355a093c5c90b8e049c09785071ab9053e2e485c70df61bf46ae92dd01bd04c610c8168809f188c3158629009e350c78b8131029e35e4674414f9e2e35aa098c62b0c52013c6a18e9302620acc2904131868e0af4674404f8c5218ac3218d671f0e013c0038249026a32ac29081bd008a0cf41a780df027a059410c8d151e11013e314862b1f0e11b40198d630c4e175c2ee85bd0a320cfc21c88af11722374425883501be58446ae804f025e3622027c62b0c523e1c19f80df2c22357423680330bae146421c88af11ba17740a784f9033618a43158f870a32053c0278d63032e16f431385dd08da00cc2eb8439115e237419f80df2c22357427b852511e2217c47688b1103a18942ac855b02622444af6874912321b5432940df8b92172c6af404f88da00cc2eb8439115e177c027881701be54fa6c6c8af1172237442588351b1313dc27c815f039e020c03f826100a2013cb0e85249acf18a43158ce91ace3e1a6bcc6290c56190c0038249026a32ac290832f06823b2c9558f089acf190c1a4834b1af1358e2e485cb1ace4d8c6b14d79849214826b5c2bd1d2535a610d85b29abf3b2c9b18e889abb17242e58e9726c63ca26abc2b91d25351610c80d69a8717242e58da126c6362269dc7650a8934562e485cb26c64aa47484ce98b92172c77393631d1932ae2e485cb1bdd329e924882c976f01140b545218b92172c2904b6581520b8247fc67f11fd218e2e485cb2bc91f8e41a88c283db11bc2a04135806a07b409a46b98b961bcc3ca41359c961ae42e380071b92218c723950f1c6200d41248e150c1a0a0c09a803f16ca17a42f58bb7087222bc3f18866976f143498e8e3696cb385401f8e4b0d72171ca878e310c1a2d9421b84a31c7657a41a78e2896cb171ca878e310c1a0a0c09a88af1162219c40e86771c3a183409a95168fc719dc70e80a905c60cf41a787e31c41218e0038dc916ca00d40f682491c2a0a0c5db8e4b0d7200d409a860d10c622dc01f84a5086d327e2a888b8976f19ac3368e312c4638725b2cf4d1c611f8e1db8e2884930afc1244795823e138235cc5c90b8e1bec37e8e372bea3882124c0350a3e1ae412487db0fd21d947258e270e96171c2e592d71c623a3c3ca821f0b651e567238e4b0fc61f6c2e385cb1c521eec3cd8d3b1aae120c696451f84921ae410d851e8d7309240038dc9057e00d412b87db0fd2378c157837d1ba61d94708874b1c2257e46fd80490a1a327c1ad8ddd027a05b410e83451bd1181633588668a170a1c303951c84931f8c3ed86b90f721e5435c80070a160afc1248dff1c161e64708424984ae1fa4157837d0fb60924a0585eb0c0a01245b24605884a18147c68f7b0f3e3c7a302cbb70f321e7470586051e352ede6ff8f750f363c44302c21907f1142e3ca86b9000e00d43ed87e9057e1d942858f7b1dea1d2c1578ef504ae1fa41be8e9919560d6c766813d278e502a285c7db0fd2012415f8765006a095c285940b0c0a17ac15782c106fa2d947058e111ba635e425795e70c56014c96c8de30e9654ec6554b658fc6094410c83f907ee0c1c9e1926b003e178e19383d08a171f6c3f482bf0eca00d45db8b652bf2329c28585e31ab616046a7450b8a9e00d42858f4d1eb1142e3a5850b1a9d329e7778f4d0a9e3baa5b2c249057e1f6c21285c71aae33a4afc85e316ca3c142858d4496cb095c3f485c7072a0e2c5b28ca7055e57725dbc24904a2171c7088de3044e1d2c6ad8d570b0e2eda5aac38f03464e3420947959c761ae47238e4b0f321f8c3ed87b9006a1fa43ca8b550b020afc71387650e96353a5aac2bf1c9600d43ed87e90b8e389c3b2874b1aad1e5615f8e4b006a1f6c3f48e270eca1d2c6ad46b9800e57bc7478dc889771bcc3544007800e57b4003803516aa1ae43ca96231c3a181c01c84b303da12ec21b47958d72001cb118e1d16aa38ec4ae8e4a8d732d5435c80072c4600d43ca8e531a2a39dc4ae8e849a2b588c6a18e528f2b00d45aa80070f2a57e4b118d151aba350c7594d5dac461bec6a18ec09a2b588c6a18d150e864c7c0de8ea70e963b026a1c4b30072181c25d84372c26) (q (ReplayFast.packedGroup 6 0x27ce4f889f30c0559ce10480d8a64b0e2c99251258eee074c2af47c588d244923aad343161e057457647518eaa1f143a8567183b61412b33c7f92ccd59be0ed8222acdb0f643b787170f4959ae07d825aabbf1ffc38d85932bbd59a638f815d0a35599e2cc85ccaccb164c2ca8c2aacc70fb43dd5661815a0b82b2fd3110af95976689871b1a0934b638d8d2ca6eb09ac2c9851926e9234e74b88d31d35596e2be824b0a6d511e135817726e910fe074817f087d4f863b681cf10bb1e9442e81f88f4f511c3d347a3928624ec3d148d5872a4f823d1c7190f4510fe21f872d11a959661f1935e92b706444ad565787220e4c583565587ca2e02aefd5df0b99594e1358f170e2e1f2c765565182b206a2b27c5af27693ce679c874eac9b0edc16f489b8b82226ab25c7ff0ba959260618b74ac8f2414473851aac8b007c00c80faa6eb4dd42e7564383220dfa64fc15707ce51c42ce89051206213c96681a1046a327a3d4d4470f51555e6b58d7908d607fa9a6c17f0a452ece0ab815b17654d0e0ab93429137100444d5107a69a4dea881c39b0ec935ae6b59103220e44f23f1c05529ca1f8c03e41ff83fe555a3d1c7a30f961d3a883c33f06a6441ab20c7d90fce0e943b2563fa8c6575ab1ec7f90b2a4dea46ac8d5098158ee13a8d62ac730e2c62956378b3a0f949af4d8d803e075c6c6562f82f258bab1ac1771b91206e417881aac6715ec2ba81df2621225e3ff8896ac634e34470562f887e58b63938524912f09ac44b562b90061752b14c8030b99440e6b5908c9af335e48814897912e52b2b13c03f0875589692f8192ac431fbc3f687e706fe587e1e0825aac3b1ca41c68752ac3330f42cc8c1ea8af515c0d15613828a096ab07d23120a21294824479f8f3e1e6c8df478f8f1e243a226c62d0899582625292f2abf707940ee8504a55b00c415e846b00aa4ab2af9c19106f95516aa28868abb3401423491e89e5700fc79554f1a9e221b2081d2410205575e31695d8a50747ec2539078a4f70514a90422f8e26219a116c03725060c5a0ffc2932bae3ecc19d8fd683fb49ec24841a983fa08b40ff41a5835208bc0d255e9839a579e0ae9350abc308d40fc5041867a4102aeec8951b91576e2ce9471259e07fa2e9c7f90ba557361c38ac086cb224c1b255a9a38211b47f25127867e4202881d12721120cfc881512da05e129c89655818ffe3b4aabfc1e507a14c7698e912d094644daabed2db0105559e0299308aacb18acad6887390e61932aabd5d71f85555638c95df0ba954ee38c94a6a00f1ca478b4ff99ff2119c803552780ce14bc230552187720ca2a8ec26b2a39512e0bb944aaa3b1ca40bb87ff0baa24144278895128637240d1833f0e9d545e416807ca98f056c56654bd8fea1c643a754b58e5205dc97554b38ffe525613585d4a827504c5f083831815509ea138fb6a78b129496c4875808a4f1214fc875053d518e43c88c125615136264806908bd492e007924aa8933f0c2349126a85f0154a9f542d98320e545fd542788d2443aa0ac3bd05c54f8613493e0a8270e1c1c88bd0a81f056c0d1540184e24f829f9c21f01ad4d7e9af92bb11594f8640393a311594f66985807ca61f1ddc98753c7987a1c6461d53c58432559c0b253b78286141a769ced30ba94e2e151837ca7030a8c746534382b62dea997c83b10ed4c963948752a63b12942579128a61300cc03e92fba5b64b62971d33f0ba94b7604d80c8925f250c49752ab8e320e448d342fb85f61b3a953d2a707c60f545fc52a797ca0f746065055894a4152950c4b3094a40a282dc4a720b54a2605480d4a4ff0f645fe524b802e026291dc71f0e36315a8ffd1ff094e41f28e5c3cf292e078406c50a9806611b402995ad194e01f2834c04101a93e3613a82209f0f13149634f7780be117a7b2d5db086d3d664a0874e9e8302c4170414b83aa052a6b4c0311ad13cde13593089e53099c9f04f258d0241a278dc6112511153e284854e995716046554f178fea5782788c61128013c26134942c9dcf0194a134ed784ca52d2765c7f928c53b0613394949d7709b49e245d387ba174a6d0c62f1b4116b613285ac9abb09bc6ae4eb3807258a2311c60b0c453abe20392a09d5700e4b044ea18c2255fa74dc0e928293a5e0e993d89d2b09b49ff4e9384de4cba748c58d271517462df85d09c6318647184d91831a3642746c1852bb93a261ef94bc9c9b098c9db490b850e242a456c8071159147e0a6851e9c8f171c91d4e31807e10da70ec291051e38661f983f903b20f42474c60b11d1381604e866d05ad37ee2b1849e9bdf012410e816c9bbb497c0b64dd3808606ec0b546318c5e18c43f94dc98e520d8a08ec01f0022047410a80d29b7b076c2bc4dad868e0d2c7e14da780ce11726d1c24b0486088a6d0c6790c36180a6cdc63708bd365e031825a9b230aa41be4d8d82d6088a6c4c62b053d35e66bc833d0676434a6bcd0a906a646326b5cd6b23320d4c8564d6b867a0cec8754d69929a01e26b3d4110651358e2e580ef04b5238613481a28b5b161c9bd454f8946153cac085ad11f623825c8c4af094a472a59dcb9102ba055c59d4b9195e6056c5c84d5f8d1202d42d7849e9abb0384a3f93789aaf038c35a84c09a8702cc2b5849e9a7702a41714d158fb21f843dc4ce984ee) (ReplayFast.packedGroup 6 0x3b9abbac18503895dce16482c70389524614685f70bde0a2ca48577198020f545f6576f85fe0c3abb6cbfb07c6306a4e9c9d313aa00a2a92c5e72a493b9e77386dc925f24bc36e570b852206040c2970aaed71a1424c4235914a228444a8899046a0d8ab90c7fd2e415da615c81c4aecf0adc1bf576590024e8e13893a2aec7196c32a92c8aec334f4a64975f91b222324acc80512b21042baec5150a1e41b25c9c5970b022e4a773c92f0e9925960a08ee68d0716044b242fb8d060beab9ac6192e695cc610d9730aa431ffca904a9b84ce2a6a675c7fd19d558d61c69634acff1cfcb3f53d58d764f52badc6132c05593e3be964eabe71cfcaf94f878d023e1aa43c3ed290d15562e08554897b171425e48db8b8a236abacd04f08ce411a9d6d3ad2c55366e2648d9aaeaf1a4c943843299fb33f421b537384d64dcabaaca7114ee13a453457538d021262b93cbfd2e4e2ddaba8c0b1078205140f3574f80be366aba6d38d081d5d2e2d388fb91f622cab99c58f0b363502901d2030a1e43aa88cd119204d422e84597332121422e286851921154e1e40193872c514e2640193890db54e469c8971c85f718e417d574997f610d460a574789663c6aba2c63709921b3ab89d713180d5d0e2368f92ae835b4cb45573f8a2610ea7cbcf9708ce3e728f5c46d08d247aab9ecc01086a30da9c8d3912e21546e051951aa233129c88c5365a6ca570a7ffc5130a123ffab9dc1910a895ce691e9346ae6f185489e50b9a182143485c57358c22182c89d51b98a32143c8dc52f780ae0a1405192f69f5b5cd47d6850d1f655cd628c850f1ffd5cce2879132ae6301140b3495f8c1a257ab97c0531ad15cb62a58541030e14daabed2d9006655f2ae6c70d2b995b5630c822c95f72becb6a53ad900657f29ccc80527324eb2b95c47905955196a3294c89a33161c68c5729838a061c2a0569f871a5a7ab71c269072a5c72b6ad6e32da95c9e1eb8be8ae4b050c28057238026008406c5721ac561924afe571f8c921b724c9c27104d2264aa16d42d1611437e28690deae3b201420b4ca18e4e3282b8dc6191e555c66234905eae2f0a3414582caae2b201c9d1d3a325715c4eb898b808daf201436b93aba7224eaab89c3d717e557769a295dd26295c4640286da95f75b8c134826315f55c3e46894c8aaab1ffcaaa570dab6616c2971c7ff25c62462b85c3270bfe48f2b84c24b04a602dc91e57078d02131424c4dc99b9208d611a83b4a72b09bc9ca51f78e2e1654a2f5065a0ca12c48fb53958186166c9ca5705a54652a2b81c05705415c0603b81a4adff113c29b56fda34a12948ce552190025482639c0e301c231cab46c5892d191f8e0ff8d6b1af2555c3f156fb8e321fd4136839129a255eeabd94a6953709a412f8a9aadf30e1c6494cb18eda32c2b7bd0b322f60cec88656e584e217529b5c93b0f411fb63f787ed2dca4dac156492192421a52081c10326f53b4e3ff87271da55bd6109827eade71a448e255cd8292141256ac4691fcd2b1656295cd15a92b161c88ac4ade30614b72444d80ae1132b77c04101312a861f183e115415bb622c806aadd7216c0d4494d929a01fa561c7271585114e229806aadd319b478d565b8fc21f9cb2d56e788ce5522b09c4671af154863fa8ceca6ab1fbc3f687e706fe096c9aa9520995b0f6c65647a78b3a1e9a9aac7ef0fda0504b095109a38212cc8274167827e059a231c63708c532d63489354972f423c19f910897172e2c65a83db172d33ae3ff880119d542be19e90ae81db03b4035549b8e4e526ab72c0652d81328e393872919455b8e138826504d62bcab70cf1105795b7e2c3859719fd5b7631b845a831b03b40c6806aada7179cb6956db8036005c00682a9247e01aab6cc33723015b5e8d390b3067e45eab6acb4104be2e52aedc2652bb55b4e2f486ce99431ca465056d18c224c22955c3e325555b3e39495de97170f841ea8b8aad831fbc3f087ed0fb25b02b66c6810939479623491e4ad97029c052825aad93003400780faad8f05141dc8322ad8b1a0c17056c38162096ab60d31b05595afe393968ead7b180428256bb82ba2beab5cd46526f55ade0228d0b01b15ad600b845ea72705c41bf530f8b7e4c3c2d64ed78b3a4e4c76b56b3925e1d42b58c68305bd5a061c99680a79f097c9e756af808e49aab56c3f9079957862cb95e0ad570a441bf56a987c25212b53c9d513a6180a5abc7f916ad513631b944cad4b578c2d956598b2a5962b51c0e117855a862f985f90d9d5a362e28e970eee5a32b4fc1770e523ce2b4ec3e113415a6e1f083d516e13d061e58f41079957760f082e0ab231fe40ab859d2bc1215eaee8856a9370e54a4d87192b2121762d1885cad3311bc29b5697839a0f6c4404b5784d6056c2ca8b56ad2b09ac78b5693851a0a441bc56918d062d9299fd33f0ea1578612f937b120a240c42792cd2bc2068ab47d4cf0ede0f7c4a787a4ad1b23d448a545b8b463a2674483df039a516ab45c6790d4d5a263fa87170e9d4dce9b981a0acff0644b3f94a8a0b7416c8e75687802a008c06c568587ce2dcab41c71b02ba030c80f568182b61c6c79c567f8e1a0dfab3ec2a500d559ee215842713d252a44e1436586ca2502b3cc04502cd59de5fd838917a559d64c389890c0527ee4fc89fb0c05))) (q (ReplayFast.packedGroup 6 0xcaa118c4830eee074c74b856111ee08c446b84bea6df497c0b5816d035e4dbaa51c3b90655511628486191d55042e02197b0820b0414118810aa8131ff445288a7128624c4bc68752a71b10040bb885e8ac34deca1a8560a59711bc268529d8c1611b4a9f489387ba224a85cc8112fc93dee9658e9a9eeb076cb2785af044a5f0c1134f5d85ba02b4b614f4d81c21adca7d893e9e8f1adc40195fd2aed34b68dc90b89a3f347c38f8d2c9e5f5734a544f2b857257ca5a8c391071e2d4277ac26928893b3633e849e9d6b2cdc1c28c829d33196432f86029cef589412d4e3b828e5af4a154dff8c22182c30a920c9b67182cb9b4d6da946314a351c5fb0bda1a8a499c5f10bd2199a431c28f2efd212e39a837a8f2b50ac110464ba71a068a2acc613253a5d6a27bc389162912f65ea8bfd071630a221fc26904da2a52158c6bb087d057e336869a825b5064a77404d9e5600d402697f110c636ca026ce3b0f2a39dc7958249007a00d43058439025a22bc0268e991ef60d2c1588ef4809b171c2e5804d0136126c7a384a7094a5022096c15f097a36ca026c7951cee3cac124803d025a0a1440b804d00ae3cba25ec795058239da0afcf2b006a182c3ca8e77049200f421b88af025a585c0af8f472c463d3475a8dff03370a1c04e881682bf3cac01a860b0f2a39dc124803d086e585c458881d116a24a445c884b115e237440c87951cee3cac124803d025a00d4027860b1ada17247bd89331eea0cfc0af8ecd032a066cb088f5d09f213dc2ab85590a86151423787431e5e192c39084490fee12f27bacf2b0f2a39dc1249617117220d401e815700fd3cae3ca82c31ced1e56a5e86192fe636ccbf887952a3e3cac2e385cb25ae3d1c37584a51ee9547e3ca86d12fe636ccbf88619006a013ca8f82bc8f2b52f42e58794afe7186401f94bd2fe600d4027922110d62074431864d0da2172c08c84e090c7119423388631e5d5fcea5e85cb023211f4bf954bd9bfe00dc30c922110de22dc71d8eb32fee3d1a71dcf7b0a321434a5e8e3aafef2544af68f74ac2f17242e5805300aa585abfac0a925095fce37a84e2afe311942e485cb08da11a401a97e91e5d551630d867f0dda1a9aa5ed5f91eb950266ff86b91ee9228e30d86ed0d4904b6097812d114524ce37e86fb11473b34b088f5c8f471fec1c88933114a1e8c45147a98ff21ea2545ca8b06262a32855c12f0a22250637d84f88bb31764858850d2155176628c850f23210a7e4a085d90bae0a7c16b4941a442250443485db24ba0b5a6e4c60d057a5024acf4941aa8a4882449c38706261ca43b78893128252f2449c89311323722bf7c59d04ca517a95dd57725765c72bf6c58b12a521860708860afd70fac98a48eb91ea23aabf4c63308b55f760f197dcafcf02bc24e57e5873633a2bf0c1e527a2140cbf057e383ca5f863c483ccafbf0e9c13d8424afbb077c01444fd89fa180abedc2530a6d5f66126857cafaf1df42be53d183ca4f42beac7810f0a180abe9c5271c554dfe30a937e9a17003c68557d18616035abe7c04701a112362e285c109195f3601c97b3118a10dabe5d40b1c5d5f2637287f2af7302acbdc44938b8a1704051867709255f1e2938f3e8133010c0dd8098af8b19b49d857c38156011406a57c181560352246c8bf10322324457848d000610dabd9c5c50b825ecabdfc5130b4f17042df85a6a6ff143421c937f09e717042e186fb09e55ef600c9310af7717042e1850d0df65eec97945a78f32169abddd37f09e55ee618580d4af6f17142e0866b091511162e285c308895ed61618e82af67027c24644f58b82170c09784f4af6304fc01441d185923e12050d25d01420b640e88816af5f00641548322af5b19ac24857ab805a01f2bafc8c3287321c415e48cb8c56014c45788cb249251e242bd62b28721492095c0e92ebd04a60958129025a215abd4c4090e6a1fcaae0c0b52b81196e03497a88cab196c32a8602a42b1ccc3b2503fa42a0ab27ddd02b067a40fa3e2cfbb08da1f12bd4c63f08bd3eee7df84671f7551d61df9474acbb50441924a85acba1c7c38c8d0294d729ac536871b150929ae38f871914d55e9e87284a321b55e9638487050fe544c628691309a3f347c38c8d1caf4712c4474557b84da2004abd8416af431dfc1e8579f8eda162c3d053538ff2165438f876f26a617329c1c0e927054e8e40393a2af3b186c333579ba59a228c2075799900a4e8abcbc7310e5e180abcac417047222944279476a6cf203c9b3872f0ec952fe13694beaf270e849dd526fab7a49bcacd54bfa97e0422b16c1792c5951de13394768cbb4e34b8e46578cae1972abbc803283d24663ff83912aee2462bc8c49709a1197632e92c8af1f20243dc474d8ffa507c4828907128624c43a6978d8f9e1b72893d00b067e408a878d12721e15e2e13a8f8d2f131edc11144fd8042127a041c4fd0af90206041800101013dc62598f70a5ab109c02f808d25a95e1e22d96dd2f0b18ec3f94ad595aa46babc1c16302c2102c078825b03ae4fd2bc0c77b0f715dfe14682feaefb4c0c17f5769856e5da2b59c6492d665c7ab3ec0872cf95dee031845caef31adcb8f577787ba0f8c65754cb84da1052497c6490d6e24bca6548878d6e0bbc443971f8ffa5c7abafc6bb29925d7c1774ee78c92) (q (ReplayFast.packedGroup 6 0x8c400a842b1c8e034cbeb81c7310e009c0b6968312fa0f6caf3497784625f5c0e3988714ce28fc4bb87ff07b64e524bac5ed004617ec00a84290d4e62024b9c2692e3908c611889ec8d071f9c29b423192e608c4c2c897513ca621c3418435071659ea4bac5810b0628fa4b9c5fb0bfe17b42fa89f292e305dc9e744e989d24d32426c9010b9908c653e83ff310e109c215823111ea28fc5258a4d140a29144ba86830b7e16043bb9379109a290247ad887084e10ac50c8a07306a23d45348a7b14ee28444bf86830b7e074c070826f14e2592ca54890d143e13949c6853b132d23d650c8a07306a29f41ff988712f617043bb897112f2299c507987512fa1f4c48a858901c21ab449888f50db65c7c9df8953095a28cc53781070a76099c4ca497183a61ddc2e0983514fa0ffcc4384270852160c2e6890d121225cc48986af0d6e1344504897109ca0374341826f1406282c9c6853b131525ce3938729140620a44b9497b94c629d4506897b0b261adc1378d5d09664e2250cc4b909c108c6c448a07143260ec11886b50d762842118ca7d046227b250cc5c514fa0ffcc438427085628fc5258a4d140a291434185810eee2904b14884da95224044268a188463286c2c1823094370ffcc4389792d1a299a503ca7d07fe621c52b8a5d14be296c2df86830b021ddc50d85cd0e52242448986b73076281ac44c42708561354c3d87e72e59621e2ff85ed0bf617d44fd5261885210ac2be95b70ae94006930959e9feb3fd42339000b0a7109c214842b0fbe1f84c295885a48a0b2ac41c42920ca292a292c46b0a4924661388918b0f7109c214987a935b1ffc2d649a381c603844d69835134562069529064925f1ff44974a23884e10ac3938a22a13b420484e833d214561fe1f49868915b0f8c1c888aca6af1adcb90534781224d1a4bcc42708561c9c394897894b30f7c9ab4a1b884e10ac50d94a914b125ce213842b12e558b6ad3962c94471ca45114a03884e10ac50194a9141561f6213842b0e4e1ca44d2536ba6d6240ac3dc0ef09a161e63fd94beb0ef201436e58758d6a1adc52e9835141d61c640186b530e161ce1f595fcb0e3244c48485aca3e3129c8e85063a0c612cc37991f0b02b073cc0a586f81863572c36d18f094e410a128c2510fe561ae39a8378b0d307641e455838c32560ac33c6d10972138aaa0c023002a5502aa9c0310c26554ac32c66b094a1a5ac31c8cb11d154fe10c80d0a78b18449e24a3b8c2a54fa502c6b70d6a2814c1a8a3ab0c3184434b928725b14bee97d807eb0bf16ec83257038c5a5c0ac2ec76530b71f7c3dd4a7384da29cc08480dd305d29ce47c985a9447288ca548a72b0b74b4450358598612273ac2bc307139d61561709420b0a75f6c26857d7885210acbeb585184de041ac27c6610ec951fe137947f26f53a462ce82650ff23a44a1a937ab09b1bcc351583b860660eac25d6c32d796126137938892f32874a548a6e92e725cca548978b08f1ffc2e65845a2720cec8cb4a8192ee165c2c0896928ba25ea53ed84514fa200c54058458ffa1ffc53d584384ee0fbc98949a5934a52a44d85841a272441419991109f773eec83b583f885210acae7583d8d6a4e3ac1dc305307521760ae871f10b960eec1a84e089db205c0be84ed0a4560e61378109306f1ab44839576b06b1b34213842901f21342c19c24b04860892c18d1bb08da3f82c17c42708521b042684a6bb05e11942a5842b306229ac99b5831884e10ac0dd8ffd14d611a48f3582fa8ba60bc53a8589149560bea2e85930b022912a2ec1db28b960b62cf858914f160ae2149065147d60662f685fb0852606451f47c381f21f0a8cac30105c143968729195067e482ac14c6912711609e1399498a25b4a84896566f84e659bac12c3d923ed478e866911f06a6478ac11d823069e5af2c11d82321220ce48415823866e0d44885456d8fe615b4bef58218f621eac3f9581f8986570ac0ec5b720c9606e26596c8aa0318ec39f9500b0331a9c832581797e6224c5ee581584ca161c88358139efa12cc7004baf8b06166c2c98baeb02312cc2538f4eb01f18ec39995009e8712c42538f42ae9f1b04ba7580d8cf219ec3f9566bad9659aa2eec6190bb9587e38f85950f510dbe1b7961eb0172ecc0ae8afc991f323c1c2980a98fb21ac2ed8c7cb0170e0c5a155a3901a568a647cb2d071e323aa27c9510072513ac04c09f0191601e01e843681d703bc075849c9ecb182c3158f64b00b19fc69d564b84de592ab21c73f2c8534be2368d2f11d1600e2b195ccaa8f551cad2580184f65dd2bffc78707a15fde0a185632e4a5c1429585f92fed036e26280daaffb15ac0f357fb8c7e0adc94082acac93592455557f98986369a985d30b0c9d5fde6a1825aafe71a142b4849eafe3130c32d57e5816a1a2417057dfaf4a1412bdcc0af098e126abd8c5f30bd6199abc9c5692ed55e362b582050b655dfe261845e89f3237427c5737aebe569ab82c5630a095b0e19e834f06a6429ab5ed6bd06760d348c456bda19e0cd485856358e6a5e4ab12c597086954c60bb95312c69585e1c4939083f707341ef81faabfb2044bef5575ae0a4a02a8fc0ab254953ee33e97b90d4d52f62038247049e10141f8978907e53aae2898eaaa82f0114055957491ef1724a0b4561a822) (ReplayFast.packedGroup 6 0x2f42ff80270bda07142d9940b28420ca416593612455276e00a80fd004603544da846508521394379906513b510be2178a04940f1b4425c846509bd10be07e86d1137210344da8465085e0c3a502c9b90bfe17b42fd85f5002a10a44b789f3060609c49d289bf0d6e047c9c789db248a0d049504a038d6e3decb8849b9939e0c1c4dc896e93db61644fb49b9b0b260ec4da85ff0bda17ec2fa89bf13ee03844f98f4704de55dc48386ad08da04224dac9b513a90076013801d004600544e949b5817a14fc4d285ff0bda17ec2fa96749367203cc2749b1a42a150a4d5c539017926964d5847b070202f44d58665136200742fa983b055a26924d8c0bd135619941c08735071e273c408876493471adc4d148f991f24f7449f49af8fc21ef24d6c46d22e126ae213842b135652a4ace49ab870a270a4d3d24111f126962f680153109268e14c82ee93431cd41be497987d233a24bac6650a85259e1ad85d892c302f44e788113076008c2fd877f07d6109412082e1079d255e38d83912af51e9e38d957a8d4709ec1cc86a28e0709ec351c80d07d61092241c03325f502f605e89da885f60d427142318e520e1cb4441c78e52255a05ec9e5038e279435180bd046210a4215842f23e6146486a89a120c510be214850d0a1e43744d086f3086108c6214842b23de14348fc40bd93ca02f40e3c57f0e0660fc3d340bd838e02f4215842912f1071e35181c709ae08c42d885ed004617ec00a84290d56035483242318d4660bc12684d3084e60d42ff8027004617ec215842f0efe0b841e88231064d10be05e89c8846352a42a041c78d4602f44b08483144a296c0e385b30b62202c3bf83ed085d071ec4387ff13ca08c453087170eda071a118c0bd144a1a8c4f29887004e0054215877f10161ef438d83ed0461120e24189ec92c329d42418a5c8d47621c4f286a314fa29ec2158429017a289c9e889612eaa29dc2c4896692c31a8c215896114e229ec53e89e5085202f451393d114ee1624c4389678b9a24144a18427085652a450f8729085a28d429d899702ee0e349ba874e92c31a8c53d8a7d12c227942158429017a289c9e88a770b12621c393871b0b9a23c4a558905132e0e0447688e70a46146c0b8842d029a4c6423d8a3492c31a8c53d86a3085610a405e8a2727a229dc4da81cf13ca1624c438023002a1ffc99e85b312022344c1d8a111d36297cc4480d312fe259c061850f12c11a8e05e8429085625d435185b312f34f444e446a38d4602f44bc9835004617ecc2a89c892f31a8c05e80230bf613844e4944128411a8e4ba89e5310e10a421586a312f21c5c3488431240a143c87689a1823e55024bcc975017a10a42158a2927a216c23d3c9790b3e1e9c4dc498ba46a41324b3c429085647bc253906c92ab14348e948f58fbe1ef2381c5930b1229d2217c6f30f7502f605e89e4838f1664252936b2ccd02f64ed81c70bfe0eb4c438027003a008c2fd85f5084e10a421587170b3e23d4195983b05ca0ab421789db017a16ec0e398870e2e10a44aa984d08634ce48ff442fa3f248048f3919722ee456c3818137085e10c4316867725ed2556013842b043e53b41ee933091eb262c213842b2952276c0e3859f310e1c5c3fa80bd004e49842a2818512ce273c47a966d14de25544a194a7070251b24c5c9db038e167cc4387170bda02f42fd8429131647e425286ab2415262e05e85b09307099cb4f4967830a0e64a364957871a5a5247ac76f04e260923d3c57f28ba60b20e3c0bd14fe02f40e389b90f4e621c5118a6d07fe16fc3ff895714f21604c238901121e1abc4b38a6130f629542d888f514d6134c51b4957b10e1ffc2df80bd038e26e43d38a2307fe51744ab857f14c21734480890f12cf1aecc1d8a1292af02f40e389b928ba621c53f87ff0b7e15fc214842b2b661e9c51183ff306a614c50985cd1202150448784d30d6e2a0a3d3c42908561d9c3bb95b314f116e61d683f6846305b499b41c7817a260c3b783df12ce260c1ef876f017a07a411885b912f2621c4ab898307be621c3fa876f039a299c13287a71dae1a3405c81c692af1fd4214842b0e2e47e490087a5094e143cb758956930702f40f4823112f20ffcc438023002a288c52a8a790eee29fc3ff89ad261e240435788f31d2e2984c3d88f501a61bcc0e3497992f216942d08a6c92f329542d18a3e92ef170cb5f4231817a49843b3823092d32e448e784a323b5259ec438a4b14aa28fc13291f6846302f40f485ed004617ec00a823101a61aac0e3c0bd03d216ecc4384293106071cc154231817a07a42dd85ed0bf608c418686ab2d0e273cc41935d305508c605e81e90b76621c21486a32d0e620cc0c81c7a0ca099452a83df23ed02f60e380bd046260fc2bf85ff0bda17ec2fa8307139e0f5c9a589f2838f08c42158e47134102f6118983f0afe5f5c0e3842b1c8e0ffcc438977136626ac4d789690ffe09bc9bd890d1346259c4bc80bd12f7119427249678b7e109c2158f37271a269205ec977085608c472389a712d2268c4d9826f310e1ffcc1f857f26f6241c3568901135616fc4b397d7038e0ffc4c1853b1362208c084810700a202f4060817d1037206c03f4979b0fa577c1c8985892ef08c4c1f857f310e25dc4bc8a4b0ffe099499e8903259a5a5a4bcc9770046))))) (q (q (q (ReplayFast.packedGroup 6 0x243a1aec86305d20bac2df840314210c364f8899f04ca0a441478411268a271c0e685ad113a0d744f2830d0bde17f4146972313b21a9c81a84b322a927ce13292e893cb267c50e89cc86bb03f42df8291051e10449a289c710c6100c30085ef0bfa17dc17582e913ca270414d8307139a201c9cf835f115208fc0bb835d2cea45ec04882c71fa2461c3068d6893cb218c174830712570a44146964313ce16fc43184030c0217bc2fe85f7139a4e7c454823f02e205e41bb839d2ce922764f8899f04ca0a441478411268a271c0e685ad0042004c4b680d1113a27944f9892b207927ce43182eb12da03842df8403076227cc4e08a1186be201c4fcc309139927ce2df886308060a44146964313ce0c244e68807273e286c4508a1113f12796009802101a225b44cf828d206a24ae06189d8913b218c4b689f104ca0a441478411268a271c0e682e7051a27d41878a0d138222741899146913b28344e08411101a200c43186b701c216fc148828f268a271c20186010bde17f42fb835f113a05dc1ae9675074645ea44ec8030b7e208c11f8901125622749bc86db076a15fc34687670f7d2116148828f08224d144f945ad93ca10444318307061225b44cf89f113ea4bb435b8803111a4b4c484892b26f216b436d857f13d61a343be884493cb27c4148828f08224d144e6899f13ca28764e189d893d3218c173830e939322a420749ab8b2251ca208c9ab139a27fc4f48411133e272472688a1113222a442d8263058a0b1c50f89c709ae27aca4289e2882326ac4ff89e9139a1fec50e89c713920e0416282c70822228444c8a1f8ede1fec148828d143e2704b218a1b073a279c4fc949b130d287e431829105160a04146828f062645848809147230e0ed47e882d105360af401880a110d12876148828f30d127a64e68291051e27a41f283c903b2267a50dc291051a0e7cc354993932628b4135899093d327a44e64a138e464e4a508c727121d283e01c94ee940b0a441468a04935726ac50689c0935726ac4e4c2910516485a4d5c3a305220094145828f002626acc11816530fe27224d5c9ff07460e94148828f135661fc4dbc9f91126271a4d5c291004a0a2c009816513561c64b6189b71332055c8434a0d85220a341cb837906ee1f5c504c243084928161cd986a937b09ec9894863937a0c0c4314a01ac8615124f9c9c707b6267a4e4c9ff07ba271a431c9bd10c60c14270436185160a344e4435f87620d7c1b092ea93db5e841f849e987b2271a4f2c99f07ae271a4efd6430a8d218e07c86cd10c50ffe1ff89db8eee074c13387fd296923ae475895293ab1bcc18749cfa3ba446c19e918493930ea433282ca9387166c9a549bf85220a2c852833d210926ae148828b2d7a448226bc1e509ad269e40094be934b269ca5c49978a4e4eca4cac3cd079226263438b6492ff0764c3f83cf0e161f54193839719d125f6a75811924f2016c02c927292df34445d185911a112586a8093ba8bff1cc432045fb8ff64fdc20845f587c62eb22f6c0331e351366132826304c22b4a26bc291051e1e241e8410384ca166c0618102885f15f42bb877d0b7510ae4029600885311a42338fee884f09a432e88e0817b185421c4027874e610a011c26f2805007640194c4802b17fc2f685fb0bea27cc05e801d135614fc00a8803085e27a44f2898902f2056ca62401d93aa00543688465003a138cc1a8015141a273c05e89bf12de03847a3957704de190c48386ad074a276c084401d941a615a00ac42f017a17fc2f685fb0bea0054213842b003a008c92284d70cc227b4134802700da1f144e1817713e65004403834d2985009e4f6842b1386008c13485ff0856009c193842f1426213c45294d10852008c1348a13109e2294217840e89af10ac50f8023003a10bc26b897f04ce01dc76088510d5a20ac508983525a2297a26bc307141e273a158d6131ad5008e4f680bd131214f41d48a0f0046279426b801d0856287453782b11349135e2ff842b004e0c9c21794012cb210a6b4e83d51402521c4e440238046277a00ec4d90039008e2178023002a10a426b80d50612273c5068a048c9706eca6b44d9817a14fc4d5842b085e17fc0138015064e05ac26c8a1f14e229a453d899702fe056c4be8b57139e2a0c1d28961214a0c4c51344d9817a14fc4d5842b085e136418489cf141a28745378995087e299c0bf8a0902b6192a509c42f2851283e53d8a0d885e4e8a505c593086910ae05e839f0855282621785ff0bda17ec2fa92b913e525f62178a6914f6056cb1892b8885727b4215830b141225f421784350afe2a02504c42f04da5c542178023002a10a406a8a0594961bccb07442b93da10ac4cb8269085e5c5453d49f79fb6119c7f149db885e109c4dcc46908da46b2215c42b017a0e8439a89b2885726e405e83a1085e10ac0dd8d2d14d126e605e93610742109c21594a90bfe009c214853f146a26e4baa93d1065126e62178427085646a42348fde89d31cb4274442f885e26e42ff85ed0bf617d44f289f3140226d62ca83e3269526961828a0e885f10bc4fb89a5061625ba4d2c0fd136a11944d284e500da26e42ff85ed0bf617d41828a730d5a241ca5c89f2934b276c07e89b508ca26941c080bd09ca198418284dd305e093412282532fae262401185fb05c2) (q (ReplayFast.packedGroup 6 0x1a9a35cc4a30d7257b44c646b9895e3d4c25886b91be9267e029805501bd2666006956a932318243068e84931b171c2e592d7095e12c470549878b3210d23d2c71f0b461e924b6c7f927cd212e396934c8e3b2044504884a8e2b1bc4be445f7972e0d4c85745ef842649aa1d8d00129c90d860f287892bc60f34bf2835f84564f421aec7fb1d750a0635b8a808027004c148828d05020e04184835f06c20ec41ae839113324d0451043b186b20e1c4cf436186be0e04148828b051a198450d89b30596263404b980f037635e46b5846714560e0c50b435f87260e141c7835e8503004c1b0881305010d860098309076227c42f785f70f721df44e6836113b117de18683f309ae0c341e989cd06c24d2c5298585148517be4f8830d07a615fc9af89cc87631bcc0094361861a0f4c4f5858326bd0a063ea880b1459006e8129053067a40ea009c01b00260c344f4841f08320d844bc83ef0bee004c148828b0502279c4df833f06a643fa140c5ef0bfa1a94009915f0036218c148828b05020a344e089c713fe0c4c16887150e3a43fc81d914522fe0a74a58975a86c30c3420c801b00260ec41f58361138d17de148918113820c4c4e343b1861a0fdc1d6896c86c30a4414589c106260ec48c090ff02cb0d4c85240258fee1a44a694021906e53ba00dc1650c0217bc2fe85f7143627ea009c1650c020a442f785fd051a17dc1c0801330d627ea009c013070a2702009c1650036004c4c3401b8c0217bc2fe85f713f5004e186886305ce0c3c20f83810522009400d828b00420a34009836120c6190c16587650376603c6bc846713a526364c883831319267e5108383145d25b6431896d061a0f4c173830f13ea271c8a383e907d6267c4ff8261039e1fdc8b0416582ca0e041c3839305220a344e09341130d059643182e7061a46a40b24da9857a00c4434886f10d649244198a1d903a56841ac8da8940b09bc97149e7861a0084009953e82cb059438d89e2936f12ccbe2975a82cb25b443182e705220a2c8c09117067643041878291004a0a3400989b702ca4d0418683d313ea27044cf87fd062609844e39147143a0fac4ff49b78e860c34148828d07de26dc4ff964326820ddc4c389e7140a1fd40b882671e71457e148828b051e457c879833d22d926ae0e789aaa3a7590c1d549b7861a0fbc1f489b6a39f200c36e51ad81c238ea8d4c419061d46162cd986ea2ef2424abb4da98c9e36a403f517182ee05e432851618eda21744f15147938e135c4f55107a20e0c244fa4a058c0217bc2fe85f70e4e1cb44fd8a051381449e1e993a6a20f27c418683d321ab4e9c4e649198e3224624dbc9ff136e2702836c30907f1418e43189f513e23d1c4b64d9780ce365a81ec0c327713dee0f287892982140c1e64f1b94ee088a76bc27326520882760d121067e4402755c0f700513a6613791f69d2f03340678a569c7709bc9a44e1db0860c3a6d9d53d08913686076802891cb23944924d698efa1eea64fd5750cb657ca5c8c76d0b0a243c48093fa95071f9c3ec876495031664c14484984ce01dc329c8492e3d1946a3197028baf194c2eb86508c6f18dcbc24a7f85760bfa475c8eb09d1005600a8e3a821700540854a7d802a3a6227ec01509f929ee00a97d494f30054bee4795802a1e5253bc0152855195e00a865694eb0054bb14a73802a4d9a538c0152f2d29be00a978294db00549eb4655802a1952535c0152e7129a600a970894cf0054b6d4a63802a3682042c0150109022e00a808a94c300549fa46c7802a1b1a52fc01525c9297600a92c894b7005491f4a57802a48f20c5c015031500a600a80288c0700543014a15a24e40c21aec291051a0d7450a4a558e3e16543d24251849e0942526c26d082d292e35b9876948b0f4cc114a419d1e52f251fc0692ff528de25397cc946b09c495d4a3381ea59f2506c26b141928b670e830c9453201cb724a27828a528a512c6151d55288e30c8db2887f0e64c0041df84e210fa041c1df010503c600a82e710c603c250fc265220d28762c893e09427099464f4a11807e4a2a506c5930b9d27e61f3959093cb0a1c97a47ed8b425cca31cc6390fd927761c68ec088a703dc229489d84c65aa2422c801264910461c9951c861b0c3420889f113b20c244e6934b0b26278a186c845061a227413a85ef0bfa1a9c4ec811f13c922762bf889d082227349a589f0913b0c1c422441193b217f42f789f90da21a9c148828f08224d144e3830d113a09d443186010bee28344f2857f0b5e278c4f588d313ba135421696a6941b047c44e49f993ea0c2c44e49e5844e48cc832492b8bde17f4ae2489d92560f5444e89cc93b709b442086ad25a6229c49f87c7082d24ae148828f08224d144e3489d86122116148828f08224d144e38411061a27a4c2182771eea218c20186010bde17f42fb83a507460e5c4b689f513d627ecb3a89c101c21adc2e089da8047200c0114361812e0d822d6c39527450ec6012801302d90d7e5178a1b14290d769a08990861b21144f885bf133e0994148828f08224d144e381cd0b5a218c201828b051a0c34877910105d60ba41ae89f510060d7c4e08a0d12550d76148828f08224d144e3828b22020ec4431828d21de0ba4175835d138227e42df886308060a441468807273e22a4450823f1426) (ReplayFast.packedGroup 6 0x18de00386368e2b001c38a497d800e25f24cfc0072cb92646003966a9283001cc06456d800e15b244ec0072fbd209600398268fe7001cc10436f800e0dba3f4c0071ced1f6e003936e8f27001c9334775800e56e23a2c0071eb9158600385608dd3001cbfb46bd800e5c9235cc0071acd1a4e0038a6e8c63001cb654623800e5e92302c0072f0d172e003903e8b93001cbd445c7800e37722dec0070c6116de0038eae8a43001cadd451f800e504228bc007291d144600394988287001c0a144ef800e4bfa247c0070d791226003931a88ff001c52f4477800e1ba223ac0072569117e003926885a7001c92f425b800e1fca12bc00704b5092613183e12f3622720cbc3a33085053e00397a5276d04d60038d9708bd049e316886681cf21ac40e9548809b2d942f48296806b2c542088bde800f053c15f8007029e1ae40268035009f0874a2a4035829e2704124804f1d0a38540738763006a26443a1851113fe1ae402685c70c4622d449495ab0e41039e0a780e7009e361409384651c2a2704742851113fe09240a785c9056e393c0cb8d8b0269065e142802f00aa04bc2e385cb105a206446e8817104249c404d8489093639aa09ac249009e38546c2802f00aa119403f4127849210f412b87e92e59013e027814f06a60b1c09a404f9c9600ec124843d04ae053c2e493330c32013c3b1847f09de049c21c88b9106a065a027c0350492392c12b93330c4622e441a88b1103a0b4c6e18467009e053c980874301cd0b4e1248467009e392c01d85c92a4654bc6ce424984ae001c0a785c90b960b4c28f936308ea11dc2478035026a13bc02783532666252c2368249115e22c40ca9249103a5684a91841906b2539a169c9c11d0a27fc73285171c2a11d423b8511025e00d46c28991133e00bc2908285102e026c02782852492219c40b8d8914120b4c1738e7f2912394a28fce2d06a63cf2277cdc306a635fa124c031295e4b6c2ab40df89665c6a003c24901be3a1478f834d0a3e3b7c725813d029e1ae402681bd29da4c7c7088763000d037e06f84ef058e053a2abc0311c6513be28f8ec90492397c1a98e29027a1ae4026800729da37a206fc2490d7201341a783511c2a037c0038dcf04361dd206fc249069e0d440a780df0b92274c4fd425789ce57e44e04249857e053e06f8f05029e3b8c1a783510f25053e06f8f050aae396c1a98e270fd2147c762825704920df4a3083ad029d092615d8248829f037c2db8ea70a3e3b1478285571cb60d4c713813d0b8e1724afa8eef0d72013427794ed1dfe053c6f145b781be3c142ab8e5b06a6389c28f8ec504ae1fa41db94611f020df42fc89448aaf0b0c124c0df0b8e172428f8ec52bea3bbc78286fb0b9600d402786090aae16dc2de8e5b04920a5c2888de30c0a3a9c14386931dfe57ac775867710ce22bc759469381be3c1402785c70b92147c76295f51dde1bec28588af12a118161db924507e6003c18082dc8b7b16dc06f8f050b8e1ae4412804c8b6f037c782851f1d8a1ae402685b71cb60d4c7138007027a53b46f145b781be171c2e4851f1d8a57d47778f050a1a1ae402687b71dfe155c01a804f0df60a5c6f18951115e142c75383b7248a003c00895d08aaf1fa43ed876501be3c1428f8ec50d7201342db87b70c421ae402687b71dfe1e342f480350c12013c2e385c92bea3bbc37d82490a221814288812f0c12013c37d8d650b7a171c2e584991dd619ac2529277115e22cc46e88671246250451c89a9149e291c34985570e8a61c2302c6b9009a1edc77f85c70b96087c6f18499096625447758a3d0c0a22ba2dbc7e90fb61d9406f85c70b92147c76295f51dde1ae402689d90492187c77f85b703d2087c6f18d8b25e116de2e386b90b6e01324ecc0df1e0a1ae402685c71cb620961a995f11c4d147e06f851f06720cd44ec47939cb60b0c124451f8a3e1e4c06f833f1e091e4e28f814d0622209228fc31101be147c3c98e27104b0afc412479381be1e4c51589e91cb528ae35c804d0f26087415f8774942f00349f849d99e0a0afc7424793867a1ae4026821d01be5154782477581be274c0b4451f81be3b8c50b82bf1cbd053e286887c824f370c2348f3c81bf1dd41618775006a147c124834b0f26123c09380df08ce188c45c883505660e04515814f1b851e4e3ba824906620d2c28f80350b92171c76f95f526660b046e188cb12951dd635c804d0b8e27643c98e85068a1dd23c9c9d906920d0478f86b90f2601324ecc9d91d0a0d2c70a49d9868e0d24725414f805e01fc0a789d894573c14725819d1b8528861c28c8c942f285c78f83351dbd285e19e834f1d9111fe23f81c3142d27062e385c9104a57d44e08e36942f17243b1854888eb17242e584752fd127fe37d86fd13fe39c2504c66b0cda39acb118e5293ff584472b49fb8ec615124facc3d0b0a30d2189c5950b02312a11ac72d07060c4c11a841293d70e2464b49e9a816187428f49e786120fca4e9c9d31c29276602980de93a706f472d46b98d7230944e98581183d274e35c85c7184527360bc94c4938f09ac1c992e28b0f161c6958d230b222eaa2c3c587175a16145d445878b0e167469249c19ed60d4c7384825904a392c70a833d1c4120964128edf06763a124dfc9bf0b2e34624dfcba90b022e9a4c6c5f90bd6))) (q (ReplayFast.packedGroup 6 0x30342cc8bfca95b30945fe8c2b2c6e2dda61ac3f9186a0fcaa55c5650b61528e1f08b74a9371dfc9a454998efa096aa47d3a3189d52169d18b12a8cb5954628546390021fec62b545d98360f945ba545587c60f845c35443984a4e9c5fe49ed93da0fe2a20c15b180150be605934b189d50ae5fd8c49a74e3052244c315091109266058b8518760924624542997f65056a008c1488eb17c42fc874108e95046103811aa80718dc935537198562ff46129371183d4bf697e89aca7ef15a42d853f5acca58622c5c58b18894fc6612934b17f94f9e53c8576a7c3092c05b8a5a8de31a8434f86f10dda3b229eec3cf03ba36141e553db8f12597a9ebc40914b600a412b814506fd4f3e00f95c29b8716745cf4baf864e3862513ca271b852eae66393a71a3526fe18e8d231a3616345d5431d975e26fa09bc13706394efe01e900a8e771cec32044558e7611524b7c40704ad16164b785852dbe2e92439c62b10e656829dbc60d1c414e9601f8f64a72f07942d95393843e4e5a9bac6110a261e64bab46878d0e0b7a9b9c73f0a894dbebb5981ca0ab12cc82a4e27800e389c12b536d9cd6485430253679fe211b48ef5363997e4e9c68052a18b6635a42dd528ba34a12cc82243bda51610241df83bd25414a2e20482df0e8a1a1c9454a3d8812064451e9280a6c333e49a58cbca6bb01ac53b534d85be0b742f896b4a693202c3dd53458d3e1a8452e9204a67332f49d18cf8953f099c54f53378e7a4f22429c17710a652b2999c1cd143d4cc60589414a64b0edc19285f91a751a2e3458602a63f091c12a81c4a637186c353530fa4f6095a577c15b02ba2bba97fc6150c32184489f478787a21e0c3c352f78156134297ac61d28154bc64849846a5d735e40ff942f25b735e423481fea15f345423f41158fbe4b6a042c10d022a010404280cd215d3cf679e8744a5d3385492552e58c6a1d9439a82ac877f1a1c1df52db8d161cf296bc1411b094b263c4957ea57716c483250018426400295cc1dd04ae05041e84e53802e394a95ac52d0a914a8612b928b86da096a93ec2070c62264493cc00d01a90efe1df82dea4eb188c9884bb385ba0b7c00785e924892d6e5d9980b16b5274e40889d2a4e74ecca4f526b800e1182934c01f01f5499e006801724fa4912930c2750445497e3d7877d2ed6419291fc4890b9548f62bc906490cb2194193522b8092490c73f50db8f5e436a902c73d04b548063ef83bb06f547fe88b90ff067e42127cbcf9708da5c628fcc8090b9147de66c8cc70b06336a4fdc51513f547ce4fd8519266d28865108b4091ef23dc39d8602a3df1ca41c39554a3b726c42a5445588aa19028bfc26b2c3d3a661378e990f963c5a653cca700fd45860239288a2bf09ac54743b18e960ec23c3c7870c05451e2a18809242941c6287851920e14516311910382864c4280bd01f0a1a405a86dc7b504b5407625390daa02b40742529014a1c7085c13f50d18a2a14648df4faf8a2642ea7d5cfab1f5e11a48684fab88da119c7d5473d8e7a1ce430150df85ce218c20582db077a42be52b8256a0c714b49b14b278e522c9a81fc5f906554006ab180d5032618c27fbc68504b53fa69b994949f9b1dfc7824d0d8ffa1ffc6864fc9803e154a7b5c1ff08da35aa729c01f0325145e28b820f0406394a7aec3bd07e13d4e1de80b10aa53cf61de82569e3f1eb43d9825a9e3b1dd41d58f058eb61d8412d4effaf3a117c33d86a49c5b38b482c4dc39b86095a0dac06703693bbe13982209dd736642368f149dc7576423684671fed26b677189ad1f913b8e23384691f993b7e35587790c053b2653887649c9f06bc0dc8256885310a47274ec7ae86413a762c64114b93b06983832906ed3abe054899505b938a628991e08d4b38a43524ea7814e59ca742c5271cff10bc2d94e7790121eea738c24d048a0892735c7df0faa1d92732c2150412095a72fc5310c7a0dd40c98e5b8a7e1d0272bc5b7256616c2729c19304ad393e8e4846d1fd1392e13988e29c6f469c1a990b29c5b11b47ca4e2994e211fa713c52f08b93886029862b2aa138560d881bf04ad38461a5912094e718c406a46bf89120ab223bc80f0efe1a84538825b08ee1afc5394e0b94ee095a6fac13d0051046e08d810f04ad2a46548815b02ba2a1a548ca9102ae2a726f4cde9205e181c8164de98c1a184c83c4de394ba1ee26eec6bb28cd373e0c585369b8705040c94d97806e60226c5c66b0ab107f633581fc9b0b147c19345718ae209426bfca7b0af5359e95186df2be935960f080288b0b16742c28ba0972f07840ee8028836b14d4a2141ab808a06ac0da8631172e034c10084ee9a4b02cc24f401583b6005268cd46528e1325e12293da989710240c2825683c7007c0f192750af930d613a8510975b612c7609086975312543c297d909a12e9e0ad838f100e0f84af04b97802618c40228a6101a529be12d80071b35297e30c962694a703c417f4a4f85e25f92523c4c326c5265e2378996948701940308256947b0f0412b4a39a68257cc2814a2f8c2a4db2516c01f02d528ae2e38a098402095a4ffcf1d067a3b1a4fdc9fb0a12144c87149fba1be439a4f4c77f07d61ef24ecc0b104ad274e39a910293831dbc1ef97ee935309dc0ec83e9044115e624e849b0d0a15e2003c0071b2d) (q (ReplayFast.packedGroup 6 0x34b4b9e5541a92e578cbb54d19ac1e120436897a906163464aa09713265a4e8c3ff8bff155237745de5541a60e578ca5c4d19ac1e120436897a928ca550468c536fabc64dbc1e7537589a63bc434e8309236a5474b0751b58612589a8a6d5f30a89346636897a928ca10d45b98bff181a34645de51418092581a852c33906a24292778c663061246d4be482cb008e0c2c06a80ab01ae08648b093f32dea0f4c23286d1236245048a6866d1de218c42a2852b13f62eaa778cef126ea3c028dac309236a5f26be48544afab241c51457cdb0a252dcb5157c9abe62d128dad7c90a8946c68da84af236145ae3ef8640a28345acbe69140a29b47048a697cdadbe3d92be4c6630596011c1848305061657cc37b86e701ae558c06a80a701565f24b1396fd2f9a5f54961889d02d634b4bb857d5814e5f2495357cd9df6129477451b5a37a128c8da57c9880e36144ca514ba3463f648a580331ec95e1e13f9786af8b47148b68fe72c02414abd4cfd9234a4114b009164952b098454a57a584de0994543579b808e5f02bcbd7e5175d5e1e31897ceaf0b5b948845783adfa011c94556fdadfa5f04945577d849a01aa986d30d0c995ce6257911081a718c406956e5adca5b7c21c88b1103a1934315973920655d8e7f383531f4d3f0e31184fe9f6b3f0c1a483331f693f0e7eb832f1f855d5e26380fa8d2b184434a8438aeab01dc4d25743803216cc93a842ea9e353c491041e78032079ab9cc4b3229914ce2999102ae67047c9f9463b8cb618eab92d235064d204e13d881308493a5e10c830d1d2d5c8e3368558aa4b2024a9257198c6649aaaa8c6cd0f8603e4bbe4da7aaa2095a31dd5f308b6369c31d837cae2b572cb4582feae23182c46592d8ae0b1b34b82527988c2005c93c57098e661182b82c0f905fd49e6185927908c15bae12d86370e81079e00b81e714855b96305861123815b7e019803d1f4d5b6e08f84e49a1759e4685813b0272046c9e140d98152036251dc05514755b2e17a96c4ad871ab441556bf8d6e4e3ab5ecfe10f323f92b5ac145079d38de71b910cad5348d419456a7a13a035cb4ec81119d1427613e88110849408681081f120fd41f683e8d0090a3222c4285049a13a412419d835322c55a569d18c08a0fb10d465f46c78d8e0bfa820c17719353b1668a8ec4a05f41f4820902e8fdb1fb45d8537194f252e293fcc8d19ce338c4758cb2975b2fa4615927f26e12bde0ae815b15ed2e3e1b483b904ad29165228bac8beb17d466783e7171d17d61f085f4ad1b30f460083e516f55a1e40187f71a95118e3668462ad0b154c17f561984965862b3ec2170416095a140c26b050159ee109820704ad59d6204923528d104563f38114ab873cbc2a2559186525a8435c5235828256428f9c2d302d527ee4fd91f2a1fb1fac3ee8764a1e344b41a39014a09343c487e501dab86262e91a898b0946412280ad01509664072b39c6fd0a1512663408498acdb56e4a54566b9bf617e4b8255518ae255424b7c145028225bc19256698d02127aa4cc8090ec94b7607e92dc96932d240ab8b9e9fef2034a4c46818d023fda0d2c1570349599634086851e0959762b18500acab102439a8940ac6f2024764545da8ba2fea9d0c4c327423ddab18c8090f7948162049204aa870f04aa1832aac531514940980329512e962cb859517494efe01c93be85cb07641725485a90a2c1ab13cc2916162ff42d68c24ac47250435349e58dfa2792221c60b088610e2814d0290946129c8155029a05212c4894561f985630945bb85d317d1586612182209cbf019472f56178b4659a23d2c3e70f4925f623d897c94ab1fe452a540f84d6503ab00c4b32c014d4e13493528f2b0c343ca469384e61a4a2d2c59b0b494b5e12a92d6ac27184c0af4a7f8d9a29fa7b8c0391ee152f638594bc97531b145d453bd83124ef24f4c80d13d14cf63ff933c8e3b0e6c38e54af807e52ba520d5ef148128ce0c18a3281071e040414089811e022404a801300515846350869f0616004c30144898532122296ac27325a921761f3885cac0319b4c305531880254c29a9c6b72c2d028614380a096ab09a45aa4129880204a24bfc3e912fd0dbe204836e87bb0f749a955f9984a4e8c5fe55f5869a0d3c86055f194ee51eaa39c1cd28e557b61a783392209579e667859d171d5786a9087f919e157661bd969314b556ee40b88af087156e638695fb254529b6b498a6c99070e441c38c828d2b4a1c34a4a21944256ae1c783831655324e5a38385192527ae4f58b4eab3b0e2464e51b1894a46c2ac8c14504ad55fe77d84b31bbd55ee186808a8bc7007c0f085e2aad712cc7f245a58b4216946a551c78f8235a66b485b29ff7471c7f64b3784d62cda53aca7526913e667fd8f99094a3e7a7fdc4b3094e3fea172c0b105c9471e8ec911b1b92471aaa8c143113955069d18b9b8b32166c5cd553f9e86387a9b5c7f926d64deaa9ecbfb072230625e9cc1917f60e2c5e9552f8e362b52a8ed657162e0e3c60541219626313c1ca8c06822304840888256a9472feca51942891ef23dc12d5501ac9e3112a2ad4552d0a30323d1c3e30f45539e5ba8c1b182a58dc5fd47bf90161efaa32d465180d53963e28fab29a30d3421454c3982a4e8c5fd54bd87760c92a5cc0b3093552d69fa8c36a963) (ReplayFast.packedGroup 6 0x2b1413785cf120e1ab4a5b985127fe31dc63a92ab18c14c362f9965ea4630c2c00985071472086c98c86f50596011c52b80ab03024c7c1398209192e238c10f83092dfa1bdc37385b124ea4f44ad987812f065dc26b4c16102c6081469cc0f11c9d28e63798a389543093412c9402947328e42329709154131ce7cb874928852a86bff8aa0972b2ef49ea8bfe95431bd4185830914721194be88ec713722a845738ddd30152a8637a8a3906162a8437389b92fa23b1c18484650da22b9c6ee941d229616dcb934ae78afe13742619231261928e6c1695f30a821bcc1848aa11ad25f246b483d30dea0c141658aa109a6141c18498292fa20c2c2bf87af0b6660b49a093bb0e7228e493d857d07e212049de8def2eea0974be2874915ce4d2c5548b7318025a0ca174ae787a62e545738c73020e4f0442087c71002234425f8d38972b2e5466d815d202d60b61849413305135a655087c11542202c6b447498e9260aac14d7d10dea141c0ca830b0da20c2481986f3305237742bf91b53056282cb9e582995420c24379930d0afe26fc3be929ea61b2ff421a8c24a067413c7c990330c1600cc828c0530c564c32550c6f315411aae82886aa95432a84be886f506160c24c169829305646d4a2a93a6b0572adc0618b80b05311947cb84dd28c7130cc2f536fafca617a550c30b06120c145508cfb28ba2efc5558bfb28c63aea550c3f9305a1bd416597d10a0e0c2c00985bb20ca134c23784812fca60a49b7982b28ca2a84996964b1202241c46886ad2f9a030c5bc94c916d960b66158b77184a4f4c5fe582b8b76415ac14c24b049a4ca409d80b300d601240144aa195422aa2a56d7d10b76377418494acb04f578c9535241a482592ac12c25724ea02bc2bc46638cc6089a573c39115cd46268c4834b0666429a8c4d0cf06624622c11c0ad1c9d60866038c4f07162f72c0ec4950b65606652e87ba826b001c12b813501e600a2422c84516dd1cf639e93bab01f09b43d1580198522ab46108bfd12ae307abffc30928255fbe5ec8c3b07163002bebca5726315f3e9d38c83990633324ecc0ad13b15f16614839117f95e1eab49212af0b598479e5709abe61502b33c1af278718c49e15595a5925f949e850518c3e0b2a67dd649181d32f677184b31f2d126620394c1093131ae22d845d0be256524fbc4b1306126e64dc89f695b30c2c65e8c6b15b233ec4009050a6bb140c696456d8a5215b2331d22926b9141e28397ef2cce198a378c7350ec9141e37883090a0e0f4cad5c52325772f441c28b068a474e9cad545078cc6141c39a880f2fde1d92283c6f32fde198cbee86632fde1bc4c008309060a141c40792150eca43f4735872323b61b9c40784d32f0e4aec9ee8a21254e4e9c2918c0ca5772eccbf28361257546f639897088a0f203c1858297008e17a42f5921521fa39ac5b291bd292e558c06a80a70156394cb2f86310a0e083410a89fb2ee225a4bc346f1afde198c37896678e6a4f864078764a1c74afc8d84ccf950616da378d7ef0cc6203c1858013199e600487186e51482187c3789245060a0c241fc83f3001e00440ec94891b0a5ffc76450e3999e60041e997ef0cc6203c18597d727c2583c6ee937721c60c1418497e5242a1d9487e8e6b0e5e5d5cb3385af04165ee48ed825709a6394c24d5667afde37742bf830b15f65f3c6ee857f0da20c2c23297c52cce5e12babd7e507e638645d785e300325d5c91a580d898e095a871c41d21c55f5ebeb8cceb0170f4ca215783a62234b2667d7ef0cc6333c37997dc999f1bccc008ccf2fde198c407830b2f060c2418293e11bba4a9c1b085b0a7c3035cab1804701aa485487e80170156064c9f091b09d87396419a8ec2999f5fbc331830b0026333cc04c6f12fb9333e18486d12fde452c66783e317f96006bf782caafbb39ac9a4445188a2115c2a157cfa8523b1cb33d7dd2369400606b80d5002e400299dc26700ee038499d9666aed74ceca4a4e179c2e2a22291c30b2ff65fdc5ed8e172cce4e9c4828901120e2ffc5de8c0311da234435680e30a465324bb5985109ce1204ad991b4af0f2c2c5fe838917a927ae4f58cc89a5730349d18c50999f333c9d18d2aa37b5e1c72997ce8f3b1e7c8e2879d23795a8e96896a302115fee58993a7160d5fde1c78c069c2f385c5545677acee2c22b7ec30b0da25bf48a5d1a31fb211b48a550d18d024afa0c7c18f21a15fbe3308662afbf09bc9fd57d9abe6150a97bc0a525ed5bb65818387162d434607b96ec9f5f43447d790c0aad755ac7c946638cc6152ab72caa927462ada9f0c2150c614ea637a82caa6eb4a1c21b5051949a4ea474a46638de6198a778c25327c134668df90bb067e45f23a4d3a72369198e33183092a39198e9ba83092fb234647788663060a1d246eecddd096212cc8de4ddda0a212bc82647498da211943a4821d22125b94be297850a3212cc85f47498da20c2c2bf960f0902134c232910907a62becbe2942f0e925f745de8aa917fe377460357dd881e4e9c4548ab7207a2e02bc2d7850a324042beccd192faf0f4c1849442af934a7cbd4c77f07e13466184951d1a315dae5ff8bbd1d3630128dacb7301862aa268cc309236a4dd437b84d31de21194b0783051a325ea4961976b26915ea6b078d192a821b4495397a8adeb)))) (q (q (ReplayFast.packedGroup 6 0x264211ad3750d2d04eeb76838507262f8209acc2907262c2a07bc30b002604d44078235027603dc350869f1d9111de19683411ca903de1848235026a04ec40780f70f2e141c29e853f21fa1d9473597dd266a0f4c1f8820b043a09cca018c75285504ee37980f713ce04ea0dac203265104ee09a8235101e1d9439880f70a0e39ac23b82730a7e14f4afe8585027631840da927915424c649168ae7a0ca2eb22c2c1350a0e57f429f976d285511de09a850701ee0fdcafe8235101e14fcbe88c2102763184c2f961e82774a9c21440f7880e08d409a880f0a0e58d418580130b0a03dc23b906d12f20b2caf7861f26323b2473581810bf219fc5d740f78b0a0f4c2838135046a14fc29e9635061603dc54183ed07d616dc3bf93350e5e4fcc165830502764ca45738c73285504ee20381b9281601246f78c910bd21f6c09d966107a103de2c28507026a08d429f853d080e203cb1a830b00260c2418283f904e607643b28a831cd61cbca01975709ba134464b80f301ee298263acfab069628e2355d2030a3214348704585880e04d418580130b0a1aac23bc69f08ed1aae2c281350a0e08d4203880f2c6a2a0c73593dd0cfe1aaa2c2c135046a5f742838135046a58d418582cb060a0d842d8858504e64c1402391611cd6472a2c2c507026a08d4b1a830506c216c416595fd0a7e14f42038797101e0c2c06b86e70eca39ac39893dd26de499c2fa858508c210a22c2d76d0b0a3fb48a8971123b1318687e84c326d93086a2e942a95cf203c3b2873121fa4db423084c32e8528e68f58ff88f2f1bcc3cb457d94f615f23cbc135101e141cb1a823506124ea4182879714720124a0581b9035e43f43b28e6b0bd217ac3ed8c912f0a09341e88e1907e22b7610e93349473141c09a82350a7a14fc1848a39101e4ca498f8add04e64c6411181810afe1b9c93a87651a5a06d44dc907c95bb141c09a82350a7e0c2451c880f06162b744dc8ec7295a1d94573933495bb141c09a82350a7e28e40ca830b0da233ec81947978da228e411a8add0a0e04d429f83050612203cb1a830b184214f473597dd037206bc3cb976d13722a8428892a6984308d43688a3915ba141c09a853f060a0c24b1a830b1dae14f4bee8797a9ce5194ad48ec72746300c5de8b7317a22aa4606840301c216740f5817f0f2e495a56ed28b229528e651c82352752011c09a8507061643f40dc81af14e528e611a93a9008e04d440785072c6a0c2c18497d126324a2451c821f0eca2a0c735933525ae386251cc30b00264ea402385072fa24c6452b80ab030208d409a853d264649142f58e6b2fba4c44b8642358cc204d611a81350dea41c209ac235026a141c51c827326522b74bc48ed695bb31d411aca39026a610c28386f5046a05843cf8add059630846f79335253e0f4c10193bb0fca1df472797b920ca320c9d398209843141c09a880b15ba1eec3ef93bb2ffd2b7651c8135046a1e7cc218d19026a1f0451c813510164b0c28382350f3e610c10287bb0fca393cbdc960f2bf11e7e10d82190f8108d609a8a393086141c1399329192e4c7cbba88e3046a088c2bf85af0d7a5ffcb7a423598ee0c2c009850714724c640c0931f04e64ca464b88e32eea04d4c2193a9008e0a5c8b08a570bd6508405597830f3e0f4c10f929f23621d9c6638cb7192a345c68e8add04da200411a479f947204d4c2186f52ee25bf224ccbd518422fa44758c22826b1bd46309071093211942a081352be65ffa09ac309147231843cf81351a3308746ee95f8826b1bd424c850718c206bc4dc83091472058c0b0846504e60c2c00982cb2dfa502c2f392a7080e076409a479f8dea1264ad483091472141c630816302c2086c95496fd0f3e34aa63bc507147209ccbba97fe98c3141c51c849908ca2b66139972889331bcc63b8499061254f224ccc771472141c56c816302c23184139830b002614ec2698d19061247dc1e9820307e6101c24c93bb030a1f5c3f3982524634194a214499880e1bd4c1082cb248a1bdc37385e70bd649d43a0849920ca5f3a8fbc273246e089c9148a7708de01aa68ccad918ee28e4283827302c60c2c10080d5014a312cbff4c779472141c56c816318c21bd40ca830b18ee3774be091b098ef347c8e291c3229e3f9c303803300a64bea56ccc6115b2141c51c931904e64ca499183d303024c7c64b88e32eea0c24c1093a70dee1b9c63b927513f52b6618580130a0e28e498c827318c24ca411180b90dea346418482cb008e295c18280ab23622b6268cc50714724c641398c612652088c0c0931f192e238cbba932309a60c241f986f70dce49d496b847513f6530468c92c723ee46c49d18d1aa0e357bc1654c618de6318269fd6fb1a7d31d637a8e8f0595318618486f50a0e0b2c63a8c61281617a42f581af1472081410e850702c209cc2d894132682312ca3694830651318637386f718c20c141848507147209cc9948c97263e4c6476b977511c606041f992d724ea56542d85017a0e2405a63bcc87070e337a63ac3090afe141c51c82730dee1b9c63a821d0416325c98f931911c6060493a96f498eb141c37a8c61060a0b2c1848a3904e63b5c0b1820528165bf42f485b1304e0b7cb308c4b06c131861848507147209cc10d977524625ca410f80b9060a15fc18584d33042) (q (ReplayFast.packedGroup 6 0x3dd609e8c9120e20c8a778cef106f53b065b98b81170628d454c4e1981862ac26b4c67f2bba4fe2429ccef10a65212677cbd127462f724ffc30f056e554229ac53504ad0bf6ab180d728420caa06ac3a31379023e06a95ef131a1aa40478097037a26f490b8c9108f20bf2047c0d5011e05a206ac0d5012e26344ff83a3073a070418782bf0816291427080f92e4927fe71b8c970c3e1a9cb45867d239526be33f93f92cc25c94aee457d84d65e921ffc327064a051498340d58d5203544068405011e544c4c68013135e187c92286a72b962974008867d12821ef41ff82bf0e82004c30f9313048216cc294857c935f03544c686a9148a38dc1cb8327064a007c0a293070cfe465244bcc3717b2225c61d43ff872e4c4c1208243055e3b0206ac0d50c3e572c18782af20650bf6165816f85460c3a06ac08f148a38dc91183ab1c6e29141b4898d0d5209fc06a816f0cfe0bf47e4832885fb102417e416f948a26343548c7713f60ffc1949771028a05bc92b43ff8d5226bc983824d2edd03561b58369081216cc3d887f3243e035463b95e306525aa400f8145085e133c24e42fd8efe0f04a41825681ab102406a96212d51035617e9660811f263435483ff1d1e023c02297c12512593ca108cef032e3e0402280d5014a083410d80b923ba273c0d68bf1145627fc6e24cef87fe023c5f0c0452ac605aa047c3ff2ac63a3c4c68be1011d32561ce977497c3291471b839d064d023e1ff8e8f148a0ffcab18e8f131a1aa4346832706525084a4595cb251223fc17983010c36023c165838106d233bc28843ff87fe2f840b0816304e626343548013032e0c3c0788c5d290e325491b89af044e1a4c0eb82a52d0932561ff8be1081635a262ecf81192206144124be1a2a20ffcb0c88251dde075c2a982730d52065cbb49033061d0ffe3548e1904ee610c1cb83011eea0ffa5ced11918ba40a21ffc6a904ee0ffc91489af044e319c8e543ff8d5226345ce98431922521c1c095ef029a1a342bf8a2d1d9a2f8464a8bc9188a2fcc55b8c4d16262f7407086b70b820ffa64ac7ff0b9a241c4988c951782534c6134c95a232317464a871b1872534c5e24be197c22c5ca238c4e9c330c3c5ce86a9131a1a34955838107560adc97d923711ea0dfc70c8cef84ba5b94b138cef265e301c6048c012bbe1f3c9c7532fa74630dc626871b27221f3cabc4cef99de302c51a8c4ea5f7102c97d90e101f2138297dc3ab25970da48e952ab861e2e74af7898d0d524aac91b88f527164b0e6489216a5572e7435485af145a3b342a284e1089e1f0a945c2a32be52e768a88b9d0c3e1aa415f82af30865c541874b9da51638dc1d582b7058a58640258b9d08a61382945d28b072e10243548229061e0adc81982f50fe60dac8e9528b8d52610c18782a3229947761398013242e38dc7c0813d1922058c0ec8c4b22373aac2704d59ae36445a677cd59274633ba7ffd11b0692477271bce371c233ffc9458e11210d4a2e1a28343212138de71b9227abea445c1a8908498e71f5c63950cfa44e46827ffc34706820d248674ffd9ffe3ff293fcfe70a1a3f7a93cc2ad059532e62fa8cb8a3134624b6b52698092171a933d2350645495e864911b06a64772916c1d7016d487e204836b1281480ea4b96a4a3ef49fc66d4da79f223e3c1a98fa099ff61148734cf7a4f6088a67ac20f040613ba638c52b0a52369a637c407064531761a7833530d905be0b7831c934f03844d3441b8836205262cc3531f552e8662c8c5d18e223ac637435f86be0c92031c06301f52e7e3e69388973b09dc3ca458f8ffa1b6a2c6c7ff0e9d16262c48b9d19ea163467b45898b1233fc2c78b9e8b1316242d08ba0a3e34a642e3926902d92ed61ac83aa942f00cc01e8fa28fdb438450b431d863a2ed43f64b9b9736579a8f5ca2325d5474e8e98544a3974b2c2705183a65e53ba8a8c24d048a0882890c24b07720dfa88cd119243e129c890833d23051b3e367825a9d5703cc755514b92825d1412d49af8fb226ba6a9d2350ac123d63eb88f4995307c48464ca3994632a43968d528e774d94af5445788ae1cea27fc4ff26224f3cb19513394720d3c3e251319a866032041c083064544be4ff8e5ca24347c482e493d817a185449e50e18422081412b507d9f5a1aacad09096945b003c516495fa12e1aac7d6895f21151b3e24486ce8bf733646318caf11a633421ecc3d90bf5325664a90309bef37dc2868e0ca0e31c2ca4b4d1f84ae0f14b544cb99a3e32e268ec1f120e532e6b8d9120967b347459e4b618646267c1929235099a5a825aec623262d2cf6898913892ab25548ee49bfaeee33841ea8cb88fdb0c743f689be8797578cae683cb07921c24afd4b3396422cc459f88eb16792cae5958b61166623ac5ae4bb5937e16242d08bb4a0db076c2bb5033ae0a13827fcc77f133d395691b8e1906fd31de63b95cc9c3308a49828f809a4b11b4b8d4c77abc64a8a4e7cc77139d34762898509226521862018860820b030c0824d19a026129c8624d17894e437265bc67d1a853256253912e990708ac5224c77abda44e419a919698e71f7c3f387eb11ed319e33e8d2492df25bc1934c61a73a4e0a610c4a7096647ea5d7d46d2b652a8634292c693cf298498c479798ce0e4c58d4585841a29ca283c2150412) (ReplayFast.packedGroup 6 0x14f4185929929b6186c26d92bd2d161342333c2490d4a57bc33349db986e4e9c6004667878a01ec16582490d4a0c0c94c92e5101250f21e2c24906160f14a89979c878b092435295ef04f209242a0807b0d4a06bc181830702260b2c14c831504ae0a6418a830b25320f1490b86670e7e276ca26898d0d523e043f98b8dabc60c747ff49dbacda4a021e2c299062a0fe41f883b90f661eb494086be84931a940d78303060e044c03d8249078a0b0c15d865f0cb21d74b1a89da93e343544f849db93b60c34c0c945526de0d842da905693b709e41fc83f10efe1ee4203939704ad0f16124853d0d4a0c0c183811300f609e487e92990b8e012416592e5276620241fc9455085250aa124c6a506060c1c03d8541078a0b0c15d95f306165ec449985412532304c64883d307e24b244ed94130d164e84a97824893b70fc420383f907a60c2c931852d2e8a130c86d9230878b01ec3528303060e044c1e2468b97a6530a1e2c541061652440d7827913b62e341658299062a095c3108c1325021cfc15595b92e5a5fc4a268c8306420f143454c839fa631ceb07905b068244b2609d2990cce485a5c6c2790092171c3ee87e50f7651542dd905693b715040a683d307e2101c3ed8257009207941dc82cb2502545460946a580f609e40e281832e524c7c994977506060c1c089830b13b650bc53486a50c361d5c3ae96228d4b0c345418b8d059617fc30f86a50cfa527a5c6d2e52a4a172a534c27906162e4c4f649db80f609e4b948303060e044c18589db14d20b0c71b4a6984f25ca498f93292eea39ac73b83cf28aa499c8c449dba63e4ca40e2977513da0fe4148896f101217e42f5851f19fe3b2426282c3009629a229bd065175510b6639853680f70adc18181bd036609e4bb982bf07520e8c1ce830b022601ec4ed857f0b66320c1b0830d037a012c0d9838104f20c2c216846f01da29e412b8e1f22be3f4c677973d2e265b3c996442d861a150426d818f14f2095c70f915f171a5dc42169726a2bf3c6477580df1cb9276e03d82bf04f2044c1d1839d0616276a641c98d12de29124edc1b3037a0e045228c8313b62e4e4c6896e93b7276c3e0915e80f7044c1d183f1080e1dd40f285b300f507765118f6b288d01ee1d183f10226101c3ba81e503ba0e74b6381e104f206cc181918b07a60afc0de977300960adc1d48381032a03f418e8b9308ca11bc0768029125601ea67fd23528112e4e18593a119fe2e4c6b594a3049219246264cff84921c6c67f4b93a7462e4aa56c21f2cf630d43ee87e50f7132b6b5593d6971b5c4c9d18cad17194a1e1e09266a4ef183c34d928724ed52365ba83e117f5520e25795829a6b55f469a5447aafa07fa333cc910bd6502c333542f8616544ca935057a0ae510aa06d3a316e55026b9296a118dd49e6a09960f1fa5464ebf282e12d9617c4a9384d09a1b26e43e283491471304e6099413137115ae2b594b897cb2f941ed8b7298272dd460c8c1518263434c0a518b87e2101c79e5135a0b610c41a7912ca25355f46cc5123a7660bfcb8296dca0b7415482d5105a20a41e42579072a20b12cc2589206a1f31e6c77146678be617ac3339278a07f0edc81f964c9f7718343048607227d27964f2913480f734d47dd9123226a00b43148055255a01ec88290f9226e44e4b39882c8aeb530498182e30f0a15d24f2cd35224618a4956910521f244e44f29128a26b44d4904833d2325448e8c59123067a479a92bc6492811276e3e091e313b6495a8f1d2df23c54db63f287ba9b0b095c91a936c8f1f1b4c3c741df83be3612569c1df281a099c5694ac38e522b0a54ac25f1529437e17990dea81b077c6c28b40a7ff2f4421a8bdc964f1c9c593486184ce21829e7d401296145ae3dd916b3031435e87484b32035426684c84b320193f3625784a521ad2f566148c25161610445ea49ff81ae0854539473b89fe1cea380c6f30e0212ec1d2830f29c211bc27086cd1f9a27fa7a9c87105291c0637993cf011e1c04237830f29c20adc4ff970501f20edc7a9877523a5457ebb8968d24522092641cc8313f53016c0b8c4e91d7300c5e88c0511d62f924abc9571aa13616137915e98df31bc6c253dda7ea167c6284919987630cc6008c3d123230da44bc897161d161606b80450b09475e28491d6a7b71b3427053cf8832023a074c0e101d22aba9dec0a501f54ea63db808ea7433004a008c369fa75c9ca214fbd8096368c111977d1e3534d67de9003067a3f4a5cdc5bf0b86171469a4a7b89120ab24edd401173519064ed8e948b0f096c3208a7a82d7273c5ce8586827305aca6c8138a19f05a44fd4fffa19e3ffc1a2834122714dd69b792c3242e101c28f4da98c1a36a292fc40924bd4dbea468e369d871a74aa0447788ee3b0a9b6c0b12a854d9623993a08d930fa4a0644578d92115a7fbc4051fed4d161f595a294ff03e453f4df5852237d25c8c5c1172126de30989b6a4bf202c9a24d338f5a497a515c04514551ace0f293da8d631ac4359886697c72f8c58c4b5396a634c42d68d32a5874b0c71b532f8b3a30da97dd6bf307a2f0a955d695189948de5de93a31791488e53b8226854f0a9c17f521fa716094ca4951dd88f65caa5f1cc5717c610446285195856e5c141875033ad96096a7e4c3272d6a0c9209cc1390a6d))) (q (ReplayFast.packedGroup 6 0x390200ac091002902060b08248802b047c00a81af037a01ec0b1808104f20c2c04584db01de358c41287db03ae0c344f38459031e55d4015408b802a06bc0de807b02c2058c04082792e2e022c72790e10fb629dc03d8825060e09e4185854109b639acb18943d05f6130c57342fbae2e198c533802b855e4dba00ac01500f6278c183863d002a39ac13c8303038a060c0c09775192e0c2c01582cb12324b9417d85f310125e5a015c30b010200541e9863d00f6325c9949261252609e429e81c509b62a0c4f88a2b1cd60c0cbba8743032a03f415789e50b620fccada83ad2b2a5fe4bf284972e1600ac4ed807b03d2065407e86ab1f5a425c80b862b00a601e441a891d26024bf477149e59cd62a0c1e9880925ae500c63a89e4945734b49d049f18dd2440c26885f32a4d278e1d48ed68c7b0ea400ac08104f20054b94428d8fb21f843dd4015810201ec13c830b002a0adc15f854109b6063c0258794802b09e4089807b036659f412b82bf056e012c03d80810616136c2a0818f14ee00544fd89e2810314fc04042499d2e28ac954957a81db10c482d83512029020613c80ed00f6044c040824905960a340b187db035e393c4128a772f5e485a124c07b02c6044c08f827905160abc23787db035e4384331408181da0c0c183811f09aa09e429d846500f60c2c9948c951dae498404091dd123218e431e90db102a16c495983f2810301ec08f8ed72652498413c8c9506060c1c08982af00f609e4185808124ce33fc1f68814810315fc13c81c5030201ec0ca830b01fa092435e80812fde5cf2124c5af102a0fcc124959481db0e8c03d827908de06f40d9811f02260adc15f877501da012c3ca8a7707a627c26b2c4310a32405269ac61327625d6a65cd3dd296918de31b8460995b0c34310981899071ed420d4573898a0946059857304a1304e336927697d7402423491ec971b19243a8407b812201ea534cf2f250128f6bf793a08c5f18bc2cb8595170d01ee08f807a8bef17dc8cd913f067643b24b1c143049124ce8cf850d234d18be62885a3170105ae0768cac81271ecc333407b82d6024c185807b078f19fc98d407b8226024c0b5847900f618bc13c8303078e101c16e86df801e496a1e3c1af1c9e1d1405883c72d961e4a317c30b12660c0c16f82e1080e02c4727407b82d611e4049828f022601ec13c830b2eea0714994931f2e5206040c397190eba0b0c26d804b14d602d418387c309a25ac4317828f0dbe197c2bf85bb30320f4c81f896312cf44b4b0783490861258e96d93608dbf1b7c83286bd0a6d0f066b581ff1af23eec4b1416b8126044c03d827906160c0c0b583cd078214fc26d97e521fa2a0c73584d124d214f4bf281c52652549ca0185f31012440c2dd90650a6f27ec60f43cd8c3e572a1e0c30b04f201ec0898093060e0c0c0b582af078214ec23784d508ca5f940ca80fd079a16ec40a9065183e14dc0d7804907f203b41df84072e4e37fc8944537838a4c7c4fd818104910f360b582af0606024c0898279079a06bc0248966879b05ac157809306060c1c089807b04f25dd4bf28bb3079a58341b085b30f810f363bf8279038a060498f9329032a0c2c07e83cd07a614dc35e82490f6a1b7a29bc42f010216cc29b43c189b65ca42a08049031e0f02511cd11274e33124f2c08126c5259e07683c1877e101c5d943bf835e0a3c1698e4f1aca1d120b5c07b0226024c183830305960c2c13c83bf2fca0c2c17d816a877f5724a8980170162312c15642fb8a7a14fc541927282d754d4bf282790616279423284d50a760bec51185bb102a0efc0d78e4f16ba1d1479e83c1298205aa1dfd7e520ca259c1df8cb8944714eca9a97e5147a16cc3be8a23038a4ca448c8181261928f6a9a97e520ca1f041e98f3d077e2eac1258185035e172c2bd89fb0be64992511c1af1c9e07943a249e5aa6a5ca42a081af1c9e1d1479e83c1147a0f1c7a092992a59259ebba81c5265254444b296ac92330a6418a97752652172a333c299062a250433346cf8c3e1a9a352c7b92f521f022b9c573093d0f5e5ff8b7907ae2faa333c7b30f5a3c7c17c86ce87ff57ccb1a85408493440cb50927481270c0c183811300f60924049866706161aa4a89898d0a7611e4232827901fa0ffc0d795ef2532477414c82ad062a0b4c35287ab24060ca490b46a591ea0dec5c696a887ff0654bba9329263e0ffc1e485cb22060204bb891888ccf0c2c354898d0a7611bc23c84d525261eb439d96330cce57bc8ee8299062a393c511831d01fa49ec1f883ad13c9199e13c9775265229a2049c24906060c1c089807b0125171e1c58bfe8103425c6968fad010220b4924896720f90f1683b83b98966482a049c53f09aa09e4185809307720f14024940b0b8e05b42f48409080e007c24e9278878b5dd4994931f078a515440a8cff23110f163e093070afe16cc93c856328265bd21dcc53b0a7e11948ee8299062a38dc72783b90f8232e448c93dd1ffd0ee6bc685b31906159c9e840938a76135413c830b07e2101c049926907e2101c1fc83d32eea4ca44f6850312de33fc2f587b5248a27ec007923d1755024e1f8840708f21354232819501fa4774b9a80931c9e0ee40f081e5093616cc18e90651a69024e1f88093265225944f6424982261a9412483c50cce) (q (ReplayFast.packedGroup 6 0xc2ca42829125550da632f87590ebe588a1b3c2c705f60e7c0408015077a09d41eb830d06ce0a343e08809040a36bc15b82bf0226188487087e90a5e45aa1b3c2fb060e0e7c18183d706d20c2c2d8836107020d9a1b4c307077a047c13a830307ae0e04185836887af0ef408f82fb073e0c1c04080150616087426b978f1a2a1dec3bc877d056e0afc089862107ae136cc05906509fa130c2ff44d787020c1c1e983030616135a1ebc5391b5e145a0eec7ff03b90db6c1e83d685f70c1c04082fb06162634354811f002a0eac1b683bd04ea0adc089863d2596438231ec8f51ca90db600a83ab01020bec18586a902260c0c09283bd0406095c0c8836d1e3e5d042f1c4d50a910ef6040837f802a05a217dc11f01020c0c17d8307022600541d5816904ea0e04185837f2e7643821bfc7c106d34c141b3d2a709ad0bee040801502d209d4101830702260eacb9d825684931adcb5941e1896240ba0eec80318a5063638c8d4881030b1c040416b8f9e5602076c809051a3fe473b406780ce064a040c2bf010203b40c681dd073e0d9c1b4836b0226047c092825700960c34185898d2d5207849eb82fb02d507760c680810616044c0928b92831b03b415f8a4481db049408982b7060e047c181808106164a4c15f86a912561ecc3d680ed073e077426a97411e3e0ef41b68257031a0fc42378fbc831b012c95c81e100520bec0c641dd86161aa43d6898d252600540ee978b1b463ef493d935504920dfa0eec01507e22e3c4ef40ed81020c2c35487ad1256049408982b7060e047c18182bf002a0eac0ee84d501d9077618580150d521eb43d992112526012c0ee85e31f79077618586a90f6600544c687ad03ba178ead7914a83bb00544b780fd03ba522479e8e530a3a1f8a0eec3f112de27b495c85e304963682076d7411e09020604080ed024a0c0c0898307057e18f41cf830d06162914933896f0bf217ac3c197451cee077231ec46f0d150206076846f010117f65c093a716e5135e91b944325561adc69586910c7a198a040c3d306060c1c1c08015061602041cf8cef290a05dc955829102b64e82148c291003a301a148c80516a902061e9838112b20202076c125023e044c18382bf052203b41cf8a4524ce17f43a1838106161d8426b45fdac321442076c291024a047c0898307057e00541d58a67002a0eac522836904ae1a2c26a9627061a012c9b880ec85230afc08f81250606044c15b8307002a0c2c2fe839f0522277c1b4825724f659fc2a4429189aa257c148836906d6235412b8c8322423ef41f8495f802a474a4acd2370d6e1804a1489db0e365aca46ac369246a5644190930e8bfb0afc08f81250606044c15b8307002a0eac1e9830b01fa17f423284d50a721d844ed896312bd17f600a83ab0e8648441c080fd11aa0a44b63896f0be617ac38385fd0afe5d243e28c59147117f685785fc91ab35e40ff8d6b2aae18a402a807d1f764c2a345c0150a95198e9c38959180d18f64ac93cf180d1806a478c0a8bfb49841fc44d7a5421f04a2a87c11ff64f3c8f143c1ad362f9217dc015061611bc26d818f0a9109e6295910284933c1495a41dd802a0c2c78283ab102a4812086cbfd26be3092077c7b9266a3b1205bc7f30b6614a42174091851a45aa040c01506162c546268c5311aa302203dd3d90c9d005603d80b7002a101c20482c705864dba03dc11f0122020400a8315053201ec0de82ca80f702dc13c807b002a093c113825901220c34040831505321f9420387dd0fd6102c18582bf2bde2ecc3b287bb01de150426d85b1031e298424b922c81df02dc00a87e50fba0204af787bb281617ac3f582bf0eca101c2049461080a14ec98b810d2afe03bc6fb97ee821b101c2028bac81df55fc2598f8906663b5205bc015010206f43ee87e500f6087412c821904aa101461a960b01220c5414c82cb07a60c2c3dc92bd010a262c8148f4301170d247064085880a510a040c07b002a093c0408eef017209549a382bf1c3d0206048808b002a095403d9319049e4984042830b07520afc949801500f6093c930830b09b615fc12a9319058e0e04202819501fa5cf420487eb080a02dca7c972d0d563eb4261846d010102de7b5868a810b0214045c01504aa0964202807b295a02e47478e1e810b01ec00a82590fba095498c83d30fde093c2048405032a0c2c07e926108f211bcaa69293057e30d470f85af010a007c63781dd23d60f04259871b1f11021600a825500f64c6415f84d508ca0e04202819501fa126c9d08081862a0a6404094f912bd02066b281dc802b01ec13c808b019e0204077807b011603340678015061a02145354015811601ec1038015021a385200ac07b0116087c10380ef002a02dc06680cf04f20c2c07e8c97263229ac47181830bfa0a2c148860129b64c6c88189fb25fe4baa077c2c70029022e045801505f60aecb1a80ef00f60b1c1618279260a4dba045c08b0226092403d42fb81de02dc045801502260b1c161807b06165ec462e9216849306bc87040ef84f201ec089808b02c61f6a05bc4790029022e00a809104f25dcc03d82c7265249841618ed708f2061c2a0875d0eae012cb8c83d30302325464b83070606022ca1580ef07e616c426b92b314d61b1426280b72c9a4b6a077c3ed06464b6a045c01508f2) (ReplayFast.packedGroup 6 0x4a433095fd1022172490083f68cc313b4576801510ee2a62094c4ed15da038c8fc877f0efa2dec5b88b7f0b02254c09444ed970209ac4218b870ff221245c18661153258ac276890d060222ac43bcb7328aa532a276cb8104d621245c18661153258ac48389310d5a2404969890d10ee210c5c387f9133a2db435b84ed1e8d21de5c088491706210c5c387f90b7e52cc4828901120e24344a1893111565b8c5b9887716de10041c687292c3a1d3c180878f29a62db243bcb8110922e0c3308a992966243445596e316e6230448386ad12024b4c135835906022db421586b725da24fc0708f4700e656848c181068bfb51542fe482b8ff220ac4b6484997022124184940c90930e3c4e74845920e08e49cd48438cc22e044218b7314522434455880715320e3c52648438612198454c8b810f1a09ac4ce8b83100655dc4808907121a4b4c356893110860c045b6842b0d6e534c49f8f4725da181cad089e50cda21dc46094f290872e043308a9916f655dc482884f106f05dc1c2940e905708e4a3e4661860e2e041858b8316e60e3cbcc444981c21adc424442b90562db218cc26700ee20041ca9795297d038e35780e316ea0c645c2842b17060c2c36086c315322de45b6844915da01dc13392d11086210442788ed25a62774b17893f16de2df414c95f307024d0cb804449970210ac5c186c316da1b045bc830b15320c645c280e316ea1abc3f387ff283e35c4482890112864b4c468893f27aa0c2414c846b16e63a34422442b86322e140718b750d5e5c7c49a890908562a64abb8b8088570c645c280e316ea1924357801515da0c1c5b98269072a10aa18ccb81089215fc18c8b830cc21fbc3f087e70e2a5e3a18cc31915da005454c826f0fb21abc3f38837275a190c3b2483786320ea457646618c5e2dea224c31915da005454c87d90d5e1f9c3308b832bfe190c1d48764825314f45be40e39702277c41b844916f2005454c80e304de4904094810693bf2e1429f883786322bb2276c9e529a50c665c089e317020c644ef8b82863309ac357972116ea28ac54c9577120e0c643568129296d112625c86c11702112418c8a99002a28ac5764449970a112454c801514962bb2224cb851706279c29f8aec863311241338b790d9a2db407086c117061abc4ce85bf0b5a52cc5b9938f1e8e2404483864525a61ab4976893f30a20424460809d0cda00b402980cb2a8e20dc924881701420a8418c953088932de43668b6d01c22e0422484c1a4826142224caed16f21b345b680e10d822e0c35787e704de5c845ba853b16fa592c7a389051202241c32288ed25a61ab449f81090532014c016807f1d1a20b45b7881908924f2a094c26f24824b4401680e30ffe16fc357899d2c96519c480809f25a62344260805509da2bb42d68b731182032c41b9249102e05cc52f838d0252531252fc6af2e060c0449f8b6c89db592c48288ed013e00b44ce853b16fa2dec3938a5f019613b441b4a5fac962404969826f0d5e1f9c2c984ad01824e245b98b8327460e2c3618b6f16da516474649e394562a644f389e29497292c4f1c9e31705292e3a189e7153228ae1838b7313e30e3c9d149e784d6200c357899d2aee4e3c4808907121a4b4c46886ad12621b7430389e516da1b345bc8d7128ce355ca5b8073095a027cacf93eb01952796303826b0b7e100c070893f25da614408480530c5619b4016809d00ee193c48b9249102e0284a3c817b10bd278e5c089df170a19863f38661136659041c0940c93bf16b44e7c30916e503060608962918323044b1c309170523064608aed018300544af8b870182164c5bd48c18822258c1808b6d11820c1c54c496387460e5c576841116dd2306a5989070d5a09ac070810900de61445b7893112022344969890511da1ffca6986b71e8e12b425f82ef0c8a0a6415095f310f22df4460962c81831ffc2df8195002a09ec54c826f26f6240448392d312620c241d18b8306024c4c5b683eb080603846ae92ed29a61adcbbc8b711c76030417795ff16ea18ac029853b00fe2df441687270a161dcc487495f953216643fc826f26f6241c498802506022db24acc4b3018d2536a3a903291ab19b416c40c78072031ca024825807e4efa3f1d3ab14951eb63d68cc904d22d3a3d6c271166d13de27b8c088f076044ac78df08ebf377c72c96d51d4913de00a830b09ee2f7a3acc7331b9d198e5eb94c9177118f62048b452afd187600f94888a9318cc238977e8a13142452f44fd8c3a0a5a1b5c25b06d6267a171c03112990a3e1478a5705c50efe0b18161051e00a453b9822815b06bc0b1816104e60a3c1718017015a1a4c1df42e385c60b84078882489b70abc07b40678a5e019a26bc6f329c10f5e5dc8bd1134a2a921dec7fd28450da603b948483ef098406181f686cf152cb4c8544852314bc2a44081857e020417d836706160da4148811f077a09d4181839f060e0e0400a86a9131a20249ad8c91290e044c1eb84d52e8257ac26b82050fe636bc39987e889af273c5ce8bf128850f5e18586a910124d6c4c68c9104ea00541eb857f040a1eac5168daf1d9a1fa43998a6f09ae44ccba444d78852446460743d786161aa4404935b04ea089c6338b9d184a4aacbcc8bfc85230204183814d07020f4c1de82750406044c12b8171002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5407e91730c56228c8b3830700662e12451c501057e43da27ec50121ee0b0c27e45d98a3228ba2abc4b32da1154e28082af21ed15260918fca8a03048c2a4850122e9152675880808a1307c406045018692459a27ec46d22e50f7e187841905950b5e319813f29be149c28085eb0f025fa4264845e82a30f7c88581512336184c5bd886f107a20cc16b80fd0246047c7eb90430e3a12cc8c684fd045a54148b142d787be442c01f81512336184c5bd886d124621bc41e886911760b5c82180df08ca54648c785091fae15248c68467059246622a4cb7b10d222ec16b904307be442c01f886f107a21b449181512336184c06f84652a32463c25995050986458c26f86d125191426232846d08d246648c686f52ae50b5e16b800d001e004402080451fae1524284918e8a930f7c885803f02a2466c3098b7b10de22dc2a48437087212bc2ec966b232d15262368469233215248c6450996f621bc45b83df221605448cd861305ae01047eb886d124661949e286d112f50b5e1ef910b02a2466c3098b7b10da248c43788b710d222ec94491632f82463c25298651c62281ca8d41518de60b5c0a89043023e562c354874709ca138438097051c3905460a891990a1203f423c838c8a1305448cc82c91fae02e45bd886f107a20cc38e84fd231a607c00b8548871b1bcc27241518a12458c3798b7b10d6207443788b7106621a416b914907be442c0a88fd7024655720a8c62b007e1864924846d00a6155cad0894b2a465eac326819b04ce1ca40bb87fd071a054479c450981722dec43788b710d2492416b91492a8a46642849181058a3f5c47495ad30da0b9cbf2450996f621bc45b83810cfe4da41ef910b0de63b6c90b834726624a4c8589197096214247189191027e393c6e98169145a3f5c2a9846d290e228c8cc4b878e0247725bdc3df2b0a442a51fc0430376059a3a3d80501ae521c354471d80aa11a4bd544fda0860f7c885918f30da365a16bc2d70576466216bca3f05e2458c17383df22163b7476c860d05723f5c15b918116f6410c27e960310d221ac92e881d0e3a0b5c2ed86750ce211b4326864f0ffa1d1ca114a4f8372293a235c46f2fe1039e30682bd08d6039a5c1c60d08d601541714a3f96f6410c15c8fd70576466415b9181147e0f7c88582bd10de20cc01b846b1b920e4c6ce4b7b87be2dec15b921696ff1cd4a4c4b7d802a0584ab44b7b96f60864ac54b7b856e46041ef910b068e42c251fca3f2319293e00a9666947f18fc0348a3f08de118238ec2e705e22e0a27ec09f013a463c527916287bf0f7c38e8b7d2086011c747919b16fe13f48cc82bf16f646025bfc4af094a465c9c9918e96fb0b0c8cc82c11fae0abc15f918100da1c748a480f730c612cc2588b7f23352deec318b7c8e3b0afc5bd8b872d3a03048c0871d2bfa42745c78b9305823f5c16182af2332618c8a44b9381865a9c8214b8f95120e145524b87857e46045bd82c11fae0b0c1578307061246648a4986309ca023c8cd84b3094a410cbcd918e96f72dec15f918105823f5c2368033170e0b9c157914900a618acad68879249220cc48b807f26020654b2b4b87857e46041608fd705860abc0199199229203dc23680530c560c3c07e8015170b01f4416883524922474ad0930106b254e25c1ce0522c5136e15f84da92a70afc4a94b81a7e61edca1e4b7fa526465a5bec2af22912dee161919887bf0b047eb40cb813a491c41d89232b4a032c1ef815e816702cc9744b798cda19ac8ba4b7791ee18da5bad669003e22725b9d18916e34294b6c90c096df11bc2a54b1da39613923cbc79707220e3c58e4b6d88de55d25aad39d25d92d3e09184e4966f1f04870922f26d91af635e82730a892bb618688090cb2197cc0c4ae7a67e52ca54cc10730a22b4a0a5c161029529be35b93ac94d71f5cc2d4a5f80a60b8a525c61329e128ae5159563065128ae67b822893cf14b4a0149e5a98e2a3a4f1cfcd2f4d277e18782f705951b1e3dc877b12bd0a2e145830f055e1b1a4eec27904ad23ee47d843a939f5064507499d9d56393a4b6c2b70bfd258ebb383aa92bf39ac3dc477b8ef61de453e49538582136a460c0372a0e580a358c30f097f0e94c2144878b5e1df440683ef0f790396097802f0c52206446e86b110ce569c938848701ca12fa43bce19183d21261d1830e9087413483b8349205519862d0859b186d17f60f292c912ca095a276c08f09c904a6163812888570054272412d8dd64c6a094c2bb01ed03065c081290bfa03044b1412981822e0c1848b731452240447993a3025a2e14094838316dd04b60608b8306122dcc071c391274503060718b8509da2bb400a86d101822dcc1c88ec0818319843c680e3170a13b45768015153209bcb15890712621ab448092d3100603041808b6d08564bb40708f4729a619b408386470d3600b4096466181c62e142768aed002a2a64137962b121a22ac5c388ad10862dca071c4ed15da005454c826f2c562434455890111e61b443308b6f01c62dcc1c18ec081c713b45768015153209bcb158901113223cc48688ab0cc22dbc20092d3100616fc07195fd07a6210c1f58b71256e2dfc7fb87230e662df40bf830116da1adc97680e1121e0ecc4114843970e13b4576801512be2dda330c80309da2bb407181850742) (q (ReplayFast.packedGroup 6 0x11e42378e3121d6434c4588629173a015440e952321820e4c241435f8aa20d7c08f901e86bf154407e84dd1f66039c876861101be08b423490a321a614d41af455181a6139229ac0e721da19ac308809f03fa580c69a88c121ce21a43c681e9117616d42a697ac89bb11ec0698b4e86eb297422f40e781ce0dd4747901e86eb039c2a8837501ce0b047d988e915c6136e157909a86eb039c30f80d3094e1a9c33e90dc81cf424426d811f203e048c7d9853521d611b42c885e901a6544c35480e714ce13740928c0f094e0dd486e82f901b50dd61c080151c92129c25890dd21ce1edc77c87f3226209f41ba96768b23034c353971b0cfa345a29ac4dd01a6392430d892b2a265a2c77f44dd88f2136c0918fb301fa424487592ad08de434a26dd09101a614d42c8838109b6407cac586a909ca2634c218479061e287415182f105fa0cbc0a844db8a6a3ecc8488619007e034c26e861b2b96428c9108869103222ec23c80d309be0aec25c84db2136434c234882089bb424429a8fb321d616441c080d30d52139426e984321d611b415e971b018211bc43780c321a620cc38e44dd81a614d47d984e52122299c2c8816f08de434c26e95371b91164629a8fb321820b1c07390ea8a6b034c5be84e489b712e426190dd094e546a0fec4ad013e5d6c0fe866b095a23042c88d3481cf430415f82b714ce4242069c6f321da034c7d9812921d611b426d909101ce037c80f40e781a604a48758fb309b6424453382b721820c1407390a329d238dc19783b702a1039e069812921d63ecc26d909114ce0c1437990ed06161b44724866d2aa6039c25284af1726434c37386f701ae4374873800f3036082410a97f30a6a291a2a8c2c321d5034e069805f0aa12dde185899881a7034c2a8c55121a5034e23980d3061639245bb901f00822e1c23296ef037e06c41858a72970f0b0484882c921d61b445c34b778da22edc16090910ab219b433590a306bf541486e40d3861639242a890d300be5d3c5bb901f00825bbc1af90e71df206fc0d884cb1cca034a5bbc30b002612cc87686ef16ed15461609091007e0b24875860d0da25b9c2a8891c976f1bcc8764b779c9212c425390e721ba565c33e84c32f262dda5cec2b714cd2e1e9d282b921352df615c8b7d21da0b0404a8b8696fb025423282c121225c6c06f84a5203e2df486e4b938966129480f97c121b92df602097c095c7232c15f90c094cf426c4c1c62b00a600c4ae3886924920a84435881d10de20cc306846d2a4601f43378a5f0ffa260a50ec6f3023e139438082ca86bf12bc25190ed21ba130c790408384560d7c9e8808293db115c77c49558cfa158c6fd9707003e141444e85eb0f621bbca7a49178d82148243dd65b2b6613443ef97da90eb1bdc27247ddadde543402c805b1cc9153e12682450445128611480c087934eccb82977b224504e640792e481eb03d491291be81eb489428691b6815b502c2f480f52d5e083423b80ad26d20b4a056c0f52d5e502c2f48bb708ee02b207ac47701ea06bc2c240f5af0e086407a8301041a0afcb4e8ce90fae11dc0228a2d23e636bc2a2854b01f6113c09c40f5857e0b04bc3820108ee011415780f7061e03d45be8d3881eb3a3c97a940b0bd65e1c16082af01ee0c3c3ee9705043608643e0820d040207a42f48477008a536443a8019000e03d45298a670fc22a0c64883c91b7a2d1495384a10b16153a43ac04529b23a3cbc382c1055e03dc3ee821b04321f04106801308ee02e40148df523e651a4c3480dd254e21d4647887b1c2e533448b8933990e0e14587491792aa1c7c8eb487b992653341c78a9690eb1f042c589331a9a2b8ca668ce08a9f46848cf917b0a9e46723eec20d040211dc02280a51c9e47ca083c10727c6068a3cec8af117222c49248835143915e626385788f0f086cac54477aab20c5414c8477058e0b2407b447786161e1c5c98315053211dc16080f688ef0c5414c80b905961fc40dd84768f0f0c2c3f287dd057e5584a8581bd10ea1eec2038405254e44ba001c9171236497441982d9000601fa3b9c2c90252538223bc409080a1dcc5a284771dc11dce745824f080a08644f6473daa563df22c5c79d234e46843cc91a486270c4c2c58c5089ef0c2c27b463590f6568218dc77306365142155c2ab0e791876b98821b149d13767d98b8321a5110e3c692a6879307647ba83c88563005429f8013056205840ec84071c9e058c75584dc85630ea4139840703b214fc29e801509ca3be45f2880f173a1b043a184431c2a03e407984c7250a3bbc1118e570e621cbc3ab8735080e0fb472b87df2b6a49d428181d9002a004c31a87870c3a0ac231ac5e90bd60b84a1085b106be4b22221c53f002a139407b853f002a13941398443101e18d25f2d3b3099638543ba80f697670bc41654443860a2462158c3b7043a087c1e982730da2101c2bf85b1060a5654bf29103192e0b046bc82b11ad618a49b088251aca110a5cec3a712f12e4e3f589b329c128ee2ee8fb7221e28ec88b45358a6a096a13ec80d04f92e167f3833d1f9d09f613e842496f707aca2b4a2fa04243ba503c25f04c62c1a4adc40107fa2f42451c95b14d11dee3bd91f88aa7086c2a4ca4f1a15141e4cc850701ad140633d8ede89fb152428090f7058613f42a9914300a6) (ReplayFast.packedGroup 6 0x4a43058079080e102c01c81551e32397425995c701be21b4775892302465384368928d251e3aa4a948f0a82ab00e405c81290c16055473e95c710d620741ad846508da119c6dc8f33049e048c02f87830132067a1adc1290c160c5431582850072571c434924910d620741ad88670c9e17743888f8886b735cc18a81290c56182c20383fb081619a416f8eb90ce219d433b8f4f049e36e423695a12a46193439483bc849f04a409194e10da2091e42285b51e650556094840708160554334866d0cd60b7c7588e5101be119c2da8eac82ab12cc01c80b90252182c123824f06b6249449388b710e223a421b95c71b02048c0aa82210a12384a1adc1290c1612cc203840508861a6a094c0791e2a3df439e861106b639e401f922110da248c09492e71f0504a67be9813096604a21adc0790812101415f89531dee538400a8317a1fa2d120cfce7d1e9e390c0f888c082ab119c730805f24d904a623b8e1e80f30b0c16380790812101c9b74079aa12101c2058155029a0b0cab08079007e186416382c902524884346886f107a1dcc07e835b0966032404d82dd0ebe0cbc0cf425584c209520cfc4b30c3200fc910886f107a3a8c0cf8a0f04c20c5a1add56105f7383419e8dd884ab12cc9468e052b4a283c0af85a30fee296442c92c0833f186401f922110de22dc4a884b3107a21a492e8ea3136e5694a2d8a0e825354240aa80790252186401f922110d24974ab083d30c860c5412a82470812102c20282fb0c36299c3b980fd19de4a4c36e8d751bb237546ef8df12e5e0d6c27b890b033e1f8c5e846dd81fa186401f922110de20f47a1822d1b2e13f217dced5065e3bea03cc2c9058654246e582fb00f203f43b942fb896212cc7398e7d0dea4a4a03cc315058636040298039080e102c03c8e872a5239f473396d124de119423484b9269a398203cc3150586360402980391ca23a0418b8615107220fc984882f117211942348079087639840ca850d0a86149c736415582aa0b0c1638e131cb20d2c74041558586387c0948255048e102c30c960310de20f40aa861b14ce1dcc07e929319de54fc1168d971d61055630c82c31c3e580c437883d2a120b24aa6824704aa5dcc16383d30c86101c2058d4d02aa34d416e92dd0ee50556ac186192c0621b4491886f107a21a492e8405045a283c0aa97231c0a5694b0986b70fee168c49686dd06a624d442d80fd05f629620aac15506293536abf84b31a730d1c721492d8c32580c436892310de20f4434925d062a560c507892d02ab36e4721805302aa066a496d7231c0a5694b0986b70ede1fdc2d186dd125a4be269ace1b06a63af23afd57f0ebd347e1a9833d2022324481d4d1d80aa11a4add4d17895a4a3a685c5632b8133fe2368f6483eb33fc0fa81f320b133fe68e91d899ef05e48204cef8cfa5712649cea7023627fa641d5c12fc64c0a63ac46d058e432a633cfb11faa0cfc8044c5dac1e3e640ce901498b31ca45ef4c35885228e41a88faa98430f9c6154c0f8d6e0bba5f2c39f297a3c1224ec0af1d5612722a9c4a50aa52ede08f80ac973b16bcae645538d1a154c610906697271b9c2724553823e035c2a991fc972311ec3ee4553895e47d410f91cd0aa60d4486c45539e92154a5c3c015061652820fec61303f9187623b861c949f11dc5274ad38a7e10aa4bec61130c9211630596e68e8f04443a3458588ee16123f2c7e5108914ce1218532835711dc0d545e388ee25f20c0c5950bc5052e0c0814a82530b2409440f381e65e420efc1df15a52a561328a9496fb04449444ae38cfe4da2088c30b0221034602280d11413083423b8a08951f5a4c778456d8ada49d211ac6110469228e3fc8b90908b1c2c68f47b388ee4f0a299c2530a651afe48092d3121a100c42f82ef02e25092333c2372729178e13593fa8a8f10043fa87290fa50b864ec82e0878f2114a4e436f861a09cc91142fb84be09841318a8e82230c0c08842e594424e3c64741118d52048c33f811106de0bec172931b27f21dfcb18867f05c2005c743800f078d0bee1b7867f05c2005c743868b08f2572ca89861f055a0bec16543c78efe1ecc35f8373a8760b2a1b7c3c7002a0b945bf937327f219fc17080b105ca0f1c5bf800f28760b2cb308373024a0dba1b9c015262a4a043d985e30ccd0b967438080822319fc3db8ae308120b846b480b10222020433f8ae305c21edc6b480b127f20c8400f97e508120b941b9812511461acc2d943738f5616cc742965e8223102400a82c9012a0444162819106e652642a34ae38cfe0b8400f87b71ad2263419342e5802a19fc354830329160b941708a2d2f15299e33f8e872f0918be060862f265e30f252ec2731e35291e1e982292d19209e1b496e48a0b09bc9ef8a9886bf5354c28414397fa2f044d28c24823b010408b97c081cf540c2b185f92f72141408e814281a7039c87680d31c920d7c25984a5095e407c86e90e71f0e02acaaf97f31f6616d4869882721d611e43c9868b09c9209e07390ed09b65b8484845b588de13762618ef889b7011ca8f435f86be424426d80e721da13747d9859121d60d7c16190908b23014c019861111d211b431588af1eca4c242418d2f24921b54133969f2b41154623495d7104e4b6229ac66d01410d7e26e8fb301ce43b4308835f08ca))) (q (ReplayFast.packedGroup 6 0xe84afe858e874318f41d08b7f13a60fe432ec2b107e518f615d96348c5b09ccbb4458f8e6a58d41d08015136605ba285ca3921f210a2284c4d702a20d447d2846d2159135e19b833901a511de03c816102c608144ce416bae4219240b5444b80f209cc705444383d2055c57b8b4a880f130c63543fb84e61e5202bc4071f520ae42038fa9058201e484a84071f52110c1fd90cd210e11dc26b90c300ae18b42c790cb01be404c020971b095e129494490c9218a4284ac285dd10d2206428580e7089613ac86344d7880e3ea42398477210e00fc1fd90cd0c22562421b84a509ba431223bc4071f5211dc16490ca88ef119484383fb219a184423390c30a1211dc850958510da248c26b928c88ef119423b84d78da218f223bc07908ce430c28484071f52017c232844307f6433418684770986132c862866b0ab2404c02080a92dde57c470a447780f2101c7d4850900be110c1fd90cd061a3ddcaf285f10b6a4314335855920264da405496ef25aa51ea203c65d210e135c33483fb219a11dc80984b30cba101c84344778cba421c1fd90cd0ce2197484382c321960abc84a88cb08ed19c69e286708cd319a4865467189b64312334c65d0586421a32ec58f219611b41fd90cd057a5c6c7888509218518f622184e48c6b144c069458f88861bd423c84e48a130fec86684a50b6a431223bc2bf2165110e0918fa908ee135c08f901307f6433407e844289af11b416190ca88ef048c7d4847718ea38da23bc3fb219a047c80980df210d110e157909500a6155a205c4c51df110267478e3687f710241fd84051f5110261fd847b1f5110163798b4e87f71014809806d07f6102415f82b71439102685983fb080a404c03686f3023e1aa406b8e8f131a610c8438a1d02de23fc17e832f214d10161fd90cb080a421c30f80b919de3464203c2bf055e42ccc319094880b0fec865846d080a4324258971a880b0fec865846d0172034c03c971b0bba34642868955218d0fee16183fa87fb047c2728665011d0fee1638e36810301e404043df871e2fea1deccfb002a2c22170c07905c10d061a0832d0686420a1adc08703890cd61fe840318c50c5e1c9953a862b099c32e947685f7298c54142eb90ee030214fccc719c21a4466e42598c5618d212ac5532275093e043808d172d091e36193da845b175cac3891c83d71d2c069419f9dea23820cdc827298505ee306960282ab1ca42c641298376066a045c087011a00a2042c611139e4a3203dc6190072488443788b712a212cc4368923107a21a492e822d04aa283a03cc07900f602146da82c11cf2022c71e9561058a1bfc767408b810a01e403d8db5058255b473c4085810a0b14045815500f636046bd83531b7d022e042815500f655841628d811b1e0cf46df408582aa02141de8155010a396403d8d950172022cabf8efb01be5d6cac1846508ce21a477288bb0246017c9368e250a1e3bb429385b52bca56fc774408b810a01ec221408582aa093c1ad8155011605ec00a824f02520214a70408b9c3e11dc04540858da2101c2058085033e12ccc0895291d720a54435881d048d067e36881bb1a72101c20585592e4619a416f8d34810b0f4c73e84b30109022e0458dc4833736bc936417b80f2066a0aac07b025201e416082bf12a63654a708015080e10243f58405168a52641f9407b825201e418a8409080a014c0aa82bf12a6538407e801502f602e40cf860b08da01ec9848743168a2904abf419fa9c2005415f8ef703371024202831682f705544a994e100f205ec08f8e0082f7005407e82bf062a1024202807b0e862d1408f8dde82ab0bec03c831500da04a414c8409080a05540bd80fd002a01ec3a183ab059505ee03c9533025205540bd806d062a0a6420583de82f70c54236862b00661b4467f864d0966247443882bd0de639f20aace7902aa02e4a7084d70da2604c7be873d0ab105561e984050616510c05c981309624a4c7b6412980f20c5414c8155033e01b4165807902520554743819f062a014c01995330fde09641fd840507020cd40bd8d6f1e2a3adc73c809d2c061bcc14f886910de0ba40cd883d169a03f41a6972f018a097c0b98b7a82f704a434681551d0e0cd403c819f062a014c01995330fde09641fd840508da14246b08e5d1ca202743798b4d01fa005403e90a900f63884416883105d20bac924819b1076163cad0817b018a24d450381eb047d142618a846d0c56014c2028da8866b055417dc7f11b8a387c23b82fa833f04a40cf833508870d6c6ca43bd9c3e11dc6ef435b8246135a19ac155058a36646c0835b2ac20cd46c7435b82aa36046cc834d1af5067e0cf80fd09ae04a20cfc079033d093e03c955a833f0e04204840521fa2d1400a8ac482ab04a403c82c1057e254ca7080fd002a055203dc0530066182c315846d00f5055630f8409080a05540cf83171ded067e18a805300660a1420484050c1618ac236929d00fa20b441a86a7123a19a432788670e861c445a28f0082ab1024202824e825301e420484050252055416082bf12a6538400a819f049f0c5c6ca419f802a03f418a862b0c161014019805308da4c2403e8835123a193c3a1811f0c79055618a81290c5605543f88dc51c3e00fcae3847710d221b47068de51bb2381c491879b0dfa3a84285954a82ab) (q (ReplayFast.packedGroup 6 0x5c1415182b705fa005c1e181ff08e238fc19f8ed088e317042df846d129622d4458892911fa20742d5920f0e963bca1e1c5130a3238e214ad48b060a601408880d7052a1d1c3548c45076e0f0c33a401789163e2c238801703a2383a14ac11109c9074637996da802f11c40e882951eae005c26e8f3b1b8216fc2348cf8802f005c74182951eae122c7c5812f8c3e33ba00bc0171d7e122c7c5811108e20e3200bc09d05060a547ab81d11b8212c430c8f7909ea3da409780171e76365c249cf531185005e0e88dc108e2122c7c597f1303e130c74f80172ba6260c7c2412f852a3d5c0e88dc1005a11c4287812f092634740298dc51e7513d624589551f15124e27a812f103d0a560e88dc109163e2c25397b3119a22ec3798871115e23a47c2861b0586572c74182951d7d074623881d105823a0c02f8123058a02646e541d19b3a074479d8467088a22fc40c88c9115e38c4a5785e31eae36842498e0f2fea3afa2f1ca311ef212c428a85e31c1d28c62458f8b08e217042e185bf196e3be44aa84c5098e341c6848a311ed2216c079850f0a96034c021875888e311c423d8dc088e311c42378f3a88e311c47c28cf31d0611946df447188e23d5c245958d1f1511c62458f8b16fa3e1423e84710c361bac6e08f3b1b2e22fc46495cb09263afa5becdc91c1e11945be8dc108e65fd479d8ebf088a49642494b7d99e63a0c5be8ebf092650e44664b7d99e63a0c6e48e0f09163e2c0888b7d0e0201146e5cf03068e034a6e4ccf31d0611946d04dbfaebe11126d0c619146d36662e285bf09a630ba679c5bf184a122c7c5861f19de3d5c74784a71c1d31162e085bf1889122e6cc846f1b3236fc7ab848b1d06136c70784b3098636842e28cf29b8b5fc474f4dbf9b42122c7418611146e12946ca8e0f119222ccc03811f015a034a6d0c48b1d060b0c7c28da108da37026dcd59b24a625f26cccf3b1b3236e42338f849b73122cbda4db58072363a6cccd991b8236862458d9d85823a0a6ccc48b1d0617142e18055088e22fc4648d991c1e365426d8f569b3317142e18055088e2064457802d1b1f1844acc448b8916363c43488191b2e3cec45d8d950b6a3d5a6cbc5c50b86015423484469b2b1294bdb4d8faa9e122e6e081231b8207446e0848b1c1e12ccbad886910de22ec45b97b31c623d5c23284671e764d94059c0af0165122e245811d1ead122e2e285c10cd6129424595871199068603b863d27c60682658c76f19613616a4c86a889fb027404f84fc972f154c941406580ca0aa45cb4855ae363eda3c7c0150616323c9d68a2081b3011410d80d88c4f1b547448a590dfa215443386270f1d1c460ed8273030e1c4453384cb10f536067388d749af735d49944d79a00644e45c191e69aeb0054009808d010e112a6b9c0150026132c02f844a9adf01dc1338905120e213c35681a7047218f26b4c3a52d392d665ac8157176135961818bc4964b0e3c1c18b249ac756745ac48f187b651ca072c26b02f21c9c3fe962b10ae4f94482890100aa250c46881790e4e09ac42b88f10ffa529c76989cd27ca1bec323802f01ca545a6b0c613276248826a9c2f9061d3536197834902a105968ff816501a60cee19d815082cb0cf40b246cb8c2635321dac1cd07690a9e36582a69a9b183c88b4d1fa0a6347c8124d39a4a2057a69ac4d9018132a60ab8056972340b4654911c90bb1fdc42e407980f22e425f2c07917c9324e03c8c9281cf01e4073495580f2255268cc0792c75245e03c891699eb01e48f94cdd80f24ba21bac07906e91f7603c87dc85af01e416b4cc780f233d22a4c0790a9102ce03c80b28a0f01e428349d980f2276263ac07924f91af603c86bc93cf01e44f34b7580f22dd22fec0790bf9253603c894c81db01e4076436b80f20daa31bc0790c6d0efe03c83be816f01e405b4c7180f24a1a13cc07904f131ae03c926898c701e493349ff80f227fa5cbc0791b092dee03c90008b0f01e42c349af80f226ba5b0c07918e12d7603c8b5c8fdb01e43f64b4f80f243825a5c07923e12bde03c8d5294e701e45b0456d80f215b2533c0792261298e03c8fc2948701e48684a4180f26092513c0791cc9277603c8a728a6701e429949cf80f25baa4dbc07924e9267e03c96a8933b01e4b8c41e780f2079a4c8c0792cd1250603c967c925b01e4b32492580f2564248ec0792cf51a0603c8680921701e478f48f780f223da47fc079144d238e03c8e2691c301e4a0848cb80f2436a44ec07924d5145e03c851690ef01e4727485b80f2385241dc0791e3920e603c923e8fe701e478247f180f2392a3f7c0791485046e03c811a829f01e40a7400780f2001a38ac0790e291fae03c899e8fd301e44c847db80f225023c9c07911391e0e03c87f28eeb01e43f4477380f21f6a3afc0790f251d1603c87748e7b01e43a2456180f21582374c0790dd11ae603c86b88c6301e4318462380f2188a302c0790c09172e03c85ca8e2301e447145bd80f216f2290c0790a41147e03c851e89df01e4277448f80f2123a23fc07908fd117e03c845e85a701e4169425b80f2096a12bc07904ad1bfe03c91448dbb01e44ee46758b5e58c404741fb8b3a0994a3892cf03f518d619881508a2b145431a4671962e192458a46698692034a31ec26727d9163e1d494988743) (ReplayFast.packedGroup 6 0x38242df866b094a365446388bb117a247c68d8043002e14346fc823d1b9a08ec2938ded055e08cc6e8423d80860004704801725ce013e6f3804f069237820f8c13f1bdd010e02185e2821717042df85631a81010e0f8810b05ae005c14a860f0b8a00e425997bb0a3208ec11e840b05fa010c1d8440b89663c9c2df8cf908d2119c6d582c91ebd08f62e285b50a4e495479f423b8b8616fc69042338b8a170c2264043802e146414a84b303e2042c16b82fd0466010c77c823d0aca1324266823a847b005443a423b827e0054009847702da01240de85c10b7e134443b86c10ace3424afb93210a7a5ec468642339df2150c119852b169e05a2119c54b046608ec11e85bf022613342b288091a222da40d08ae8808728fc0dd80430422081427794d685af111400b82950c1e07c41e1803909665eec7ad82d71b620b041628e7506923bca16bc4b305ae00e451b84371e8a22bc20588191b2e3cb2085c445002e0a540f885bf0f36111c1e18f0f007212ccbdd8f5b021636c416b8cf88217048c08542d788d211b47968f6f0dea0b5a085c013147e06ec9258cc70215111e14a878d03e2170c2df8ef90b62111c2b184c50ad2125461f878d0b7616c477c85bf0e22148496f44478f1a16ecadb85b103e23be400b8717052a170c2df844709663484694887b0a7a52ac29589171a321392223c78d0b7656dc0f88ef90996111c42d85430a9656bc2978d1909ca0b144d9444783e23be4265878d0b7656dc2d8847d2b6a111c3c287810c66549c68c82570026139413986550a9511f677c84cb132e149c2a185410e8a03dc569444783e23be4265878d0b7656dc2d88017052a1e6c05c95b50faa1e14223852f0e222d3c12b894123b63eb4355827720aa0e042369338888f150c2a087451cd511162898016876349547174295802e18540f88001052a3cd41d88f630a4e102c7a8848b09ea144c72293171ee657dc2f985430ace06e444e440b8a4e130c5cd43b180020a5479a80170c2a143424585b51ea10a5600083b11efe0a54234840a852b00041d88f7f0072005c30a81f1146e4dfc7a88f63052a3dcc51288af1032365c205c2c91b750a562e085bf05290ec601c80170c2a07c400085c10b7e119c19f8a3726fe144c7a88f631ee60a562b18d0883e30a5423781f108ca005c30a8a37007200042e1847b08163d4479a8dbb067e0ec428c85131dfa39147b9804f027e158cb2e97b90b6216cc2958b368817185451b80390966363c45788b5103223f42228f2305fa5efc79642fd8b8216fc2b18d22852b11bc01c8465000211e423d8f311efe36dc6c792971b2d07c6232801700724dfc0008f631b1e22bc40c81f108de3c9a0f8c465088a365c7af847d1b55000600b82950816119430a81f1000200e451b8d9926fe3cfc33e92bd0d4e3d7c30f8e6f08de3c9c314844510322842000c4650b8a170c6fc850d26fe13cc000803311be35dc45e8473088e37b20f8c017052a102c0f886f30c2a170c4c682fd0e02378423c846f08f6380c6f683b11aed0bf62e285c10b7e135469b8d310a2604940898dfd0ace1b720f8c017081618542e285bf03e23664354878d0a1e0bf426a8c2e85fb19f423d846f025a170c3808c450ac63dbc7968db107623bca0f8c6f3002e18542058465146e1aa43c6850f1e8a1edc786834f1cd2187c17e80c103e25f2a2b2c62316ba4c84294856504b5102e20580170c2a1b8c2458a370a1a144c2d483c31eb624ac379867b131a3dbca6f84671e5916a600b861508161b8c245850d146e129c33a85c30b7e16a471a8a491a4219ec2938e3f08ce38aa2d4c40b0dc6129c2e085bf1a461bcc2d492930d5213949ad837e8dc70a5400b86e30a2637f437787478dd619ec949830c8ddf0a5400b86751b8e1b8c2898dfd0b5214346fc813f0c2a17042e185bf1c06374c6bb846d1a0e342429385290aca37b412d83b1172602046f046e38b7e2994680867b1c0611b41c6864b824635da2d4c6ef0f621aa2238c6e32d15102e33a840b052a005c6f98e2f08e23c8c2d48f4500724a54186867b1e9615bc2368da500be010c325456f8b8616fc9bf97c71a0d11c62058017052a37cc33a8e2f0b523d142df8471061a19ec2b78f4a8cf7186c37594fd2a265a2c1ba45a98b8216fc51284b10a2622bc45a881911ba23f427985a91e7e07a433d8f231b2e28fc6d2467b8a1e144c51288af11ba13cc79f878d1bd6537a33ac0170a32178e2df8c368b5704441c6445f8dd6186c09695132d1619ec22f44f58a32122a205c67d052a005c2e185bf025a1bcc354878d09ea380c2878f6f071a32dc3d587b1081603ac09282572b62096a287c5c10b7e289425885132e9513d600b829519de187cacb85eb0b7e13d4287850d1e4e15be2338c148a1f15bc6f6850f1b9915be01c833f1e4e4dfc23684051b3d13d64aa84f51bda37f46e685130a1f00fc19f44f592aa1bcc354878d0b8216fc01c84f5067e3cb451284b12e9513d64aa86f30cfa0f0c990856f09ca03ac09286dc8917129cbd988c51d6511c63db8e2f043a16ea19fc467017a4a5c2224295823e0a5217ec5c10b7e540214ac6f3052a02e4346958b0d521f442e08233047a1f242df964f1aaa4b8457242958de60a54790950f023a5f0cbe092bd008e1aa44c680d70f1a16bc24381e9061e)))) (q (q (ReplayFast.packedGroup 6 0xc2c18387e10d5e190c00a931b07be0c3419f828d047a08b45d68f412c4e29f419085f51eea28b4b6243df802a0f4c9bb86af1a2a4194116433f860e005416382c305762bec71b9217145a5b2cbec8f74847b08f477c84c50d8a047c161812d22690ace2958542847b3be436684c50d8a0b1c08f83070d5e190c00a83d305664eb419f823d16810cfe32187e317910ace1e98ef9098a1b14163830b023e005415993a7047a2d9a159c307061600545a18ef9098a1b14163811f047b04b483282c9002a4ddc62e422d802a0c2c3d6819319924b7c36b8d2683274eb49d38cca82734eb43f18cc88253232c23b406784da564a01dc6f500760ea409c403b83260c2c033812916ee0c1437a880f0dce0c244a982d70fbe00ec1ef823d2eda0c2c18280b9045908f6033830b0dea04a411e8be11f5508f6185806702521bd44a987c529a200ee18580670252035c37a8219047a00ec7d5423d8616004c40786f300ce1bd44a980d7043e08f405c830503260c241e9822d944608b45fd423d92be188415b80ee80770f4c3798305101e1bd45bb830b02521b9c033895305ae262418486d101721f1477189ad007619b4525822d177a301c1598aa8845b4e9c3fd8bc91d762ada0c9c30b00ce04a440786f30dea558c06b8b77060a02e42698539277a1b9c184895305ae2a844c4822d0432087c48e8193073e1524282422d8616035c40786f50de60c144a982d70fbe0f7c55083092ac608b472b9869047a2f8419f854993c64c741a391b08a0b2ff45568c251782201c28243df92a61bd4379880f136625b4656422d901e1bd4379830512a60b5c55087df0a720c2cab1830908ca1d0c368822d0a0e26cc1cf8192845b2eb498e8cb904590b5e2e487f314f60b2a116c22d0aa6481a09cc30b133204e409480f685671fe428241ab87be2c22033c46f0616019c0d582b3041a08042a480f72766196c29782d68a930c2c0de8be085671524033c0670616558a033cb77101e11bc31b86f527c20acc18580d7060a0e7c1d48213040e019c16b87e88567254c5bb846f1b36203c18586f50566291231bc7df0e6618da119d6110f7106ae0d582332a1915c647286968adb15b44db87931afe14a42b847c9a8aa525c953479d898e56d2334c3470cd118c6152869281a306bc0dc86310026293c068806114c1019603080648f0b59242ac47818966560a388cef9175216ca30ac6152e7d1bbe054947a8dc70f8460046c790ee216c02546bf95fe0e44579467b85e60b7233ac44d08711956373825a8a0b038428244c98992116a325c015032e0c3a291c5231d6918a60078d8c8c4f4c8cc198d808003000431345478002151a311c0010d7d178e00088608b8b0004a1145c380024e322e0c0011cf516fe000968e8b530004a6745a78002244211fc001047d168e00088228adf000442f455b80021f4a28fc0011229143e000891289eb000448743198632301a147c27313b20a3a279d31d13c60d344b4448d9bea5762245c2730446368c1268d7a88fb1dfc2ad447790121b1a226c0530c561e72223c77f2cc5111656e8a6a8817058c22543c38e3618021d8d775030a01044ff43af830a112a19fcb0b184a27c45fe42fda37e444419e917c85af132c12b4139860a04e215ac2b51a222e8c2d18d00856b2e946e18d048567147cab1823b047b0e7c637423b8eca1cd419340a798362af403b8b1880bf029c08c801300be11cc0208a5728f635cc77c405f88e6017cb774233809e51aa094c47b02174a14053c0a5014e337205ed82b184901e637b825a80871fc40b18eaa807b119477c4017824604a2000c5e3000200f402180170a260f0c6fe80ad1cea0d241a78ef31e1e06f4098404f80b6016450440018002047c021864a800300f402180170002013c289811f1bf9013e01980170476013c7a285b51e5a11a46cb92970179013e30a804e8003010c000811f1c11013e25788fb0b4d00f60278787009e01e411e803d0b6a042c6be84691c55042e00b85c10a32042c159846708d236dc6d590ab06a6237c6c188bd04660ad46c342b38b6a005c1a98e63008e0d449c98f06807b013c11e8079002e0acc01e8da51c5e11b47a58353058639a201ec03d0b8616fc2528d9504765eec69088c70a3222f46be8e351b2e5f4a159c23d00f2119477c80011b7611a42368f351efe132c3199527052b289cac5423d80f211940208119052a1f7203cc23d0082046403c8295836227fa11ec001002e170c2df803d26fe0a5411e846f0b6a33e4683856f0a4e12947b14295802e00f49bf82950566039c71a42b38a32176408582d7115d0a5600b803d0c2a0004159851905290b5e40c8d971b550ace6be8e451c5e365c252848c852b000400b85bf067e340468d84790aa63dfa11ec001002e38ac7938f350a32042c11d8f22807b00cc01e8d7c809f010c0278dc700860004704803d002e146411d8df30b8216d46f6810b1bf242ac9bf88df06a611a445e8dcd1aee08cc1598dd0847736544629608809f010c11d8dcd0086005c1a7804e8477010c0008e09002e170411d8df90a1a13cc46f961b117a37cc11e8d771b2e16d46f6423d808608f46f3821d287d08f600b8043068a0afc6f0423b808607c411e823b1be508f60218de70b8216fc2b18d0b3006375c1e58ddb075e32ea11dc0430002) (q (ReplayFast.packedGroup 6 0x22e445d883f01ce42141e6909f2a36032450c40e7800242fc2028fa700b6404403e90b7094e349203ec60b00b6404400090bf080a3e9c03e894b117221c40979603210901f608d8001217e2554696405f80021bcc85f405b800242fc379805b000242fc202805f02362e0408f81d12b161aa404785af2d3a2a0ca8789df1639017e08d8001217e2e0437583fc80b7000474790be8003016cb6f8fa700be42f42368439117221c441a88af24920004808807d217a571c842405f8002404408f86f509ca0b0c842805f01ce11942ee405f85861bd484280012022047c4bd971a80b717bc321868d0b7200048088119058210cc02f90b48003184401c84b3034642f40008fa705820ae484281ef21260a0cac1862b00b6034a000c1a3217a12cc01c86111c4611b447480df115e22e48429249106a19fc157810101fe424c142862b19fe014cad095ad1a5e01fc0bb872905ce000416697e525da42dc444888d013e225411f881702660d8a000c1a3217a12cc23680df210a0abc849862b1a5e23a445792492b421ca401c8cff0da61b5414286110cfe04044598923117220fc92e811b0afe388c84f866d013a0b64507815f000216fa0f7c1a3217a3e9c85b81ef216a119c259867a83df11cc26e41a385923e9c0d1846508d242d42648951117221c4bad86368347037c31b411b8aaa3e9c0f790bf0236404401c84fd092242f432f8d8f117220d445792490c2242ec25882af0cfe424c0808cff00a65684ad6807f02ee034c4ae92ed10a2068a2aac2c109f9124616184fc83df13f431984fd0c3e33bc85b84051f4e1a3408d90112176388c32f8659013e5e8c45c883f03de22bc45d92490c1600e4258862b00a633fcab395a11b1234bc24187fd01fe05dc39486b70b8a1554339849089fb42ec08d90110962421428a95828237046c23290bb09fa42fc257867b023613f485f84650c2a10e445788b9249220d4160807d1f4d185616096de89fb1bcc4c686a9023e3a3cac580b12ac6508419481648237074408d4433a17a119c27e411b8866421401f90bb217e12bc06987990c2a22cc49196130236427a219c2c3217a197c85f90bb095e18447d78433115e22e41609249106a1a7c7d3465f88da197a34fd6df00f91a5e0c58c928cff0abcab390928cf75c6c842465f85823e9a32cc2af212518de16190848c670b0c85e440588f610122fac53b1cb50aae00a80130bce17c415545ef859242f22dcc465058213f685f90852e36039c2ee44c98c6634b429384c909f9041e1db816480fb02e416182af217a424c02995ad2b4201f403f826701c205dc08344398c2210dc21c80e79a5a3ebc25984a52022039c85b411b9c6e046c0b2418983d216e208dc3b71a7602a499285f90cf60ca493d899f0022062408d85ee8b5705a406945498e3e034a299c039006600fc7c845238a4619a4bb145239f6e36b47d1450582b6057457a44fda9ba149c00c89b70eba15021cacc31161a0e545ff423d847a1bd41c084fd047a11f4185801310122dfca4c82f10e621414182820b042e476c2e5847b01ed11f6185801330120c2c00986ed14e908f627e80db0d620e04c2181df047a52643978e6b16fe2884647847d1cee1a34c1e85230a4b0e3c1c18b028a470e042a480f92586187c1e6828a88fb0e04c2184fd047a2dfc510847d01b6077c404921507a60fb49d392390a460e1463d8c89190e32ac645452396662c3a23ec3813086036c27e823d29321cbc5418809242a2dfc2d78e4726b611f428294f7262e26dc1e980112ac650ec2918669308212c450a40db89fa0e0411e94990e5e036c7358809242a0254b8b85250b5e391cb2781db08ee14cc68c873a8a4b13f44048381047a2dfca4c872f04ea0c0c2d580db242a610c26a85248b570fb4a1089af088d1496510852524722fc49d34525991e2884292868d14d60f4c9a58eb511d617ea292c525270e27ac8fb8d6316560e2464c8c5b194a234c64045258d6e1ad45d08bc4847b036c33284fc81b713942fa84fd0cb2197c06d8735143604e423f40db89ca0c0c31b85ab0bea0b0c27e86590c860e04c218c8f0a4a1ebc11e80db0ebd14961c0847710c6264c292423d8702610c51083d30afe087c10e934b047a3ad231bc5ab0bea190c1f683d309fa20241c098430d1a4af498d964f2caa1f6c5108c8f0e46200c36c8935126e24244559495273e2c6c59f8b2116621adc44d45f589fa20241c089b08b5713f41c08809228e197c3ab8aed0fb61a9a2a4cb39070a3212292c6b70f1d1416009847689fb0e04c21951c87bf0abc8a6433f858a0202190c38127450bc634f86a12c6d09a609189b8834f05e413483890e5a25cc452884f11da14940d342dfae4e4e9a115c5032be608aa117c04b0d8e05a2058c2f10de61aa4a4480b102221bcc187867f05be203411797ea85e30bc48ee85aa845f1bcc088822f061e0bc43798111079a47741c6422f876e1dfc33f86f315c604443de84e5025a4ea45418b1d06025f9202dc66b24423584117886880b306ec02c805b0fd908b63ec87e70fb64c6a064c0fd09fa032209cc1391df1064e62693a7181104e6163830b060e0b0c3578643002a1b3411683210f5a38dc1e981931a4e04e46364321845a0c2c362931b023e131416382c3047b44b4334960e845b1b3408f84c50d8a) (ReplayFast.packedGroup 6 0x94c1214075861601d2155c39d055518ce0298da88c2f084c63a4091861a024230ac253232518263eb89e68bf720244af45738d0215ca13ccb610dfd09061208c708487090c13c45b987fa16e46c84107820e38da2efcc6f06e20eea2edc3330696420a2e4c0d302a20cc40b245c5a76603da27cc4190037006c6a684f9206116f60d38aba8acf2aec1c38aa4862b166465a423980ee61e411c8314868703040b4834288133e045154143828610222b2c3010559007e00f80a914a515560708e95278221043e393ae809f0d2c1a4908e8083010437785df009e0b4a2a6c0e11e8e55dc321890125a6268c1654531a6821ce47c0450595fe0e3c5cc44f98666408a276c38f1819110e2088bb888675b245a540178a66005c4124427884e301a178c01305e21ac21a1c44300ad0bf62e282fc823b1bcc1a18f21023a4af4354898d03a2047cac58a1d1f0e131cab1891d1cbe242a1a1c61f0aa90a860bc842680eb1b0c360964480e31fe4135845900e227e427680c105420c1c1808309072e10cc55c864900e90a8622c830700e21fe42768aa502ee2d5c558407188b21fe40ca838500e20c1c5c7941f120e1ab431e830101c22ee2038c459060e11641c0807101820e4c1a18075957620444bc8aa707ba2ac2038c7f9292a240c966890125a611641c9834306020e1413583e702ae26acaed859d1426174c50f815300ea01c411b81cb09f22aec4b58aa3156a2a9c408873500164acc43c88830d5e0bbc17682a10bb641d227cc30708b10d0e22c87f900ee507c7948a131202241c05c80c111321ab431e8237047203847f4814d06620d0c4d494bb06022eea22cc7f90f1a065422c80772896507c79484ed1ae2284c48380b9070254741c78bff01821ab45e8863d0e6a08e40708fe9177a0534366938b0546487cb0c961530d511661358459071e2aa427c84f688b309ac22c97992dca13e65fe86912d7e0c0c5de445988b213de604830b15511166b2c845889db35bca0f445995620c2c61c4409984e0c2c55643cb8eaa16aa01acc4d006a314a0c5cc3b186e2f642088b0e8053062c0148eab08b21a0c268437fa4764f1a169c30d265602a4100820d1bea00a475782f305a5045608a8a8e86db015cb7b83470662440217dc01510261392172c30709c109f600a8848834f030c06041198dca497a067c66516fd033600a830b000a036c3db827d02221eac3468afb08de11e426a9203019a2dfc647830305ca1ad435b8bc2819b005400287b704fa1514aba8b44816f14145a440058de613dc3d88531000a1bcc3db830d016e069c2e48119019e033434b41198f6e1bcc4c680b7000a069c2e48111284216bcc21857f0d1a04620d3c1a7016f1bcc27b87b70f621eac0478b7f011e2a0c30b4005816e102482984f7209e18242b386f305f61edc3c6836d209613b437d850d00020dfc04787430e4224f42d98939000a153427c436d8ace1bcc27b87b70f620f2c1b6808e87972a0c90a85650a062dca1b6c7b7016e102482285670de61a3400a811104fa2bec1e59713171613541b644098f6e035c00a8f672cf210222b3c6f309ee1ec4298c0eb09c913b68298351208902de05b87b705f61bcc3d884f70c2a485427685fb01d700548ed40b78f6e0bec37987b109ee185490a84ed0bf609f400a868d0b662bec1bf800109aa03ac1738d651a5a25542b380b70d5e16f49c88b5a81d713b43db82fb0de61ec427b8615242a17ec1bf81110f56480cba087830a521cfc29886331cfe19f4075812504ad18ce120824d15ee2dca276c7b109ee185490a80b90de626343db857f0d1a610c2d784ed002a04448ed942102330c0c08c811309aa2d3cba085310f0504667c684d5028e34b408c44ed8de61edc276461589ee18545bf8a830de61edc3d887ab0c2f26349ba95ef079a3f245b946158de617222fdc08f19f517263db85410a8a005404745bd82d22cec00044f788f21ec43d585bd0c3613dc7aa42fb8de6119427280150a96119417d84650f5613de3af813917250bee3db830d29320bc456995ae834f069c3db830d0616263417d87830e6620243d585c9060615fc3db827d27fe1eac088920306161a3427b85af0bf648dcb9e88eb27464d4c62644f7802a182a0d3c7b7061a0c2c4c682fb0f061ccc40487ab0b9209f400a857f0d1a036c0608303140e13dc00a8a2110064dec4838931034e135497d41a7944259dc36c96bf177a2ee458081a7178d182e3aa8169000117be0b485ee8bf70054a4245ef8eaa547400045c587023534c2045bf8e5655da2dcc7d70fbe1f9ca4b86b88aeb0d141a180d28aab011ca7d44fd8e4a1da438787f509ea3d62264c2e30c2e1b2c8e24491970a3eda239c0f51a9a2cf2233c8010ea625244558a4c8873154c874403f807e285a219caa3156e29bc55c441b9b464c62202c7610835051e0a3967087fb0c8c83883268777096c1dd86b886c7108c40a431391c2084c4ee42c986a2423a141c34d069e034a11fc0b50aea57020f7c0810595068e35384e10cfa1f0a099c5a11789046e1b8896e82330054b138d650bf610d45a98d4714063502073d3a90d51032618989f5186d01f65938b2f0e5a2d7a02fc0e102124e14a64405b8c262302000c11b000242fc3a3805b2022000485f84052dbe3e9c85e805f00fa42dc25388e9115e))) (q (ReplayFast.packedGroup 6 0x18418484e30a760194a0585e70bd217acb6993110e82107c12d878b148215da032c16304e61dcc00183e9040608740dd81970d26005400982cb083e172c3f78639107229845ae92ef015e4f9a030c003061205840b18273002a004cafe853f01c5000e001806100c9038e340877280cb0054349800300ca0ac41d083f326de254c1874065a9320bc422240618d2605840b181bb035e14fc29e86310d060f241658a51051d010e38f85951e2e1f2c9b5400380860184a908119035e1a0c07880030532051c0b08163002a004c0c6853b00ca078c0718ce115ae31a4672871b140a5be415483af1d560ffc66a40e3802a010c0788061028e0a640018119035e1a0c0c6853b00ca038c0f1cced1a962ba415587a71aa1019600a8043028e03c414c8003023206bc3418061031a14ec38c806503c61e8c1368ab683c7051c264804300c2548408c81af0d06000c078829902c2058c00a801318ca338c39381e305520ebc53b8a61077e3aac0578cd30d7607b44a7979f19ce2ebca36965f0a0617e42f5933683db319420184f50b521db46598ce72592486c35941e38e4e608464683652d1101960308719002a010c0a380f10532000c08c81af0d06063429d952103da0cd42ca8065159e1c9c0f18ac1158a0d9411841e3802a2afc201816102c6004c15483af14ee29841df8eab015e2b2c35d81e30f4224ec28f41e38ece1db43b78ad106de2b1a032c0150086051c0788299000604640d7868300c2063429d81ed066a165438c952102c2058c0a6801304de5f7c3d4936b120a0f4c3e5876711ce250c3a7851b065a139c0a8806507fa16e4a4b83af14c232c405781e2866b010c0309521023206bc34180f1028e05840b18015002610b419a8bc519ae2b34bf7872704de0aa41d78a7714c20efc75580af19a2592c35d890109ea228c2d4876719b232bc1b7d65f24364b220c6ca85081606341b781ed197d102e66280e31a210dbe0c6859503da2b2462f97df04de24049b592d30f9a24fa0f6c2710f450636660980f15b501860a3804300c2340c6618d0f136a344a030c119035e1a0c00a89d500c1026e0b18273242e0dbc98297ae80c314ec078809b01e206bc13981ed00c206320f6c1af01e2034400a801314c2102c05782af226a600204dc0d102c609cc00a801307a6087410187730fde298405790651a524e9c666406584e601941df40038136000c0788119028e06ec349819501a207b4264871f235e3f9c8e1905300aa00b403f882f055e21ac15e9116899300546808d4919b62b7c29d8d3e83db03c404d80030232051c0dd81ed274610b600a8acd19be32fc13787190a764b8c66b41ed8d1a065438f91af1fce015415784c9222d026e00181470086005404d81ed198a338456b8ced0a761c6c13792e319c907b604d8147008600540f68d111a962ba429d895683db000c9d1418d8a220aa4015409b8006010c67893a31ab5000e0788119028e06ec021869302c60054009819528260a8c15480d114c20ebc0578003031a0aac32f809b085a2bac6788c7903da0d1475d442d8e3607b2155cced0722356a04dc01501e2504c00982a914c2026c0a382aa831b353c1c88ce08007005400980f128260aa45308163075e02bc04d81bb077e03441518119028e010c34981e9031a000a215c3e3274d0636346818c87ff3184a0f42ab8d1a1a4c0f4818d9bfe2562001c693032a000c0f6871f0319000e3498015032a197c00182ab15c20e44566400384de0aac5e280030f361e649bd890d1156532c38c8cde80072de4830907b1f42015430380030b32120a001c055207241dc6ae821d2a9241744df83ad00050aae38f81eda0c241ec7d0906b00aa181c252848281e304640dd86930596254c0b08163002a0c3c0788683049621da08cc1470376010c3498163029a00540f681870a7614b4542811906fa0b2c1b98bd3015a47147f391c3229e414c0c7c4b30b21051e0dd869308ca051c08c82cb12a610aa08cd3b3030e04620a3c1bb0d263434232816102c600540098953055e138c0d785411d56063c225411982c2058c00a801300d2196c755840a808706ec00a8013028e061408c82a90086102a08cc69302c60dcc22293ba80870054009816102c603c40a380430a760aac06882af05520c3c5308119015e0ffc832980087ff08746399800808705840b1801500260ffc2a082a914ee0efc0219421193d051e349816102c6005400986970a82051c1658953085a010c271442d8a82004c53b818f09c5051e2a081af0c6254542168205040623d4b9681470f8110b6a8a81af04e6005400988770fde172c53085e70be217cc057842d2c9e4c8234bc69302c200540d7869705960344318830f0de60c3c405863709a60c8c90b83d3043a1ee469994428c63005400986308d2f06bc139869302c2058c00a8953055e0dcc18780f10ee62cda349c4790cfd1a0e00a801314661a4a340ceab09c519fe00a867b8dea13920a3c015028e1c24382871509c919cebf290668cbf201caf046598ade2432256c3e1018100d61cb803480b712b402d411b8e0e046a067c39f019d034600a80d0810b12cc042435b83060d6a093c285024d18263ef86088c9315d45b842518d02094200fc575244d003e007801e8c6f0fb4a4d40db8616036a116c6e10459090612682408487) (q (ReplayFast.packedGroup 6 0x52e40486f3088e1b9c00989530296084410b847d073e1fac522414b90120c1477c86e70de6111c4a985af0dea052c48b854323b61ebc15b89ed1959052e37a8809075214f400183a106b639ac53182d70fd602340d88d7502963aaa10cc6f5073e1cd46674205849a501a0fbc73d08ea0b82088c37f079501e62728b9300f10266386811080eb01d43f5405980b202620f1c5211cd6152a0e3cbd70b8e30c2088c5272f7a537203ac32300ea318a06dc0950e01033606680db08f6048c04c811081b7036c088c0d3058a0d1c8e240db8032374a066c2c1227d025618584790d52025408880cd10121d9447a83d31cd648544c684d50e7613fc0e3801501b6610c08f898b01ea2eaa0e3c47906161aa40888809012a48540668e6b131a135427f876511ea0f4c00a816913f60c1c4ed411186161aa404a80cd002a151426a830708de17bc18586a90222005406d82752842047caba8629203a2f5204ac0950101064e22d845d0be65ef20b6c53b0a05043e02a905e8087000c0b64035984e00d461c85a103d231340878307008505e69678a58808731346138035187216840218b1502b2097c0f48ab903c6173c4818907259a1ab496281f6806b010c58a8035188203040c98c53040a30240e38c55047a121cc218c4d188e0e6c5ef8c3902f2503c94d84e8838f03040c98c53040a302413b881100862c5461c871f038e0e04212897907a62fd43b78ecb1899071e0e38043162a30e40ad80351882506c62641c7838e309a102c04305560e3c58a41fb8ede0f620c9c1931899071e2cf8c38832700d4620872700862c540bc826b0ffe5a0461c418784d64dec96788f0821f302410c934a808730e400a8ab9006a3104883810f0182000c1398c4d04de010c604819314524e8c1e98905120e0e0447686ad030e315431385af188e32ac2748bf517be06141024187851e010e61c810f0182313402183e907de2fd41ee8c548087043c0608c27006a3104afe8c530e4e005455c8c4d04de000c61c823118aa010c78b9833023208a41c0931903ae41a2087cc39002a2ae401a8c4103d2309c0f18c4d030e071c62a80431d22043c0fd8c4707a63dec5fa41c7802a2ae41308c39006a31342cb85cf120a240c4a192cd030e09ecb4b8bf50d460fac989987319460e041138c52830f07a410c8192806b313461c81870182165c0e38c09086a00d41c88c52806b00d458a83a107062f7a0e3c035162a071c29e8c52838f071c01a8b150b2e005455c826f267a240c966969717ea0fac06a42278e3616320c3cc39038e00d458a82270afe309c1188c09030e10d439f87332c722f7a118c0273086314c1c0839918b2577a113c1c7006a2c541138197030f00d458a81c70c9609cc001818718125dcc9c0858f17be314c1c593a2844f071c47a83d307de064a0e3cc55038e165461c41c7987231540e380c1006a2c5400a8ab90a3a1fe413785d5120624ec966890511ce0f9c3d281ed02ba1c7cb0b81530f5260543b4876b09f618442b841c7806a2c5400a8ab904de071c1c0843518120e9c1cc8c5317be401c61c41c7806a2c540018015157209bc0c39319187201b4b1e89070d5a042406e8d74806b31341548c530b5a30240ca8035189a0aa462994b312024b4c2d68c0905da2ae41358227308631541788c39038e3c5c5ef87230f9e06441be928b053208c2178c2a90726314a176c2ed060e3022176cc4d055216b462942a985520c1c604838f05574e8c62642a98a72305c55c8077189a089c15493a31056302425f8c54855314e46268c17044e065411e807118a90a3e60483e3032508c649f8bca844f089c1c28bdf070257cc0608c4d18722e9c604839318a60aec4e942278182313461c8ba71812065430583a5032a182c0608c4d18722e9c604815704be314c0ee871b2d3e0e5c5ef42258f7600143de4219895a3022102c1c500da093c08480dd04ad010e62a87f904de15fc61385bb26f624144278205162a086462981c717be1c5c13780fd0726056c0218b5701a612cc0b88585072e414a10cc3dd106e2fd45ef83e921710816137857f0ff24dec481893b040a314cafe82b107a62fd43b78a54840b09bc07e800304ee47bc1ee8bdf17ea0e641d889a883db0f9c08741e3834e309a0dbc41d061d05960b285c90692176a0d6c649231106366b68c2882c730e461e8691183d05861808bc4828f2bbc5e24119800609cc1124115927e4f34176410f8ff2199c95740f1886240541a5960e81c700540db81ad0f6503464a185a6815f077cb728601246e038454c86ad120e229cb259571180d026e1068003008a33d4129810f0b0901ae315863280c314446314003837a000c180801503761a4c04d82cb00c2058c00181af04e61094a0585e90fb20c240b0801300d6446c43b406b802609340eb81db14ee01ac9be8b1c8137018405782af2586018415780af01a209cc2f985cb040a026a057c273000610943ea87d7032e058c00a8013277636449e480d114ee29841df83af18ee089c05795b480c306bc00183e900c2038c298837c81c7018400a801302c2058c13987731d56000c0d783e90e7a080c10c86930fde298405780e3055e0c2400a8013083e2494310811481c7000c0cb943680cb35e4904406180060fa400a801302c2058c13987731d5606bc101821d032e) (ReplayFast.packedGroup 6 0x18b212fc00308350966001966e83df3fd423691e48343000c56c4175860a54520b9c36d068200041a6833721fd04e608b848b0479048e13987f11339002e0b981750015047e394850e82270054acd9867251d03ae9a0986b1401039601c8cfc819f2e7c9b54081839610d459d4015802a03949d180150102309200ac0e5023e0c1c0758015070208f412c88090d4a15fc089934b1442033c50d8b7f02721dea089c3d304be39da040c0150606044c0d0812301022c4c0ad800083430c0c61b4113822603ac08f801502d21e7c09180811bb9044e08f801502d2044c0758a2d024616bc0f7849b010206820f7c4d503dd0c0e9d180e484b3039408f8307002a08f40908b5104b2087625689c28397072c5ac40e5860e039460341abae760eaa072c0e5002a0c1c58340fd8b2e307a072c307061600d440180e517a20e140bb944129890396185803504d6047c18380e50e6a0c0c5de86b7275a190c1cf949881cb0d64185803504d60c1c00a80fd2a3a302c0b58bfb09aa0c0c1358bff2966240446892d3120a213c0b589cb177a2e549c191710ca2503c072411f860e00540d5811f16320f8c1b2411f823e0e3c0d5c1ab060e2ff2092c38f1625047e183811f28aa0fe400a81ab0685047e08f81ab060e30949fa810c823f0494089811f060e0f4c95391590a2205340b88307002a0872140d45503b24a9a0d5c307067e0a040d5436f981a0e3c58c4281861600d45c3869109d906ae19f8307002a0a0477c81ab06de0d141b2838f180e1164606436f81d6048c5f5811f098610c2140c307067e03ac26a8cb9023e0c0c14083d328aa4a9c1a28ec308610a0619f830b006a0c1c00a82812fee0d9219fc33f060e03ac1b791c5023e37742bf8d2b0e3e5cf21ccc2db12990dbe1858035060e1a4469540eba87a117c1b78809012a036c075436f812a1a2a140d34b160e2ef41408c0c86cb0054bfd41099fca04247c94363880e419219ad137096640aa09cc13915050c363cb812b07290ace4028ceb181509d604f976083df000c0a68b4f02e20c1c0f785b1047a08761858035290a007600e842683df2d3c00185430a5e152c10e830d056621ec24b8759009213142b4875f0fe6064413a8123060607bc30a85fd26dd045e001823c804f0c1c0134041822e0102155c2ab2c0d0cb6541921516b90b9630094c302d6301cb8e92570c0109a6259944e825f165438f9647030104b66ee898b0cfa04b4097832d13ee3b1a097cddd13160d8c09791dd06c637744c5846f025e02c433e812d065a1bcc354826905ca610c25c80c1066a12c42d085dd204909a66ee86f304d205bc50c83631bba262c237812f016219f4096832d0de6263419a84b11a3d0d8e134898b1bba1bcc09784df016212e426192bd065a0cd42589025208e413cb9b8f92866b41348d591bb22d244447f084932b4d09a66ee898b0b6a09a4183812f012a03f41968bfb182a282c51d42698616262c6ee92bd04d10cb6091955d0de6377216cc15b0a910ac637b881484e30e9484e86650cf5096635f83930a09072e0ad96ba8343047cb0741898006293a0bfd03d139105861368271156d054ea0e848e82133dc47e340bf80324a64bc14027804e2c3c05f816902a604241d2875500020e140bf8b888213009c05f8b0f044e04240a98c3702d21d5401a83a502c200044018b0f0e86100c35b80e122ee223449a893f25da05fc36d91cf19ee19b4303862b03123cdc0d081cb039a0b64327881d10fd06261c28c9a82ff25d44e94153817e009c0b48109161e089c01a81531762055c1d28001070a327429c95f30602340414c8bc500ee3d320a9c0bf01820c045e28153017e009c0b48109161e00d40ab805707b627842df8bec82a704240138b0f017e089c0a983eb187a01c429c8c1082a705a406083d3006a1ccc4088153073655d494085390c760c44abb890111322fb40e683b50ece1f3412d86cd178a03843114153961e054c01a880307a607349ca8c1e82a731fc0ab8385074a0002084c161017e00d454e8adf02a6307a05fcab1004e02fc61b80351ad20fa41f7880308ca2c3c1338743060214e45e284030d6e0384b5f8f472aee181c61e8bed18662404483876f25a613d4356893f0e5a096408440bf986e00d40cd9687004e2c3c1338301178a304407080772ed5009e01a95fd07a602fc1588027156230f45f68c370ede09bc18a8c1e817f030405f803507420c045e28403187a14f4c398c37100609945ec8ab118662fb4070817f283e073432c4153a30a2ac205fcc37006a57f41808bc5031209942ce86b72bfa0f4c4f08ab101c261249bc8d5d1c761a3c4808903017702ec05f92d3259a054c08a41898f1a0622178c16904610bb606e947e85c3000c98c40db8de6036a155c0032499036e06d82aa8327149c0c940e38136038cb5b42ab867e1392154c76106c50a3e210827e84bf0f043bf945484630f9c6544227952a15f454f420f8702148c3349449069611a484441ff800609cc1ad8ed7011a1e520cdc0fb09c9052e4048aed30b903ee37a86e70de6052c3e085fb07de0e04162895317ca0ea40cd86f50de6052c2fd83a9056e1f044a9830503fe20241018a2d1b5e18840098de301de114407d88e283ff1bcc0a587c1041e09cc37a85fb058a0e041f786e712a62f940cdc19b03fd))))) (q (q (q (ReplayFast.packedGroup 6 0xc41e99414806302dc04280310172005c05b830b1556306407d8bbe8063005c05b840d060e1bd437986d100b630640188085000e411488691a522ca00dc0bd809d0cda21a42ac8a4b24ba12d438c81fb11a9021620686f32eda0214a4640318de602dc20681f500625db4042c3d50c6e2f9a018c1f503d202dc185805b155609b400b840d060e3064ab888a125a62efc07086f50da2001c042860d0062580c435881d0c9a19bc31282ee810b1bcc36890f5223e021481341f58de6016c05b840d06161b44a4681f521ea447c813866d058a14ccb24823483eb1bd405b840d291a001c368820c80b702dc20686f50da25f9402d948d000e07d4197820d8c1a00c401b82332eb631f415a40318dea001c30680b7081a005c36882c5056e3e5481a803104190ad618586d10f0907d605b840d291a005c18386f306161b44822910d234a4674b248d8a80b75f9400b80b7081a0c1c37981e9056a1a1c100976d00b607d2100c6f32691016e37a81e92fca0b3405b840d002e1bccbb680071f760cbc10080370466016c54291d0865f1bd437980070da20cba15ac1e92fca005c05b840d060e1bd437986d10c6e5db400381f5056a0cbe89682c5056e14cc7b290ee856b1bd405b840d2eda001c166860d040200dc06f82338dea1bcc00380b7081a005c36882c5056e3fc48aa820da0a221cc0ca8bb484031bd4003860d016e1b4416282b71f2a40d401893b70aaa55920fad045221a469402d919c81f7200475d40b786122fea00bc30917f60c2400b976d002e02dc9d38d0119f2167c688401786160c2407d80170402083405bd34b1829005e18586f519f6254c01d801703ea1b44184838107520b1415b948d02d202dc0ef840f1f1e4034805901b11524edc42380e1153108362bf86f50de617ec15a4201861603eca4641f5860a2efa0e8c19b0a95073e80c904d033a3e6a0ccc381047a045c99140ff87da1f0206cd1470a9501665928932800f03fc7f78059000e468c06d91df02264474259954f01b221c421485b501624732093c4b30072184404f97ad29fe56f468b8ea10eda09840e7885c8227001c11940ff800e074202cd059000e468c15f911d01fe016402b40ff800e038c8d140b18c2222e446689271b6a1194089405986a64782003c00700ae0d2c8f04043802a1392020c00700ae07d425040078086477c02c8553239a001c02082af22a60054056905912a602c423784e481631844335809f1fde014c142802d239210a46da88af103222ec40b812725625eb427886f90a3a4c5c8ea4059800e3fbc020804323be0abc8a98053002a02b482c802d1e26120405880ff0202254c30884b300b236d424188af0332206410091c90aa2208435d97610a6a236a100c46f2ae501660038041002a0162058c0071fde010402191df055e454c0298015015a41642ab805992a61194ab98428808757bc020d11d008601041979186808747647148042800f001c160958b20b2447430c80152c0621bc45b8059147e4764a2291d4800f001c106820109de53aa003c3810582447430c9059007207a400a80070162580c8b7886f107a53bc258805923b107f60ae8c1e83f30b1408541d1858a468a02cc47b00b10366b8d911c812b1bcc06d809511ea52640474043ab061774a4184b108ca477c0e89058808304f4020804900864502020c13d29da4474020800680bb00541c64041a3c2036c1a491a2800f41640a6911d23be005402080d922de037c1ac805d058a001a06cc14d00f5001e0039059223a477c8a9975b10d249240a680412fca0b9caeb950523910106bad886d124621bc41e88691176184c01b91cd0aa607f404f866b2b7a53fcacd8d170d365eb413081cf0d6a07e442c924e800f44740228041002a0364be080b126560b4c4b4820d0402001c214971a85a70114169435988ca13742144233857e468a082c06d02160c241a0823302070c2c1828d3501820d6408184bd17fa5d9461441038616041455d8c0b179a201c0708102820b166c18586d10ffe4dec48386ad020a13dc562976486b32adcc108c071792269c627423385722582085c36d012e042c77c410d86160d62085c10b06da021c1858013011a29dc04b830904e6000c379834128265f140c28c4b13ba131c119410b86da000c043830b0026023453b83090de60e2c08583fb14ba0f4c2bf83f3021a16bcb0797b910b50e2e1c5810b86da025c185810a87171bcc1b680971df2000c043830b0026023453b830904e6456452e83d30afe0434b0784c710b50db623d8342867f09bc19f83d72c960e2c48396c317790d96137943325a10d660cd865c8687152c1a0c6f503c508ce80a834b0861078e0a1830903c6203c01d830b17263be40dd81b1037e0d04263885b068609e42b987df0e621cbc4fd8233148e276a1a1cef9098e130c3748a670e22066cadb434180761bccb0782c121e1078e1858b9303c5050e18483050da201b40a1433f98162aec62789a517990cde0619430860f1504a168bfb060e0e045e9833706061cfc37b86e704b60cfc31d8340867f1b9c39f86f704b61bcc181833f068329a43be945d18910cfe0ca83bd03221cfc94084c30a4e132c19f9329085e39fc2c4906520325d7460f433f84b606e43f2433787022f4c185830301ad0c1e1c08f2b17a50c0eaf981910006) (q (ReplayFast.packedGroup 6 0xd8419281ac812b1bcc3db81b704f2433a008c6f3004e036c5bf824d048a172c98982cb06e61edc0b4861f0022122c4fd40058de6263418080050c3e0f3414580f90429001618084bb01b6023c5bf86f3131a116c16582a52586003425d805d01261f5c047853f012a14e406d8b7f000a09fc13c86f3131a1edc47f80e700b2036c23940e7825a03d460f40058fbe1f5c06d823d000a04b41128c1f0a2e3eba047c4bb00ba025437980db01ce023cc21813904be04b4b13408f8de6017407384bb001a024c04a9513131a036c047861f2bde33bc08e830f055e27a4a1d80110652111c1268253192e0f641bb87410a520c744fd82eb039e2c3a08ec3010de60f3430f87d70345023e02e86f3011e0f4c07384bb001a024c04a9513131a036c165811d06020a8c2fa9443168a04b208ec4bb00ba1bcc047830f023a0254006809301b60b2c0db80e713d213e43eb837114e5047606d86f300ba039c25d800d0126544c4c6811d0de61a3406080bd006a0994b5f82ef01862f0208ec2cb05320c0415185f50e822d1429480f5112d024e37980db1b0a242c047400d8976017411686f30cf21b3c3f3951301b62a0c047811d01ce1f8404a898d059611fc17c809313d210744a284c5099a267c0f3857b2b9e092c1bd82ad001a490c0b241e7899a1f9c0f3840506f62a3c125822e823b1bcc06d98430239025625d86f301b6562cc218e8f012a08b408ec47f0595025602e84bb2b1611c415d849d0cfa047495f85af0129127637984bb01b6562cc21830f08e20bdc223447180ba036c74791dc88a33b5c11e41a38de6010ca89845108e2263410a830f034603e4a49844f139d125e24b8c28880b1b34b604317ac860adc94040d18fea1c9c068831683d707ac00042d3880603842b7423f899e5b3200bd58b047e036c10f80ff010a005c24e82b7042a11bcaa8423f802e10140428017093a1064ac5821f042611bc10a8247085a03e42688279047d02160218017807602dc16382c508320afcac5821f010a005c77c84a105a607ba250c207099624743a2829085a7036c1c08ee314721e64695408580760c1420c958b01720e04269845d036602ba00ac0150109074600a81d0844f00541694161802a0582031c01500c5022e00a82268027004c0454079802a01e2147c015051d066e00a819a836f00540db449d802a46a2057c015015d10ce00a8432893700542b34029802600a224bc0150b79124e00a9644834700540d1448f802a3a72073c01501cd04a600981288917004c2b640a7802a029a241c0151a6911fe00a8d52817b005405e4477802611da175c01505d5112e009844a88fb004cbeb4247802a091a127c013049d11a6009849c82df00540b7445f802a209a1bac01306e902ce00a80b288bb005430b445b802a277a22cc01513c911460098500888f005458e4445802a1ac221dc015171d102600a840885170054145442f802a2d32216c0152329077e00a81de81d300540744427802a2b0a20dc01516f5102e0098586811f00540474407802a60aa1ffc01523690ff600a874887f70054c0043ed802a5b921edc01311ed0f660098d7e87af00548b043d5802a2a421e5c01509b10f2600a8a8a878f004c53c43c1802a558a1dfc0130cad0ef60098a708777005454d43b5802a5b221d8c01308fd0ebe0098a5a8737004c52b430f802a0c3a13fc01504fd0e3600a8ab08717005455e436d802a2ada1acc01515110cfe00a8aa88667005455d432f802a2a9218cc015154d0c2e00a8a8c860f004c30142ef802a2a8a15ac015155d0aae00a8a9684db00545554235802a2ad2119c0151565086e00a8a86842b0054270420d802a2ab2104c0151525004e00a801282b305640cf419987d248744bc40b1802a01b4562833f304102b605680b1057e3ee20b3c049055502b67ec81f5000e059c02b8ff30e96146461d80ad2d3a276a056c015015a0bac7ca416781623ee402482ab1fe63f641998fd081f711bc00a84de816302b40fa800701f621c47ca81671fe212cc06f80b108ca0664214416781b63f641a48ff2815b02b415f8fb9015a036c7f8820900ae026c02281bd0f0e059c7f68ffd290508267dc83531fe507ee2328042815b3f647f980ad06923ee2056c015015a015c7ec834b1fe507d623c86f5008506ae2f0843b0e261a6a0ccc4dd1fd505ee018803482a74c9c6da40fb8c1a0af4b018f9481df0d042e240d7aea6158c1b340818702020205bd7d1016e0c2c18283090076035c07784d30a0e06ac05b830b060a03bc26985070366035a077c0d703f202dc10f86f512a6082410d80311df203bc3a284cb29c903be18581d081af07e405b803b0436085418580d72e52074206bc1f9016e03dc18595630de618dc4058305043e00ec184821b0172134c28380d7006e5bc42b081ac81af0c2c11e80ae816f1bcc05b87bf0efa054c95f830912a6035c07183810de613ccafc40d786161bcc05b86f501ae254c18481530f7e0c143be92bf0172042c1658199053246c45568bc10c822ff205bc953016e0c2c37995631a8a202c99a8d150776059205bc2c5056e0c2c37a86f3253e035c10987790efe10246a289530026202c31080ef08de3dac018408583be1804b729485104e0c6402dc3c7296500de0c2810b05c100c64a98017860a005c05b840d060e) (ReplayFast.packedGroup 6 0x12f2022c6d1007205ec4a9958b02161bd437987c51dc626e42a9951f008a027e1a38faa8073254c37a958b02160b2c18283090de600e426983c1016e2a8434e92c7010a17e472f81130f92001a01cc55304aa47048fd84a3068e481c3c38438801300240028fe48013027c07d80b500123e4c01c8fe10c221a347db8fe72d7a289419e88b31f9e0d3c49180ad09520edc9818fdc816b00e47f0809f176e3edc06594828073027c05a813f1fba129401c8bb72b063eda01cc0b5013e3e4c4a888af1176042409392f5034a00e209fc09f016a505c34681aa816b49fc04f86110d1a04fc0a48f932ad63f9c0e180b51fba19ac0e481671bde3f3c05682890dfa04243cd846524aa4a4425c844103263f6a0e4c149024f070c05a8fdd1f263edc093975a83871a340a481abaad6307a0a4c787013d02d600480b50d1237ec93f412790da248c437883d10d222ec0938f9282131a34ab5809f10aa03ee97a82af0071027e04f80fb058600e207dc2af013d032e7f3927f0a32144c000861d1fc1027ebb18fb680f70d4c00040399f8a3f8c31582850c220b2c03d8bb72dbe136c7ee84a50cd600e497988af10ce1be47f386fd0df63f3c7ef8149013e02b4b998d672be60c9a04fc351000100e601c800080f70b2c7e28fe30c560a14308868d2ad6002403d80390002059c7f3927f1f9e144c09f86fd1fc237bc056879b252219ac6418fdc80f73f8c7e28f9300120b34346956b0c560a143088d9312a222bc4588819249222ec40e807b1fb626e49588821108a538caeb87270d6a1b5469e97611116027c33597ad0ab61dc40a9407b9f26254407b88af11763e4c07d84b90986566c7ee40398a323f9a004cfe71f263f1c4ae8fe10356000400481c91f6e070c03d400983563f1c7c9895d013a00e4308868d2ad6254443e810904d222bc45981cd24ba032c70280e1001106ae1a98fb7055e01ee7e28f931f8e0274336828700721a34ab5807b1fc60b2c31581ab1c0a235417483ad03de0d4428c8c13015a04243c681e907ed07be7e38f9312ba3f8404e80390c221a34ab580010392254408488b3039a032c0048268839349fc0b381f11f9e0ce405641ab8c22220c92e9247116e247c0d585e480f7190c1618fb706a601ea0e1cf9301be5d6c43488bb0576069623289b92fe2196cadf8fdc8143350c53397e704ad01be1b18cbc80171adc070840304de58acc1c96bf1e8e0254480890d00de01cc96992ed127e19b404e800b0043028408a80208017170c2d195a1001621e208ac0e1022901fe029807e822b07340e4811480ff19b404e802d00fe206c416883124ba219c065831b11a9068e2d7825881bb0374c1c417f82d203b41f883051366086439887330e5e254c2a191dd10ca059206cc38101b216840f48263070212b40bf40d9ac4a0db205fc1fb017e036423280ed03461ebc08c8ef8834711940cd80bf01b6069206cc7630eb6036c232853d038606f40d1846501da202406c81ef0f5e232c360860483df11940cd81a590121a9206cc0b71f2e3eac37381f3119607ba05fc0d9050220243b2872f16fe119412981a30a7a066c07683d3034a05741458383000202fc0dd91bd13710a2e23281a301da0f4c12981a526b22f72140c4650cfe03620d2d3a7186d036606c846510121bd48ed40d9834a119407683d30346094cad780d90c860a042bf88cb0d5e0a2c9cc8b668517119412993e901d90a060028476834b01dc232819b077603b41e981a304a60e3cba681a484c31b9c3f94253980e30040d1819b090603b41e9859702ba173c48192cd0352030c9f841a3833603020a5c8090f720efc2fd40ed8296068c15f83a5073e036c73b80ed0f820ea41c08a45040228b4bf991352bf1068e40481a2829700140a5424b8e564dea013c309004d09161228432820b025c082422f84c20cda097c15b025d08b636882b2844b0c4cac5420b8136484a102c0031dad0806002879e83cf1bcc94f41cf80063bba066c0cd201103fe00280fe8117065404541b78ebe0b5a094c90b0251068e00291c680eb01d453941399f6a124208cc4d3122d044e22e958a821b01dc4154079800611f2014c3a90052044c08685af04160c243a2854107e61e2477c80790a521e72089cef90d8207e4014810d0416000c0028273006216c431b880b11961ebc37a836b12a61824aab410d836604340898ef90052132c5134113800609cc77794a503ae004c018800304e64564a5286f5073a0c8c5228509022611b4056410d9df21b0436886f502f6043497b9285000630d2086c6f50d82000c18482731dde52948a881d7040a004c26886850852080414040298052000c11480b70231021637b865480531bd41848085021a02dc4058ef90d82000c139822303ae07546d182590a9e001415f8d750a825e0413c849f009600a208cc6f5010b0c2404283d305020462042c139000609cc18483f303b202141114139800639c4c198d75000e02b4368846d02f5047e3488b42823b0b141a140f58802047a073c26504c20db204ad83730a1024e281908a811f0dc441c405daa3a3254a09401184fe095a006ca7f091d0016379804308f612ec3799513001a001430d8374800b12ec02e800d01261f7c3eb86f32a26036c047853f16fe00141878445004e004404a87bd0b661bcc4c680db02d2))) (q (ReplayFast.packedGroup 6 0xc418480bf00822004627404183d212b40f480bd06120f2c01d8305082a3aec4548133277100ee612830917fa004c615832100820c2418284d3006200ec0a18bfd12a61b9c07b809f276605d439f85b705bd0106184830509a600c401d814317fa254c014803701ee545404f403b80d22ff2009c4d300620c14184801317fa01a4009830917fa134c020802900750106009814306122ff4269803112a603dc04f8175006e00ee06093d31849004e3c684d300621bd418283090de6020401d82c503f20ae40f181052b160114bac81bf0162617c26380b32cea004a01dc4d300621bd418486f30076562c037403b8f1a020401d804109a60682037c78d008a518c7cb404181021e3426980310dea0c24014958b008a51541fc8e2c8077134c01886f512a61b9c379803b0a7a0ea403780ef0b6216ec07980030082012c1cd408189a600c437a86f3023a02041e9850b09a6047401886f50dee0c2437984c3010600ec7cc845f070248540774083aa3a0052040c4d300620c1418481df01022ef419f8c0726762c1a040c7fb274e10541b68bc9162622a407088470c79011606080bd27a60ffa020c02905c100ce1fc83f10efe079c1fc880b060a0fc43bf84d3008216cc0f2826100661d1429d81b3073a0ed4249847508d2020c0e081f72f41010623d83f910160c141f8877f09a60f4c07b8489008a01040818032808b01140608bfd183e4d64612404584fe16cc0dc958b0de60ff40788563202e276a019c3f9101600ccb134041923216cc12281e510ed00ce019827f07f20fc4ac584d3060a0f4c23d937707fa01041c080ae80831dfc18286f301ee03c42b583d1011e259406b825a806715fcac584d30de61a749bb8431202a0d2c040960e803300cc01d8033016e0dfc019958b0032005c37a800712a6026c89e834d01a500ce019804503d20104269846500321bd43798c1d057e0c14b9a80851782031c04e8274810b0b1418280b48067006437a86f3010a41e48828553058a3e7401980c500821bd4379907909a61a7481b866d08ca1b442ee8a4b0f1a16c42b1906f0a1a41ea062c9532059021602084d30dea1bcc042869d172d021625986f50de645e45cb86f50de644140208045013a07a4269857f2f260104232801907021bd4379847b08de40148f480c5056e0afc18486e7010a457489d97350fe61c8c52f860108ce3d8460340c5805a0314b02871c816b1bd437986d120f23e7481695530cda19ac3399036808b032c00c80b5058a011205ac6f50de62e5a022c3050082134c34e80c10902119400c86f50de61b44022840d01b202d483c8f9d206e19b401986950f1a0f941fc8006816b030407380c3017a0bbc15a88070b365ae4a6440458082134c34e80c1008a0c241ff40458dea1bcc83c8f9d206e19b401986f50de641e402084d300321b4415f8309205a0cfc5ff8c072902292a020c6f50da205ec02080b506120114ac580fb0aa604241ff84dd1f2d0426022958b0dea010407d8553018202d4368817b1df2130c25689c3080e3e5a07dc04501970c2400c838117fa03041f08bfd28023092022c30506120064368817b008a2ff40148068808b0064014830506120e0402280b9007602ba022c6f5008a1bcc8824045803200a402086f5008a154c0e88ef927ee046205ac2c50031010600c82c5008201161848019070257e2020c6f50de61b440bd804109ba3b8a020c6f30dea1b440bd8ee30de61bd48fd8019172e128c903803b1df2132cac5829500520a4200cc6f50de61b4402080b501ee00640bd80cb008a470483c8ee308d647ec25192070f0e48341a590e8808b032c368801902f602d407b80410dea154cbf880451f2d032e37a80b50de6032c02080190da205ec05c8b970b6a3b8a065c4b3008100e6586812b1601006626980b500821bd437980f7053203ec1848039220a44245cb80190afe120401b853f040a071cc1083d302560c149a58bbc807300e4020401981f60c2405a80f709a6010437a86f3220a44245cb857f0ad65e4c373848103be254c18286f7010a032c0db872f00321fbc11d82111ad503ee05a80f70532134c02086f50de6562c5cb848101f6069c15a81a702560c1417740fbab16134c02086f30dea2e5c8829793016a03dc23290791f3a184407d819512a602148169063021e0b8a07dd58b09a6010437986f5172e1204882857f221202d407b81030182039c07d41038b760c240bf40fb8612032e1ca8121168a173c15189012e1e1e5a05ac47b0216562c02086f50de62e5c77c84c706860c241a0810b2b1601b402086f50de6441415c81032682216c0598145049e5ff2020c143016a119477c830917fa0c1405a804100d32c2c5e08c252eaa0832020c4b906122ff44a980b508ca03dc37a86f30da2027c0ba97f100d218fc2308041060646ccbe891c11b72413a04fc6f50de61b4477189b90f8a032c001809e81970304ac58f972eb621b4612892327a61a62020c6f5061202d423280f702ea5fc4034863f08c20c0c39f97d1010a1b0406585b70efa0fc4b9385b30081032e25c86f30da216ec317920723ea36e483940b592a602d437a80fb01965c6c81640fb8dea1bccb8d913a81970c1405a85330de61bd4b9a86d101be10dc7df88b32c02248c87d97e512fa44aa05ac3092b1600ecb1395f9006e) (q (ReplayFast.packedGroup 6 0x1ffc227813303b62c2c2c9812b115a02e402f8037019d02e60ed82771352095c05c82ec825700d44cd8127168e09dc1f482570b7e03e458f40158e360d64027890512860474581890d115609bc090814d0ffe054400a9281066204aa099c71b06b2013c4828943023a2c0c48688ab04de04a4090814d0ffe57345348015070204ae74c8413072e2d1a094c7430ffe1c6c0928b03070e05544a38909009e0aac2ca85cc809f09bcabb963d009d018e39f81912952152c5a796ff00c5049e1c88a34824304842c98b0a8103610c2438397165101f63a886430e860204590807d171a20341f7984316460afc14682b708aa32b2090c7430e361ffc2e6890511ce146c2738943023a0482092cb6f29510486021854508de52a4581411f82ba1c6c0f485aa823b0e1c0aa411b81da0fbc060411984f60e9c0e24115896e120404f41138056593a087ca6b1d19008649f8053013a00b4010410b88f6010a084d5ad00a6329a083cfaf2362307a082c4af066903f60f58497202d03ee23787c281ef05749a740f382ca041cae8409b892a00ca044c38d185a35c461b402b81f603cc0158033001a3e1c04284c729260f0426d9421000a0c8c31080f6805703cc04280fb0056041412681d503ae080c0ed80891e4a026c17f82af036a03f2082c041005603cc04280fb2842041404b81a3000609cc64a822300661ed4bdc808f2e0a2bdc1578164820b03cc04280fb020a0abc0814105847a00ac07980fb000a04140a6937702120a6415b80af02960402084c1030109041601580f3010a03ec07e8103ae0a00ca07ec23d010a001415b80af05ee000407e814b0252085c08d816481fb062c077c15b290900ae079808501f6508402080fd039e03bc01985af2f72023cb829493005503be07780ed010a08a4914814d05fe524c14c810183be214c30040fd81e60754126808501f6508404d82ff29260abc91985f90656485a079c3ef090e203413b800514d60a340798251132208840e78a2c81f7357c07f930281ef521c9818297040200cc079808f02c903ce00283ef101a121c5358a4281df0e040ff823c81d31f0c01940e585ce021203fc07f181d03660ad838f0541004e00982a881af004c0b140cb8026063201ac0130069031600981dc8187004c5ad40bf802609f205bc0130c9502d6009847e8167004c33840b180260a7a057c01302dd029e0098ad28147004c22d409f8026111a04dc013085d023e009842c810b004c187408380262cd2040c013165901be0098afc80d3004c5b1405f80262d0a021c0130085013e0098b6a808b004cc0e82148083004c2628214807b004c01a8c25178208344eb800b161500ee1ff8bfc807336d44598923117220fc457925d0966183c4ae80e52b4a53bc0af81011d1100de009811f168d00ce009821480630ebc1bb40298cd2013c89f40118e8a004200cc46d000d005638d84d702a1004e0098305061200645ff8bbd067e301c5fe826f002a2c1c0198907141a300200ac30900321b4400a817b180e004c1828bfd006200a407b8381073a0ea45e88c0b0e52577c6004029867e09bc5fe8bbd17fe0a6429f812b2706302c44687ff1212211c9bd84ab2f99006601886d1002a05ec00983050612006401493a3070203dc14c853f006e09cc001805c806f0584060803705de0ad49c1888b007500de060816100761ab444597cd034e30749c18bc0805300640b08013060a30bc1b68bc9184a00dc01c88a9108e236401440378da200540bd8c25060a2f241b68013185e00c4184838101ee0a649c1888d108e08bc060853f006e608200cc16100260c1400c8c2f06da2f246128033114e049401cc161082e55c420787fb189e0f4c0768c5080671ab446b8029a862129ca644019805203040188013060a5f5444588d700320bbc15a9383053203dc1c0820d2992120474d82352c9e261c1c54019afaa1ab400983052f9a00649d184a700620e0407b829900260c1437b83090dea0c3401c83891e121bc43314019805200c4368801500260c1400c8c1d17822c2c35d85ad0bae246c41e803306ca23e41c0829901ed00ce0168f0929fe5322014c6d1002a05ec0b08013060a0c240f48029007a0104022803b0d5a5f340619627006603b2022c1e9185e27bc5e48c25017a2c4c35d822f00e6210496988d1270634f4a6493d522e219dc05181150bc501060f480411792314405e946506b901060f4880727a630ac5e781a70b4a03a4a3f403d83d2058400983052d461ab44538e4d00760c1400996a310824b4c36880152b1600c44a980190dea1bcc6178bc9184a02f402f93831bd23e7c24289210cdd00ee483880726f6166c07e40318da2005423d817a80530db4106835913864f4c2d683d3071603b41994015807a004e182830909a600c4009803b008230345de833f180e02fc0708c0b09820ffc0fc8029047a0052020c013008a314402080c100d2134c0188309017e07e4014854a80d301141b64029816e0c1437b8029000609cc01b820504be03dc1ad87af14f50116034804100264e8c9d38045016e0e2a022c3d3002603041c581f9008901a68938041018207e4403801309a600c4182830900d22f3c07093a307022694053835f01720812034c0b70336011400a8029040901161c0811708a1010601d81e9043a0db40098c5109a6) (ReplayFast.packedGroup 6 0x17c02287b500c6259cbc6823f10ed018e2ef91dc808b001489a8033008a299a02fc12d066a11e4237834900c900ee00980030182006c0b680230cc206f4002853f03120dfc2dd83b91085008e0098003018214fc29d81b9037a0534612801d018a16ec610961f302a5304611401b802606f40028003018214fc0c481bb032a053423c846f003604e490c849705d602f438d93590b2e4d4407580650076073425985bb0e062fa200ec3fb183e30949898703018a165c1e9933317d1004e01b801d0702010c01a81f5029a004c29c8023186e30fc06c83a5180d008e01a93a3100653144e68bdb13a6300a009c0132c4e0c0401e4013803a0afc06d80e300464ddc89a80230a8a05a4516801d057e036c02181f52fe600ac31080130b62026c01984c507b5008e0b4801d01c6036c021906500560dfc65c83c4803b017c0118085003a54742a2928b0786062a00ec043004636bc516847b03ea053429c809d00c600d4a428bdb0039018e1a295aa80bf010c011808502d236bc516847b03ea053402f853900c6045c1b7809d144210ac95d409d815e1cd49f7848c80c7001401a91c3238a1b54a4280e902e22f6c05789a080bf0b9c232951d0a8a147494580b52c7e11bc8d7402382d2010c232805f308603241bf800500460664364816700c604ec002846f026a58a42184063a0a6471406f9116804703242a28005018e05a4c21837f006a0c0404e80230196018c5f1813b2de5018e0b48a2d25024a8c03140cba37e482c1c980ca813b28b418082dd0192151400281693086010c1bf805f03d207d404e8b6d0275031e516805f02d215fc364830105ba610c02180c906fe07a40fa8005197204d404ec4652386414c8b691c50c0e027406340c983ea274c0b4969d04064ddc4088979004e010c29c8005308609dc02f8daf03ea1dd408a804929b239ac6de80c92f72419424c411582d220444bc9461308639ac19682fd1b7a0322086c03507da5214a618d2b04720434603410795aa3562080c03503be547417240ff88ca010a079cc4f04de0cca075d13f241a2e0c8f640cd819a3ec41a98fc081af2d54abb409f800a11e404f85fb01da2dfc2bf83d30c1610ec5108e932575027e04f80d7006a08b4060948507da0f7c0758bdd186e301c0bb815881d700d4abb8a35120a30045e8884f12e103a60cf94c5180d035e1ef8b44813f05a404f40b5968a040204fd1dd016a02bc23d84790146030401b809f01ae2d140ab800081af11e400285fb2932011431083bc819f57cc07585452c2a1cd4541921e817300bc08440ab87d603b2054c15d0a910296af197e52fc101561cb95f280a3206c028805510ad020e2ba8007015a015c017819d069604248ab408189b603a203ec2c1010e023442d81bb078e5d440b9407b809e26a2037c165192e318a014c029222a01ec8e24031870200c4026821f3086017c0278165254627ec03784bb01ae00a2037c04d043e017c027803102ca4a8c4fd8207308609dc1e084bb0812307ca3785f921c500c6027805f04ee013410f8047248a17ac2048e8f0582610c018807905c202ac121906d13f6032406b90e48063013410f82c11d1e011c20f82af009e09dc92285eb081200c410f805f08364a9411280ab0a5627ec60f89e3236201a61a586348063610c13b805f192a4a040188379014a02ac3ef87e7276a053c4fd810701ae307c58789e3033a319a026c27700be013c67487d70faa38dc0239245055e0c042f581ad009a267c7e480a514d9017e0718bb7031204c4105813d242d013e02783e92b15013eac581d9009e0e5c1808423132a0f04637969112fd013eac581d912f21f541e783d72b1607644bc87d5079e1f5c0cc804f0152364418f82271c2203ca027d58b03b225e43ea83cf06022d942fc8199192238da01bcb0b006a008e589803706b209bc0118b1915021f3418a830116320f8c5834023804608f40278b0714162c3a027c301006f0d644c2802304de200c58086b715022c6404283ef090e2c442c1882904962c12011c359034e008c3488b190182166c4f98903259a00dc58b8015161d00de06080ed07a61d540d4402386b2069c019802301822c042cd89f3048e03e448188cf022900563a18545023e1c6c3a18037002a086c0379577120a24044a188d1023a2bc439f8191295210f42a58d572dfe2be200ac0370e86013c02f83170e86005401b804f00be1c6c0a883c9047a0014b2593a3120a250c08e807d0b19017e092832506461cdc0a08366809f005411e8037000a1d0c07f857f086a2c2c9a281252bbe1ca45904037802a00dc02780ff173a521a027c015006e08f427381210e364a8c027805f010201a422c40818e86049cabb8905128604742c68b210e4606444b1928080bf08f402f806994162c2a027c487010209bc02780690106160489294350ba102063ff830b0412074c2c087770abe23cc426404f847a1ffc38d826f0e9a55dc0b586470c8a24144808907128623cc498811d0b1a02043e587cf0e4a16042af855d0db6449411b866b131e054ca3f4037802a048408f871b043601bc4c09577024e241459d8943023a2bc439f803725460e5c9404037901a1dfc1f5825b0b7e091c0a34015823e030401987430e3604840948359009e24144a1811d1606152c00a92a303222434455826f029a)))) (q (q (ReplayFast.packedGroup 6 0xe615f804b056e11bc00d8465007200cc26280190036188401887610eb624b42ff87f30762102c5ba83070b621c2c01d853680630eac8e98545006259fc22b8306809706cc008801b00960adc0ca803308a6112c020c0f9004100e600c912d0072307c0ad8b0a8023562c00840078032013c0034011857e00441d1842308320adc31083a508de02440884011857e006c15b8465007200443aa403980325cd49088fa320fe423c846900b089a36d2008c0530622006c02082b708ca06540d9853f00720e74120801105e602fa01cc019242200e404280350182023c11682e7145e2e440ae81090111014e00d80411489014600c82c9227d010623282b700360afc02083112c1a00e4029838100a100e600c92111f4641fc847908d2016420401c818e80a70064020816d0a7e0afc1e9801b073a422c51e405183960f540618a351675010615f801b0096014402083f91eba02141f882f305ea0b6c147877f04ae0ebc41d4041803648442328019142a17dc82480411b6a1e3445783f524ba5752028c01b057e012c9088465038202141fc83f10f1a437c020c01900822852027c0ad0cea43ba020c5f7209200de25996e88033006c01b80190526059201bc03701c6006400b984a806f036c163801b003200dc08582930bee034c7b5833d01be403a014c195009e021200cc04100520064149810b0036036c1639735056e0a0c056805706a6455c02985dd02b60b8a00cc01b00820b1c014810b05060064056404f80420bea020c01b00520a4c71b40318a8a113c24a95c28053006c014801701fe07d4014810b05261774b99958b13f63ebc10382130e1a00c405186dc805300a4163804308ca00a420c82b701b6013c14992ff0bba5614b8d886f116e0104028806b14be056c86b40518a2a425c84c980306a6456a027c10b0526033406f8da6808340542ec84308053042c14985230cd20014000802906a6414c259810b0526037c3c0810708da34b404c91c2806f0d4c19d402d8ffa1adc773402586020052010c085003b006c001803707461c0c04b805f101a09ec05b853b0a7e00841618015192e009437f80c1006a00740168c37230a0e32016d58b02ba03f4355402581820014020801d2b1603c200ec1fd0039008600d806e800700dc29f803500420094001802d0181000e001807a805b313c04b83a300be2f741c3809b02ba30da012c021002a00941d6801508ca013c070826f2aee025406b98392d7e24043369075005a4b4c4418c0f106638ca027c04f0a760e8c1c6805107d2006c05480c080a30e3411981ff014a03047488234804b0eb44fe838b01c209bc2df8f47012a035cb5f83e90c0e19b483a81a71a71008600a86b70a7611942018025100600845fc8c4313fa315c1c5872701c209bcabb809501ae60e448082cf005a13d402883b302fa168a010c015004a200c35b853b08ca100c01089c517de0c645fb957701c209bc04a872712022a04b5f84f50f2201fa010c015013a025c29d83a3014203049fa876f10061adc010826f01e60cbc97880f480430b840b888030d6e2a049fd8901121a4b4c2d480af01c2025406b91ad05a60a1c1688020815f109c19940a186fe270204ec097074609ec0c28c9505c20534060862f28e209940bc40258d6e025c29d83a3004a061417080c10c5e30dc6288c4f17e630fc38b87f712ed009629d8bf318a20db45ee80e10ede1fdc35b84650806313c4f78c3f194203d42a388ef113e23644458931181e4bb40128c37053a0a6c16887170b824f2c42582cf2fda191c27594531b6501fe07086b726f257fc8d689010c0e1914969889900fe4bb2045c59d0495016e1ac86b701c21a3ca38859d0ba624044818d5d235a263c05d4015810a016c04e83eb179e00540538b01013a016c1f483ad002a0e941e98bc90116010c5e28465032a16540ad81810e3e04bc8bf816900022414481945f070a224496687690142594406040a19b6a037c4578357111e04da02dcbc90142016c05780851ad203041788b00815f2f24050805b2bfa0212050c0a1010a00540558bce802b00545e440a1810a02765dd809d015e2f240508bce815f2c040cb80d501820f4c5e48035039a200c07b8bc4813b2f2401a809d0086200c0028bbb074a02bc0a5857f030e046a057cbcf17762f24050c3dd1789005600a8bcc813b2f3400a808480cb055c1c9809a802b005402d8bce802b0bbc00a839300ca03040ab809b072e110a04dc01b000101963ff826f30860e5c5e2871b02b65a7c5dc401580ca005405b80c080cb01941d189bd0e060f4c5e295e91775019608f8bc480b70bbc5e6805b0109018e0018273030a35d4bba405b80c6016c032803480db01b4c1c406580ca000c03d8bbb11262ee2032c003030a10fc03680dd1ae9016e13780350e320054a598393138e10445739555120a016c32386450e461f3c3928891271e1a3c5e38bb9137606441cb886706f621a418882bd06aa056c5e24015802a2f12031c0c103da2f0202fc01b087d012600d8e36808b09bc135835880770cd408281e080471594a0986008037010c00981890372000c00286df00360124a058c6b248617a41268023007615e4832403b800606e4635824d035e0284915401b802606f400186df000a03040c481bb037206bc0ca801b027a05b401186610076) (q (ReplayFast.packedGroup 5 0x24013801b1506034c96b827900d246e2005c0350d6e30544e88b09008a002a00ac035182a2c4c2248c4e801f065401e400d84ce01dc01a86b7001a0db4b908332801b00d435b80e13072194c6274009800a010400d8009001e0b0c00f800d0a76008a006c00f0586012400d81650012005464b9329005e00ac77c8019001a048cb06400f805e005407280050012010c00b8049055e00cc0879413013600dc060800f008e081201bc15d0dc6276a019c0090a76119400d8005007500be0538008802b03940048097058a0ae40468087037e06c477c8039005e095c2258f5d00f9003e157853b032a008404b82e103fe01e40c18015006e003a015d53d29850026025800905760b0c8ee80428013039401982af007e00240028017000a5474009802b035a34ac2c5857f04565bd201fc033055e0b0400980e5000a00242328539002e03b401dc0831a56162c028857f2e79002601982af05820024bec803a801300241f68369298500ce0198005007d00ce0808005006600fe00b80488077149495d403381ca004c00f804902ca2a0c77c802f228e0434b0a803b2b5500ae04f802b007e00ca028d35d0359013e00d972880172a040054019841e0062025c0db00830b1c003402985ce00a200ac08100290076173801c80070b9c001402185ce008201fc0fb002900f6173803c801f003c00a403ba926005201cd705002900de231801480330064a1340318032445a017c0f90029005e23d8007002e00bc157801b006200dc11e809e806f021429f8c9700ba504c1399341277658349fe403180360f4c04d80310072276a018c3d30a7e14ec64b89db02ba030408986bd237100be00b878d000e02141658bb30546006c01794130a7e14e40088058805f0064232800700124454879809b0cda00bc01897332e7217b2018c01908ca445487980372049005e1e98007002e021415780310a7e033c4ed95ab007303bc04d4031802e02141f983f905ce0abc1e98007056200c40ef951d02060e64391860107da34ac38c80672aaa301a018c01b08ca065464b806306fe504c069914f001202e48e1401787a6001c04283f301460b2c5d983ad054e006c00b8539004700444ed401780320214151895b006a0a9417380072826444c88a90f30c0e1b4c143866d1a56008c16a84fd0c8a2212008c01901260592003c043058a0afc00380110036108c2108419148a0c041cb807b00e9001e01c82bf0c4200ec15b801b08ca00c429c8019007e5cd41c08017148a03b4281908b186e001c9d180b100a100c62378033006203ec042403b8072004415f81b304e6065400d8017006629141ce804100c1) (ReplayFast.packedGroup 4 0x9400e826701c200d4002804108ca000c0068009189e314403298430181000600480430cca009400e826701c200140208465000600d400d802702b600041c28007001b035cb5f9839012a19b40399746800f31445bf8bdc8007002400780050082001c3c680250006002e004801b04620304674807b009a1f5cb0c8e37035a0abc1be956e800f0024003800f000a00940208029001a00d2003c009000a003c138800700165a7406095fd0f1a009400180130461002e004801505820094007800504e2001cb4e80c107ce2044212825d2bfa00d43fb801b001608c49b38b13130a022c02d401580120094007800504e2001cb4e80c12bfa00d400d801f04622c4a007c009006a009435b840300460abc00a878d0006006420c841f001e313c015806500aa03044bc8c04801f099c01a86b71502003a015c009189e30fc03280d101821dbc4bc8bf28047002400a878d004a000c00c8419006a007c6278719072600c200ac0090032107420c80230582013c00a4023801200940708019083200d400f8c4f182a1c64443892f005a0a6461f87292be62f7200fc0e1003d00560048019006a0094006c01500163d1c00680b2803f01b42a640198012010c013801b0f1a009416c8002802f00241d082c30582106420f841d0036046464b80270e3e))) (q (ReplayFast.packedGroup 2 0xd4136807126ae0924497835901ce126c11983030181000e004803500020db4401800500060e2c0768477023602ac1e9857f01ce0c649bd81cd12064b3444080268007002401a80250d6e00041b68003003a09ac540820c8007002400d800106da09b403883590a7a57f400b8011004d000600480010086) (q (ReplayFast.packedGroup 1 0xccc003838b30860304073806526ae00841364007801200040018333004a0db4003801d00160e4c1e996530719001e004800100060ccc38c802506da) (ReplayFast.packedGroup 0 0x140208009004a00041b680350006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38990 : (runProg 6 (evenMask 217) (s38990,get4 s38990 0) p38990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h34 h44 h84 h86 h88 h90 h102 h104 h106 h108 h112 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3271 63),Z6878,(R u1 Z3 1)⟩,⟨Z702,(R (R Z4312 u22 22) u86 86),(R Z7839 u122 122),Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6090,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3521,Z7038,(R Z166 u20 20)⟩,⟨Z811,Z4724,Z811,Z811⟩,⟨Z1871,(R Z5594 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6230 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3758,Z7216,Z364⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4937 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5770 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6490 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4049,(R Z7577 u122 122),(R u79 Z539 79)⟩,⟨Z1394,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1394,Z1394⟩,⟨Z2349,Z5962,Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6704,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,Z6901,(R u65 Z29 65)⟩,⟨Z718,Z4462,Z718,Z718⟩,⟨(R u88 Z1649 88),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2593 u98 98) u122 122),Z6120,(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩⟩,⟨⟨(R u1 Z211 1),Z3614,Z7071,(R u1 Z211 1)⟩,⟨(R Z941 u20 20),Z4767,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z5639 u112 112),Z1923,Z1923⟩,⟨Z2790,(R Z6292 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R u104 Z397 104),Z3811,(R Z7247 u122 122),(R u104 Z397 104)⟩,⟨Z1274,Z4980,Z1274,Z1274⟩,⟨Z2204,(R (R Z5803 u102 102) u112 112),Z2204,Z2204⟩,⟨Z2986,Z6570,Z2986,Z2986⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4128 u22 22) u86 86),Z7639,(R Z587 u44 44)⟩,⟨Z1430,Z5152,Z1430,Z1430⟩,⟨Z2366,Z5996,Z2366,Z2366⟩,⟨Z3198,(R Z6730 u122 122),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,Z6969,(R u65 Z62 65)⟩,⟨(R u79 Z742 79),(R Z4600 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1771,(R (R Z5405 u22 22) u86 86),Z1771,Z1771⟩,⟨Z2645,Z6160,Z2645,Z2645⟩⟩,⟨⟨Z260,Z3649,(R Z7117 u122 122),Z260⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4827,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5713 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6348 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,Z7295,(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),(R Z5008 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R Z5843 u106 106) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4262 u22 22) u86 86),Z7685,(R u108 Z610 108)⟩,⟨Z1490,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6027 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u122 122),Z6762,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R Z7008 u122 122),(R u65 Z126 65)⟩,⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5456,Z1815,Z1815⟩,⟨(R u84 Z2691 84),Z6198,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3701,Z7160,(R u15 Z308 15)⟩,⟨(R Z1072 u86 86),(R Z4887 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5737 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2886,Z6450,Z2886,Z2886⟩⟩,⟨⟨Z486,Z3883,Z7412,Z486⟩,⟨Z1356,(R Z5047 u112 112),Z1356,Z1356⟩,⟨Z2319,Z5887,Z2319,Z2319⟩,⟨(R u108 Z3116 108),Z6664,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4285 u22 22) u86 86) u106 106),(R Z7731 u122 122),(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),(R (R Z5350 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),Z6055,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z6825,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3291 127),(R Z6883 u122 122),(R u1 Z12 1)⟩,⟨Z706,(R Z4344 u106 106),(R Z7850 u122 122),Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5370 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6095,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3539,Z7044,(R u84 Z177 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4735 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,Z5602,Z1886,Z1886⟩,⟨(R u113 Z2745 113),Z6244,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3762,Z7225,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4942 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u34 Z2141 34),(R Z5779 u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2955 113),Z6500,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4060 u22 22) u86 86),(R Z7587 u122 122),(R u79 Z550 79)⟩,⟨Z1400,(R Z5120 u106 106),Z1400,Z1400⟩,⟨Z2353,Z5968,Z2353,Z2353⟩,⟨(R u127 Z3166 127),(R Z6710 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z6909,(R u65 Z34 65)⟩,⟨Z722,Z4512,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6128,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,Z7098,(R u65 Z226 65)⟩,⟨(R u84 Z951 84),(R (R Z4788 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1932,Z5650,Z1932,Z1932⟩,⟨(R (R Z2803 u86 86) u102 102),Z6306,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7268,(R u1 Z408 1)⟩,⟨(R Z1286 u90 90),Z4986,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2218 108),(R (R Z5812 u102 102) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4153 u102 102),Z7654,(R Z591 u44 44)⟩,⟨(R u84 Z1440 84),(R Z5160 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2370,Z6006,Z2370,Z2370⟩,⟨Z3203,Z6737,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z6974,(R u65 Z69 65)⟩,⟨(R u79 Z746 79),(R (R Z4606 u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u33 33),(R (R Z5410 u22 22) u86 86),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2664,(R Z6166 u122 122),Z2664,Z2664⟩⟩,⟨⟨(R Z270 u22 22),Z3665,Z7124,(R Z270 u22 22)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4849,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5721 u102 102) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),Z6408,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R Z7331 u122 122),(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),(R Z5014 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z5848 u106 106) u112 112),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3082,Z6618,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4268 u22 22) u86 86),Z7702,(R u15 Z619 15)⟩,⟨Z1494,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6784,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7014,(R u65 Z130 65)⟩,⟨(R u15 Z764 15),(R Z4664 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 Z1822 34),Z5463,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2700,Z6203,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3716,Z7170,(R u15 Z320 15)⟩,⟨Z1141,(R Z4900 u112 112),Z1141,Z1141⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,⟨Z2896,Z6462,Z2896,Z2896⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3980,Z7430,(R (R Z508 u90 90) u106 106)⟩,⟨Z1370,(R Z5053 u112 112),Z1370,Z1370⟩,⟨Z2329,Z5922,Z2329,Z2329⟩,⟨(R u63 Z3125 63),(R Z6671 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R (R Z4292 u22 22) u86 86),Z7794,Z671⟩,⟨Z1529,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2526 113),Z6060,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z6830,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3297 127),Z6889,(R u65 Z21 65)⟩,⟨Z710,Z4360,Z710,Z710⟩,⟨(R Z1628 u24 24),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6100 u122 122),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3566,(R Z7052 u122 122),(R u84 Z184 84)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4744 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u33 33),Z5606,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2767,Z6252,Z2767,Z2767⟩⟩,⟨⟨(R u104 Z386 104),Z3769,Z7234,(R u104 Z386 104)⟩,⟨Z1235,(R (R Z4947 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2146,(R Z5785 u112 112),Z2146,Z2146⟩,⟨Z2968,Z6520,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z557 79),Z4078,(R Z7622 u122 122),(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),(R Z5141 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2358,Z5980,Z2358,Z2358⟩,⟨Z3185,Z6714,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R Z6916 u122 122),(R u1 Z38 1)⟩,⟨(R u15 Z728 15),(R Z4574 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u34 Z1730 34),(R (R Z5395 u22 22) u86 86),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R Z7106 u122 122),(R u65 Z237 65)⟩,⟨(R u84 Z998 84),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u34 Z1942 34),Z5658,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u63 Z2808 63),Z6318,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3829,Z7279,(R u1 Z421 1)⟩,⟨(R u26 Z1291 26),Z4991,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2225 108),(R (R Z5819 u106 106) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4168,Z7663,(R u108 Z600 108)⟩,⟨Z1465,(R (R Z5174 u106 106) u112 112),Z1465,Z1465⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6015,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3217,Z6746,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3436,Z6980,(R u1 Z90 1)⟩,⟨(R u79 Z750 79),(R Z4617 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1797,Z1797⟩,⟨(R Z2672 u20 20),Z6174,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3680,Z7142,(R Z294 u86 86)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨Z2029,(R Z5725 u106 106),Z2029,Z2029⟩,⟨Z2859,Z6439,Z2859,Z2859⟩⟩,⟨⟨Z463,Z3874,Z7349,Z463⟩,⟨(R u26 Z1307 26),(R Z5027 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2302,(R Z5859 u112 112),Z2302,Z2302⟩,⟨(R Z3095 u44 44),Z6623,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4273 u22 22) u86 86),(R Z7711 u122 122),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z5341 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z6039,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),Z6807,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z150,Z3496,(R Z7026 u122 122),Z150⟩,⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1850 104),Z5483,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2713 49),Z6212,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3724,Z7189,(R u79 Z340 79)⟩,⟨(R u88 Z1156 88),Z4908,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2096,Z5752,Z2096,Z2096⟩,⟨(R u88 Z2900 88),Z6478,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z512,Z3992,Z7458,Z512⟩,⟨Z1382,(R (R Z5076 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2340,Z5946,Z2340,Z2340⟩,⟨(R u63 Z3136 63),Z6692,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,(R (R (R Z4298 u22 22) u86 86) u112 112),Z7806,Z688⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5358 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z6070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),Z6837,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z6897,(R u65 Z25 65)⟩,⟨Z714,(R Z4436 u102 102),Z714,Z714⟩,⟨(R u88 Z1643 88),(R (R Z5380 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6108,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨Z189,Z3589,Z7066,Z189⟩,⟨Z917,(R (R Z4752 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z5628 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2777 u22 22),Z6280,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u104 Z392 104),Z3794,Z7240,(R u104 Z392 104)⟩,⟨Z1247,(R (R Z4951 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u34 Z2156 34),(R (R Z5797 u102 102) u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u26 Z2978 26),Z6526,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z573,Z4114,(R Z7631 u122 122),Z573⟩,⟨Z1426,Z5146,Z1426,Z1426⟩,⟨Z2362,Z5986,Z2362,Z2362⟩,⟨Z3194,Z6723,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3373,(R Z6945 u122 122),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z735 15),(R Z4589 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2633 113),Z6155,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3641,Z7112,Z247⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,(R Z5692 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2820 63),Z6342,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R Z7289 u122 122),(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),Z5004,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2276 108),(R Z5833 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3057 127),(R Z6598 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4188,(R Z7677 u122 122),(R u108 Z604 108)⟩,⟨Z1479,(R (R Z5314 u22 22) u86 86),Z1479,Z1479⟩,⟨(R (R Z2399 u102 102) u106 106),Z6022,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3224 u122 122),Z6753,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,Z6989,(R u65 Z115 65)⟩,⟨(R u79 Z754 79),Z4628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z5435,Z1809,Z1809⟩,⟨(R u84 Z2682 84),Z6186,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3686,Z7149,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1048 u22 22),(R Z4859 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2075 104),(R Z5733 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6445 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z472,Z3879,(R Z7387 u122 122),Z472⟩,⟨Z1341,(R (R Z5038 u106 106) u112 112),Z1341,Z1341⟩,⟨Z2313,(R Z5869 u112 112),Z2313,Z2313⟩,⟨Z3106,(R Z6628 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7727,(R u79 Z647 79)⟩,⟨Z1504,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6050,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6818,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3505,Z7034,(R Z162 u20 20)⟩,⟨(R u79 Z789 79),Z4708,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5508,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2727 113),Z6222,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7198,(R u79 Z346 79)⟩,⟨(R u88 Z1162 88),Z4913,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u33 33),(R (R Z5757 u102 102) u112 112),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2912,Z6484,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z519 15),Z4028,Z7486,(R u15 Z519 15)⟩,⟨Z1389,(R (R Z5080 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2344,Z5956,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6699 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R (R Z4306 u22 22) u86 86),(R Z7814 u122 122),Z694⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5362 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z6855 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),(R Z6880 u122 122),(R u1 Z4 1)⟩,⟨Z703,Z4320,(R Z7841 u122 122),Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5367 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3524,Z7040,(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4728,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,(R Z5599 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R Z6231 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3759,Z7218,(R Z375 u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4939 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5772 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6491 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4052,Z7580,(R u79 Z543 79)⟩,⟨(R u26 Z1395 26),(R (R Z5085 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2350,Z5963,Z2350,Z2350⟩,⟨(R u127 Z3163 127),(R Z6706 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z6904,(R u65 Z30 65)⟩,⟨Z719,Z4468,Z719,Z719⟩,⟨(R u88 Z1650 88),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,Z6121,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R Z7081 u122 122),(R u1 Z213 1)⟩,⟨(R u84 Z948 84),(R (R Z4784 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u34 Z1929 34),Z5640,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2800 u102 102),Z6298,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3813,Z7261,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1282 u90 90),Z4981,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z5807 u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),Z4132,Z7640,(R Z588 u44 44)⟩,⟨(R u84 Z1437 84),(R Z5153 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2367,Z5998,Z2367,Z2367⟩,⟨Z3199,Z6731,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3394,(R Z6970 u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z743 79),(R Z4602 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5407 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2647,Z6162,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3651,Z7119,Z262⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4832,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2004 104),Z5715,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z6402,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7299,(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),Z5009,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R Z5845 u106 106),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4264 u22 22) u86 86),(R Z7686 u122 122),(R u108 Z611 108)⟩,⟨Z1491,(R (R Z5319 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6028 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u122 122),(R Z6763 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7010,(R u65 Z127 65)⟩,⟨(R u15 Z761 15),(R Z4656 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5457 u106 106),Z1817,Z1817⟩,⟨(R u84 Z2692 84),Z6199,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,(R Z7162 u122 122),(R u15 Z309 15)⟩,⟨(R Z1074 u86 86),(R Z4888 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5739 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u104 Z2888 104),Z6452,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z496,Z3884,(R Z7422 u122 122),Z496⟩,⟨Z1364,Z5048,Z1364,Z1364⟩,⟨Z2326,Z5890,Z2326,Z2326⟩,⟨(R u108 Z3117 108),Z6667,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7732 u122 122),(R u79 Z659 79)⟩,⟨(R u26 Z1513 26),(R (R Z5351 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2520 49),Z6056,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3255 127),Z6826,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u127 Z3292 127),Z6884,(R (R u1 Z18 1) u33 33)⟩,⟨Z707,Z4348,(R Z7851 u122 122),Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5371 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6096,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨Z178,Z3540,Z7047,Z178⟩,⟨(R u113 (R u65 Z847 65) 113),Z4738,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1892 u33 33),Z5603,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2750,Z6246,Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3763,(R Z7226 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2142,Z5781,Z2142,Z2142⟩,⟨(R u113 Z2956 113),Z6502,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4064,Z7601,(R u79 Z551 79)⟩,⟨Z1401,Z5135,Z1401,Z1401⟩,⟨Z2354,Z5970,Z2354,Z2354⟩,⟨Z3175,(R Z6711 u122 122),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z6913,Z35⟩,⟨Z723,Z4514,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,Z7101,(R u65 Z227 65)⟩,⟨(R u84 Z952 84),(R (R Z4789 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1933,Z5652,Z1933,Z1933⟩,⟨(R (R Z2804 u86 86) u102 102),Z6308,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,Z7269,(R u1 Z411 1)⟩,⟨Z1287,(R Z4987 u112 112),Z1287,Z1287⟩,⟨(R u108 Z2219 108),(R (R Z5813 u102 102) u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3031 63),Z6586,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z593,(R Z4156 u102 102),Z7656,Z593⟩,⟨(R Z1443 u90 90),(R (R Z5161 u102 102) u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2371,Z6007,Z2371,Z2371⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3420,Z6976,(R Z87 u98 98)⟩,⟨(R u79 Z747 79),(R (R Z4608 u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u33 33),(R (R Z5411 u22 22) u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2668,(R Z6168 u122 122),Z2668,Z2668⟩⟩,⟨⟨(R Z272 u22 22),Z3668,Z7125,(R Z272 u22 22)⟩,⟨(R u84 Z1020 84),Z4851,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2010 104),(R Z5722 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),Z6416,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3866,Z7332,Z455⟩,⟨(R u26 Z1304 26),(R (R Z5022 u102 102) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R Z5849 u106 106) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨Z3086,Z6619,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4269 u22 22) u86 86),Z7708,(R u15 Z620 15)⟩,⟨Z1495,(R (R Z5324 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6034,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6785,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R Z7015 u122 122),Z139⟩,⟨(R u15 Z765 15),(R Z4668 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R Z5464 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2706 49),Z6204,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3718,(R Z7171 u122 122),(R u79 Z328 79)⟩,⟨Z1142,Z4903,Z1142,Z1142⟩,⟨Z2086,(R Z5747 u112 112),Z2086,Z2086⟩,⟨(R u104 Z2897 104),Z6464,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3985 u22 22) u86 86),Z7431,(R (R Z509 u90 90) u106 106)⟩,⟨Z1371,Z5055,Z1371,Z1371⟩,⟨Z2330,Z5930,Z2330,Z2330⟩,⟨(R u63 Z3126 63),(R Z6672 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z679,(R (R Z4294 u22 22) u86 86),(R Z7795 u122 122),Z679⟩,⟨Z1530,(R (R Z5355 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6066,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z6831,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3299 127),Z6890,(R u65 Z22 65)⟩,⟨Z711,Z4368,Z711,Z711⟩,⟨Z1629,(R (R Z5377 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6102,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z185,Z3572,Z7056,Z185⟩,⟨Z864,Z4746,Z864,Z864⟩,⟨(R Z1897 u33 33),Z5607,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2774,Z6260,Z2774,Z2774⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3773,Z7235,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u26 Z1236 26),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u34 Z2153 34),Z5788,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2971,Z6521,Z2971,Z2971⟩⟩,⟨⟨Z562,(R Z4106 u112 112),Z7627,Z562⟩,⟨(R u26 Z1410 26),Z5143,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2359,Z5981,Z2359,Z2359⟩,⟨Z3189,Z6719,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3357,Z6920,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z730 15),(R Z4576 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2623 113),Z6146,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3635,Z7107,(R u65 Z238 65)⟩,⟨(R u84 Z999 84),(R (R Z4793 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u34 Z1943 34),(R Z5659 u112 112),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u63 Z2811 63),Z6328,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3830,(R Z7282 u122 122),(R u1 Z423 1)⟩,⟨(R u26 Z1292 26),(R Z4998 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2231,(R Z5821 u106 106),Z2231,Z2231⟩,⟨(R u127 Z3050 127),Z6594,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4176 u112 112),Z7664,(R u108 Z601 108)⟩,⟨Z1467,(R Z5175 u106 106),Z1467,Z1467⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6016,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3218,(R Z6747 u122 122),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R Z6981 u122 122),(R u1 Z91 1)⟩,⟨(R u79 Z751 79),(R Z4618 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R (R Z5415 u22 22) u86 86),Z1798,Z1798⟩,⟨(R Z2673 u20 20),Z6176,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z295 u102 102),Z3682,(R Z7144 u122 122),(R Z295 u102 102)⟩,⟨Z1039,(R Z4855 u112 112),Z1039,Z1039⟩,⟨(R u104 Z2062 104),(R Z5728 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2860,Z6440,Z2860,Z2860⟩⟩,⟨⟨(R u26 Z465 26),Z3875,Z7350,(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z5029 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2303,Z5860,Z2303,Z2303⟩,⟨(R Z3096 u44 44),Z6624,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4274 u22 22) u86 86),Z7719,(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5342 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2478 u40 40),Z6040,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),Z6814,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z152,Z3498,Z7031,Z152⟩,⟨(R u79 Z785 79),Z4692,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1851 104),(R Z5484 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2717 49),Z6218,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3733,Z7190,(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),Z4910,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u33 33),(R Z5753 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6479,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z513 15),Z4000,Z7465,(R u15 Z513 15)⟩,⟨Z1383,(R (R Z5077 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2341,Z5947,Z2341,Z2341⟩,⟨(R u63 Z3137 63),Z6695,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7807 u122 122),Z689⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5359 u22 22) u86 86) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6838 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z6898,(R u65 Z26 65)⟩,⟨Z715,Z4440,Z715,Z715⟩,⟨Z1645,(R (R Z5381 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u113 Z2568 113),Z6110,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z194,Z3591,(R Z7067 u122 122),Z194⟩,⟨Z934,Z4757,Z934,Z934⟩,⟨(R Z1919 u102 102),(R Z5632 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2778 u22 22),Z6288,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3799,Z7244,(R u88 Z393 88)⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨(R Z2159 u44 44),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2981 26),Z6528,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z576,Z4117,(R Z7632 u122 122),Z576⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨Z2363,Z5988,Z2363,Z2363⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z6959,(R u1 Z43 1)⟩,⟨(R u15 Z737 15),(R Z4592 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2634 113),Z6156,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z249,Z3642,Z7114,Z249⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1989,(R Z5698 u112 112),Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6344,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,Z7290,(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),(R Z5005 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2277 108),Z5837,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3061 127),(R Z6599 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4253 u22 22) u86 86),Z7682,(R u108 Z606 108)⟩,⟨Z1480,(R (R Z5315 u22 22) u86 86),Z1480,Z1480⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6023,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R Z3225 u122 122),Z6755,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,Z6990,(R u65 Z116 65)⟩,⟨(R u79 Z757 79),Z4632,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5439 u112 112),Z1812,Z1812⟩,⟨Z2684,Z6188,Z2684,Z2684⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3688,Z7150,(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,(R Z4864 u112 112),Z1063,Z1063⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z5734 u106 106) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6446 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z475 26),Z3880,(R Z7394 u122 122),(R u26 Z475 26)⟩,⟨Z1343,(R Z5039 u106 106),Z1343,Z1343⟩,⟨Z2314,(R Z5871 u112 112),Z2314,Z2314⟩,⟨(R u108 Z3107 108),Z6659,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7728,(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R (R Z5346 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2514 49),Z6051,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z6820,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z163,Z3506,(R Z7035 u122 122),Z163⟩,⟨(R u79 Z790 79),(R Z4712 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5587,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2731 113),Z6224,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z349,Z3745,Z7199,Z349⟩,⟨Z1168,(R Z4917 u112 112),Z1168,Z1168⟩,⟨(R Z2109 u33 33),(R Z5759 u102 102),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2920 49),Z6486,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4032,Z7567,(R u15 Z524 15)⟩,⟨Z1390,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1390,Z1390⟩,⟨Z2345,Z5958,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6700 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,(R (R Z4308 u22 22) u86 86),Z7815,Z695⟩,⟨Z1553,(R (R Z5363 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),Z6861,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),Z6881,(R u1 Z5 1)⟩,⟨Z704,(R Z4336 u102 102),(R Z7842 u122 122),Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5368 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6092,Z2541,Z2541⟩⟩,⟨⟨Z172,Z3525,Z7041,Z172⟩,⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,Z5600,Z1874,Z1874⟩,⟨(R u113 Z2743 113),(R Z6232 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3760,Z7223,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4940 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5773 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6492 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4057 u22 22) u86 86),Z7584,(R u79 Z544 79)⟩,⟨(R u26 Z1397 26),(R (R Z5086 u22 22) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,Z5964,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6707 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z6905,(R u65 Z31 65)⟩,⟨Z720,Z4484,Z720,Z720⟩,⟨Z1655,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2595 49),Z6122,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7095,(R u65 Z221 65)⟩,⟨(R u84 Z949 84),(R (R Z4786 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u34 Z1930 34),(R Z5643 u112 112),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2801 u86 86),Z6302,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3816,Z7262,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1283 u90 90),(R Z4984 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2214 u44 44),(R Z5810 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3019 63),Z6572,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4140,Z7641,(R Z589 u44 44)⟩,⟨(R u84 Z1438 84),Z5156,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2368,Z5999,Z2368,Z2368⟩,⟨Z3200,Z6735,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z6971,(R u65 Z66 65)⟩,⟨(R u79 Z744 79),(R Z4604 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u33 33),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2652,Z6163,Z2652,Z2652⟩⟩,⟨⟨(R Z268 u22 22),Z3661,Z7120,(R Z268 u22 22)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4836,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2006 104),Z5716,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),Z6404,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7320,(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),Z5010,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z5846 u106 106),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z3073,Z6615,Z3073,Z3073⟩⟩,⟨⟨Z612,(R (R Z4265 u22 22) u86 86),(R Z7687 u122 122),Z612⟩,⟨Z1492,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6767,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z7012,(R u65 Z128 65)⟩,⟨(R u15 Z762 15),(R (R Z4658 u106 106) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R Z5460 u112 112),Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6200,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3704,Z7168,(R u15 Z315 15)⟩,⟨Z1075,(R Z4894 u112 112),Z1075,Z1075⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5742,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u88 Z2889 88),Z6458,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z506 u90 90),Z3885,Z7423,(R Z506 u90 90)⟩,⟨Z1366,Z5050,Z1366,Z1366⟩,⟨Z2327,Z5906,Z2327,Z2327⟩,⟨(R Z3119 u122 122),Z6668,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4288 u22 22) u86 86) u106 106),Z7791,(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5352 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6058,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3256 127),Z6827,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3294 127),Z6885,(R u65 Z19 65)⟩,⟨Z708,Z4352,(R Z7852 u122 122),Z708⟩,⟨Z1606,(R (R Z5372 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R Z6098 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3542,Z7050,(R u84 Z181 84)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4739,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u33 33),(R Z5604 u112 112),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2753,Z6248,Z2753,Z2753⟩⟩,⟨⟨Z380,Z3764,Z7227,Z380⟩,⟨(R u88 Z1228 88),(R (R Z4944 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u34 Z2144 34),(R Z5783 u112 112),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2958 113),Z6503,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4070,(R Z7604 u122 122),(R u79 Z555 79)⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨Z2355,Z5972,Z2355,Z2355⟩,⟨Z3177,(R Z6712 u122 122),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z6914,(R u1 Z36 1)⟩,⟨(R u15 Z726 15),(R Z4538 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 Z1723 34),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,Z7104,(R u65 Z232 65)⟩,⟨Z969,(R (R (R Z4790 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨(R (R Z2805 u86 86) u102 102),Z6314,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,Z7270,(R u1 Z414 1)⟩,⟨(R u26 Z1289 26),Z4988,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2223 108),(R Z5816 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,Z4160,Z7657,Z594⟩,⟨Z1447,(R Z5164 u102 102),Z1447,Z1447⟩,⟨Z2373,Z6008,Z2373,Z2373⟩,⟨Z3212,Z6742,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z6978,Z88⟩,⟨(R u79 Z748 79),(R Z4612 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1791 u33 33),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2670 u20 20),Z6170,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z275,Z3670,Z7126,Z275⟩,⟨Z1023,(R Z4852 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2013 104),(R Z5723 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3868,Z7341,Z459⟩,⟨(R u26 Z1305 26),(R Z5024 u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R Z5851 u106 106),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6620,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4270 u22 22) u86 86),Z7709,(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5325 u22 22) u86 86),Z1496,Z1496⟩,⟨(R (R Z2475 u40 40) u44 44),Z6035,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z6790,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7023,Z141⟩,⟨(R u15 Z766 15),(R Z4672 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1834 34),(R (R Z5477 u102 102) u112 112),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2707 49),Z6210,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R Z7172 u122 122),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),(R (R Z4905 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,(R Z5749 u112 112),Z2087,Z2087⟩,⟨(R u88 Z2898 88),Z6470,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3986 u22 22) u86 86),(R Z7433 u122 122),(R (R Z510 u90 90) u106 106)⟩,⟨Z1377,(R (R Z5073 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2338,Z5938,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6690,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,(R (R Z4296 u22 22) u86 86),(R Z7796 u122 122),Z680⟩,⟨Z1536,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z6835,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3316 u112 112),Z6893,(R u65 Z23 65)⟩,⟨Z712,Z4426,Z712,Z712⟩,⟨(R Z1630 u24 24),(R (R (R Z5378 u22 22) u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6104,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3575,Z7057,(R u84 Z186 84)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4747 u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1911,(R (R Z5618 u102 102) u106 106),Z1911,Z1911⟩,⟨(R Z2775 u22 22),Z6264,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z390,Z3774,Z7236,Z390⟩,⟨(R u26 Z1239 26),(R (R Z4949 u22 22) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u34 Z2154 34),(R (R Z5789 u102 102) u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u26 Z2972 26),Z6522,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z565,(R Z4108 u112 112),Z7628,Z565⟩,⟨Z1413,(R Z5144 u112 112),Z1413,Z1413⟩,⟨Z2360,Z5982,Z2360,Z2360⟩,⟨Z3191,Z6720,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,Z6921,(R u1 Z40 1)⟩,⟨(R u15 Z731 15),Z4580,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2624 113),Z6147,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,Z7109,(R u65 Z239 65)⟩,⟨(R u84 Z1000 84),(R (R Z4794 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1944,Z5660,Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3831,Z7287,(R u1 Z424 1)⟩,⟨(R u26 Z1293 26),Z4999,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2235,(R Z5824 u112 112),Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z602,Z4180,Z7665,Z602⟩,⟨Z1470,(R Z5183 u112 112),Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),Z6018,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3219,Z6751,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z6984,(R u1 Z92 1)⟩,⟨(R u79 Z752 79),(R Z4620 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R (R Z5416 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2678,Z6182,Z2678,Z2678⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3683,Z7146,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1045 u22 22),Z4857,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2063 104),Z5731,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2870,Z6442,Z2870,Z2870⟩⟩,⟨⟨Z466,Z3876,Z7351,Z466⟩,⟨(R u26 Z1312 26),Z5031,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2304,(R Z5863 u112 112),Z2304,Z2304⟩,⟨(R Z3097 u44 44),(R Z6626 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4276 u22 22) u86 86),Z7720,(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6042,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),Z6816,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z156,Z3500,Z7032,Z156⟩,⟨(R u79 Z786 79),(R Z4696 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1852 108),Z5486,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2718 49),Z6219,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,Z7191,(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),Z4911,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u33 33),(R (R Z5754 u102 102) u106 106),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6480,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4016 u102 102),(R Z7467 u122 122),(R u15 Z517 15)⟩,⟨Z1387,(R (R Z5078 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z6696,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,(R (R Z4302 u22 22) u86 86),Z7812,Z690⟩,⟨(R Z1549 u90 90),(R (R Z5360 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z6852,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z6899,(R u65 Z27 65)⟩,⟨Z716,(R Z4456 u112 112),Z716,Z716⟩,⟨(R u88 Z1646 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2571 113),Z6112,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z7069,(R u1 Z200 1)⟩,⟨Z935,(R Z4761 u106 106),Z935,Z935⟩,⟨(R Z1920 u102 102),(R (R Z5634 u106 106) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2779 u22 22),(R Z6290 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u104 Z394 104),Z3800,Z7245,(R u104 Z394 104)⟩,⟨Z1261,Z4964,Z1261,Z1261⟩,⟨Z2189,(R (R Z5800 u102 102) u106 106),Z2189,Z2189⟩,⟨(R u26 Z2983 26),(R Z6530 u122 122),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z579,(R (R Z4125 u22 22) u86 86),Z7635,Z579⟩,⟨(R u84 Z1428 84),(R Z5148 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨Z3196,Z6728,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3378,Z6960,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z739 15),(R (R Z4593 u102 102) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z251,Z3644,Z7115,Z251⟩,⟨(R u84 Z1004 84),(R (R Z4798 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1990,(R Z5708 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2834 127),(R Z6346 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R Z7291 u122 122),(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),Z5006,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2278 108),(R Z5838 u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3062 127),(R Z6600 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4254 u22 22) u86 86),Z7683,(R u108 Z607 108)⟩,⟨Z1481,(R (R Z5316 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨(R Z3226 u122 122),Z6760,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R Z6991 u122 122),(R u65 Z117 65)⟩,⟨Z758,(R Z4636 u112 112),Z758,Z758⟩,⟨Z1813,Z5446,Z1813,Z1813⟩,⟨Z2687,Z6190,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3697,(R Z7151 u122 122),Z300⟩,⟨(R Z1070 u86 86),(R (R Z4869 u102 102) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5735 u106 106),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6447 u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z478 26),Z3881,Z7395,(R u26 Z478 26)⟩,⟨Z1349,(R Z5043 u112 112),Z1349,Z1349⟩,⟨Z2316,Z5882,Z2316,Z2316⟩,⟨(R u108 Z3114 108),Z6660,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4282 u22 22) u86 86),(R Z7729 u122 122),(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),Z6821,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3517,(R Z7036 u122 122),(R Z164 u20 20)⟩,⟨(R u79 Z792 79),(R Z4716 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1863 104),(R Z5589 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2732 113),Z6226,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3746,(R Z7201 u122 122),Z353⟩,⟨Z1171,Z4918,Z1171,Z1171⟩,⟨Z2128,Z5763,Z2128,Z2128⟩,⟨(R u49 Z2921 49),Z6487,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4036 u112 112),Z7574,(R u15 Z525 15)⟩,⟨Z1392,(R (R Z5082 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2347,Z5959,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,(R (R Z4309 u22 22) u86 86),(R Z7816 u122 122),Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6087,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z6870,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3274 63),(R Z6882 u122 122),(R u1 Z9 1)⟩,⟨Z705,Z4340,Z7849,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6094,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3536,Z7042,(R u84 Z175 84)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4733,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R Z5601 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z6242,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3761,Z7224,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4941 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2135,(R Z5775 u112 112),Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6499,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4058 u22 22) u86 86),Z7585,(R u79 Z545 79)⟩,⟨(R u26 Z1398 26),(R (R Z5087 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,Z5967,Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z6708 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z6906,(R u65 Z32 65)⟩,⟨Z721,Z4504,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6124,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,Z7096,(R u65 Z225 65)⟩,⟨(R u84 Z950 84),(R (R Z4787 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u34 Z1931 34),Z5646,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6304,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3817,(R Z7264 u122 122),Z406⟩,⟨(R Z1285 u90 90),Z4985,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2217 108),(R (R Z5811 u102 102) u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4152,(R Z7642 u122 122),(R Z590 u44 44)⟩,⟨Z1439,(R (R Z5158 u102 102) u106 106),Z1439,Z1439⟩,⟨Z2369,Z6000,Z2369,Z2369⟩,⟨Z3201,Z6736,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,Z6973,(R u65 Z67 65)⟩,⟨(R u79 Z745 79),(R (R Z4605 u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u33 33),(R (R Z5409 u22 22) u86 86),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2658,Z6164,Z2658,Z2658⟩⟩,⟨⟨Z269,Z3663,Z7122,Z269⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4838,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z5718 u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),Z6406,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,Z7321,(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),Z5011,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5847 u106 106) u112 112),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3080,Z6616,Z3080,Z3080⟩⟩,⟨⟨Z618,(R (R Z4266 u22 22) u86 86),Z7701,Z618⟩,⟨Z1493,(R (R Z5321 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z6781,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7013,(R u65 Z129 65)⟩,⟨(R u15 Z763 15),(R (R Z4660 u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1821 34),Z5462,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2694,Z6202,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z318 15),Z3710,(R Z7169 u122 122),(R u15 Z318 15)⟩,⟨Z1129,(R Z4899 u112 112),Z1129,Z1129⟩,⟨Z2083,(R Z5743 u112 112),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6460,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z507 u106 106),Z3902,Z7426,(R Z507 u106 106)⟩,⟨Z1369,(R Z5051 u112 112),Z1369,Z1369⟩,⟨Z2328,Z5918,Z2328,Z2328⟩,⟨Z3124,(R Z6670 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z669,(R (R Z4290 u22 22) u86 86),(R Z7793 u122 122),Z669⟩,⟨(R u26 Z1519 26),(R (R Z5353 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),Z6059,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z6828 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3295 127),Z6888,(R u65 Z20 65)⟩,⟨Z709,(R Z4356 u112 112),Z709,Z709⟩,⟨(R Z1627 u24 24),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6099 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3553,Z7051,(R u84 Z183 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4740,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u33 33),Z5605,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2755,Z6250,Z2755,Z2755⟩⟩,⟨⟨(R u88 Z382 88),Z3765,Z7229,(R u88 Z382 88)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u34 Z2145 34),(R Z5784 u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2966,Z6519,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),Z4073,(R Z7611 u122 122),(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),(R Z5139 u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2357,Z5978,Z2357,Z2357⟩,⟨Z3182,Z6713,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z6915,(R u1 Z37 1)⟩,⟨(R u15 Z727 15),Z4546,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u34 Z1729 34),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7105,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4791 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u34 Z1941 34),(R Z5656 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2806,Z6316,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R Z7271 u122 122),(R u1 Z415 1)⟩,⟨(R u26 Z1290 26),Z4989,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2224 108),(R Z5817 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),Z6588,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4164 u106 106),(R Z7659 u122 122),(R u108 Z595 108)⟩,⟨Z1452,(R Z5173 u106 106),Z1452,Z1452⟩,⟨Z2384,Z6014,Z2384,Z2384⟩,⟨Z3213,Z6745,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z6979,(R u1 Z89 1)⟩,⟨(R u79 Z749 79),(R Z4613 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1796,Z1796⟩,⟨(R Z2671 u20 20),Z6172,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z284,Z3672,(R Z7127 u122 122),Z284⟩,⟨Z1037,Z4853,Z1037,Z1037⟩,⟨Z2019,(R Z5724 u102 102),Z2019,Z2019⟩,⟨Z2855,Z6438,Z2855,Z2855⟩⟩,⟨⟨(R u26 Z462 26),Z3873,(R Z7342 u122 122),(R u26 Z462 26)⟩,⟨(R u26 Z1306 26),(R (R Z5025 u102 102) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R Z5852 u106 106),Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6622,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4272 u22 22) u86 86),Z7710,(R u15 Z622 15)⟩,⟨Z1497,(R (R Z5326 u22 22) u86 86),Z1497,Z1497⟩,⟨(R (R Z2476 u40 40) u44 44),Z6036,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),Z6806,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z146,Z3495,Z7024,Z146⟩,⟨(R u15 Z767 15),(R Z4680 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5482,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2712 49),Z6211,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3722,Z7177,(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),Z4906,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z5750,Z2089,Z2089⟩,⟨(R u104 Z2899 104),Z6472,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z3988 u22 22) u86 86),Z7441,(R (R Z511 u90 90) u106 106)⟩,⟨Z1381,(R (R Z5075 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2339,Z5943,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6691,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z686,(R (R (R Z4297 u22 22) u86 86) u112 112),Z7804,Z686⟩,⟨Z1542,(R (R Z5357 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z6836,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z6895,(R u65 Z24 65)⟩,⟨Z713,Z4430,Z713,Z713⟩,⟨(R Z1631 u24 24),(R (R Z5379 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6106,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3578,Z7062,(R u84 Z187 84)⟩,⟨(R (R Z915 u86 86) u90 90),Z4750,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1912,(R (R Z5621 u102 102) u112 112),Z1912,Z1912⟩,⟨(R Z2776 u22 22),Z6272,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),Z3793,(R Z7237 u122 122),(R u88 Z391 88)⟩,⟨(R u26 Z1242 26),(R (R Z4950 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2155,(R (R Z5796 u102 102) u106 106),Z2155,Z2155⟩,⟨Z2977,Z6524,Z2977,Z2977⟩⟩,⟨⟨Z567,Z4112,(R Z7629 u122 122),Z567⟩,⟨(R u84 Z1425 84),Z5145,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2361,Z5984,Z2361,Z2361⟩,⟨Z3192,Z6722,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z6943,(R u1 Z41 1)⟩,⟨(R u15 Z732 15),Z4588,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3639,Z7110,Z244⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1948 u40 40),(R (R Z5673 u102 102) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2815 63),Z6338,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,Z7288,(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),(R Z5003 u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,(R Z5828 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z603,Z4182,Z7674,Z603⟩,⟨Z1478,Z5192,Z1478,Z1478⟩,⟨(R (R Z2398 u102 102) u112 112),Z6019,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3223,Z6752,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,Z6988,(R u1 Z104 1)⟩,⟨(R u79 Z753 79),(R Z4624 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R (R Z5417 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2681,Z6184,Z2681,Z2681⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3684,Z7148,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1046 u22 22),Z4858,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2066 104),(R Z5732 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),Z6444,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u26 Z471 26),Z3878,(R Z7352 u122 122),(R u26 Z471 26)⟩,⟨(R u26 Z1313 26),(R Z5037 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2312,Z5868,Z2312,Z2312⟩,⟨(R u108 Z3105 108),(R Z6627 u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z7722 u122 122),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5344 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6817 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z159,Z3501,(R Z7033 u122 122),Z159⟩,⟨(R u79 Z787 79),Z4700,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z1853 108),Z5487,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2719 49),Z6220,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7194,(R u79 Z344 79)⟩,⟨(R u88 Z1161 88),(R Z4912 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u33 33),(R Z5756 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6482,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4024 u106 106),(R Z7485 u122 122),(R u15 Z518 15)⟩,⟨Z1388,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1388,Z1388⟩,⟨Z2343,Z5955,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6698 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,(R (R Z4304 u22 22) u86 86),Z7813,Z693⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5361 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),Z6854,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R Z6900 u122 122),(R u65 Z28 65)⟩,⟨Z717,Z4460,Z717,Z717⟩,⟨(R u88 Z1647 88),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2574 113),Z6118,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7070,(R u1 Z201 1)⟩,⟨(R Z940 u20 20),(R Z4764 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),(R Z5636 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,(R Z6291 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3810,Z7246,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1273,Z4965,Z1273,Z1273⟩,⟨Z2203,(R (R Z5801 u102 102) u106 106),Z2203,Z2203⟩,⟨(R u26 Z2984 26),(R Z6532 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z582,(R (R Z4126 u22 22) u86 86),Z7637,Z582⟩,⟨(R u84 Z1429 84),(R Z5150 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2365,Z5995,Z2365,Z2365⟩,⟨Z3197,Z6729,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3380,Z6967,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z741 15),(R (R Z4596 u102 102) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z258,Z3645,Z7116,Z258⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4802,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5710 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6347 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7292 u122 122),(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),Z5007,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2288 108),(R (R Z5839 u106 106) u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4256 u22 22) u86 86),(R Z7684 u122 122),(R u108 Z609 108)⟩,⟨Z1482,(R (R Z5317 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6026 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,Z6761,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7006,(R u65 Z118 65)⟩,⟨(R u15 Z759 15),Z4640,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5454,Z1814,Z1814⟩,⟨(R u84 Z2688 84),Z6192,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3699,Z7159,(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R (R Z4885 u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5736 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6448 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z481,Z3882,Z7411,Z481⟩,⟨Z1355,Z5045,Z1355,Z1355⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨Z3115,Z6663,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4284 u22 22) u86 86),Z7730,(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5349 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2517 49),Z6054,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),Z6823,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3519,Z7037,(R Z165 u20 20)⟩,⟨(R Z810 u112 112),(R Z4720 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 Z1864 108),(R Z5591 u106 106),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2733 113),Z6228,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z354,Z3756,Z7215,Z354⟩,⟨Z1181,Z4919,Z1181,Z1181⟩,⟨(R Z2130 u106 106),(R Z5769 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),Z6488,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,Z7576,(R u15 Z531 15)⟩,⟨Z1393,(R (R Z5083 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2348,Z5960,Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,(R (R Z4310 u22 22) u86 86),(R Z7817 u122 122),Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5365 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6873 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38990 ok38990)
