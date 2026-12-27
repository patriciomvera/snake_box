import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 57349) (lf 57349)) (node (lf 270351) (lf 138552156323916) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 6272523563778688778248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 7305793452179133595690) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9740205143287027277828) (lf 3473791) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816082649227) (lf 127556167467103) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174882961) (lf 81373255860236) (lf 16174882961) (lf 16174882961)) (node (lf 13872528070710259515496) (lf 127556503011396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971784716) (lf 131951059927056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134153036513428) (lf 122606955348004) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398229021) (lf 115458116829196) (lf 51133398229021) (lf 51133398229021)) (lf 2105535)) (node (node (lf 14429642899) (lf 8265060165114212745244) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 12819333180) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 101161244229668) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 666607518889443336) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 882803390747803698) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 7315365925) (lf 74773166784520) (lf 7315365925) (lf 7315365925)) (node (lf 14430134419) (lf 6936723446222775697420) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 13556875338) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 95667712540696) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1826852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 891794094777729044) (lf 1827031) (lf 1827031)) (lf 8658034785)) (node (node (lf 101715094446217) (lf 109962840309806) (lf 101715094446217) (lf 101715094446217)) (node (lf 13758963909) (lf 909835989198389318) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960349040712) (lf 1098986069003108388) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 7896134317226884448332) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 93467615510536) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 111063023042616) (lf 16712114419) (lf 16712114419))) (node (node (lf 5167521805) (lf 13826023502) (lf 5167521805) (lf 5167521805)) (node (lf 16040452263) (lf 891817738975625228) (lf 16040452263) (lf 16040452263)) (node (lf 12617996332616565440534) (lf 97865930522636) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9298289549712696230074)) (node (node (lf 1243006692703223812) (lf 9150503878454858579992) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 945860936517435434) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 107762072190996) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 12550627475) (lf 123157516910646) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 122609103372362) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 134148204101668) (lf 8255266891) (lf 8255266891)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 12282290311) (lf 8855446074954330406990) (lf 12282290311) (lf 12282290311)) (node (lf 15101190349) (lf 108860778528776) (lf 15101190349) (lf 15101190349)) (node (lf 7986798679) (lf 909830486070214716) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973575) (lf 1080976071694614604) (lf 1140973575) (lf 1140973575)) (node (lf 16308986035) (lf 81370236092436) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 846753703007846412) (lf 51133398212635) (lf 51133398212635)) (lf 1153060609606975676)) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 12819251250) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 828755793682972708) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 85837127663781805736230924) (lf 8043699252721969889338) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1477237857281687560) (lf 884799) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211047) (lf 127554489745446) (lf 7584211047) (lf 7584211047)) (lf 3162443)))) (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 778255) (lf 131955220676686) (lf 778255) (lf 778255)) (node (lf 129206509478091) (lf 7231754255613330292744) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200706664) (lf 8560181056392919564330) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13490004103) (lf 10939924496) (lf 13490004103) (lf 13490004103)) (node (lf 837765199679471754) (lf 105012487553032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080977173958426768) (lf 828739301008506892) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 13872528070710125199416) (lf 1044942872938086468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956877) (lf 7600959357463881646096) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 107764957872164) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057693) (lf 134149814779916) (lf 68725987057693) (lf 68725987057693)) (lf 2056383)) (node (node (lf 7896026202252887867526) (lf 8043708243428550230044) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 1004413780731969604) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 909830483788398628) (lf 15638257831) (lf 15638257831)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 2214830105) (lf 138555109113976) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688525) (lf 846751500763168776) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 7231970454783723536440) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (node (lf 1351139265865924620) (lf 860268902083624972) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16443400389) (lf 747674510131773452) (lf 16443400389) (lf 16443400389)) (node (lf 8389615707) (lf 15570108508) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 112160387203096) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 127556167467044) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348640) (lf 1044916484390027284) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249050849)) (node (node (lf 828746454143238280) (lf 119858445107246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369609413) (lf 14966898758) (lf 15369609413) (lf 15369609413)) (node (lf 136904835915977) (lf 13556596772) (lf 136904835915977) (lf 136904835915977)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 8265105227498765598796) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 801715507710803976) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582645) (lf 945857084065988664) (lf 16980582645) (lf 16980582645))) (node (node (lf 112709673787531) (lf 14631329882) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974447) (lf 1004418175020449804) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 6936804511016068513804) (lf 135804116164807) (lf 135804116164807)) (lf 68727329235005)) (node (node (lf 10268876947) (lf 8855419023669752184856) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648939) (lf 14966669354) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 108861583835156) (lf 1876131) (lf 1876131)) (lf 3260681)) (node (node (lf 14698373275) (lf 8043699250522946633782) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 115455097012306) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 101166210285606) (lf 16846250187) (lf 16846250187)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 1515687) (lf 9150666042126304673878) (lf 1515687) (lf 1515687)) (node (lf 16174932169) (lf 909801898767892488) (lf 16174932169) (lf 16174932169)) (node (lf 16712130775) (lf 12617351228) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 85771570872336) (lf 5301985295) (lf 5301985295)) (node (lf 12416606357) (lf 909808494965243924) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 107761535320076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056891)) (node (node (lf 3691192343) (lf 117658213859356) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 105015306715186) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 909820588183601188) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (node (lf 110514274869385) (lf 16376127604) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 8560090984400371990570) (lf 16175194347) (lf 16175194347)) (lf 3293515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 131955757547606) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 11409391658) (lf 1990771) (lf 1990771))) (node (node (lf 13490069641) (lf 10200834072) (lf 13490069641) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 882780300131205128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 909804095509135372) (lf 1728595) (lf 1728595)) (node (lf 141303956283625) (lf 127556637229126) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731940489) (lf 9150503874056812068880) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 111063492804644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441746460) (lf 1044912086612508684) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 1958111)) (node (node (lf 31338296188949) (lf 9150566931048665137180) (lf 31338296188949) (lf 31338296188949)) (node (lf 1663171) (lf 14966882372) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 103361341259812) (lf 16577781927) (lf 16577781927)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 8855401035659521736776) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 74772964999176) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7453367412465659838520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 13423108168) (lf 13624369291) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 860278797688422412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376283332) (lf 6936741460621285212172) (lf 16376283332) (lf 16376283332)) (node (lf 16980599019) (lf 127550597431388) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 123155503644696) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908952) (lf 860280998456541222) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 140752589668512) (lf 93468420816916) (lf 140752589668512) (lf 140752589668512)) (lf 1157563659344281824)) (node (node (lf 1946378251) (lf 138550143057966) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 13556596799) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 753700) (lf 16712016101) (lf 16712016101)) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8855446073854818779212) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 828737105475076104) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2040053) (lf 134152767569976) (lf 2040053) (lf 2040053))) (node (node (lf 702640716170477700) (lf 16107724912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 14966423564) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 101164465455116) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672658288700)) (node (node (lf 1220755) (lf 9150593950447406153752) (lf 1220755) (lf 1220755)) (node (lf 138001394393243) (lf 105014769844266) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 127553281785876) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 51129237020685) (lf 109963645616186) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 1098993770618060882) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 846767996659007526) (lf 62129722712141) (lf 62129722712141)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 9298276025712291807322) (lf 15637733513) (lf 15637733513)) (node (lf 16174932113) (lf 134149546344456) (lf 16174932113) (lf 16174932113)) (node (lf 16577781975) (lf 1098981670956924988) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 16443138197) (lf 105013293318164) (lf 16443138197) (lf 16443138197)) (node (lf 999919527894007962) (lf 9002893890470824935436) (lf 999919527894007962) (lf 999919527894007962)) (lf 1007727)) (node (node (lf 3691175943) (lf 136349911810076) (lf 3691175943) (lf 3691175943)) (node (lf 139100906021021) (lf 12819300408) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 93465736462372) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 6936696433977169445004) (lf 136352864600136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 7248535644) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 8560118005998136262698) (lf 16040943791) (lf 16040943791)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 1269903) (lf 131956025983066) (lf 1269903) (lf 1269903)) (node (lf 8634004080183119200394) (lf 9002641686692668473352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332435) (lf 101167015591986) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885787659) (lf 837759151358033948) (lf 2885787659) (lf 2885787659)) (node (lf 4093992973) (lf 945830694914506760) (lf 4093992973) (lf 4093992973)) (node (lf 12470512451469747699730) (lf 1044912086343516172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 108858899660870) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187981) (lf 9150666003643397701648) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 122609640030244) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 765693303332306964) (lf 778327) (lf 778327)) (lf 8658067577)) (node (node (lf 10330428900450345598984) (lf 9150666010240467468316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953832472922519257092) (lf 107759388057668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 13153894436) (lf 66527500755017) (lf 66527500755017)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 9298167929425630068808) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153036) (lf 6789167505832317108232) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724936103172250681444) (lf 8560172056890246201400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 13691543628) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452199) (lf 860285394758287372) (lf 11745452199) (lf 11745452199)) (node (lf 16376168596) (lf 765688908641288204) (lf 16376168596) (lf 16376168596)) (lf 16846315707)) (node (node (lf 7748434236364146507923) (lf 7527172385566955733016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 860285396771553322) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 101165002326036) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 10537361555) (lf 109963377180726) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 111057050501194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 127550328897572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 9298276018015710412876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7453367414664683094076) (lf 2007269) (lf 2007269))) (node (node (lf 918820095354028164) (lf 16913031292) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550856883) (lf 76973062479884) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 7231970430594467725324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067245757)) (node (node (lf 10268876933) (lf 95667980976156) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 1004410480989077554) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 846767993437601828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457297)) (node (node (lf 85837127537679366701088780) (lf 123157785346106) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 1826908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 108862791794726) (lf 7584194637) (lf 7584194637)) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698213000) (lf 105012756471820) (lf 127555698213000) (lf 127555698213000)) (node (lf 16175079629) (lf 666609713080860684) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 16443220117) (lf 122605479493652) (lf 16443220117) (lf 16443220117)) (node (lf 53332555817037) (lf 891789699281633292) (lf 53332555817037) (lf 53332555817037)) (lf 2105595)) (node (node (lf 10268893319) (lf 8043681221830785957916) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 1099000916973879352) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 846777889042399268) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 846763051944411276) (lf 119860458373196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 50033081294923) (lf 134153237332076) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 103365502009386) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457359))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 90117) (lf 90117)) (node (lf 778273) (lf 117661569302606) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 6567671468958578475016) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662171752) (lf 107763548586026) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (node (lf 129205167055019) (lf 860264503768612872) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079569) (lf 666609717912698892) (lf 16175079569) (lf 16175079569)) (node (lf 13872528070710259515448) (lf 13154222148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971784712) (lf 136349106503696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134153036562580) (lf 105015306240036) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718605853) (lf 9395994636) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 12282159239) (lf 9150503880653881835548) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1044940129527726140) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1044936275599491108) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 765686706262540296) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 108863597101106) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 7315169293) (lf 1044940126038065160) (lf 7315169293) (lf 7315169293)) (node (lf 16309248211) (lf 7231871351402665394188) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410180968632) (lf 111057922916426) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 12818546724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 909808493555646484) (lf 1827023) (lf 1827023)) (lf 8657969249)) (node (node (lf 6789122479188201341064) (lf 112161863598126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 112713432342661) (lf 945864786217418822) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757368004680) (lf 13288128548) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408175))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 8043708269816829296716) (lf 319523) (lf 319523)) (node (lf 13758931085) (lf 8560054936911655288840) (lf 13758931085) (lf 13758931085)) (node (lf 16980549875) (lf 909828285973217336) (lf 16980549875) (lf 16980549875))) (node (node (lf 5167620109) (lf 14362632278) (lf 5167620109) (lf 5167620109)) (node (lf 16040452239) (lf 909832137485139980) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 801717705660317708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072701)) (node (node (lf 1243008891726479364) (lf 8855364980474223640600) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622809) (lf 11409023018) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 882786896999645204) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 14698111123) (lf 131953610063926) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 14094426194) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 6936741474914936373286) (lf 7181262891) (lf 7181262891)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 8265123247394833252438) (lf 15503646887) (lf 15503646887)) (node (lf 16174932173) (lf 891787500258377736) (lf 16174932173) (lf 16174932173)) (node (lf 7986667575) (lf 115461338054716) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 1008919577168183374) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 122605478903828) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 9002857861673805905932) (lf 67626072694859) (lf 67626072694859)) (lf 140754468946108)) (node (node (lf 1286293) (lf 109961632350236) (lf 1286293) (lf 1286293)) (node (lf 1548349) (lf 11946156082) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 846770192460890148) (lf 7047258149) (lf 7047258149)) (lf 3277077)) (node (node (lf 86322065875085) (lf 9150566947541339553850) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477237857281671176) (lf 1564780) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584211023) (lf 11140956198) (lf 7584211023) (lf 7584211023)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 86441664369572614215221262) (lf 136353267253326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 7305541231908302716936) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974511) (lf 891806191956049962) (lf 1974511) (lf 1974511))) (node (node (lf 10268778629) (lf 13087408144) (lf 10268778629) (lf 10268778629)) (node (lf 1053944579064422562) (lf 860280996443275272) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1080987069697327248) (lf 846753699786424332) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 136905775554793) (lf 9003056050843736145988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956877) (lf 8855337954478412857360) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 107758515421220) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 1044912086343974924) (lf 68725718491165) (lf 68725718491165)) (lf 2023663)) (node (node (lf 1253401) (lf 8265069172313467502620) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 945863686705791044) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 12616957988) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 2214830097) (lf 7600977402648716738632) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 882780298319003656) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 103366441533496) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 13087752250) (lf 11476787339) (lf 11476787339)) (node (lf 1351139265865875468) (lf 105012755988492) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 14161584277) (lf 747674511205515276) (lf 14161584277) (lf 14161584277)) (node (lf 8389615675) (lf 884828) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 113259898847256) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 12818677796) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 81371108507668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018097)) (node (node (lf 828750302635278472) (lf 123156980039726) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758931077) (lf 1044943978019749958) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 111057922768932) (lf 16712016103) (lf 16712016103)) (lf 3195187))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 9298122895628379537484) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 7231952413996934955016) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 12348784696) (lf 16980582645) (lf 16980582645))) (node (node (lf 112710479093899) (lf 15033720928) (lf 112710479093899) (lf 112710479093899)) (node (lf 1974417) (lf 9395757068) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 7231952416195958210572) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093)) (node (node (lf 10268876947) (lf 9150566928849641881624) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393267) (lf 105014769713194) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 909808494763917332) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 8043618171440365453450) (lf 9150503894947532996662) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 1044950575089516626) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 828753598149492774) (lf 16846250155) (lf 16846250155)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 1368201) (lf 8855446081551400173658) (lf 1368201) (lf 1368201)) (node (lf 13893181585) (lf 9127559176) (lf 13893181585) (lf 13893181585)) (node (lf 16712130743) (lf 134153036005436) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 7379400270195359711248) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 12819005460) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 882782498953134092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056887)) (node (node (lf 5838675991) (lf 119857237147676) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 882810542673657912) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 11408850980) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 103914654638229) (lf 119860189937736) (lf 103914654638229) (lf 103914654638229)) (node (lf 15638012103) (lf 16375513183) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 6936804527508742930474) (lf 16175194343) (lf 16175194343)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1564833) (lf 136353804124246) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 630578720796672008) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 1044928579018391594) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490135177) (lf 10939990040) (lf 13490135177) (lf 13490135177)) (node (lf 4093992997) (lf 891817738707189768) (lf 4093992997) (lf 4093992997)) (node (lf 63228026183699) (lf 945832893064970252) (lf 63228026183699) (lf 63228026183699)) (node (lf 141303956283577) (lf 13288439878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 8265069165716397735952) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 111057050353700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 9003056020057410568204) (lf 1826911) (lf 1826911)) (lf 1958079)) (node (node (lf 31337759285257) (lf 9298140883638609985564) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 107758515617860) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1098981670956531748) (lf 15503777959) (lf 15503777959)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 6509830161) (lf 8265123239698251857992) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468941) (lf 1044909887320260616) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 7748515317645549535288) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 13422362691) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 860280996711710732) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14094467220) (lf 7231889365801174908940) (lf 14094467220) (lf 14094467220)) (node (lf 16980599003) (lf 134148204101724) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (node (lf 171531867463704) (lf 11140849702) (lf 171531867463704) (lf 171531867463704)) (node (lf 843877) (lf 8560054943508725055508) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 3959660571) (lf 7600959373956556062766) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 13557555274) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 15570108452) (lf 15638241481) (lf 15638241481)) (lf 3211577))) (node (node (node (lf 882786900221427845) (lf 3506545) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10846928735012479320070) (lf 9150593979034708475980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 103363220307976) (lf 13893198023) (lf 13893198023)) (node (lf 16980549861) (lf 101162318266424) (lf 16980549861) (lf 16980549861))) (node (node (lf 7526974222789667537028) (lf 16644333688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11289668611578869858322) (lf 76972190040076) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999917328870719638) (lf 828739303424589836) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792889672121417788)) (node (node (lf 86321931657349) (lf 9150666008041444212760) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 122606955888682) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 9932996628) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 51131384569877) (lf 112162668904506) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 753727) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478797) (lf 7453367402570055188518) (lf 68726792478797) (lf 68726792478797)) (lf 3227975))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515657) (lf 9298240000213807661152) (lf 1515657) (lf 1515657)) (node (lf 15101173961) (lf 74774039199752) (lf 15101173961) (lf 15101173961)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 12685090965) (lf 81370236551188) (lf 12685090965) (lf 12685090965)) (node (lf 1126021967331868826) (lf 108861046964236) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 974959)) (node (node (lf 5838659591) (lf 138548935098396) (lf 5838659591) (lf 5838659591)) (node (lf 16980091037) (lf 14966784056) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 1098971775351734308) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 720662262378037388) (lf 138551887888456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 134153237332060) (lf 15638012041) (lf 15638012041)) (node (lf 16040911055) (lf 828755797172748330) (lf 16040911055) (lf 16040911055)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 1564827) (lf 136354072559706) (lf 1564827) (lf 1564827)) (node (lf 8634058123378647646346) (lf 666607514057605128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 846774593728774194) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 10940022812) (lf 5033271307) (lf 5033271307)) (node (lf 7315365931) (lf 12818907144) (lf 7315365931) (lf 7315365931)) (node (lf 12470512453668770955282) (lf 76973061996556) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 1044943972449714246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187977) (lf 9298275985030361579536) (lf 1187977) (lf 1187977)) (node (lf 135801968418967) (lf 516132) (lf 135801968418967) (lf 135801968418967)) (node (lf 778319) (lf 828743699055018004) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 84122774184073) (lf 9298275991627431346204) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 122608700719172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 107758314094628) (lf 66528037642341) (lf 66528037642341)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 9150666034429723279432) (lf 15100813465) (lf 15100813465)) (node (lf 12249124504285601103884) (lf 6936741458422261956616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936103172250681444) (lf 882806689282687032) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143932939) (lf 13690830915) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745452175) (lf 860288693293219852) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 8560054939110678544396) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 882810541734133802) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 828743701471100948) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 10537361547) (lf 112162400469046) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 1044946177043005514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7248511012) (lf 1925227) (lf 1925227)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 12282355879) (lf 8265105228598277226574) (lf 12282355879) (lf 12282355879)) (node (lf 13893165199) (lf 882780299929878536) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 107764756545596) (lf 2023543) (lf 2023543))) (node (node (lf 918820095555379332) (lf 1080973872671359048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282388627) (lf 122604942622732) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7453331359479384997900) (lf 1794139) (lf 1794139)) (lf 141304224719037)) (node (node (lf 10268876933) (lf 7379481341585722294300) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029098) (lf 891817741525762098) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 882796790993436708) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 85837127663781805736280084) (lf 131953878499386) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 15570821224) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501005) (lf 891803992932794406) (lf 8389501005) (lf 8389501005)) (lf 3375433))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 12818571300) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 6272559594774731063308) (lf 15101173905) (lf 15101173905)) (node (lf 66528440393785) (lf 909834883042984004) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9346855575561) (lf 117657408552976) (lf 9346855575561) (lf 9346855575561)) (node (lf 103366442500244) (lf 105014500835364) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057755) (lf 9002902897670079692812) (lf 68725987057755) (lf 68725987057755)) (lf 2105591)) (node (node (lf 12282175639) (lf 8265042150715703230492) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 882810542942093372) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 882806686598234148) (lf 7047274567) (lf 7047274567)) (lf 3440927)) (node (node (lf 846764701413179532) (lf 123158993305676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 846770194608521258) (lf 1974385) (lf 1974385)) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 6789032397843495747592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 8560172049193664806954) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 129204361715851) (lf 630578720997998600) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069697327304) (lf 747674506507878412) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 13872496543863466164280) (lf 1044942872669552708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971768328) (lf 138548129792016) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 105015708942372) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 127552744914956) (lf 68725987057741) (lf 68725987057741)) (lf 2056431)) (node (node (lf 14429642887) (lf 9298077833243826683932) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 891820491177246788) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 101162317971492) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 1826959) (lf 136355548954736) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 801715503818375176) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 127555295051826) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (node (lf 7315365901) (lf 105012488142856) (lf 7315365901) (lf 7315365901)) (node (lf 14698569875) (lf 7305658327697637818380) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 1044946171472969802) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 102264782405656) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 6376095780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 9932406804) (lf 1843297) (lf 1843297)) (lf 17249050873)) (node (node (lf 720660063086346376) (lf 113261375242286) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369576645) (lf 13289119814) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 1044943972181000228) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 8265069198701746569292) (lf 352291) (lf 352291)) (node (lf 112713499443340) (lf 765686710691774472) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549875) (lf 909828287046959160) (lf 16980549875) (lf 16980549875))) (node (node (lf 81000833945388945089052676) (lf 14362894422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1004413776973873164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 8560090967907697573900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727329366109)) (node (node (lf 1243008891927830532) (lf 8855401009271242670104) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1531963) (lf 12819185706) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 8560172037099036901396) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 12550627467) (lf 136351656640566) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 14093639762) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 765703203366191142) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 9298140915524447191126) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214353) (lf 111059801817096) (lf 13893214353) (lf 13893214353)) (node (lf 16712130803) (lf 12617220156) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 5756068777307456864272) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 860280997248581652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 7305793435686459179020) (lf 50033349713947) (lf 50033349713947)) (lf 139105000128700)) (node (node (lf 1220741) (lf 112160655638556) (lf 1220741) (lf 1220741)) (node (lf 4094124061) (lf 14966734898) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 882798990016725028) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 103914386186389) (lf 112163608428616) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490512069) (lf 884831) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 91266713616422) (lf 7584210991) (lf 7584210991)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3473751) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 138552290541646) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 7453115184498247565320) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974505) (lf 11409260586) (lf 1974505) (lf 1974505))) (node (node (lf 110511187370117) (lf 927831143100301328) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981793255562) (lf 860285394489851912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069697294480) (lf 882782497342259212) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 136905775554745) (lf 909835983628353606) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187983) (lf 7600977371862391160848) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 122608700391460) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861196) (lf 76973062455308) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 2023647)) (node (node (lf 13745439023113) (lf 8043744272225569259548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 13154902084) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 103360267517988) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 6509830173) (lf 8265060189303468556360) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468997) (lf 891787497707962376) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 846777891189915704) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 1008908582051905594) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 76972189581324) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 6567806579146423091212) (lf 16443400341) (lf 16443400341)) (node (lf 8255135803) (lf 15570141288) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 171527639580696) (lf 14966161444) (lf 171527639580696) (lf 171527639580696)) (node (lf 12987084341976450695200) (lf 747678909252026388) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 828750302635262088) (lf 131953073193006) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369543813) (lf 108864469827654) (lf 15369543813) (lf 15369543813)) (node (lf 15638257865) (lf 14093533220) (lf 15638257865) (lf 15638257865)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 8265123241897275113548) (lf 1466531) (lf 1466531)) (node (lf 12322848423038629232654) (lf 101164197019656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712114405) (lf 127555697705016) (lf 16712114405) (lf 16712114405))) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (node (lf 16107552912) (lf 12818939916) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164759) (lf 7305739392490930634764) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658419804)) (node (node (lf 10537312403) (lf 9298140881439586730008) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 93464864456746) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 909808495837659156) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1286173) (lf 8265123229802647207990) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 1044950569250971730) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 7305757421183091310630) (lf 15772246187) (lf 15772246187)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 1908903) (lf 9150593986731289870426) (lf 1908903) (lf 1908903)) (node (lf 16175079631) (lf 127552476479496) (lf 16175079631) (lf 16175079631)) (node (lf 16577880279) (lf 103361341521980) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 9150287701274697891856) (lf 11745222795) (lf 11745222795)) (node (lf 12685041813) (lf 9932890132) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855819) (lf 8560172032700990390284) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 3691175955) (lf 123155772080156) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 1004410481391730744) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 93464662720548) (lf 7852564517) (lf 7852564517)) (lf 3522841)) (node (node (lf 103914654638221) (lf 123158724870216) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512009) (lf 16376389748) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 7231952432688632627242) (lf 16175194287) (lf 16175194287)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 1826977) (lf 138552827412566) (lf 1826977) (lf 1826977)) (node (lf 8634058124478226456770) (lf 8559919828922833928200) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 93465736871978) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2885984269) (lf 909832137216704520) (lf 2885984269) (lf 2885984269)) (node (lf 12470512453668972421186) (lf 9395535884) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641238713) (lf 134153707094086) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715085) (lf 8265123208911926280208) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 122609103093796) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 1098955282677858316) (lf 794719) (lf 794719)) (lf 9445859000902036996286)) (node (node (lf 31338296188937) (lf 9150593952646429409308) (lf 31338296188937) (lf 31338296188937)) (node (lf 1613893) (lf 1044942878508122180) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 891820483057057828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 9298140907827865796680) (lf 10805813401) (lf 10805813401)) (node (lf 12249052438445024641036) (lf 74774038741000) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727597867123) (lf 107764488110136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 13423370312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 765688908842614796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376283284) (lf 7305676342096147333132) (lf 16376283284) (lf 16376283284)) (node (lf 16980598971) (lf 1099005860212736104) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 1515703) (lf 14966636582) (lf 1515703) (lf 1515703)) (node (lf 876645) (lf 765693307761541140) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 6107144219) (lf 8855446057362144362542) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 13556768842) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 884772) (lf 16712081641) (lf 16712081641)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109418018) (lf 9298167931624653324364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040714443) (lf 846751503984590856) (lf 16040714443) (lf 16040714443)) (node (lf 16980549861) (lf 1044936275868319800) (lf 16980549861) (lf 16980549861))) (node (node (lf 918813498284261508) (lf 16644595832) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920813158002606098) (lf 1044940126306500620) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951382) (lf 8560117989505461846028) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852565098911132447113276)) (node (node (lf 10537345173) (lf 9298239960631389061144) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 1098983323848310826) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 81371108966420) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 51131384569869) (lf 113262180548666) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 1564764) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 107763280150566) (lf 68727060930637) (lf 68727060930637)) (lf 3260743))) (node (node (node (lf 40133315338245) (lf 3506557) (lf 40133315338245) (lf 40133315338245)) (node (lf 1908921) (lf 9298276029010826690656) (lf 1908921) (lf 1908921)) (node (lf 16174915785) (lf 1044909887589253128) (lf 16174915785) (lf 16174915785)) (node (lf 16577650871) (lf 891820484533469252) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 109960827043856) (lf 13892968591) (lf 13892968591)) (node (lf 16443220153) (lf 105013293449236) (lf 16443220153) (lf 16443220153)) (node (lf 1126021967331803290) (lf 891789698207891468) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 909407)) (node (node (lf 5838921751) (lf 7527172387765978988572) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198940) (lf 1044940129259290680) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 882803388063301668) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 846764701413228692) (lf 113263388508236) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1044945627757707400) (lf 127556167499880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 7231970447087142141994) (lf 16040911023) (lf 16040911023)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 1138823) (lf 1138823)) (node (lf 1826971) (lf 138553095848026) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033287691) (lf 13087506460) (lf 5033287691) (lf 5033287691)) (node (lf 7315218445) (lf 9127583752) (lf 7315218445) (lf 7315218445)) (node (lf 14698602707) (lf 1098955282677268492) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 13556744266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 85772107743256) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 1564708) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 846758097832935444) (lf 1843423) (lf 1843423)) (lf 8658067553)) (node (node (lf 88520954912905) (lf 100067235512366) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940559313576148996) (lf 1098986074036666436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 1044942872669356068) (lf 66528037642313) (lf 66528037642313)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 15100813457) (lf 9298239987019668127816) (lf 15100813457) (lf 15100813457)) (node (lf 13758980293) (lf 7231889363602151653384) (lf 13758980293) (lf 13758980293)) (node (lf 1675405039932162148) (lf 108863999754296) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1946296333) (lf 13691805772) (lf 1946296333) (lf 1946296333)) (node (lf 16040452267) (lf 882810539720867852) (lf 16040452267) (lf 16040452267)) (node (lf 65426781003847) (lf 6936777489418304241676) (lf 65426781003847) (lf 65426781003847)) (lf 16846250171)) (node (node (lf 10182728842672787832836) (lf 9298059816646293913624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515673) (lf 891817740988891178) (lf 1515673) (lf 1515673)) (node (lf 942187) (lf 103364025614356) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 12550643867) (lf 113261912113206) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 111063493083210) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 127550597431332) (lf 7315742795) (lf 7315742795)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 11745419399) (lf 8265123242996786741326) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 8560172030501967134728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 882808888305942588) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 981896874993221667) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1098983321835044876) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 103363488743436) (lf 51133398278219) (lf 51133398278219)) (lf 140754468946164)) (node (node (lf 1253525) (lf 100066027552796) (lf 1253525) (lf 1253525)) (node (lf 9224227824150620029082) (lf 945860937054306354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 11140382756) (lf 7315726437) (lf 7315726437)) (lf 3522833)) (node (node (lf 85837127663781805736280076) (lf 136351925076026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 15570108511) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 909818391442309158) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424585))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959808043) (lf 107764958093380) (lf 3959808043) (lf 3959808043)) (node (lf 16175079625) (lf 6789068428839538032652) (lf 16175079625) (lf 16175079625)) (node (lf 70926621122617) (lf 909834884116725828) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035172900632860393480) (lf 119856431841296) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134153036562610) (lf 105014769303588) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555816989) (lf 909804096717406220) (lf 53332555816989) (lf 53332555816989)) (lf 2105583)) (node (node (lf 14429659287) (lf 9298059818845317169180) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 882808887433527356) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 891813885987192868) (lf 7047274535) (lf 7047274535)) (lf 3473695)) (node (node (lf 270363) (lf 131955086458956) (lf 270363) (lf 270363)) (node (lf 99740291233317385855918146) (lf 630578717038575624) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129856946281) (lf 8560136020396645777450) (lf 62129856946281) (lf 62129856946281)) (lf 3539279))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 286725) (lf 286725)) (node (lf 188431) (lf 123159127523406) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 6936606350433440595976) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723048) (lf 882798992701292586) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 110511187370119) (lf 734172510832263184) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167022219) (lf 666607518017028104) (lf 129205167022219) (lf 129205167022219)) (node (lf 1008919579920498832) (lf 765688905285795852) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 13872528070710259417144) (lf 107759388033092) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 79724190736521) (lf 7527172381168909221904) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 105015977410596) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 9396125708) (lf 53332555702301) (lf 53332555702301)) (lf 2056415)) (node (node (lf 14429905047) (lf 7896134290838605381660) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 909834883244310596) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 882808885621522468) (lf 15638257863) (lf 15638257863)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 8191210140627507527822) (lf 138554572243056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625469003) (lf 828737101985251336) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 11946262578) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 1351139264657915916) (lf 1098983321566609416) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8929206034056095482002) (lf 91268860657676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 14093746258) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 14966030372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 81370034765844) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050865)) (node (node (lf 828750302635278484) (lf 117659421818926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13490495621) (lf 13288333382) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860028488) (lf 108858899480612) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 8043744298613848326220) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 97865662087176) (lf 1695823) (lf 1695823)) (node (lf 2007283) (lf 115461069619256) (lf 2007283) (lf 2007283))) (node (node (lf 86321394720907) (lf 14631067738) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433745) (lf 945860934504169484) (lf 1433745) (lf 1433745)) (node (lf 103367511432038389123694614) (lf 801717706734059532) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68727329366077)) (node (node (lf 86321931657363) (lf 8265123213309972791320) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 11409285162) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 882786898073387028) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 14698111115) (lf 138550679928886) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 14966997074) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 801732000385220646) (lf 16040943787) (lf 16040943787)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 8855446079352376918102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190345) (lf 909801897694150664) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 127555966140476) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239495) (lf 83572547584016) (lf 3154239495) (lf 3154239495)) (node (lf 12685090995) (lf 882810540257738772) (lf 12685090995) (lf 12685090995)) (node (lf 104575551798932480008470554) (lf 7453367388276404027404) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140754468896956)) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1044940128856637490) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 891806189405683748) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 103914386186381) (lf 113263120072776) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147973) (lf 1826924) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 7231925411090868355114) (lf 7449731119) (lf 7449731119)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 1319063) (lf 123159664394326) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 7748263089678137262088) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105585) (lf 127554758180906) (lf 2105585) (lf 2105585))) (node (node (lf 13490004101) (lf 1008895936393117712) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578863022218) (lf 882810539452432392) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080987069563076752) (lf 891789696731217932) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 136905775456441) (lf 13288308806) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520417976457) (lf 8265060158517142978576) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 108864469516324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406604316) (lf 1098955282677727244) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 2023615)) (node (node (lf 18143619751945) (lf 8265123215508996046876) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 13154115652) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1044938474622779428) (lf 16577781959) (lf 16577781959)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 8855355999663247949896) (lf 2214797329) (lf 2214797329)) (node (lf 51132458639373) (lf 9127100424) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 846777892263657528) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 13422362659) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 122604942032908) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443285653) (lf 6789167508031340363788) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 16375513196) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (node (lf 171531867463734) (lf 134153237332004) (lf 171531867463734) (lf 171531867463734)) (node (lf 1585337444088922144) (lf 7231889370199221420052) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17248952545)) (node (node (lf 1269787) (lf 136351119769646) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1098987173548294214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 115455969345572) (lf 136904835899593) (lf 136904835899593)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 9298140910026889052236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 828737104401334280) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114405) (lf 12348915768) (lf 16712114405) (lf 16712114405))) (node (node (lf 112710479093893) (lf 16107462768) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 9396019212) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7453313345080875483148) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658419772)) (node (node (lf 10537312403) (lf 8855446045267516456984) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 1044940128319766570) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 9932865556) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 33537050976269) (lf 9150666024534118629430) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 122609640243282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126030764498567338) (lf 103365233573926) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 9298167939321234718810) (lf 12416508041) (lf 12416508041)) (node (lf 15101190289) (lf 9127690248) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 1044938474891575356) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 16443220147) (lf 14966489108) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331868874) (lf 882782500026875916) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1056863)) (node (node (lf 5838659603) (lf 131951865233436) (lf 5838659603) (lf 5838659603)) (node (lf 16980091067) (lf 945860937456959544) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 1044928579017981988) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 103914386137229) (lf 131954818023496) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012101) (lf 127556167467100) (lf 15638012101) (lf 15638012101)) (node (lf 16040943823) (lf 101166478721066) (lf 16040943823) (lf 16040943823)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 1269911) (lf 123159932829786) (lf 1269911) (lf 1269911)) (node (lf 8043708269824413548682) (lf 630578721870413832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 1044928579286925354) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (node (lf 7315218469) (lf 945860934235734024) (lf 7315218469) (lf 7315218469)) (node (lf 12470404365078690807826) (lf 76971988254732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956185273) (lf 1044943972181180486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805715085) (lf 9150593946049359642640) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 115461539381284) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 747678904554389524) (lf 778331) (lf 778331)) (lf 2105473)) (node (node (lf 10330428900450345598996) (lf 9298167905236374257692) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940561512800755778) (lf 107764958199876) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 909834881834975268) (lf 1908841) (lf 1908841)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 10805813393) (lf 8855446071655795523656) (lf 10805813393) (lf 10805813393)) (node (lf 12249124496039062568972) (lf 1098953083654012936) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727597867109) (lf 882806688208945208) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 13690830883) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 1004396184787566604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134154513055892) (lf 93467883945996) (lf 134154513055892) (lf 134154513055892)) (lf 16846315739)) (node (node (lf 14161436819) (lf 138548666662936) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 105014501408806) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 6936804515414115024916) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 6107389979) (lf 102266795671606) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 14966931530) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016073) (lf 16375513124) (lf 16712016073) (lf 16712016073)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 9150666036628746534988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893197967) (lf 7453367386077380771848) (lf 13893197967) (lf 13893197967)) (node (lf 2072821) (lf 1098979471933669432) (lf 2072821) (lf 2072821))) (node (node (lf 918820095555379338) (lf 16912769148) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11289920815357025861650) (lf 105012756578316) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 828739304498331660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792886373586534460)) (node (node (lf 10537345173) (lf 9298275989428408090648) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109979) (lf 882810542271004722) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 765703198936973348) (lf 1990819) (lf 1990819)) (lf 3440913)) (node (node (lf 85835946946058649289785356) (lf 119859250413626) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 778332) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 882796793678037030) (lf 8389533805) (lf 8389533805)) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908873) (lf 9298276037806919712880) (lf 1908873) (lf 1908873)) (node (lf 13758963857) (lf 1098953083654602760) (lf 13758963857) (lf 13758963857)) (node (lf 9150697582724241866934) (lf 891820485607211076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 112159850332176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187349) (lf 81371108990996) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 8560181039900245147660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138689183988937637950)) (node (node (lf 10268893331) (lf 7600959364060951412764) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 105015709368376) (lf 1564735) (lf 1564735)) (node (lf 134155989721284) (lf 11945787428) (lf 134155989721284) (lf 134155989721284)) (lf 3359007)) (node (node (lf 846764701413228684) (lf 117661435084876) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663051) (lf 1099005865245966440) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 7305757423382114566186) (lf 16040714415) (lf 16040714415)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 1237135) (lf 131956428636256) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 8560172053591711318066) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033385995) (lf 1008895937198424092) (lf 5033385995) (lf 5033385995)) (node (lf 4093943821) (lf 14966390792) (lf 4093943821) (lf 4093943821)) (node (lf 16309215443) (lf 6272640659568023879692) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521933496) (lf 127556905664586) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 778276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 882786895388770324) (lf 1827035) (lf 1827035)) (lf 8658034801)) (node (node (lf 101715631349909) (lf 102266258800686) (lf 101715631349909) (lf 101715631349909)) (node (lf 11953940561512599404548) (lf 1099000917779185732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 107759387836452) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837687255184) (lf 9298276015816687157320) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980237) (lf 7305676339897124077576) (lf 13758980237) (lf 13758980237)) (node (lf 1675407238955417700) (lf 891813888537444408) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 42333143965709) (lf 13825761358) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 882782499154460684) (lf 11745419407) (lf 11745419407)) (node (lf 47834326425623) (lf 7231925394598193938444) (lf 47834326425623) (lf 47834326425623)) (lf 16846119099)) (node (node (lf 1243008891927830546) (lf 8043699234030272217112) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 2039993) (lf 909832139498405930) (lf 2039993) (lf 2039993)) (node (lf 106994141370981130044981282) (lf 7453367392674450538516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 14698127515) (lf 117659958689846) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 111057922941002) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 1099005860212703268) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 9298140911126400680014) (lf 15503581351) (lf 15503581351)) (node (lf 13893214409) (lf 882780301003620360) (lf 13893214409) (lf 13893214409)) (node (lf 8121147447) (lf 108864268189756) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 1008918477656555596) (lf 1140973579) (lf 1140973579)) (node (lf 12550824083) (lf 105013292859412) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 8560136003903971360780) (lf 67626206978123) (lf 67626206978123)) (lf 1153060609606975676)) (node (node (lf 10537312389) (lf 8043600157037493141532) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 1004418177570586674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 91266713174052) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 85837127663780156267462668) (lf 138550948364346) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477237857281687620) (lf 15571083368) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211051) (lf 945847188461338662) (lf 7584211051) (lf 7584211051)) (lf 3539273))) (node (node (node (lf 9740205143287027277830) (lf 3441023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 1826879) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 7231790286609372577804) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 13154091076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 123154966773776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152768077972) (lf 93464864047140) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605901) (lf 909804097791148044) (lf 68725718605901) (lf 68725718605901)) (lf 2105567)) (node (node (lf 12282159251) (lf 8043699236229295472668) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1004418178241675324) (lf 1564859) (lf 1564859)) (node (lf 7449927719) (lf 12348489764) (lf 7449927719) (lf 7449927719)) (lf 3490079)) (node (node (lf 270359) (lf 136353133035596) (lf 270359) (lf 270359)) (node (lf 99739700883462732043010058) (lf 6124949611188743929864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926084186217) (lf 846770195682263082) (lf 70926084186217) (lf 70926084186217)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p28358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ee32486e083f307e410681fa9b5f158c1274da18b02016c1de474780f61cfe3c2812790d61d1a083c1270f121cfc3e581071c9a15cc71a83851afe01142ad839f020e39342b98e351c9e34a62168e4a8f1b044c0694127820e39342b98daf1c69041e2cb810704f235fc0938e4e8e77046406a41278a92150c14b8d29024e37ba351c6b50e291a7e35186fb0d3d1cd639386dc8a8f3bcc3e141079c9e041c6bf4397870a0e5a083cd291b4239442ad85490a8e1e346bf87351c6a012c727802f020e34e40208e1904d6372439d8edc9c33184c30a8e47026e38626c4c6c50c7d041e3c68d7f0a92151c39a8e35009600bc7278b7116e60a8c66882a1020e38aa39dc7870e7621646c4863e8e6b3bf439a80470ec733442178e4a8e6b36bc3c4873f0f961e1c39d87631dfa35fc02283850f1a156c2a485470a8200bc08f87351a720e740a083d507ae062c71e8095079e044c2298cd1084a390239ac11f0f121cfc3e587830e6a1ffc1c28da11ca2156c095812d1c32391c30a8499073a12ec7774daf9b5e35fa775c0471dd53bf66bf80450482156c77887cb0e7e1e241274ef1870a0e7a777c5470a820f541eb83d11c793bb60c581409dc308d40d341079dce07bc03a810701a11e363c68d7f007a33447768ee11c553bb66bf82a11c9d3bae08980d48f1b1e340308edd1b913b8602f805d00262dc45b98ee09dcf07b408780d09dc3044406881ed03ce089a76ec2430ab6093c6bf478d9afe393c6b485430a92018c71e857b00c237243c187350f1a01541218257055a0a3276ac6c70c7d36867278da11afe15d471a8daf808a09042ad824e9b431e2439f87cb1afe15d471a8045070a156c6d08e4108460e7a6d0cd7f0aea38d402283850ae239342ad85470a820e741ea83d707ba38f4626845300c60f3a6cbc73b10b218fa6c6c675030e0c8a3f0c7e110d21f0a6c4c6c51c95361e7278d291afd35d61518cd09a5334a466880a71ad30a5c6f74d298546393a693c7e110d21e0a691c19d0336089a690c56b00860e7a68ec1230285345e33a818709a92c360a189778f0e1a4642387628d171a2c348871492b7013c1d7493982d619740cc88578d0e1dae3b5882f10c91f8e35984f28fa3029c06847cf8722173405984188f2f1af41ad4129814e049e15c828c80eb04a40938226801303e4039800900ea1e5c01b8443006a00c406d80d5014a02a45968d2b1b5612bc0f784ab02ae37046c886e51b7636bc27886c909ba25323cbc039006e367a39cc57d1de2168c31dceef0f1901d601b80331935002676a80e300ea01cc07280f901ba3b8431d885712b63bac221855d006e00d401880d5014e02a47768d230f2e345c49c8d210af63b9c3e787d10e6a1ce441d87e30b4217640044939814e346400e8443071a0f942c983d112720a6c68e49398152348c0528ae315be07b46938227084e05f449c495b8c76215c01b84430062036c06a81ef014e02a425786e512b60f946948977161a00226adc5230bee1172694c7e30e721f447738da2961b25dc2138d8d053635b24bbcd69053636224adc1571272176c49e4857807200dc6cc463b806e00d4018863b10ae3b6469448578c7600dc018844301b603540f780a71db21b9e6c7829b1add1b9637286f90dcd1e3e035802e8c7700e401b8d9d12ee256c77f841f006e00e421f8d9700121f8c39c878f0fc21cd442b8d9b1b3a183401a8d1f000e000477e825704a63654299853b0af20fac2dc82750cf235ec1838d7505e23684362863a92b700dc01c8d9d12b625de1368d5a92b700e401b8d9d0a92151c2a18eff083e10fc6cb80090fc61ce43c780351a3e2c245868031000e00041288efd04a6365418283eb12b609ec053828f1dba06f40f482271d8e049c03581810311256e01c8037006a347c5848d650536361c0f7895b12ee17dc1624eff807200dc01a8d1f0062036c06a81ef014e3b7e6c3829b1ac9002600480031dbd1e5e2ae8009000615f4778878d0f1e1cd439c883b0fc616842ec84008e871d0c3cb4efd8012001c000858104ae0eec77dc7950faf208c3eb4ef98dee181c43c8ef790f6212277ac8690fc13bce39a87ce9de3001c000857d04ad3bbe434883a9ddb16fc2de8d689dd700c422180da9dd305f411348058e762012773c00900023b962bd83ba907b1ce441e4ed98ae63b623d6c73b0f593b8e39c87d09dc300dc0198c949dbf16f42004edd807200dc0188edd01b6034405384431ac93b7601c8037006600d40188009000a000c7698c79191a32641c683ef075e12ac257841f087a324c64b8c9d1922326c30984dd0b7a100424d87e510be200a3d5c78f10d61eaa76dc86b0f1d3b661c683ef08860eba3f4c73f0fd13b5e38f86829dab073407c8039006e00cc0188c9501b6110c6cc4ed3991a15cc64c4ed190d21e323ccc85f0f313b3e2be85a29b2f110c6cb4ecd820a3b2e415875990a21d620c0c181030a00ba764c18302fe00ba763c17902ee00ba762c0e302053b0e1e8845f07a53b06107821703ed3afe75f8e45086238c275fc42b084a38ea72cc4311cb13af6108821903ed31861eb83dd18c13aee0328069044d3ae619b817b03510e661c2839897f73ae45fd8033006e31e25fdceb9183600f45fd4eb9806a00ec0208bfc9d6f3adc683842f1d553ade218842d1a05) (ReplayFast.packedGroup 6 0x3de629586d31ebb21644134f499d96040a79dc7cb0efd3cd6017814b034d3cce41a88249e471d044124ecd84660304766852a9e3b017402f82269e271cf43bf4f059e0a0772783c20b10713c0608086051dcf1d7442a4ee5846a3dc276ac0cb005d3b0e35488629ca303940814591849a16426d7c22d1e25362638d8f22910b15946c448838ada3b52440c3831eb921fe2158f3490f710c4799487180723cea437c6b11ca121ae1be8f48873f0e141cf4869870a3c72431c5171e01217e1c38ee490a309046d7482f808e3b9a411c3911e0d07ee39281fa8253092c09442d3848e0b4a15ac37d056909fe122827e880b0e2420243b7870e0eda1dec38707790c461bd831084b3090c12c42558486095212bc24304ad094e1218252856f0df415b42b186fa0ac2200c38908010c4e1bd831285670df4159424f8482093a16bc24705ad205e1c78ec287370e141cd47c180860e6224cc38b09310ee61c383b887770e1c1dd43bf870e0efa24ac38b0929125e1c5849689cf145c27344eb8a2e13aa227c51b089d1dee3e0877a8f4f1f043d3476d8f821db23aec7c10eb9082e417820a8ee720bc3b947f1905e1fc23fdc82f0ff51efe41788168eb720bc3ad40118f7e00423c5c7bf0f151d463df87508e9b1efc3a6473d90461cf23a7c8230e9d201e4118806909f214442747f990a21fe23cec8510f39202e431880a8fbb218c3ee485990e221ba409c87110251fbe43887ee8f7321c43dc479b90e21e6a41ac87b10691d0643d8740902321ec408480990f620223f9c87b0fe51ede43d87b6908f211c42c481f908e207a3dac8470f69207642f881c8fcb217c3f247b390d61eca418c86910611cce43487328fff21a43ff46f791021bda43ec8850ded21e643e86f69073220c37b483790fe1bda41ac8790ded14fe41a853e906720cc29f4831906214fa3c0c8390a7d1dfe41b853e84171dfc105477d8efa082a3bdc78104151dde3bd820a8e831ddc10540118e82004239ec73d00211cde39b80108e671ccc008434786f20d1a274c51709d1130e28c84c2898f146426344c18a321302262c5190989113628d844c88a3146c22843ff87120ffa201c38908050ff61c483fc89370e2c24d452b8a2a14aa293c5150a4d14a628a85289ebf0dfc7af47e38a3e1f8a298c51d0a613cde2908f369ea7092c7a94f4b86fe3d2a7bbc2330a593c661c88f189e370e4478d4f218c5e3c8277fc3911dfd34861c28d209eeb08e47234f0987223c226d0c3871b4138661c68e1892b70e344ad4efd8a3e3bf23cbc37f0f2d0b161c182c488bb148c22e428984960a22146c24b05190a2e125828a875f0e341d744ef8a3e13ba20ec3910839105e1c88416882b0e4420a432187020c82192c38106490c9e1c0832686c30dfc1b0435b86fe0d6a1acc37f06b1099e1248266851f092c14744a78726129a1e8c38f07a1136629084d889af148426b44d58a42135218fc381063d0c8e1c0832285cb0934172429184960a421e9c38f07a50f3e1c783ce87970e3c1e543cd871e0f3220cc3910831106e1c8841a89a3148426844d38a42134a27bc51f09ed13ce28f84f289e3147c27844f58a3e13d27b2c38f1ec93d8619d8f609e87092c7a14d178a42345a6c6c3811b193b660278ed89ee720a43b4c8630ed13dc60ab81a48ef31de41054f6f80860e72407c82f101d1ebe43187ae9edb18f43e5885a9ed71d9442d4f69847606aa7b3c06100da0fd27b2c06d0b260f4a7b1c0f101da00ba1cec38507393d861c0866b02f60c8a3bac7c10ee93d7e35a835a9ebb0a0c1ad452f8a2a14ba2f4c5eb0bd215627adc38102f60c7a7acc82910c3218c4304f578df61c0c36e4f2d870a010c0a08f2d07393d562908671078a135a7a9c3910b9a15627a8c04d0fa10d761bf835c8a6308ec2984f4f9e9a08d410b81f48b230b940178281038a0d7a2c6c5910b1a1c5216ac24705a93d3611a81a29e971ad41ae4e518e4e394277bc8410e97208c3a547a19dee1e827a4c0e3056d0d7e1bf835e9e8f0dfc35a835e9e8b06f40fb4f438b9a02cc1474f418ac2168a79fc5f50be215624bac907017a25d267eccfd1d020f6c7394f3d9d860fd267ec3dd07b23a4248bc917017a2652675ccd103263202673cce719fa33ac2118d0c99fb339c67e842119dd3cee1ee8561073933f62138ce799fe33f42168ce69e731c0c37c86a09e6f05f426a4f35885210947434f33807e0e7a798c20d042e06921cfc567073d1f2e41187ca9e5f083410b81aa8ecb208c3b24f2d8f9a1d9e3df87669e5710b42178c169e5314643f987f910f621443a9880d020207fc2624f278bca0df407182b49e4b21bc438884a9e4717942eb86048a5b1454391852c8d2f036c39287148d1f1a3c34b87148f5321a43d441ad8bae176452a41a98352083c0d64f21826e129a187c37b061d3c7e09387c49e3b00e41cd4f1b8152105a78cc1bf0376105a78bc521030200bc0dc82269e2b21ec3d04f138a2a14b40ec8f11904e1dbe438876e9e1f05f40d54f0d8c0e3c2e77b87f281b71ac4357855881af035c00a80da9e1302a420c4f078b92106420a80270d6e1562782c20502013c0e35986e29e0306d42754eff8152106a77ec6b7094613ca416c82f10593bbe0268075005d3b761bf86bd1ca317a438a4e478a3a14c270cc051075d)) (q (ReplayFast.packedGroup 6 0x2ec0a140a186fe0e0c1488ad515822a0c55580a107b6016420c8851088e1e0c779885e967f1d14060807a95872cfc14a8b1081432b545548ac115722b0c5418aab15660e1c123812100b20284428873d0f1143fe384821b095213ca87ec381070643ee2c9806d04cd43e65b88be90cfe2f6a87bc3810706105420b90f58a96007413350f3812a43c600e80d2a1df1e2c12750ed88a61f3a1dbc57b076d43ae03183d0a1d3044c04a50dd839a4372873c99d06562482872c11b0129438e1bf838121c304dc31782e4a1bf012c1d750dd8d860dd26cbcd970f0d270e512832b13852cde1c18b318c1a0b3257dc37f0706436a558cafb06fe0e0c59b829705462cc455890db814e0a224bbc14112ee214286cc3db0af601641de50d78082050486ac977049d434e257869c9e830f5c2bd8f40a1a3161c1e850cf8c7a43364238786a197179430250c986f21aac41a50c7846623e280dc62d2035431635586d2a18715d44ad50c1847605f485fce470df6135a82dc59720b60fd280ec0e9203942f60be81a4a0db08cc072906d0a5d42ee072880d10121fe441284510dda40b285cc07d0e7e093a3c7c22702621e3a85bc231032e1da4414852ea16b072435f84f2a1671c94324869c9ebb1c747ae50b18e5a1a72857c72d1ee906c605d81b103b942b638e84fb0a5542ae3968e46a15308cc81f43118cc605d4188500386d609f480150a782d619742614fcf8a163f3a852c78b0f010b3e167863306013f3e1b48fcea1473b2401782db064542862f186049ddf029c1258eeea13f08b40da84fd1f29427619581690cbe0c4284dc1ad14e6176c528509983a607546405097830e136284ac6a91ef1424e11881989cf71974341413599ce21fc73d84311d4504c609a8131044d264e282850709f2264a848c16303e13ade75b8e7e9ee71c841188f72a11f06f41b681f0a11b06f41af508b837e103427a503380ee40ca7b8c2351daa3dc2844c25b0589421e13e8fcca10b16e413c5051a0a20e6a7a3c3711e8d420e11c8f44a103418c0e48fd106bd3c9e3568f26a07308ac38d80bf207140be41a902e9e0b08ac3ad87731e09401e803907f9d96040281dc723046640ea0adc1750cc6082c3d8830e8297052c0ad802e8efb1df4080507d84663f9c081507b808e034283cc49d09a93c8e28a816b1e4614ba83bc05704b141d603b8198a0e7172c1475071845a401a529c6a90da5260e4c189950a16294a4c1c5090a0a260a837c049012941b6227906b8ff220aa834c18709ad3d762958f5d0da1419e117903a9ef31c747bc505587260e442784f2784fa3c9c82a8346a0cb06f40fa4ed5842e05e40bb8fb11fde3b52831c40f20c3071c27a4f359e6a06ac0d4815b1d8d3cd6042808b1d8e3cd27fdc71b0456175c05e8f008fef3fec3fb505f8ef61ff282ec1750cc63c1a82dc071020541667c1810293c71aac35489e2a0af21dc0ee50558f721e8a7e7c1b30d563f3c0ee47778ed21dda829c04d01a141462d1883d0f89413e0248f1d005d41367ae852aa097163c1e84fb38d663eca824c76f03b93f4614682890b9a3f42823c16b0a5e1304822c80b1051410e805844ea0833b2c80448139026209a81fc0e5020140f67f6839ca077178c0728f00a07317548065037901220942975035837206ec017503382d206623efc75d0fbd40c611c8ff88633089c18c82c48efb1d643be47f590261fd2817c8490c093d1e0de8f46a05b08cc297502b8fc20e72814c4af0889405e2f280e30ffa1fcc3ae87a710923c9c80b8100a04f1bec38186e2a04b1ca480750238ea6178c1fc87f3089d40863368714a03f0fe480ec5e7089d406e3148714a033179c15a5017853a181280ac5a3202720f43c250118d7a0d7a807c6b50dc5403607185e51e01402e7c181008fbb20a43ee83e0a013038c08050078a12401638e852aa00706cc35583469dd3148477450018d663efa7ffc153028e00ba7fec27d068d3fee40584c49ff31ca47234ff780ee040a7fac15703513fce3598ff1837e3eca7c6cf8d0c093dce2978f7303313fbe067816103e53ef63598fbc9fdb1e2c3e64feb80ee3fa60828fe79d9614ba7f2cf150ea53f8e76483249fc303a42284fdf8bae3c027eecee702013f6e2848fa09fb31afc27b4fa1845a02f47bb8fa1105608143ac81009faf0ecc7eac66302ea13127cec5e31f393f4e02680d29f6b175438d850b036a1aa41fc86d31f6a13aa7e8c1c909e91de63b787789f9f1b4c43bc77510ed3f360db86ad068d3f2e65b82a31c213f2632186dc9f8f0e842584fc58422087c0d24fc382f60c927e0c40709e13efe0df84f49f7b12742774fbb8bc6113a7dcc59307a13ede35484ea9f6b1efc43a4fb3880e13d27d0c22d1f413ec611a815703e53e2e3558d890bca09f44248f150f6e3e2c15a4faf9e2a0ad27d6c4071f57072435f84f48c131db440c46038c121bb43014fa98da61bc43024fa7905a14ba7d2c0b707ee11127d1c6530db93e867bb8f1103b93e7e41687a49f3b03942274f9b8eb2040a7ccc1b303b93e5e05480d89f2b0774788852a9f2717643024f918d6613d27c7c5e3076611427c6cf870a5d3e2e10283469f1314ac7c3c82d10a53e1677381029f071fcc3a94f818bce0ada7bfcee70c0d1dc63ac87709efb20143e44f259e4a1b4a7bdc21f0355) (ReplayFast.packedGroup 6 0x2c7442880ba95372ac40508b1d152b2cec14b8b96951b2ac41358b1d006e00f40228055151e110c54140bb81762fd458e80bb15620a5c5464a9388860152546c0a1169d2a262bd85a094f7093c7f6839a80ab2ac41368054939726e419589f09283048c42fc37f0702438c172862517a120fe09081231606438c58b480f8f860e723c0c15d0345186e3a6807c8c2f0f5c1ee8a9281430dfc1c08383051643d414440558142015430b85630ac22c2230bcb950ade2ca202ac0a100aa2ac22e9cb3b05262dea2e1c37f070204ac17243bd8ed6065a148c05900f909be0208193217101561de90fd00aa2e145ca8b090af609ac54783db006e093c3c2883d0b4619fc1348b6a848f404c2cf4055877a43f402a86151396091c5878bad0c3643f45d68b8d0f0220fc2df89411679091e4e582471656011442f8aa504de2ddc127867f0f0a20f47a042479396185454d826b151229ec2bd8247070a0ddc30b8b1112822bf42df8bbd0efd01561de805516522fd4022824f0f121f2c407839e80ab0e1487e8055161e2d6c5d68241008a438c5d18613049e1e0c3c487870f96211c438839f0c7e2f6c2e9883080ab0f5c5468055165601860228a9480ab438c1eb857b070a0dfc1c0838315362c5c309805504ce152c2a682e5004a04ac1488adf15fa010c12285bf1e760e7202ac3d7070a0dfc1c0838300aa007400f806105ca2a242a8887105221f0c57e82450b852a6e02283d7152b40f412748858ba220c21ded0fd06fe0e041de8b67152a2a34442801f00c20b943128b9d175e2a9c5978bf900722a6c1274885951a2e841bf83810706099c2a682e50256047c5ab8b2f15be0bac7968b05032622125abc045207a2142546d0fd16ae2d6c5818b69008a214454d826b15192e865ce8b09172e2d5c15082ef16f52a5687e8ba1170a0f6c54a4ba1a1fa0f5c1ee8ba096cf2ca45fb8bf516ce0bbc1508b82877b0ef45ca89cb96522fd41358aa321fa2eac1ec804513962eec211886921de1f325a5c0a70521272e4a089ca901f10b45f743bd877a203c5a54a9584d62a3a407c80f04d62a92407cb8d101e20fe1358a94901f2504135883e8f0301141c28bdb048e203c3c04b8d87ee2e325edd0fd07020e0c2bc857b04ce01845494b8d8e120dfc389838107062e342a585cf04ce00741444ba184d62a4a5c6c37f07060a5c145826b15152d2e1de888584d62a221ded0fd077a2e145878bad0c3701141ee861b1742108c1cd87cd101f1e2c428461ba1fa25045a543bd86ee2e345848a7b1656185c1de8b108c2f00e42bd83db00b20e1c12384230b7a0e6c3e187cd0f8a3bcc418874d11090ef601c8a7b0af60f6c02c8387048e0ddc4a08afd0b7e2ef4420877f0b42168c30e861b0c2e1c7c2fe8839101e2f6c1cd87c30f9a3bcc3a683bd214e01f25edc42d16452ef601c83db174b1f2c1ce4a9b80720f6c3c487cb10d210c42118a9a971b2e3442fcba507b6217c4344ba5806e15ec1ed805907061f343e2874d107a01ec2d080f90bf60b3242fc0370af60f6c02c838710e21f0c3e687c51de61d3441e885f00fa01ec2d085a3045e0394060871f0bb2178c7804a9b8af60f6c02c87830f121e14779874b107a217c03e807b0b4208bc07285fd208525061bf83830b9a02cc1484885907a217c1de861d0c36185c03e85a10b46178c853871f101e20e22e1c57b070e170a050cab121fa02842ad85730aea0e0c1c0854104ce01841bf8543003a0a442a2801f05ca250402a8a9b110a2c3c5d68b4b852e2cf254dcb2917ea272e14b8b4e910b0dfc1c1829115362bf45aa8b51006e272c5a58851219a221254dcb1d07b600dc54d8b3f852e2fe254dc2450af60e1c4e588510f06170e779883110be170c2df844708322ef24e5c61516c125065528a89107f0a5c5454701a026168205dc26d156102860508ab104d62a6a050c0bb156201c405083ef167e1c04575826916e2064c494470197b601c459f84af17d22f54255855f1786184c41f87010e1e1a641c08b7121f2250431cc6391395028603890fd06fe0e041c18e1912b60ebc0098015002e00c4133854b0a9a162414882e501422f6c5d28b1d15d62d145b0838700b209042b1809902421ccc3c1824e9767152c20c47b19f4e1ec231cc32b13fd02ee558826b1b2e2a6c05d83af07de18e45d98aeb07aa2f6c5f4857b2202157c42185a304d243e25d9c3ef00b20f5487f8aeb17b62f5488087d910be111c87b8bb3084e2f8a880c0350f16214458e50158ac640544284d97956243f45d2463981760ebc13583d521fa12bc2558a9b174a084c3808e4704361c24279870f0d322f6c5f48bd5178615ec2af86130c7243e441fc2f3163a2e0401b88510d92365a31cc55f0b4620fc42386390a0a13fc5364b5d806e214259fc221042605740d24ac38ada093a560c73f00f925de0908976817743f41bf83810706004c00a801700620144025804f04ce152c2a685790b120a4417280a101762cf414a8b0e81770dfc1c1829101762b7c14a8ae481770dfc1c1829101762a2414a8a8a81770e1c1bf838105ca0e0c14880590176106c561842901362c8c56083db17dd2b061208059070e0dfc1c082e5167e3bcc39983bd0246048425d84a716b902ee87f8b61163a090409080bb10a2093c2b68bf681771e0c3c487330eca))) (q (q (ReplayFast.packedGroup 6 0x1f141484ab3825a129a558c3931e411f163e2883d0f9a1d343e18ef30af629f402c85a120ce01ea555c06307992aa638e86d686bf1afc0e4835e954f0da44924aa580da3ee2551c36f1e952a6e39586a08d471c9c3514a97866e0c9254ac1d118612a4e02d82568177026c21480ba951f0a546224a8d8b0e0f3a545c349051d2a0e35984ee8a6f173420d42d78a6e0b5a540c57d00ae095a200c09b0b7a100253ec57b07b601641dd4a7987b63a4a441c57b07b6168a432cedb0e6d1006215840090c71d9c0a0485f88620e6a42dc675212d1eae2a1854108a60f3c00e84188f1b00f401b8c088c133df477845d19db61e1204ecb1d013a1e342e88b81008a15bc12787890f963bc43b28b610c1204840a181d317a917463c68b1d013a1744566856f008a20fc3c487cb1de2182441f8afb0f562d8241fc56f008a093a3d5c04500aa1e0c3d48b71060e048402a837705a609f45a245d1963a02743d58ab91552174417a8adc8f572c7404e8afb0f562b9414b8af48f570bd457d87ab0ba22cfc5aa45d1824217423d5cb39052e2da23c6cb1d157a2bec54a45d18c2a174229bc7a90f050dde1bb8783049e14dc29982d50f5609521bbced10f520dda2e8c0410ada174412745d38232035a2e8c37f0f121e1c3b288470286437431f45c3824a187424d453b89ba126a26dc7430f990dde12a853b05a9028632b8374813b0dfc1c0809d06ee2c2455584db165e0bc431282ef15be0b944318017004a2b7c58380a1083e1cea050c0431de21f343b380a089b7027458483771556136c2e1885e89b72cac2a885d115fa136c41f85d289b715442e88afd09b6174e56f82ed05362c1a26dc55121c62c5c30984db10b6174c31f44db8c26136a2e9c6c51645136e3e584db083e34822cfc3eb0b71136e40387cb0936348426d84231dfe2c421bbc09d1612159c59540a18286074c591409d813a15bc2b48b96813b438c1bf83810142167c1bb80450ba602745638aa902461e3456e862505d60b9455d8017003e093c3c487650f9605041ce818b03260f5404a8a828f1b167c42f409da1c61e344418bcb14f2048c5408045049e02743c487650f9605040a18d21073a062c0c981cd083e0f544328aa294f3438c5e58123008a0dfc1c08bf70c4a0bac1728b75002e007c12787890eca1f2c0a0839d0316064c1ea8095154524e600b802501a9220e02290e304ea24e412787890eca1f2c690839d083e0f5444181cd1a3a05145b7818b03262a5c02380951283007406a4939808a218c12787890eca1f2c0a18ef1039a220e20f80d690cb011c87947ff802e0094069478d808a093c3c487cb1de2182657a842d15e1174e2cf85d302322aa22e9c78d06ee167c05087ff10be015402280f9049e1e243a586090f961d942e98ef090c7047c4a045d3883e011408890e306fe0e0454b8aa7024618940a182e5039a174a42fc63321c612da3ffc055008a03e412787890e96182456a827715051e361bb80450b3e0284871811914f22b1c5548abb013a0bac56e44998a32126231ec58707f50dde2cf80a121c62e5453e8abd17162b9c0208b3710be1e3404ec24f0c26048c1c5805504860ddc3c187890f0e1ffc3b288470932126c68e81410c7a18fc32e816b0d52140c0da82290e321a1c49c886500ae1efc1058733013a13aa3c6c0f900822af43c6805490bf03e40208055173a0bac5b5878d849e1e243a5860902222a3a304c057032601e22cfc0a10b861544176859f157a2dec2e882931675167e022859f21de21722cfc2ed0b860bc42cf86090f1a09dc5c1478d8c22220c13b8bf48c1309dc5fb45d186fe0e0c5a5459f8b861844178859f008a093c3c487cb1de218f45fc842d17e516fe2ea8f008b3f011412787890f960ba42e185450a9a0e741ea867900aa094413c83fb8c1a16e2050c055048615f40508385008a0fec17885c30c220ba442887830f121e1c3c288310f96211c41e859721f201542be859f1de218f42e88bf887f72bac0508045070a01542be90e3048621443c187890f0e1d943e588470b7e34844388bc30ffe048c3098d1d028220c424c849b0c7a18fc114816b07f61aa428088630cfe18240cc45bf808a21443c487cb0eca0e14871837f070216fc5638add02461894438839d02820b9454183d50316185e00b801f21c916fe02288510f121f2c3b285bf15f60e14871837f07022d045aa81230c4a050c778887105ca073420f8a8b002e00943c645bf808a21443c487cb0eca16fc42f811f02863bc40e6841f0ba516fe3c487cb0eca01542be837f0702048c0a18ef1039a107c2df82e50ba7005c012811901a516fe3088625070a01541218783106216fc5fc40a1957a0284428804115ce2bec17685d281432af41c187890f0e1e143b28847107a028454786170bf62a3230bcb9721c62e2c02a857d06fe0e042d0859f07aa185c5ce82f10c4a2b9c1728041003e048c02381111dda0252546c111059902865cb80550afa01c43c2883d0f0e211c55e8a8d0b3e17ec08c80a0951b165c02a82510c2e2e7417582788c2f438c5c5867f0c262dac173888316f502ee26e840281430e0c1664055963a2ac4050805501760a541518b5081772ac40508b1d15660a5c56b405595262ac41358a8d15362ac458e80bb0ac6015420f90fd0c2e0e6c3e6878b151a) (ReplayFast.packedGroup 6 0x3c441da47d78fae2a4a7edc20d09e51fde3fb84509f730cd41814fa79a8235241eb8d509f2f030c2838f969f33085c193473782d20c3a093c1270e6d3e5e11683651f311ec639087b09f170ecc7bec65d09891ec611887b09ed71c8c2974cfd840e11423d8c7b121392fd667e8bf49b2b0f741ed8d949eb315ec80a4f4b808a3bc216fc2ff05be0dd27a0c3a51e7719642bb4ebf8cb20ea42bb4ccf9d7e335c6658423199d0efe2c083be873f108c1cf4b6f887e2dba3b5c1990ed61a0a796c5d1049d3c8e0c383248fb711443f987da9e43007c04a4f1f9d060f5c7494f099c2e381c1eb8e0a9ddb344467783d719f13b6e6888c1707b633e274dcc751d120f6474d40fd9d9603f2549c58115253b567528d11084a3a2273dcead1a0a10c47404d97836a415c52942d798de3a0c1ec8e9283fb185416b41e186920bfa0efc1df03fa07826bec49d216934861a483749a3b395462883dd1c75250e4a283b312852f6e0528bda99b7012c04a4c6d80be136257ac72115e931862eb8a0097f307241b04bf79eea035a42bc65f10ae2d7a31dc57d150218ec2d04bf598da318462c4bf38cbe05a47834bef8e422fa6118852e95cb004c5724bc39af62f0c6134bdb83ce03425eac42310d11f5e3ca87d71b412f4605281e701b12dde00a8b76979f30bc6cc83d91b452f2e40487da97870f646be4bbd806a30aa5ddc34d051d2ebe1d984c4975b0f6c1ee8e76975719fc7574af595ea14ba5d1c25b06492e8612d8a96973b197c3434b97807201ec78f8868972b3d642974b8d837a0d725c5c86110992e16415884f0c012e0e66d842319b12e062128ce096f7029c06a4b77803a02525bac05715021d1403d4b6f88aa3c225b5c063079d2da61188f2296cf08bc7f54b6189f642524bbc04112ed2d7e117903296b71afc8404b57841e3b525aac3671f15112e27e844a9697044483d409f8ac2027a351c37f0d452cb6074901e964f0dac7ed4b0f8ade2c3a46ec18311b92a5e0bd8a968f1b01143c648818d7a220243dc38510f521c61c28870961f01141cd4afd9152235c1b4889a95c715845714441809e11047cb4aeb8cea41a256bc5830b0a1c52187c65f061d29fe295906b08a1291e0df84f2939301ac1e64989842e083c0f9493f80ce089a46ec261064903ae11b80eb044d21160908b0c906315f412b45ef8bde1562403c5d70e3618123bfc0e50bc6114230cc0a7051d177637e87050db9170639286988a7b1ad416c836f06ba085c18f453b8ca21a7a289c341034d112e0da83b5845a077218ac7211cf5056e3908231206e429a04fc3d71edd004657e8215043a147c2cb8831095200445688bc715ae04ec0f98bd903a2027c0ad8bb7031f12fc5a4829d17cd056e26e842912fd027e2cb8ad717b20744290851f0a460e8421e8989176d00460088563164100464188afd16462edc2548bc7031e0e1c59680110c3217043bf82411641004641884af15de15d457e8bd909522f1c221818f166a2cb45f3884516462edc26e83870a3e2c9c21388dd0efe18745918bb7084e048c26e8a7f070e088c28e8521042a144c28f8523148e2934521815b076a2b9c3f581a5153e24fc01a85dd013e00420c7c83109522f1c2578aef02462f645918bb709ba15d459a8afd100e1fa429d85c3092e14f45f3815b96ca2c8c5db84dd14fe088c10a85130a3e109c57584030896027c2218ae7034a2a7c49f818f0326056c5b98315139114ee091853a90632bf41c38b2d0a3e148c2cb8b0f172215845a58ad715de12b45aa8ad116422f9c5e38b650482011430e8b2710621f0c1cd841f08463c6c5db4b278b7616f45938bb696ab2d2c1788aee96a7048c0908b5e96a3148428f8b4f8c46129a5a5cb9115fa2c3c2b08043073a1f343c5824f16412c360208b0d049d2d060f78f50967f0d241444b3d804a005c0684b3b82323d42380c701049d2ce60f79052966f01041274761824e1d82597c04102812cb62be857b15f91d1676887449657029c1464b2980ae42e2593c51f0a4602a420e4b238a3e148c2208f1a962f029c39d4b118232122a587c3d717212ade55b84bf15892c1e5e084dd179d2c0608c87d095af2c3c5838ad7097e0a745804b0f965a2c1e56b84bf160d2c26166826905892c1e151829516a52b8e1ee886889271ccc249883095af2bbc5ec8ae315ae2edc2558bdf17da157c5e3861317be2c2457e857d160d2c262bd8b07801e16f45f34b0597da19fc5b94b03a0be113a05dc0e520f9003e26e838901761f9c3f488050efe003c24d4ad795ae2e42270c4e109be3c1a56bcbd917be158401f8ad70f9a1e2c4288b2095fb14842918b351eca2ea2559c5210a3e2aca57cc7231f192b8e57e8ae315f1170e26e85c295c70a8c5714afd895a12bc5f38b9115fa0a8c5934afd870a21ec3e18ef5176e16f405d82a31631263602390e88bbb08c422487230e3a17721ddc05b0b020eea4c4c4dd131226341d9897895eb3d643434af187da2aaa575c5bd084e13741fe4ae787e2437a431c8630f9912fe28f8523097b02cc2e6841c889312fc25e844b08923c1a572c01d01a104f686a813c95bf148428f8ab095bb0f942594ad7885e3bc256acf6b0c7d2b1e1b98abc84c70c8c19282dd04c6156255ec16303e92aee07490189573195c36e47c59f0e181a3a6c7cd0e9a)) (q (ReplayFast.packedGroup 6 0x20a44158861109e1a043798606a34f08dc0f9409d83e602dc04e4081899601ac1e8407f8cd2135a000c081000201fa8d2c36d2119468e1e5911d2343163c38a519b81d2466a8cfcad70b713ffe79881f2801f184c007415382a6051c1c18f63044e06ec7ff519d84920b128c9cf4305891a162ce868522a542560429094a323464c11c815723212d3e25c8b4f0965019e03383cca32307cc4c491911e611e862f282b70f42454a8cdc5e50c0a1e8415b51538e3e454a67ec5e30e3e1674303884d10a6202c67e519990c21d5a09ec04102794216124854f0a92421267ec7fb19f9465e2ce8686a32711e411c8e470886464a874c54f21d1464e37e80cd0196033c0aa833d034e087c8c98ec7049609248cac2c50599464e1c984b2a32309cc0d3518f84560dac05e8d96a31b172420a518b8c921b928aac71f22a9462632b86e4a30f19242e05185957640740a2c7fb0f4900460088bde827f0514002813ea3070fe42f1871b0baa13fc354860110a61efc3fd84eb040a113a8b8c96713aa0da450651418e461c74513513392da288c2818a16a24f15bc8b851238e4244ca845c22f2281420638f9126a0fb19bc83e50578cd6420239bc32b0e6d19b633690569fc3179c7f044a38d6e128a5c6c6b917191a2633686889e4719d47914b6f8b8a2dba3a6c6bb211513861ed874c8927145c270438b8716124a224c51b08911e3e1c7878e9607146c581431987060c6279ed14b1e7931b60318c6c9acb448c7b54cb385463582645cc8b05460a746b24c8b99660a5c6464c87990e322a70bc5c50829358e6de8e171a21321e152829b0542321a645cd6319160a5c6584d638546358a2fcc0af06a604cc0e545838b0617e28c0c3c115d545fe27e89eaa2fb085c27947c7903a1f1a53dc56f008a29ea7e5c1d1028600340624c159f9630527c4c7231f1218128bdc2d91ebd2e163918b850a5545e62b183db00b21d1a8bbc15d035145d66c28cd7052a37ca6b1c29d054a358a600d17518013f2e7e58d6b053a32528bac29d0546308a60ace111a0e0a546da4c0b98160f5c60a517399ba362c14a8df89e27016c78951718ace15846de516f8ac615a42b78e88a2db0bcc25c516b8c2a18fa600cc01052e2ff270bc2951c2d2a3e60b8a8f186945a602b87469f970a5c7e551678ad215746d951659a4a064c6bf4747806e1d1c12751639b3e381c1498e5c83573b1c0d55161852639a2652c05900ae32928afc05900ae376a60ec041183945762b4824e987330e414b8c269bdb37b414b8d7a8cab19542bb515b92c60d944e851238e461f12887cf1515753956835901c937b0cac4de4d839caa0a8c6c143bd86560ef27c6c7231f19363e891910e99bf337c1518d8ea2b30d944e940d98032009c06c4f8d8bb23e328abc27d157545567b5859d0f89454e2ce86069f0f3e1c3014cf787b233da8a8c1630605453e2be901484c70cd46a48262a29b0cd4551514b871e0e341fa51498d5206d428184e889ef13dc4f54877835e21da18ac721172a0c5273ec3d919d1339e10b821f016a3b1a43fc1bf1f6104d6673813510fe10cc2178e7ca28f016c12c514582c607e28a1c5d5218943d61078e4690871d9c4215019a1ea28027e4d0191f9217a28a0c22911d1275e35489d6a27f13ec4b540fd81fa14aa7a6c1551e990efe02d83bea27b011c04a513b9206239c19588f0825b04b425850f1802643c289cccf307b634127e4c7050dfa3f2289bc3d7151144d6692803d190144ce38c8a22a06714248195131808a01046a0512f92da27641b48a22a25b13f44fc512b8b160f4a894c5d51ef1449e3908a1e9bb3016402b8dd8a24b17544ff5123845a08c448e4e8f91ba428a635ce7f18d60f6474751219cce396c1ee8c52a23f15cc2f9511d8b160f2a88dc23d1c8d4466513896f06d2276a88bc97309fa287288acda3185e0f6c6d951139d1e3aa41ed8c6aa22315f46ec510f926208a44b647138e261c1438886fd15ae17cc2a185f8a21b142c2818a4c9d2f3a5c1ec8e84a21702940518226a213013c068510780ce0f3a67ec65d076633f426251058b8e0a32881c0af044d435676390d5005d440604990e295470b645518217064543fe009801d01b143f61ee8c10a1f3092c12688c717f222a287bc5050a552e2e14e90c490bb00741e7468597161a123a1c74310b943d628189f8a1e7017c0c44b8d86da0b845c650ef876614bc8358fe0a1d300841e750e382ba437619e81a8a1ab05240d143bd82d2197c1de5097a12e0c9a866c33f0ca242c285cc4d109520fd284bc21706c1398632b85dc9a93092412683208be7160c2dc45ef8be617ba60fc2e106b92e067308b811cb9291e6a08d4907b2307a251c4a3148d41f619a907ca12b0974037507d84b641f2840c25b06723c8a83ec2dd064141a626a84d1030a0f3a833c393071e134282fc24d072618bc2ac4da58b6e1a82375cda507b23672344c49f1e6d1a1634486eb0d09415e24f84d0a06f1c7481b504d837e07ca821c0f7044d40f611688e8a06f141429343b5876a14a243bc49109ed1fde2198ce88feb1fd459646d181d205d43fb41db8d5206d4368887703b540ce82690c48fef0ecc33187f6a03f048c58650198ca617721dec3bd0d05404e1a4828a9fd71c842974f11830e0c9a554d04d1551130e0ba84c2876b) (ReplayFast.packedGroup 6 0x7741c7847111a10776466822d0e3a22f42858f8f11460e441c988c10a56209441387f30ede2164596901d11923f6445581dd0856492a069c8bd039a00a41c6801b0722034a1c7c483119a08b445e850b1f1e228c1c6838f0bca40e42ea888b170a11ac45a8e9907ae3a1a241c8bd1f1e228c1c8839309060da44558fd90c02230423688d1207211bc4454601919222f42858f8f11460fe43fa8ec2890722f430088d1117a0734014838d00360e4424180d381a604d2300cf8f114640e4445860108de2302300cf8f114640e444585d50bca1c6c285838d07220e4c7da88c91fb222ac8a1887510e61fec4278fe10c0211fc45a83d71d053e3e1638f8ea4af0e341c88445026a22f292ac2331f11490e1c7839309a51dc63b8844aa18b175c8625183871a0e4c32884b095f3178c57c514b81ca178c7fd50bb8052006c06a48a78e5e3dd242dc38f0726197c32e88a710b6231282dc82b0eb242a2811c38d071e3a641ec8e869f270b6417e4f8f8592490c7c7848920b63e3c45e9243118223442f1888b2046452c85d88531f2542ee072875b0ff604047dd80bf07f242ea8a5c38d071e08ac117889d112e024c1fa90310b2e23648c190c1a0aa2322811c0e50e3e1c6c46a88d90b6e40c48a5889d00e208ac92381032046232282dcf8f2486122a7c7c8d1248623044458f8f2182123446687230466178c072838d071e14bc4158759109e416c303525382fa134a860c4732486230446888b500ee225c11d838f218242ac4628cfd11a9493e11d90aa9f1f222c4689243118203947c788cd0466040c833c759105646ba7c7d2431182178c072924f020611cc3a9875b116a1fcc4298f8f22a6231446a866920cd494623988b4a49f08ac117889d2322225a926c8530eb603fa925c369218949263948530a48f0e441c98a82a48717dc921524591561aa47ec88c8a177232482a889c9faf0ecc85d8fd6a4870e3c1c880f508b9490610b820f03e941560df90549ceb0f6c73a523fa1523f9455d4d5b81ea356a91ec23502aa07d291dc2c9051948e60f08302a09b08d4826451382fa144a91bc2311265193e327869ea46b163c33a90ea9f2b06cc283836501863e52919c509045a3de2918c58f0cd243aa3d5c43d0f5548be0b4832b2125410e8859042a45b202c7be40ad815602b42e7516f8e161bf43505127a2de449c6cf855d1b3948ae6d9867f1b6d2eae5d58eaca4530a3414485cb06b9489e021839a80c315bc030522582fa19a426a506b81ca3e3c83591ae88930df42248fe0a44717642838f888fbb1f747b54feb84663faa8fcc61523f13c4633a8f108b27164c1348d8d04cd488600e801521c9121e24382cb0909487e22991b8a36302cc2e6828c8a9b02b422b84168a8b15342a285b88f571eac22983af002600545d983cea32f19ac8d84d9781ca2f8e05e8100968b19748cb41dd83660da40ee4b1d8a06365a566cbe3243e2d1457d8acd05462c7290fc297163940862909020a03714147bc45bfa0360b92252c71b0b7d08060e184a509e1041626783d281ff03fc1008104a43b0dec0b4877aa437085c1ae505981ca41643bf48138a56204c27552198f361e8a60fc6b9183d450e38d9142a42f030c2ed82aaa42b3e1c7bb4faf84023ebc4245103851202ac88152138c961a7a908c66b0d411f1639187c5235d483e45e88b9005d46f609291bca41b16ac2d88558a417153c2a485b8a4130a9464452078ade158c71c52058bb2176c53b52038a820f42900c54b0a8616e28cec24b233947fe2da872b06721a828fec2db063d381e04981a89917322c7038d9f052a33ba432c86504ad16862be85a0a3f73b4412946d18bce1b428fcc57d060e168c41d8ed10f52096400582d49e27090c78951f7956612c28fac443218547ce05391f183de47be08c905295531c7455451ed8c26126a7aec509045a3d728f5c1bf23d308e40fa51e78cd21342320c64d0c8215628f2c3830bea1c527cac22d1f29478e1778d8ca3b3161c1e541c7838e47628e3c047238d47860be91df846a0692489c0bd1225477635b8559082213d28edc1c90d7e0d728ecc1c3005d475e1a081a8881b103427748578656215a7ecc1c91fb11ade35b86bb0ab1475624e8a4ca3a7127452151d18596035a8e7c36d06bd47367d5861890370ff440d850ca39702a47754b7d85422df2693cd270809472605480d487ff146c28b83fe892b184c28b85190929143628b85150a19471e054802e821f02948858d23021e44f2286c6c50a194716402849687fb146c28b85bd07f90ede28d8519076d0ffe04d83fea387074428744978a2e14640918496a3830ffc40dcef5103546fe02c83b8a37b187416a51bb8b7a100a822cf6b208a131229bc0b30a6d46e603691b89d770dcc3724e018032009c06a4d959d76099a61ece011c0a0f6c61e4c2d99d233cc1eb8d048dd730b46ca86eaa373164c1e74c2d986630ac1eb8c2ca0e719c426b4d55869e41ca6a6cd551a8e10846a64a5f946a0ecc52f462b8c56189c38a461f8c42187c38a51b784560dac05e81dca36b1ad41b04f81829a057c7b14b7381d23e025b8cb7316e2089a343d1530de61a1a8d9c6670cca15628d8c33b1f853df60b58f7ca0eb08bc83a51ad8b5246b28d7c7232059104e209845ca35b16bc06d51ab8e4a1b728d4c71f205a)))) (q (q (q (ReplayFast.packedGroup 6 0x224c06cc2ad0599033606c8019004e033406886cd1126092c3bc827d1962226c05e888881b3036423d80cd0da60abc46b889310da09f4165835890db226428488ac81b30334366824b01b245ca1acc6cd11ae092c6ff85d7119d03361ac824b0d9a224c3bc827d055a45cc06682cd08ea118c306844321d237f46fa8df707ae22c21acc8930ef209f4366824b22e637fc1ac8e008ef30abc45446d3855e22a43668893049609f46fd43598496235c2ed8c870bae0334186c2cb11c10abe126824b06b206bc0de8cff0f3a1b3446b889306fa009c1248019118e229444d85170a060abc44480d11c1202f43bc8ca1061632f2157c24d04960d640de889b11ae1e7446385030a2e33fc452835b0d4a1b3412488a10d9a235c12582af1bfe175c16588ce855f224c36688d706fa093415782cb119e1c6c2eb86d31c360c3443646cd91ae0934125836b201a1b3444d50398d4a1aa435590f8861b0c3441a4f99849a092419c885a99ff0934124824b06b60d643818f989143370c6ac82971ba1224e44988cb11420b1c67f502382fa01fa7bfc7230bc63dfc854500f87421112801c59704f13ede32b8eba99ff33fc4508fb7111222fc119824b1ed620ac3ac8c15016e42a267fc8a10592233a57ec335063d22e60b181f2912722e423d88a1117211e457e9191111233fc4678fb7117e178c449822f00ee39443ad8853100e40c446b4cff917211cc4584afd9172228457e90ab0422467438590cc95fb33fc00c802701a20934124824b0a62492437c86fd058a08641b0837515f933fe23c847300420064872908520060bd41798cff1ff208442ee919c99ff3edc874837519fe1e742ab802b0492092c25a84a71c8e1bec37e8fd309ad33fe126824b041a084467f8360a007400c00c802701a246241258afd95fa45ca806c8d706ce22a2801c24d04960d641ad821919ff1c148ce48b9914222e41648cfe9fa7087c1624cff858e15547db8027083238047e988cf200640c480680c119fd403644380c319ff17647db8cff118e0fe445f50038e521acc09a84ef09521b727e9c8cf0bb222240608cff11ae03047db871b117e178c0728fd31ff6226a7e9c5e301ca0fe478088c7045e3efc44986f90a613ede07a85f723393ed637e8f749ebf11e41664e0d8e36175c3674baf8e3643123ddc15d05fd1e760e48e0c8e6f0934125836f1ebd1b5e2f882c48dab08e40f946838dae1ba436a42cf87661fcc40484510de62eba0cbc65f02d21da43d78861032e1cdc341813b059d0d1e0db86ad068e0aa43ce87ba8b83006c3248703235a17027c7c35d06b23e362e58b2a947302a47e9497b947225ec2818a329f172a947a3d2351f853c4e2be85630b453b0e2c08f129d4708b411588fe9c1b093412586bf06c1382611588889b4b14243694d699afe35a47274c399872314265bc28d1829319622284888e571cac2da869a980309dc29d4a8f98022a3a3d9c7b30f092f561ee8e08970b16dc29d4b5f88fa0b3246cc72d1b4923561b68237019a3d120fdc6b506de07ea468c66b06491de60718779236d233606090a8824f049c03e48a38e3e228a3bbc16906561ddc5af48c984663fac0609040918b38346d882971d5523061b888bd8e4e403a45ac5e721dd22ae1b690649147167442b489d846a07c444bc217034d222e2db869e90f30d0c703487387663f8214cc299053e0a4c65b4299992a0a646b546098546362a2e1c0450ade108430485c290b719ac19047f59da200b2366c1bd06b1180682d91ae8aa7397c1eb8e668907064c6a0447185b20c8418f87032435112633591fe876b159c5ea439198b231942118c6e871b1c0c37c869c81a7046409a402d8b02451a014c7030dbd008e2f28f8c8037495c08c8f8f059a034c46c8023003600b4014838d241e222c923925708f2232405b88cd08c608cc4608391113a06d427e83b507270d8c8c44391816e222c06988d91f1e228c0148553051a3d1c91f827d11550e3692b841f21750776119810081a70e340ee88cd01a6227427d90c0871b0774466871d1f1e228c92b80b7071a0e44445438d871a034c44e80cd0bb622f21c6c1dd119a1c74069889d0906415446484fb071a1b342248874871b034c44e838d072618cc0b184b6889320b4293439181c60e3e11981ffa0fe14aa0eec1ff08f2234438d81dd1f1e228c92b847b016e222c2eb900c83bb034c44e81dd03ff22f4069889d114e23442ea9257016e034c44e9055119213fc7c788a307223a8c1fc88c108da11bc23388d1111622d438d90cb204649320eed191112e08bc23d888a81a7120c7c788a306fa034c8c188d510b61c641c78471119a07740ff88790f72400a0ffc51b0c0107760ee8229112e07fc462817d248507fe0ee81ff0fea460c46a871901a60e3c7c788a306fa120c42d8393072222ac7ec88c90a2e20dc4058471119a3e2c92841dd8fea120c1c9839111563f644648503036a460c46a871910b63e3c451837d01a60e3c28b88390f7e13a47db87fb10fa07743bd887308922312439c16724851fd60698471119a180623088c089070e441c986ab248911c6069838f2306235438c885b1f1e228c1be83910726145411685090a5620944168839219249121c7cf8f114617942f388d108c623020eecf8f1146038c074888b08ca2302069c48301a6) (ReplayFast.packedGroup 6 0x1bfc34d85630902107c28e851f11ae2e7c33f815d02c6247c4a584fd12a11f06399818f17be2c842b189410902107c5b68b79008a3d2c3e6878b15851cce4bf8b208c7f12cc56f8b648c230f7403045c384a209e225fcb2f05de2d4a091cb2f027e048c3f643998086218c3e0418f8a4212040c783a10a3e12fc5a7811f12820f5420f8b9115de010c1cc87cd0ece050413b88ca897f12fc240818f07420f5420f84ad156618445c88bed0ad60e5c3e488470c7e1b145f344bf8902063c1d08b21097e12c425982f10b8508964a082250446085410e8b70831f25041128223042a08745b8826d130a2ea459a818f16422f9c577804100b6090c1c389410a42147c2b4915d0f061e247688765005a0c1c5b28ab1178e048c58681410e6607340e888cb012e2d2c56847f58fea1e0a0c7c13b130a2ea4240841f1642293c5f6856d11ae063c5c84a5f9642293e2578481083e231c5c848cb844a088c10a821d119525064a08b20930b148429191d89283250413a8bde928325044bfc48108862f9c1518ad09283158c240841f11ae2e42471c5ad0ab1229620f88c689d713ac3088481083e2fb45c888a5164100368dd800d23d91c1e2b6916a831f2f9c37f87070dba2fb424083a10a3e148c3628aef0956238c52f88a91646063a471c4810a42147c532843d1151235e7a58fed107d234e2b080431de1232e5b88a9f03262bba463c83f0ade3fb47a548c381ca178c7ef48a58ad63db47a5418f914a063c58382a31185229656d8aaf15920a5c26e8ab68903147424088a513f5230e58a84dd1631229628f8481114a22fe8968964914b085410e8ac7114922a65db84dd178d2296240851f113f280427d89f8897f12fc5f382971691170e5908b9116ca2f1c2e18bb6913705ac85b4897911e261427d897e911f13f42848a4e911b046449c47ed83a62dfa275d1f70971120627584810a3a148c58887ec8903147c2918481082a2edc2138be69113004c4a0471195be2d62240c7110e0e13ac2e787ed090222245e0842117352226216842717111206027854312b612045bd47ed8fda2b6c2148bc08fdb10cc2138ac489d7147c2918f1b17ce10cc568444f8c923d5a21ac1b507f210d43f687f31022113c37884ea8f7b2a9c48e473785ea478a261c71b06d6175c6d243598cc6130a185c15d23ad0abe0218421073103ce07780f30295082e17282e706bd008644480cd004e0064010873706e603443de889301c60df4126824904960d6444d88a9017a09f41578ab5195a327c105830b02ce2bf445247bd8456226a3dcc72f0a61008601088d6855f224c13e80cd06c61e943de8213856a1bc47fe4021842600ac010802700321ee444482af08da483c0668363119640e42ed82332035221e05e90068f730abc23182128f4719a434e4771853a37022a4c2351f62055c44b4371893a134a109c8890a920dc410988cb113608cc4498771017a40243ac882b20e2235c45486b521f11e763b791b68ee308cc0668363112602f43b890088a9315241b88213019a0d8c4498887111a223c11681b304fa2aec3d287a3105a1ee47fe86e90a5d15261b8821311261524471889f04fa08ac05e8abb1fca40222a4c371117e224c13e923f017a226a1b8c213111215240668363112622fc46b8371115209f48c28abb07ee1e8c80087b9210e231a2a4c8930f3a232c28a871d117e40e445285e70a911e764658233019a0d8c44988bf118622a43ce88c7215a2d84412882b1e2a1d6455d829d2151230e5d788c311a52ebe44985e720721c7428a837d0cbe21f43d39156918709340b18555867e2eba2a4c89306fa09341248f111f32230c469865d1e663faa109c893055a3d7c7008555004e106444982ad0a920064166847d075e04d40158021004e0064907409d8436084c04e493f816e07ca2d7c06b127d16a62d785a90ab1413e281918e9e0b02fc78250418a0a14b2407cf7103e50e2e1c5880ea06b03cc017503386e606fc91e4813836a08b44094ac1808a2b0441f500d8a9e16242c3806f005d3f8e11692229f0b391c10790788b4f08bc03b85a59f0a454a299c5a70a6616922c5c58b23413bee77d8a929f9709b4162401b80364832320c01b0c813f2600d91c69f03006c8ee46b780361ada0e3c01b038d3dc600d90349ec7006c8d64f3f803646ca79ac01b1f01054e00d81529e4f006c7f141ab803606aa673c01b19cd098e00d82629e2f006c7e44e8f80363a3a781c01b21a917be00d85ee9e03006c8514eef80363dc20a5c01b02953b2600d8eee9d8f006c79f4b5780362d5a70dc01b209d382600d8f348bd3006c2f445918036164234bc01b0d2d37fe00d8f1681b7006c06d4dfb80363b226fbc01b1d8d060600d8180805f006c0174559803615626e9c01b0d16172c3204cff885610c46e94cbd852e0a8c64f4cb1990a0a746ab4c879b8a0a546554baf8ca20bfa436c22d10d9164e1b38bae80db01b42c94b458e3e2d125f9c6b30db903c60789094820b163c08248e18ac62cda0bfc17f23f9233e1b7917a9163029c6aa47ab87ca1eaa456c01b055a224c7b148a186f62fca44cc03b1f9521b638e903283b7140c0ed477998de0a5c62041b7836e3c9a066d18901991b4e06085d91e01065e5f7832b032e20a2366c7291e05036607c80d886b322a40d9889a855f)) (q (ReplayFast.packedGroup 6 0x7041ba50658526315282dd1611c21415632b89369aaf355c14d8d589be737cc1498e2ea09737141498dd0a08737dc0178075034d40e62e5828a92c33e3c4b0836712e5373602c80571b993b0e1c38ec2a043172c28f4ac59cd22b146da4c05980a309c1518c50a0370a7c66b500785420a8c6644e59854638ea5c1ce59170535be1518db2912f326414e8d6e8d170a245d7889686ff0dfc1a485230d160bfa72cc42b1cb1302e6058b91053a2e6a7fecc2f1fdb0a8c6084cb398de3ab46da91791d2532be8ba8caf053a32ca657cc89052e32ba7f2ce4f1aea35fa764c28b0512150c76444819a6221741bf858b10ba0d342404327830e19d416c83269fbf161433b4fd7803a2a327c7c36b06ca277a7b7c06f1ee1217614582890a9621727b6c9f306ce274236fc7270dbd3d7e4e589269e9724c45108f7d141d3cce49489ff1efa27da5f3c9290c732f9c31c4c3d867a0bfa5ddc0af1775187e30f8c3c9e3f00941444f1d8b9e1562788c0af051d3b862b886d910c530ce1b086b918653b76054845c9cfb304473e8cf29d9f0a0c1ba4ec9802a0eba74dc4211d413a3e16c83749cd719a48594e558152173a71fc70b0dfa1a7270dc675123d382e35c86bd0035380635983749ba7161c8394da582a200ba5fcc70317f1365671d8c5107b238fa5d6cbad112d360678f8eac9adb142489f4d318b9634c25fcc5cf0cdd12de87084b697ab1afc5fc49a783da2f524cec99d1fae269a5d7c01d175d359e00980d49a630d3c1454d2386c20dd267bcd050cfe3422672c01107a1302e6728c0b07ba33da690cc6f1a373a0c1ee8eac99cb339467683db181110d6280843499d70cf40a44ccda04219c42ac487190e228a265ac3c50b2932b63a2807c993f44e46084c6387b633ca5d4c9c117522882620c9ed00ee24c261fc23111cd127e3188131093e062261ec62b096d30ce35e855896a72d4c6374bed99d630425f3c32b137519be339866f0ab10e0e156889307060a041a68df7044d1ade63a8c43052e30ca0e3c6b7038e13d25efc28f17b315441724bd5927203540c487ec8b93172428f4bc78b9a3d0c32081e08d27154433b468d8d1a1a4c28f4bc19b6636641eb8da2976f30bc6d983dd1b312ebe0128188975b0d341134ba9865624c20a4c211043e05240d14b5196a2314a5cfcc0519960f646664ab380d62aca56ace2b1cce19fc735414395aa050a5cdce9b175a317c1eb8c62972330f45c88bd5187d2e461eb83d9188523ae06180c111d52e2605e896296ff341487e8ce896f323cc1b3890496e319fc2af91f896db165406d4b65814e3e3c14440a5814a03425acc7cf026921c64e3832b126d1386270887096a7064c6a94b51832634f25a4cc41032634c23c7c25100aa089c6fd878e966b086410881f4965f1c0c37c869a96432c844b14b29809e110c5bd463f9e7e18fa591c45d09152c861b589f29633110c4ad4b158fda0352588cf71044d0456095802e821304540848226961b2c3464d855d19312c362b185691a212c1e06d86dc960b37dc7704afd9a420bfa578c37f06de0d3c398871495df04841bbc30706ed2b7e0e88db095b7438417f49c3938624ca56bc8d1064a16142dc4ad18ada2cda564c613219d13ae32084ea917322e41ba4ab7956e2b2467c82951c152b2614b82a3196920ce2e4841c8a7f1adc27a400d8aca16f41c484dd0c2620cc29f87e5100a0032563c2a1158b0a7c6834ac3991236040e88d1a956f323c6d3829d1acd2ad66b68c97053a36ea4bcc50909f625e20e0c1c5038200ba559c4cf20952abe62983d91cbd03ae07590fe870339548384159870205ec1134153870605f411a81531dd2068c0458f70829305240ac88ac954f05743288302881b12742064a9fa0f21bec7234a658476297e0be81a6949f15bc7a54993915a0b124c2c2b9236101a60348065044d25fe2af8ece92bf15ac7b7495183c6089a4a0c0af044d16d632885b5067e1a7a48fc3351d1d045e08b870c91af19a435045afa2ca30ba008c0110b5d162e008858a919700446e948a98022410a44bc011220516fe00885be90df00448f2410f8022043a431c011233d054e00881528fdb0044885462b802218aa30fc0110c3d1f0600891a28f1f00446ca47338022348a075c01101d51c560088ad68d470044351471180221e3a386c0111d9104c600881308dff004470d431980220c6234bc0111e391a3e008886e8b1b00442c6468b80221a3a31fc0110d2d148e008868a8a43004476e4075802201d228fc0110e29089e00882268a3b0dcc32b915089d73cfc34e44bf9aee0c1c6ae4481802216bc1e742258b9a02cc21e84188447264c44b421da3623eaa10ac00b0279063e01b8b2882470094147401197b2048c52f8010824725040c78bdf160a1ccc2754011802212d456f894105fd0046112818f17be004457781231282120420f85210a46232c10a8b910c7e234c18387c31da200b45788ba8842b063c4a0870d044600441288325095225040c786ff0e1a1a845778123044a120410a821d0a3e110c21e81f315a222a40e889910656257a091c51d1642048c5278aee8247063c28e8bdf1642158c59b90d70f12047c3b28b51097e048a28ec18f17be2c842b18481083e1ccc28e813b12ee12dc46b87108a3b2bbc0c78bdf16421f04399870d1282) (ReplayFast.packedGroup 6 0x2572886c26d1e4529568868a54a03340644b25171a3fa45c44b94b239646123a8fec5010a1628728b8c4ff12d52c8e1f28b228aa7154c72d41eb9362407450641e583d6079434b4f21802e3c82432c09b10c9388e7398a931ba91dae32f81690ed51ffe01087ff1f91311e6238e1d07b2388a096c4b1025a129a537c9630a0227aa52aca550a0229ba096c12d09711d863b0807c8a07140c53a41978462065a8acc71f0c09306e01c8043183521b643689f2a1972a9468b90fa90db27b44368962a0a7421c865503593e627441b489628c5f178c8b841f98c5e12c20fbc0ef206905860fb816103f117be2f7848880531bec01444858912446c242486d90da274205ac0b50301333637d8ccca04306fc2784ccd8e061c2c66644a58bc61292387c7030e161c3c6664f2b83d22c521aacf2b18be10cc60441238b960d5409185be9f3f45644b24f6f94460dac4b648878466221a5cac721172a1c843404ec186ea0bb45ea4941815625020a4c14905893af606780cb1bed25d63f6905291d723ac4ba4e3d865626da5cdc3d119ca00740e541f79d8207dc75e8f6e9723313471e8e348dd72e6c5c882970dd5269e06b80d5003a269a5c4cb8911e91a6e227869a9e9301dc1198f4917d1311621f8a389847308c6224efb887e171477f4c5b8862316a76ec0a31db9394e38e88709c7b0f6471e43bb9df60eea57dcafb20421862722c0bd12bb257448e832b12e12abe1b588708ec71d8c5574e43934609f44e94e3195763e7c5f74df3a11a0d7c8c6436786ce27526f6cded1c6210b47214ded9c76394c2108e4491cb08cc11688e48a07140c5364deb9bda38ea6b0cdf31ac237aa8fcc60d04f141ce49b8367124938de83983028c87190c32985589c6338dc2138e30955f38ec71b843319951ef65578e5a8f671ef449b433386661ecc1274d838e5e0b2c5fb46c18b961b0266acd8319a90f2e8dc83caa3ef17dc2455173823245ca8f6cab308b947967558db10546340a8f1c58708b9232e12588ca9ef708447bd51dd8b0e3392142c2850589464e2fb8d5b01ea464a8ebc66f06490f2e79183cb1392163c19251b3a36204d22e8cdb516ba17445404ce9854633a282dc5f723650b4e09082d29acf0f4400e8d669f0f0c84559831e9d3b108c74e4df99f0e416c15082971bf1380e14b8e029f0f3e1c6da4a799d5a29e463751c7985e0f6c6d14c6398c630428d9c0f50589359e16583cb07a2118c6b344838b5e29ec2418c58a35b058c25c51a3887e035289cc283227135ce33783208ee332743b88d729ac30a6c1508d60a3430464594519f88860464247519d8bae255a80dc5c70b96148a803c04d0232058c3e84df39be636126bcd0071af2406c6c2518f83de174a49ec93b0bae24f2630cc6113f9460e09982e4a143195c25c50079af2401c9044f0b8606005c83947618ec204fa3e6d0a10c373c2c3bf43998bae1c6c827400b87321f34005861a9b4b05946d2517b8efe402e072900aa2eb029c882c2bd22093e1e6b5829b1b1514b67c3852ca2e7117c06b5165823232ba8a3d147100d45862eb8602a28f1bc4706444b817a112a717c017094d35e66648d79054638ba8a1c97113ba0da45144e6f8e72453a5a2c861168935be14f8d1099bf34146b78eac958f337c7374ac593e627b427d89ea8c132b143048ac6a27f011c13589928e03158c2be8700a27322b436b4b6d8bba2db2304c2a50c1144b66d6861d1aed3ad62b68eb4a25717dc89544e7836a139a887c6510971442e0f681e7044d2fe63858bf8826704bc09945eb8bd61652881c72d24211c5635a87149dcf06fc8d3468d8d1a19022e4ce511dce42822e2c5c50b911a362e585c70d1900f6022803c9ddb10bc2168eec9767114c5d98b6a9a9f340c0e78d4ea1fb405474050b78c8238fa747c3031d1e0bfa825c5cb1aaa42dc1474c7f807e412a01ec03d008231fa87cc7030df21a62877c36d047d43a638587050c6217ba86aca2710da276a7e5d1350076325208bc037049d042e0858116902713f4409410f8146043a447c507111d1ae62fb8fca8c5b0dac90b435b8d720d6a206c6bb081903c60bc80f086af18b41ab410580d60412048c08f01120244010802e80ab094402a505d8a324172432c24310c9043e00e810e9fff08d47ff4f019a923c0278ec2cb00423c72867c0ab015e1cca865ca010a122592862c7211451430618f8325049a19ba793cd491e4d390e2118e42826704cc113435b85c20d6a85dcc95085636a285bc355060142b62a885cb1fbe147a851c18109a93c762f48f1ca12b42546068423182d4256218842518d1421e282850712e542161ed8fe0999b333428f48bd86de22f2436c36910d941ce17f836f05c9419605884168dbf195c36f4aa784f6443a51ac341154d28560a6815f005d25f6176831e8b1b3dc4839405580aa16324bdc1e7021125e64bd897912fa13f451a435786ae04cc1724299853245ca4e3c9f3141a271c50a86d11361412e0218c78996b19c465a4dfd8c9246aa373c6e705421b9c14b8dfc988b311461a4d2383de348a6e1d04b1abd355e6ab82970542370a622d065188937ae6f58d79052e38ba643cc871abd41fe1ba82d906c132ee6b78d0498770a5c1518cba984730ec611829b185130ee14b82a11875348e1768d22958f32545638cdca0e7))) (q (q (ReplayFast.packedGroup 6 0xae413c44598c1a406c4658459057a160a10dc21704362eb2922d2450a3d328693382a305423282933cdd1053e32aa899cc3f226549960b182fea4c74234172509785da0c82210c42105020b643858705212d49862ac8ec7000d497e5d78940a4bb0944791525b843e26f458a80471f8949662588e190969333666684d090df084410f81a68e7f14244374421804a0054140899280db01b4552400191c2064c39f8000855f018c1f48094828f3cac0a38b3c8017108401a800b055d495e21f80d6a4a3114c1fa4e9d9d3a3aaa806c10103ba32420dcc21903724032902c021002e007c49c880ea1ab23dc4d189ff13fa43544944d4d9706356a6a1c25f058934fe30c920494ab353452a8d43084e34fa12ec25d05994936166924b857e09e234dc6dd0d361ac4357801aa40b2eec0f952038a6e118425e47c78f8e3bc28f6cf1b20ca07ca8e3c21f23d936fe8758dbea37701240d3518793f6030c4b651718236120288ec2331d89445e0af8052a223464c1664db9843206f46dc4a5b8596296a878ce470e5e122286fc95b21be3ffa7cdc82b040e3e6a0a1c6150242050a86ac0e30bca169a867c72d223542d61e58aea859f039472882cf0ea542b60ee875910563faa851c3eb151939666bd8ccb9cb2332a538cd5514e131ee16c828e98f331ec641829718f131fe01e8c7e865f1ed4197509988ca268a84ac2cb143d417686a896e9d6f195c5f947f78fee3ada80cce3514f635fa7edd0d11b7d1fde7ed87f71d053f8e76580fe9fb710bc2168d069f0b10b44634ef7893a3e1472387031fb51c562ac87150c313a4602e80f68af715ec8888e9087930f2426b4761806a1d82761d1712031065e390819698c32a0462c485d98c2176c42e4e799e8611121d3c3a700a533d62128dd69107304c68583db19e901ee03d8ef711051a162f286848b97172c1464d6382323052240c48105e6358a6a7ce792132353a73ccd3d19ba0744732448184ea120257ac6f315e937862138e789a63480c1d74c6394520dac4b84c2998523ac242ec5d9144d16f64228c208903046430485bd09020f9425c4481867e16f408c82c709020dbc42e8465182a3b2425c448198c616f408e8119058e043416587310902116460a8d31175a2acc28f448185961cc42408c1498c716f408e8119058e0434631485d90ba3052631c46f08fe30545d689c9099612d22decd63058e09a4173811901f232cc2de8a599976471c1518c62843b08745ea45bd97f632cc60a9167236229641518d5d1aee36dc6928da31b521854090809b0b7a3b0a52ccca7182245a464a4a57a40a29642eb8a568af715ec2c08de09fa732ac2be8d10801b090c0064b6d8dba3d5c5b64e139c2611127bcc57d04b1384e5f988330db9189e264858f0c4e19da6dccf11058932fe2c583d0913f425444f4ca3813646ea3b8c67f0ee130a66dc82971c252dc66518b71197d2f7e1528c288833176468640b1816210623cbca8f19160f7444b435385de30ca099c0af02660d4c5ef44d98e1e13621adc79706b53a6e2168e9a881f103c2224f2b8236438a774ca8f19160f6455b4ee1889e42ca769c44f230d2e0e55282c520b644725c0cb8317011636037858c9d6b37dc0a581a69beb225c54783db156d36fe552827897b30d245ec90128abf055c7ff455d8aba36f42b28dbe8abb158c2af855d1b811aee85a8f43051e1aec2774d638232182264cc43308523a821adc35b0ab130ee1528c98912f358c44b8c3b1ac537ce2f28fe29adb093c8ae8eb48a23074428848bf944216744f646b98a4a22fc28386b89923324411788fe9a9715348328ee8992710bc2168c9a992327844984c578e3a14ba461c8c3144530fe6b6911697670a5c6fa4a5ba35a45b423a80d70c11295621684231a95227e62f8c5708563022250c0250942428a447c89f0a0a223a4f0c233187d24365b9886b121926f606b804d1e55266e05180f6930702f44cd486f86d63de2339c67310dd201628a85190a36296a133c983100a296202ac05504cd04e609c820d034d265e35586a913c1235e11789289187285c27f89fa911f227c27c8a1c8447100c1118981132e13fc4c748059306266c2838a748fff433c0a546b992da13e44b540eb81d62222006c4270019184e4de8a0a8a731c6c461449ba1e21ffa201c88f14a90a163e78df2822f0fb45d940ed8ada045a018c72d11ad001e0768284800b03d435c4003806e00cc01c8c8d00e22fec64c83ef095e32742558c930c2600140188ed3075e10f46488c9709ba126c402841f0006001c64d800d0a721f9c2014115849a0452186c30d0041236e01082cb11b5127e10f849e978f092c5e34c7d8b8e42b23c7c6db1dc10926124878e932b0dec82e499187d6135a281c503132a266c27d899085bb0b7433783251d8e3f4a472c8e50a5d02d610b821f0169075666481d503a631f2882cba3043e4222716c25b132534de134905b059929c6882851e8a07140c28484fd14e1332669b8e2d03a23322923d21b0599491626782268dc31ca437048e584622392921c5970b8701c42e1523d84b60b32644cccb00c2322291ac9930599488e0ad89f6a437096c791497f8cfe25fa387c6fb0e1d485e0498ff4a4230fac22e503d846640f2907c66f04c54836190831f24131bec87a51ff8e16264a8fed13b017e) (ReplayFast.packedGroup 6 0x1caa3a8c17d046a2c448dd8f0e8e7b08bc05e81b306ca03fc0c981d68023004454647078e363f3a371c5d71f1116e66508c848a2329e41519114875300841668ec716110b0616082cc801b195c00641238e521b8a006d249075211ec01090310e521b0c006847908e6110c3728b07059a097c5b682af0245050e722913a8247097c091857904f20b9c0a1426398f20a741518d1882870ab4292841f04c6258c1218bfb02862fec2dc85110e0e015c12b8ed10f061c564288d6c8e0f37940e88caa8b732b7c64a4511a2ba0a8c3c388471a121c1c660426397f6090c13181438a22050c7f68a9517f9050e2dc855d186e050c61245b9854615a460c8143180514465fd8edf18ee30d4624856d0285098e5fd82631d56341c0e8851110421d9c3a8813f00ee2262131c263192a45743c187871da2211c1c38d130e0e33121c3ca81194d098e151855d1b6e36c46bb81d10285090e6a98c8105463492091c2f304f1003623c872908e60ea423d8021001a16ac583400d8e52118487a83a90b72162439485f30a8a480423d80212062003459e8715009e48d2006c3a90b72162439488630d661ad42f9847b001a3d0c4198015004a48d204bcd43059900361d4826308f61b9413b85b90b0e16242bc872910c61acc38185450b2e40c413a82cd055a391c6e982111a8629c40918097004a129c7f2913b12ba02f4121800d182d090e0018ca5194e090c12b87951da21e0c5ff83870e7a34040928cc097ff323c0768cfa84c70ea439486dd1eae1ac4131872921e900365ff8c0d1826303c0068c189dbf308476f8c169a8717d46a15163859a0cd488246778cee147a566cacd230511665668458a2a32b3492241ab959a06aa89bcacd24bd079656681e492832b344a0510b959a496a666cacd199929c65668a708e2b2b3438a4cbf959a32fa099cacd02651a36566868c9a972b346a5468b959a1a2a4d3cacd134d1ffe56687fe9df72b3477d4b9b959a2e6a58acacd1629048e566812291972b3446550b7959a442a2e2cacd0b8931f65668c7c92f72b344bd478f959a1e3a672cacd19c918fe566863e80d32b3403440eb959a03aa084cacd0211004656680108b172b342c548a9959a22a22dfcacd0b7d218e56688628fdb2b343f6462b959a18aa3e0cacd0f811cce566873282632b3409846ff959a1bfa34bcacd0d2d1a3e566868e9bff2b346ff4523959a148a03acacd00e9147e566851e844f2b341134ff7880e356a7b0d079093a45f2743c119215e2b921b3c367141939e67438a7b1b7528d630c8e788e5708bc7fb433b946a3d84177866b232e0cec795872b247917c62f890b69ffb3ff46374af5a2aa167457a508b93fe23dc42b89baa0a308ac4948f2b11ed411e5669170a0873dd42454e71959a25048214b11959a08d45884e09959a06a404590429b8308ec7044777845e1dda6c9c23b034d345687d8d171ec90d4e1a983749317013c5bd49139226262a240cacd0901338e3289150993b32746718d93054639c2671c29f054a370264ecc9d1a2a0a8467141a3810a068a81ed22b1afd4086042808b038117b62f691f69fdf0cfc48146138c2624aa0c7c569031d2d7e23f8b5e99933324845891c9fa30214045802e9f3715848284f73823609e214dc29b05420a4c69a429b9a560a6c68c4bb39766458a792c48b0742123276fc1d118e53a7e2a8841a897b111422f84bc80f70f6c02c807a97673b7c1508bb29d0b08c46b24d4d900e175c38d8f2497bf2ff45ef8c3499232aec90c82a8856f179415b4c7f9c320c0a614ce9f0856108c2138e851a1604645948c28804f009c930421b8432086a5abc561226d28f607a8d4c937b2b344de44a1802e1282091c6f90245042e566810a821f2b34087470d959a1c322e5c5cb1fa128de3948bf2855f012c1574a318e16471a4bac671079125461ca8c7e882703bc209493b93c23242003c5f1000d242e02680d10e2307a45668950893f14946c78f2b20790886110849e82c303340b042dd849a0b721bfc34f06fd1c26566897482471c140914699837e236c7f98ff1080e11842318a3d0e061be438287092042080451b871d08ca124424e8d3b121628c422e823307621a6411a904712751a66518849111b63fbc8ee82270e222d5c065893b03e6056c2568699147534ee1088fef03ed1bde1bd87190cbe1bda669cf9b1ee5238e2d988e2947f1c7c38d8a3e999308a411588e683ab160c16641cf83aa332466981cf1a7540364f8872113d93f9e1198fe72019468e4fe871b140143a679c916f0b9d423e17f923921c121a619a82fe89b70f6454984db10d1406e77e8f809d23110c06a80d71dba3dd42434b83808e472230fc219042207ca04ec09d0c3d019e552905b00ce2e0a6fbce8718e60f6474c4b7b8152468a54dd0e908b922767b28320901f17cc8f185b88307060c18f408d8c323c440f84087846a3cac010808d010e203a34ac69502ae0db41a083028d2b22740ab82351e56008434a81a70352423c0238ebd16f6382c8d2489d82ae0d0c0d4808b046a055c1a181a70d3e3ce48d2889d1536199c79580211bee0a1c320489d82ae0d0c0d4808b02ae08d41a181a703523ce410f91a51d222274795838305993a467958021008e3af45bd48c3911e230a0d5cf2b00421bfc0d54bad9e563dec0558e908b07)) (q (ReplayFast.packedGroup 6 0x27c5ee4209877a2e3a101c3bd171e06b4101843f04121f4c3f2827197ca0ff45da42098b2e0ee41df827084072f9413b8597077a2e3c1ff81250ace08242168203072e1f0c77983f3076d08261ff8125041215941ce87c31de60ee45504209829e12b45e44203835a02dc37a851b040608243778515145a28ac236846f145e241c7ee860687ff0ef45c783d915390ef60a7812509522f12092c1ad029e12440928575095e110c58c8aed15ce0f5424c8a9c824b2e3c1de8497024a053c57682f116c50ef64008ee307720efc54f8271953a2ccc1388bdc835b0ef457681ad07fe15ac1de81ad07fe151c2698461159e146c28c8495130d0ffe0d68be507fe2b3c90184950a1a2b3c43d87c9103e10c428b85150a1e1f9a1ffcacf084a10241ff8ef50f860ef42868a4f0c3a2b82204c425077a143456785170a2a2ee457481d10a1e207c3e48a4f162506b628b8515035a10244c7851b14ba2b3c2178465017a2452217c5170a2a06b42868acf0f5629320d6c4090a2a06b421784ef09b21f1c4c044ef859614543e3890e89b302f4567442f835a0b2c2048acf0a3614542318912835b14341ca81ad09de206a0d6c51b0a2a1f1c52285150f8e2944204898109b2300c54181ad085d136628a87c7081226042088453085e426c28c85151492237c0a78c030ca61f8c10b84d889df101c222442f877a2b3c57b81d117e1102621784d308ca0084231845f083e0ef42868395029e145c37785151312111422b8453080e1f542048a3314d6245426b807f15d61c3c53689cd0ae2167442b8bf51042251a269c7c70b4d10be28b85150a36297440283bd0a1a0e5424e84b2877b134c21783bd029e146428a84ad084a13bc2788703042e41e48148a4889a710bc1de814f0a2e14542129029149910be1de8425085e11842d3442f877a109428d8519085e15ac3ec8a40885f0ef4212851b0a2e290c0a783bd205110962868acf084a10bc5dc43bd8f8e04ec0a786330a2e080c3778515095a1f8468b880313ae114c8f3925309a2134c381821709e6273453683bd128d275e3e3814f095a1f84401881b8a36145450348038a36145c6078453140a15ae77b86fb0ad51f8628c87d513ee1f6628d851908c2280a3eac5170a3214544028a49080e298a3e3c50d159e1eae218842f17e118765928bcd162514362868acf0c3a10f42d38bd708662f9230ec50d029e12bc567861d10060a8c5708bcd164918760a784af17e22bdc5e68bbe8ad71be47b04547837e1b52286ca5f159d126628687d5238a2f1224ac1d117ad049630e81250931027e1eb8547013d053e24a8acf029e110c5f5856b17ca2f5c3e38bb50f56472c54e47ab829e1eac5d3851b14fa1f643c58b5d163d15ae0a78ed917b9143628d8519237d053e2b5814f00722fac2868bd68ad72fac5cc8b930f8e2e1c24a8abf0fc212e462281ef0ad5053e3f0849517d6053c55f8b9917262a443e389d7170d1f1e213881a873f017c02e8710829f1f1c3f0802114962fc45508a8515e62c94022839f177202a462281e303d2053c37f4a8597e21f84021839f13ae2ee2525cb1f17d60114286c50d17c91f1e24a87c7008a2ab23f0c7e102321254542481d907a2d5a3f0c4950fc220722b5cb7d161514362b5850c8fc300e43f0481d82322afa3f0c1190f8f2fac2b5849515b22b4c286c42d0f8e14322b2c03900862a1a1cfc3fd0fc20e7a24dc1110935125624a8beb17ca00fc2b284311de21f2440f8a988fcf0a745a6449597ca1f9c52f8495087a200a24acbe50fce12544018bd717ca2fac28c86c508660a8c14e8aff0a6e292c51b8c0290070a8c589449597ca2fac5e284951006207454cca9917fd303e269920909a1292e24e8a4a8fcf2fac3f38be49807145c28c851523aa29223f3c42b0a3610043f3881f0a1a2ffe1518b24877f146c28c83be979b026c28d8517085247045ff4a998866143252fcb9905462c2a1f9c5190a2a0fcc235846908ce297c24e8a4887e7146c28b851923a629021dbc3d5076e0ee45e683f315312a1608d8a8497ff145c28a842923852c462328a0a8a8f151c1db4adf8e5a1e8a54fc3d7076d2a5635f8fbe94bf1bd428b820304121bbc28a8a4d122a1b4c5354117887e045a42fc03f0ace217a1dcc51b0a3201641ec83b887fb108c1fe49d7808e2dea089c04702262dea18ec31d062e47e244cce9b1bc23a0a431ce9d1cfd13a63f9881108a21bc427445a78dea218c2d389fc90c714544fd851913ee145c4fc872f1ded169e28d89f50a2a27ec28c89f708ce279428b89f90412275c47b88631252169c44c89fe93af146c4fa851508de27ea44cc72d1ded218e28b89f90a3227dc28a89fb047605f454f48478d56275a349ceff0a963bfc3498efa848f19fc1238850834f055c0d3809321b90a4e15082931e11208679580210116021458841a7904209cc0d348339e56008422d8063162120868c88235104220cc0ab91e11e62437c2a08ce49067055c7959191046a391c37c90f11042114c7df91e1240a2d3a410d191046a3cac8788e470dfa055c0d491df1f8a3ffc920845d16f6013c3b3c2f5097101f68af807c834f46447958021046a3dd40ab8a5f0a921be437e81a9034e011c0bc81771d6a3f247df8b4f07e243c46988edc833301dc117882910561da43ac8199040e) (ReplayFast.packedGroup 6 0x42fc0be847f15d611cc23e856b08ce0f540e782f5092e2f9c35d896501ae2b0c0308cca8d772bac23990ab217e05f4233856b0bde11f423f84a9095a391c38b81cf05ea235c24bc17d0d76270c30983a923da053a1d4c5e32276039466486d2839f19647238717215612b425490bf02fa087c10b847f15d619b4239847d0ad6119c0fa8cc9039e0ea41fa891304ea1aea1d4c1f51992251c24b81350ec61f3c1d449478e2e244e4e1913b0c2603942f186d2892f3c6c1398dec839f12b485f821703ea42ac0be847f15d611cc5f38965092e035c13981ce892f11cc7238717215617bc25690bf042e07d44b2856b02fa2bac49489ff08fa27f423389f50bc611fc66484a907ea244c48a88f7140227e44dd80e5132e06d424b4915a0220a0c1664913819a243e32388e2921711fc239896501ae353a250c65121c6128423384731c8e1bec23e85ef024a135c46bc8cb1311128623384730ad647b43d180211c8e1bec25086fd0df2191c32c90e308fa17bc85c84cb078e0f142ac85cf128200bc88b88cb816e27f447b8a0113ea235c29c47a395ba303a35dc7631e3637b22f7cff9041e3d5423f80210e52195c5838f5713223d021bfc54b0a860fea00cc23502ae42f200bc60d0d760dfc39683ef0ae609d41d780190b5613ac2a885ef04da005a2f7c3ef0ae60ebc00c84550bdd005e1f786bb06fe1cb42d588cb090a1aec1bf872d07de15cc1d782751c321e8c00c84eb0aa2005c85584b5041a3e0425348cb87de1aec2d5837f0e5a232c88d890b09090dfe1f7848f058e1aec1f7848f07de15cc2d5845504ea386476c865105fe0e34487905f06fe173460a437f8ae6194463f8e1906fe3b242e7490f8ca2496235dc6bb07de15cc16392011db20ebc00a8cb68d770fbc2b983af04ea00541fd858724023864244890f1662194c6ad9239083612a435d490f87de12242b983fb0b12242e82d8b30920f43544f2426384c631e469582951a69237e4a98a3b00ee24621e7cf5706e904266148eb081df25ec0f68b1481d730840e98c7281ab2f440758109079e035406b80ef216d236605986bb0a6d22862408278913b1f944ae89c31be62ea2402d19b13551c3e166826d0dad032640289dc8147032405380a3012d0dfe17f837f0e1e12d244ccb3d0fa2264a43ec34b06e921de20f8b5890c70dec1bc89b690af13542688185214520e665e8c86906f20dc66883f1020e2c6241bc0b71fc920d608c80a490430ae4166481f8152206e2218287809e1cea01fc03f007201145fe41c592c2071460f8559050e40421e9cd8d07a6163c44e48059c7a24922f4c2cb0042191c32c85e890071c748624801965e37f2288c511193d1fae1458c148d370fc434d47e784c2060a28ec3290a391f9687389ae8fc3197c2694213836609f410942cf82d608bc03b82ce8fb7382c79c47d986863cac244809311b221e42db888b1ed212bc08283f48f8f0ec46ad4713887a11721efc3b30fb60f7a22ac27508aa194471f4455858e09b408c82cb0e163cac9008713223e115423287c68fab35944fe47c7826a182460a8fe517ce404c19045219fc63faa1a8cbcf0082291a0e5d0b7167a08fc11387ed06a238040e544b1896218ac096406580ca266a07bc60d0a75031e165847501ae0b241f282cb0f8611d444487c708d21f5407b80c7216e1eac3f040c787ca11d4234860f0faa1f6416580211bf2436c59580c70a411f66165888907a6152c91d8df88fab1f0c23a87d9078a1f543f0c335059624e4444833d03111f661f282cb08ea22243e3846907a61eac3eac0a701461f523e1c46908ea0fb48fc8f650f86028c05391d10592345426587d5a16e37e23e1c4750596035c23483e507da47e47b283eb1ece0b2c305860f0592345407b84c9099642dc3e1851e8f8f11a423a83ed059601343e391f901aa0b2c06b8f6503d21fb426582c91a291f1e1f287c68fa7029c6fc47c785ee296a3e1cf8d1bf11eae26584b28f17305c5fe82a1180d1df61b691448ef7017422e477796ee0edc837805d12150ee60ab83b88e830674738470f8b9e417a37bc037183916fe17f836d0b7d1bd65bb8047227a2f6c41786968ddf3dc4454469b87de09e2339c0a720f5194e0028f431ab518766fb8e788b4f355c6e1459f885210cc63445658ce6009a28dc2bb051114664108f4c8a2f038c7f344cf9e560b32063c4c9099e0f1c2598a15018e26f228ac2ad11263b1a287cf4f24822cd4410409f813e1dda286c09f0ded13be04f8f0689b3027c81744d3813e3be224cc09f2439125e04f88a0892b027c8644459813e1df2217c09f106d109604f87408813027c3bd43ff813e21f21fec09f10710fce04f8834877f0dcc18143bd8e4a1a6a1dcc989046a06940f9821910410ede02f906e872f027c0ba837b10522094405874110ee0d62138cea3171227cc47a9071110e209c1029048841327b44b1850913e5053e44c8862822f42dc1ba409f97ca027c08b8587029e082422c8b1f052e2d1a104c09f0412045a0d6c57107f5027e04f8ba6822f0e5c08b8bdd0c222c7a08bca9d072e2c7c08b87eb0f1620fa08bc1ad013e2e9c08b8270872f053c5c78575013e06b45d38203171d045e05481168413053c306812484070f9458c41258ae2161c2cf409f813e04940a78bc5095a2bb204fc2090406))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c2eb871b09b22d542f189ab140e03d41138ebd091d0d561aa87a28fbf122c246844307e91ce62be87391f351f0e2459181091d1e8e6098c5b18e51e76421813e88af2ad422b8297054632e23c6c23312051e2e22984448b8b15447ef85c48ef72eac083474591ba3c0239fc7e5175244ec729851687c701dc39587df07c51cde6788b7119d914660638d6683470cf428c415582aa21e20bcc1790345153e79587368373085c0dc439f802a0e7a01dc951007509962a782648a3702ac28d46f7808a1bda114c22920a1086e106821a826708640994221841e0882046cd3f01191cde108910a837306ec0dc435b819a0d6a116c22d0e7d04ce10681328d1b092c346471384961ffa383c2d9063d1b8e7f58ecb22391b4e06080c311d91aee4439071040a1e744134693817a3e747c190a88cef1414894445b8e3a43da1f4c36b045a14242eb86e30de248ca0e5c2a12079035606a81cb059217e44fd82cb13fe24a44d188f70e422fbc0718517105602dc3ac830d0e5611a44f2430d982a09ec18643b793f60c364ff892913ea38c44d140d581aa0b2c186804f01ae182c30792171d210c3688082c9182a46c40e580d50bf60c3430583b7090d072e165872f17ee14c460a860d08fa27940e582c901aa0b2c764836d12ca23dc05e83e90a862b9c64f43e9851a2ddc64f41cb859217e46bc829917ce072c23e8ec883973e4c16c84af05f5035616582c901aa0fa487d860b0c1e0f948dc8aa5219601b4236845b030e19d425484ab0a3e0b641818ec9039630521f4c26b03520f9425590ca81ab183416482cb04f2012c157806307d20ebc0ae8d310a82150c2ba8303187a05f406a90131829188e5478caf0326098a2fcc0170a751686053910889db1e2c5ef82a3053e31521cfc025014e264a03ecdd71cee317c549874500f906ae2ea8706828f032c582823503c6051c0d54075808e19cc5a0839f00e90ade2f287530eb63c5442982b70c0e094480144579a1a0a5470a42658a82152c1328d7286471c0c1768322878f406c5a743b7878e117201fc03f0f1a30ac0198c8c863b09cc600421384ee1a7a0fbc19b076d06b689a80411f9500f6010848d03ee123a01dc03d191a00ec68f41599e2a1edc109409d813a02a408c843f16de123c24492571672262c2a68939111242bc0d38457216e123c244845308ae12e40d68bf502b248f419a827882b33d7c0c4856b24062c24083409d81520b2c59c898b0a9a10fc5b7860f24ae360c49c8889090e115c85b809d096605640c4849d099a3bea0acc4b3030e0c745a784ed0a3d027621f848708ae07b40f385b516de47840ac86930966027427686768a9b2ce4010907b008e1bd41398b04895b30e408c8b29095a231c62544ad9896313c2168c5080270074009882f02222f6c34b439b87ba00e42b387951da21f2c41d839b0bb216820ccc199205912860678052810709cc1f880830942012c25690e48107128425680830eee1822256c0cd033602140a587ff021e0a62250c4a100960fc41d78575060512862218277060612a469e8e691b16398c6a79167203d04568fe863880eb03347a880a703c607a408a802f16ca0aec03a449795922b42211cac7084635bc6de4423854230ea20bc0630ef5102e246848f081611720fbc1f70e250f1e079886e878b06d405e8458874f127c751896c820f041c6268d871fca3bac22183c4820f3f9408383a716320f1671a8e4f1afe3e1472543a7874e39341e28e351c9e34a41ea9018878b0f1400b43a79c9e490c6e48107074e0f1c7f28b191c6a35a44c28e41084640621e3c3a7020e0f7471a8b191fc90e9e7278597074e01c49218dc91afe0f1c1fa8d75165235a21e3cd7f074e393c1518cd10f8620846b443c588863f921d4c43d002d0e9e08c8fe486bb12347fb848e83e310f41fa41db8b6e440a0e7cf19047247ac78d81f0815b42ac0e783e508e60fb4056835d074e076c25690bd1a7a295417a873717ce34e20edc7a305ee119c2f7847d08e611fc0568d170f46391c38b86fb1e6e0ea41d3835d039e0f94319856b1bda0f14664896513f2076c50043c582c61e8a1d4cbe702c60ea21d3c47f039e11cc23e856b08ce352c8c690651c2e3c6c2a69151044e1c5c0c384cb0f46058c17c82f71af20ea45f3435d839e11cc2b5846702760d74832854d044e132c3d1435d86ba0e9c0e783e5029d0e9e233847d08e611fc0e783ed027642f42f788ca86bb073c1f6813b217a02b41f28473026a0d741d382f51b150e9e09d85af12510d7609d83a7039e0f941ea835d20310e9e0e783ed08e642f45f38737228a242a1aec1cf015a0f941ea82f500c2396a0e0c0451835010e0218041177902b60568363039e0fb423f8021078a0f1c23985ef06ba035c32c864705d60bdc2ac83a703810d760e783ed08fe0f94239856b08ce058c8f6814f094102b623f847d248e0d8c0e7847f00420f1c0568f750df60d7410b81bb037a135450a90e105f50d761b18abc815b0d8c2f780ad095a0bc472386fb0df2135410b835d12c102b61b181cf08fe00841e2847308fa15ac23387a30c46132c72386f90dfa196417d905f21c202b448a865905f615642fc85ce8753270c1d48612815b208c83284171c2e02b411341c192c207141ad8881038248a20e7cc0f1c8e1c5c85584ad0952) (ReplayFast.packedGroup 6 0x476c1ad90070fee12f45f3408d91da09d4328826d020e002c0668053011a191c23888e3031e2abc4ae418f8d7a4514846811905062cc2046c57104ea002c066860d04da014c1f782fb096604dc8708f23156225848a2924123d606fc08c91d70a961d341e3848a80a7002c0298ed90c11014e13a81070ca2183400588ed04ee04940298f5f0f7a2f3c15082d680a7014c13a86510c1a15c41fd8579001609dc092826d15ae4904182865708e2023481a818e811b0d445e782d722ba1e0c7688c6b1f0a316483b8dd480a7195c2578275020e1944306857106fe002c06688ed04ee049413682f102c635cc7af895d155e1ef2005c6510c1a15c413688ed04ea18cc2cb82ef0016014c905837f07f617cc3c78d730b0a1cc428f86a506c6041c5d489c310e23d744ae836d0619014e00586510c1a09b447682750b2e0fbc0298f23020e0d4c20f847701190d4e32882750c1a09b40298f2311da041c00583ef024a2f9c3fb811901ae122c598836d23250c3649c80c8811b2ea44e1913b17ce1c8c22f861301ca3dfc7d2888080a7014c20f83ef00161834046848b023206e643b8c14811b014c48985ad001623b423580211276002c47682770c1a023450f893105f217645a9408d8ca20bbc1b1860d024a09b413a86330b2e02345128d650bca1bc44d78677000a194c51482830c8502365ca865b0cba197c19089be80a7002c306865111da18cc2cb805308d6117c49d89fb0faa1bcc5ca89fe80a7165c47686510c1a002c48983ef07aa09dc13a8053058e046423b830d13f5014e319893b00a61ab417c848280a724ec029884d10a621844168f6b141e288432e90810d01014e49d80530bc61a746b28a2080a7281c50591a911f1002e17c88ed04da09d40058f23011a06e41f7847f08e6119c06b8053125204d43e78c14837309d42b886510c1a09b40058f2311da09dc092920b06fe1e3c66684a9020e3d7c4e182d7022b175c438408d8ae21944306826d0016049411c811524160dfc1fd85f3199a374c1b684a9043e02340dc9194822b08e4056405391da09dc328827517da0454083400b8ca2002c1f7860d0f1e005c1d584a904ea09b4177920d08f6482c1d48ed911da09dc092807d0daa13c4421805320aa239c4998399125d014e47682770ca209d45f681431225002e328857105de23b413b860d024a09b413a800b06da0dbc1a9920b06fe35cc1f182c7023a0464086805300fa089c5d78cb687c719442b882750c1a482c13682ef06fe35cc4768277024a165c2538bcf05ae2e445238c470ad2050c09090d717da0f8c23080d687c744ec244841f118e184c07283e2894f23b43288f5f12250d4e1b7836d0ca209dc306812504da11fc23980211662035c029807d06a60a0c487407d842e08642c6400b8ca215c4177860d04da09d40dc80211662002c3c786db0db21914471920d18fa171428a85ce80170dd411c85710ca21834136812503722cc4329802105de23b413a85970c8e3dd428a920d09661c5c37c800b0b5a11cc4719205094e3efc1fb8f530e1e037448986131102270a005c6510c1a09b40928b310ca60ab4476827704ea0dfc244882f1b72107c0f9843f0016231c70182d71c762d4c03e400b8b5e2f3c49e800a837309dc30686510ae2046423f805307f61e3c1ba81b90da90d4e2b885ad06a51ab64a78953128a19745ca418f98a61ab46c5818f1b9d1ace359906292f71c8c2f286071f5e35924a8c1190531251e49b83e9123924e68b086ab122b212c42c8e0c922709d408347b38232333a317c7b3223218bc742912e921703d4908452386fe1ac429148ed84ea09dc8bb418f9b9a063c5608e5c91af37e45958608919730ac1508c5e86d30da4438429b853634f244ec6130a7221c234ec5e30d39221e07288818bc63c347dd40438086347a374c0e51fcd1a3e813868e8d3b1c7c30344ad984e12b4602401f803e2e6a330cf570d39193e2d8864e83ff1c7428281fe8c7b1ba437886068b83018c65f43e78ae60f9c31e44c5a3261232138c6610b021312059c5c11bf902ae05580b308b90826590820913da09c44b14673a1d63cbc672461d822219ca005c61d00fa367c6d58c35001634aa03eca7b0dee01f2421c95d020d20be51a84889047035c44481a72279208621f845c8d77142435d47ff834e24a23d1c5e30e4641b23b5cafd0605067e0cf823e8ddf182430c8df8812b025420b848c8d5b2d447154695859626b2331c6571ead144e79582cb113a2f9a25bc50b1e090efe13a910c86570cac3b5434782c622aa16dd19d12a506ae24a8848828f08ac05f81aa81430d84050409d9e5600840d383b9068e011c19e809d05b612a40a389fb06772e0c0a742db813a0d1c1dc833d0126011c0ab8f2b0042051c86184b2813b0cf41a380850772011c0ab8f2b00420bfc181836d013a032c01782db08860cea04ec347034e09dc19e8157013a28841df8a2313f6176c3bd434782ae437219dc2ef096d06de01086ee813b02740ab83430a1d02760ab88790b6a3cac0d388ff143e0d8c34a89d90f46285c3568379077202dc0ab82350a260dcc507833b1446175c0db89c10e360d1c4d5866304f613642f18a0701ea28f46a1809c8f47069c34a89d906f20ee47958157046a00840df85132066283c51186ab02aa0cec4e086630b6a)) (q (ReplayFast.packedGroup 6 0x32668482a31b6d026e84a85d7144501ee036844308ca00fc79582cb0fca184c4e18ba90bca03a4391860710923c5415a807984f6305202cc2c70056003c0368465007e3cac16580590fca184c4e18ba901d2175c3918871175214748c4836f1b1e25741b180c90a5e056441240598236003c036844308ca11dc07c869f095e09e433c91b917f63ff40ca916700f632ea015c06d08ee058404d8597023619e423283cb060a003c22180f91ffa000c015819500b201e43a487b50661065667982a31b4500ae0368443087a11dc04d866b1a9205842b98455005623742d583ab038e00fc0ca8ac523c906560368443023611dc23290b5013619ac6a481610b2e15cc22a802b058e3ff40ca82cb03a2450429788250fe601b423282cb03e626b45048873142107ce007806d08ca07cc2f18e8483e7175c50641d180da11dc23290b502c2165c1638395007e0b2c0f98a071356283c2f181d083e726d45308a670bce074607483de82c314ec04dc06d08ee110c165809b0ae6482c1bf835b058e35cc16c87ea8137046c036847708ca0f2c85a800f08860b1c04d81610a3a29640c7c5d713e50586036847708ca0f2c85a82c701363cac01f800f1b1e05844f689a11ed6175c4128f1513ce455c5b9825113e614f44e84161823601b423b84650796110c288409b801e01b4221846508ee046c1658695031e327c14e8a09007e3cac1658abb0f4a20b43fd8fe110e6250c5348bef14cd003e036809b001e0ca42328477023603e413c91b919650436490893716aa249205acf2b059648dc5138b61143101f651189ab16aa2762015c5ab077a148c31f400f80da110c23b803f05960b1c007837f06a6341c6da82951c22235c578828a801f002c04d8329001e0ef4392844f0056155c7cc90d31c6d003e03e806d04da002c232859701360ca401f8f2b0596003c42d8e8f05b20bb43178e68801f3cac036843d0886026c1948477016a002c23291d9182a0b1c136811d0d1644dc91c828d095616ec7578e931d42341c7558db51bc63a9c2b68581001d01f6005809b065201f4126926480fb046c036844308ee119405a91d9023a09b40b0809b0a3a0eac03e8163234d02d62b9806d08ee115404d8329087a11941368f23001602d42d5866920d20e34255908f0b9e417c17f40b5823a043404d8329023601b423b8465088609b479182c70756165c21e8f2b0596482c1f387e50c26270c30188491e2a2aec8ab827b0192254405a836f00fa089a062c44310ae01fc255821703e5026e036844306d212bc0838d071d56026c0e88d52813701b413a8ead083e110c68380f91b6a10f4750809b095e046c5fd80c50e9e1e2442843898902041a11ec805140d02c62158c6680db005c058823d00da411c81e406d8162005c08d823d071201b415181191a0901b6058811b047a01b41df8c7080db01b41f280b1047a03e48bc8e95077f19fc1b4438989021dea11ec06d0162005c1f2823d06d3411c083423d82360b2c07c83290d3e32cc4ff85d9144902c632b80b081a73cac49840b180da0f9400b811b059603e442e8cb280db01b408d848121860fea036c0b1002e046c08c82c704f20b2c60a8ec90c120d244f2836f00da217453c40b1802e02c490980b1020e147408c82c7007e198c2898c1515463b22058c0170236046413c82cb182a47944c28c9910ba341a01fc23d08f6034c058803f023211bc08d8c9f097a1f3c6fa423d88fe02c4253846f23723dca069c0b1007e129c23f846f08f6046c069872d0bf21052069c47b059627f4795847b01a62f9c01f84a7058e11bc16589a313ea27fc074836924ba1e82069c47b016200fc2538119059627f44ff859d19a902c625382c7023211fc237847b1e56136c1bf83890796428c00e828d01622f9c65740b188fe136c1bf847b08de08f41c480110162005c069438988f6005c01f811908de046c1c481350f9e3ba21c4c47b002e00fc253811902360e245e18b9f054636521c4c4db08f600fc2378f2b17ce0efc1c444db8e5a11ec00b803f094e046423f846f0236002c1c68adf0f820b5e16b8bcf054639f220ac03117ea3ce43e04111802e1d8a01fc47b08fe2794795847f124e136c08c813508fe433c01f811b08f611bc08c837f0016129c3e78415146e188c4a881631d8100fe26d91270236046401f90cf08fe129c237847b1e5603e409a87630f9e3d7c311895107960be408844db894e11fc237847b02360b2c07c801704f246e44f785d9196512f664c9112894f046408d848389020fee17a860887c730a476a43c7990e20e46584389859627fc1b4c9fd13ee33f44fa4111912e2a3c55b91790ee201ea03ac11100e90d6e2b9858907f50d4e2b983fa8447088c1d0897886a319ec33e867f09a50c361658a26833b183c398418f859627ba092c38910c90366042819b033a01240d08f2b04d60b3406c8ff909190366795802101ea39c482d408d8e4a1982029c5cd0dad002e02983ef07aa002c13b86510c1a0494136808d18a6373c7348e5b1cbe39946ec842d0ace2e5c06c84da819b17941dd408d8cae09d402983ef001623b42b8865104da18cc2cb808d05e216b4066818f0642483432d81632286363c5ca912e831f15c413a88ed0ca209b4005805307de023408385ad019a03241b4816312b90336178810708e2) (ReplayFast.packedGroup 6 0x4344d083290232279407e823502ae3cac0108329209a22ac164850f016e3af408b89ef0c0203d44f3411984660652086cf5f1e5623d415680e3021a046c04e8fb7023208cc4f9812b13ca065606081fe82573d7c194823502ae05e47958021209a033c75e8699036d046e08689ef1ebe3cac47a80e312c6046c3938b89025640344f6838f09fa3adc4f5416193ce402c596412b823649247af411b9ebe04344f7811b0f7227b208dc96313e63d7c79586bb11e904667af8f2b11ea038c4f88329013a069c3908fb713e603f656285491ebe0ca411a815702f23cac47a8233004202dc0ff89e5019e032c781807101f904361568f5f0bf6133a085c6a9036a038c1ff84ef0f4e0c2443540f984b6475a079c22b12c5039e74b83dd1ce9031607180e51365014617e82ff142a0dd201fc02101ae44f42a7875080570d0c0158879018a00ae01f924f1e56123c246843d005612bc79580210d3e15cc25580f3244a03e454d402b8ca200aa01fc343007e04ac028924f1e5612bc255869f1c7e4894073803d01f3161c33940e7868600fc062c4af111501b62b68496807f19441a0802b842606a2011c65f07f9003e1408a7080030004165800f13de0464007c00f01f2358c13d806d1e5600fc6c7802b058e03147b58af5104a26bc78a802315762c444ff40c5807e046c4d58a210d0a18cc1c4402b807e0b2c50f80f9007e3cac1658a25126642045f482c7104a3c5401f82cb01f22894840806d12de358c13d802b135a2aec504846513fa3e5408589da801f03e46b1806d001e00fc16580c5212a04341638f4321b628944ed896f21023e5422289fc818b0b1c08c8d63021a3d0c07c827b000201b4795803f1b1e0a2c86d837f01ce3dac0628825060a3c543f285131576119430940e7807e003c4d585e5144222fc8a983e3109227ec78a84651576281a062c119021a03e46b1827b00da3cac01f8d8f01ce03144cf40e79ed6209478a85e512f6455415a82b301ce3de419787928233358c0868f4304f600040368f2b007e363c01589ed22b60b1c7b58289104a274405787b71f9a3e444f5410d8056042e1b7918881f30cfc6b1802b0496192c1de40c59e5600fc6c78f6b1056213c39189af12b2167434e8f95018903264e8915713cd0166325833f011900066b1846b08ee09ec00085b7007e3cac02c8329058e0edc23b846b00da003c005887721fe436c085923880b30b1c000827b0b6e11dc235805908d611dc3e7802b001e046c32b84810f65026e2ec852c80b300fc79583b68003046416380c904d2026c000846b08ee1f3c13d800f007e3cac09a83b680030324134809b058e046423b846b005601b401f8f2b021a144c13088cf00fa11dc01f806d0136144c23583d5001e046c07c8a8f1916225c0008c9300b1000614c800122f2098c55b82ed07a50436064826922c90326015811b0cae228204dd213005501f672183b680f74494514402b80fa00fc1658a1f007e01b403e8f6f00563cac6c7807b088e11944b68a23230e27ec38d8b1d0a16026c3028d4d10a6212c35387730fe21e6c42c81b103be10e415586831a4e2b4204dc5e5058e26aa03dc03f00da01f4015807b07aa11dc4b68a23140e461c4fd871b0bc6142c302885310961fc43cd809a80f700fc036807d00563cac6c7896d144627b450389310e36178c302885310aa1fec163807b135608f4074901d10e609441fb8a0f064e270424c81b5016b3eac50b407d805601b403e82cb22823cac01f8d8f016a414c2958f89104e1bc42f288590192130c163895881930b1c4d840b59e5600fc6c78465016a0fa457c8a0c816b2be44b3407d85964504015806d1e5600fc6c780c907aa0c3403e8be920ba209c4b7876f0f361fbc42c836b0a1208b452980b50d4e04342328a09058e26b41c0811d87ee3eaa086c36b13fa121c06181b1087618b422384391a4e20fa064c2cb00da25bc51389ef20e2142423b882713fa1e6c3f780c3013710ec030862c805701b4163809b021a0b2c8a0830d00fa2fa44b7885d00562094415836b08ca3c544278a0901920e0455d83f7053a427c7d58a18821b0b2c04d9141058e01b4795800f023604342eb894710ba00ac5f484650bca20945068e851e2a1fcc55d8fe10b2e09ec1d881191815043616585d713e611dc42e409b807e026a03ecf2b059624ca036c06d0236043417a848080f700fc165807c80db041c28e807b00da3cac16589370bae24ca036c06d021b04648a240d382c6443a036c36d00f60464083851d001e00fc165806d08ca11141fb82c701a601f4118852f005620944158f150fe6213c06481ea81a7450403e40c99b12276c6c49157141101ee083807b0236058c5a9407d80fa287a062d099134901ee03d81bb020e147408c8237018a0db484840c59e560b2c163810d126501ee7958119046e031406482c700f60a2470a892104fa2492064c03f01a503161b68f4480f7046479581070a3a0b2c03d895509f625240b18ee680f73cac083851d124224dc5aa8505124a2354494406d8596217202ccdbb192e10c46cd402b9362175c4d6401185fe48e478f8bd8801f003c08d806d0886120a007c107001e01b4221843d08ca11dc01f802b023a0b1c02c8597001601ec1c691ab0192026c60a860923ca086c36284f50022271c61f86690189))) (q (q (ReplayFast.packedGroup 6 0x4ac30682c9024611e4165847d104611b401081490316022c11d8bad010a39c40cd817d02f627246168bc100220a7c151855305de21dc46381539d1238844bb8d4680230044181414981ee04ac30682c904d6048c23c82cb08fa208c083846d16ee48ec144854b16d630b45e0814302a605241a4831f03ee0bfa0a4c107059611f423c8823185a05240a9c29f0aa505261658c2d02860bbc906412b8c1a11f4083805b0d3e194402d412388f211f4165810f90463052086c1930242435a07cc77702ae07dc087907a81bb02fc81f40af800223d202ec0010072016c166403981f2037412d82ad021a0ca44f680af0072048c02e870b212d02be06e825b065202bc156810d13da224c16c84710fce369402e4123855a043419480dd01f20dfc05789ed04b60a3c01c908900ba087c4be40af81ba096c19480f9058e486c156805b003a108405790d1098903e606e825b065209e419480dd01f2048c12d82ad021a04ac4f6805d08e20a3c0a4412b858e0ab44498b77015e04aa091c25b02fe0b1c13c81f700922e8c38388ad0e1642241478f110e662dda07cc0dd0652096c0bf82c7055a224c00380f904f23f440fb8777063e0bb41788c9d084619fc4f840f9855a04344f6805d01f21ac409141498652037415688930292054c02e80f90cae3ee20a9c25b02fe0b1c13c906f009247fc46e40398652037415680af1126486c12d837f04ee002c14782fd0606019c16e855b0ae60a6401c804d0e06247a07cc0dd04b60ca402e82ad015e224c0a4921b124e016c4f78a3f13e60ca406e84710376175c69e819301f2279c2fb905b23260a3c7a1854b18aa105c1e840f98bc627c44f489d122b219740d5405d8652037412d82ad015e224c0a482c701f2054c13c82af19b6012c37a88dd0fce017438582d905de42248c9828f0a860ebc0068e8f0a8e27cc02d89ef0bae3abc4f889e713a2211c2f1837906a1054e12d82ad11260dfc2b98d7318f60b7207cc2ad015e224c07c82ad11260ca406e814904b641f416382790dea054c16c82ef031e06dc8828f3b0a2906de385908904321b541e7418f9e8604d422289e482a7096c190831f10d21c2c10b821f0cb2195c36a90891d9e35ca07cc32901ba016c1bf827700160bfc16c828f000a0bfc16c80f9041e08e41e78ba281f3096c0bf82c702a62e8c37d87030e1638b4844821901f22ae483f4153842e087c6fd83190dfa1c14730907f01f3128482140af86520374449814920fa0b1c90d825b00b600745bb80af0e161bf438285f7225614545d183210ab6085c13c82bd001615cc01c82ed1cc241fc36a80cb208500e606e83050652169c5d986e1184600e40dd8dcd04a62e943ca40af81ba096c19482c702922ddc0038421002a05fc1cf8e2d1e8602bc107823917460c7c07c915b04f215cc0a982ed170228d44f24153801608e47ab8e8e815f037412d8329058e05245bb8421002a05fc716839f000e486c4a0815301ba0ca4190818f015e2ddc00e805b1fb609e4055800b036e1b5474741b789120034417418f85da1bba0a9c6fb0e060c6c33782790ae20bfc17e81630dba0dd20a4c25b02fe05ec5d0823b0e16052400a89411c5905265d0870b04b605ec383817f1fa206dc0a4410d9126268406e83292436096c02d82c7021a27840a9851d038e07444f7818f15f2279a0e8c52513c240348c983b10a5e27c44148927245a27a20e3c36d08e106ee1b184711ed9054e06e82c70652096c02d81bb08e20dbc0a941bb8a4a40344f0852f12c6209c41588f5124e27443b787590e79043606e825b065214940bd8ba10e0e1c2c0958149021a06de147837f04f1054e4b189ef07d227ca086c0dd17421c2c1948525025633ac02d82c724360074086840a82570ca406e825b02fe016c5d0870b058e486c0458f8b1fa222b4205405b80b6046e16489a080b704ac08d80dd00b605ec165832901c6054a0d8c1570a1d054e80689ed046614bc4158759020604040388f4d171104ae16588f482371ee402dc2cb01ba0c1419482c91342046c4f288f5124e08bc095846d00b6279a095c9f1059623d408d89e50592268446489ec80b7179c071860d059617ec06090090ea63c543f9886b056a3f84128805b0b02096413d8ed1107609e44118b0d1512225a08dc2c9134211e44f6900d13e2046c4f4865d124e0b2c47a837d01c6118c5b4815b17de279c0d78491104a179c83683f307ee139435284f68237037419490b5059623d44f880dd0652486c4d0846d13da118c46489e48233118c4f2411782ba364a086caa507a2163c7e140dd821a268408c8f5f1e5623d408b89f301ba03cc4b183e913da2e242eb853913ce11844f280d701fb142c68640dd8bf6045c08689a113e226e432f8f5f1e5623d40108329013a069c0ab823501fa08cc0bc80dd040e03940a989e713d241141d88d5b091e10fc2a441179ebe0ca408b815706e6143a08bc10d13420b247af8f2b022e49242474119859227ba08bcf5f21c609dc7af8f2b11ea04344d082c9171204644f3846113da26e44f889cb13ce0ca429085c3022d04664f78f5f1e5623d4300924913d9045e4b180f30cbe22bc4598feb0a4220a4413882b0f5e1dbc3ac8101040a081c06f80e100120c4c09382d1024227440ec8fad22fd03f67af8f2b11ea14944f889f30e32) (ReplayFast.packedGroup 6 0x459e432d80021c22193c00117110c860108ebc8637008461943198002222218ac001122d0c4e0008ae4861b008429f4309804219ba182c02109d50bc60008b7885a3008432042cd804216a200dc02100350b2e0108f70858f00847b142b380423cfa14ac0211e690a4e0108ce6851b000489d428b8002431a0a5c02102950a2601086fe850b00846ff40db8042036a131c0211bf50606010818084c30004246423f800208fa017c021005d096600088f2849b00842ac424b800223ba123c00111f108f60008908846f0004480423180022442116c0011235087600088f084370004474421380022462104c00111cd07de00088fa83eb000447f41f38002240a0f5c0010911077e000848a83b3000447b41d5800224120e8c00111f900860008020839f18642e38afa82a7054c56f41bb926a282c1678a1283730f34532848c836f175c08d41ab800207520d1c2ad03370004166411b80b627ba06bc11b05963edc06b41958fda256c24384b50a82020476e411b88ea183423182c9083e110c0ca86df1f1a046c8dc819b002209e20cdc05b0c1a09cc5d98c2307ba1b9c4638dbc82371b7c164860d1f1a409c34786e500b60b2c010811b04d617ac32141958c1a110c02d86570e6a22c40bd86eb0c1a195c221817b08c646e40c7d16d04f105ee139801082c309cc01f411b8c1a1baa08cc0cb047e1fb2079ccd317dd03160bd803f1e99016e02d80c512c60b2c47a80f313ca02fc4f9850b01ae176c68640f380b6031416584790411031602d82cb11ea03244f980c513da03cc16489a101c6065408c40f38596016c47a89e701ca03144f680c90b6a27c44f9871901e62b144f59005071e209441380b70f6e21643be89d11eda2e2c7e640f3818a121c07989d106da0b245ad40f3837e0b2c47a89e701ca03144f685b513e2046c0ee80b71f62249c5f780f31049046e4f3875301e73c548ab811a818b016c16588f5019227cc23684790592279c06289e5134203042ed810102c21d4c4f58f1501e632448ab827b239e2742079c3631eda0a1454a40c9846608bc07989ed034e249a02dc5b513e20b2c47a82c91342016c0c789ed201a23247f5851713ca20945c484631e2a2304064418f859623d402d8927045e0b24236818f08f227920c7c2cb20622e244f388f51342058481f89eb0ea61b3451b8f1505de455c10e89d080b7492416489a10b6a0b2c47a89ed201a063c4f2846313ce179c119837d13e2016c0cd89e91fd6197418a882507e618cc3528734833716d416489a1059623d44f6818f13ca118c4f38689033602dc1dc8b88833717ec46d8f17059623d439390a9247e1d4c13d827d0fe6274480e86b50d460fdc7d186711e39063e46489f083070cfc13c4153801600c20a4c001091d0506005827882570a8414f8cee82473eac2e5903920c103de23381ce814b058c51c40a1860a47ea03ec02103ee04aa020c475002100fe0088093002211a40088475020e03dc135810f007e2f9c0e382c900f900fe00883f103720b2c19d4011814a00fc06880850592048c3898010807f028417c803f028236d201fc0a1007e01040a482f9048505260208123007e054c0a4826282a7057406840418c1a054c15180411d5905261648010808309ac0a982a3052a010409d8123020e17ec2b181491d5e19fc123806d0afa377c8478dc48293041c47087870f6a09ac0a982a3014203440c582ef0306052471341838546062c4bb8dc682a700fc1358ca70c1a00fc58681070082028406885fb02a615f4123818305de34220c1c18b166e1e1c3da81491981054e306803f1a090526183832c82830284177803f04d6041c068818b048606b464a8d77097e04840a0875f0d221ea43e491bd10f636b42548d988247028413580d102f63f0c7ad86fb0e061c1c17682ef014a146c0d18ab91d1d029601f8c148143182401fc2cb008e0284305860f08862c647488889007e150428c40a18292011c135860d01a20b2c01080a11f863d6c5bd8bf90aee0bbc050814904d60344306810702f6234402d8f4717820a4c2a940a182920b2c07c80470c1a03440c5810f024641ec05280a91bf212e405082cb01ae107c1ba8fab09720bbc0a991331b61054e4638153052e379c69789771c09048e08780d10306004c02382cb17b60b240c785b50245063e11a82cb0042121c75e88a882470b2c0238b7b01a201c4231809d029e048a0c1c0d1046a052416580f905f60c0c31281830e064234566821903e9060e16580f906060bec06882350bd2183c28f835703e9052602382cb0fa2029c0a440a185de1b64050414981a2055c16580211609034616580d101f2305416580d101f207dc07b82c904d62ddc08780710512041c30487070291034607b82cb059209ac3068b77021e17ec03880d10dea041c02d81491e46060c893803b182a48ec2a590eb178230b412782a30f0a3a4c756881d1d05060e03882cb021e0b2407b80d1020e052437a826b16ee336c0c18b3f1829052649d87e522762ea4071911d0ea61d6478a882b0dc614bc3768e53056a0dbc13e89dc81a3182416580f7020e043c5bb8f210592008405b804701a23bac2218b7b0a3a1cfc48f8e1b0e063efc5a7412b80921d02091c9a311ee1b8c4ff410f88f2048c5738543059611f43dc8b772476043a091c72f1eea)) (q (ReplayFast.packedGroup 6 0x35400c846913ea27ec039882b0eb242a405b88251e2a0b2428489a280e707644fd80d51fd6145c4ff401983be04944fd81d901aa27f439182330a5e20ac3ac80730126062c1ea88b7117600641d883c113ee19742749045040e059c0b7817302063b9401989650172049a00cc1a3134617dc06a8073012627ec00c80f102b606a40ab86b90826052a0adc33d00e500660d189a31ab60fdc2fb80f5088e27ec0ec80d513fa1c8c119852f104a204441487af101601cc049801913ee065c20980ab02b60e3490b419793460f54078814b1c0e3ae419489bb1faa0eec188415b92ca068c4d18d5b07ee27ec0ec80d513fa1c8c119852f1056213c039809313f214dc409863d0b2e0fd42208456803305f400c925306e2259424884e713f101ce03981258a2627fa039c92903ae27dc0b589fb03b203544fe8723046614bc4158759104a1fcc41487af10161da40d183d50cf23df40ad89bb0c721ec4917830f1136015c13883bb00e6048485481251f39056e0d189a304b6065c0ec89fb1252075c4fb815b092227f439182330a5e20a44058f7d0762068c4d18af913ea356c46c905a83af08140cbc1d7032e2172102c51313fe035425d8929034627f40ec89fb07aa08cc57c89f5095e0f044dd8e930fae1ec20cbc5130a3a041c19a89ff125227ec4dd8373032d075e4fd81d912ca1aec50080bd125227f4391823306ae125c41382050ede144c4ff82b10d72195c8c4836303ae04ec25a8491093a488a158c9fb03b2259435d8a011f420d8c7cf81970cae26ec014914c81ab05242da81490a360cf40ec89fb13ca27fc7f5882b0eb208cc28c80710592268c0718101016e18344128f1501aa47e412882b104f61e5a28cc1d913f627fc7f5882b0eb208cc28c81028a3707644fd89e513fe3fac415875912521cac28cc0e313460b240a4451783b227ec1198c5701662802289c1490a260cfc08345138b6e0ca429d416d82da049a1f0cf7d17960f82171c24d05c60d4a288c59d0e3e144442a88670d0d14463ae876d0e56081c83a44a581ca12920d2c157046a06a40d28321062d021e2a480870abd13fe1fb87a289d319748228207092d137e05e80fe858f09840a4843d1ab505de32487250dba0b1c40040978772025a09cc177027113360238b4b16023952242c0bd0e4614420bcc86f02f1108662081f487bf2d246f740dd845603720edc33903b503be07785d287b317dc48543cd8b7e0c0a0e2c04f079906861b181c482f305e421040878342021a16ec2dd06a50d968f98d2282b30d940ac409f86f6027a10cc21907bd03461ea85f704c101fe03f83d5041215ac011892f126611e4453846d1252247449580bf01ca10d41ca85d316fe09cc068407f8046183449940238ad6008c03f8f7508c224741048929017e24bc28085d3083101fe011856b125e1ca449b846107b1008e2b5892f00fe1ca449b802307b324a42ea84ff1d55008e03f872d126a24ac1048473124e008c26683b10c3501fe7ba891d00fe24dc104914b125501fe2fd85ef090a003403f89350c923b8425c82f3231501fe2fd85ef090a24ac01185ef124e1674495820907621dfc3f988490d39008e575892306f611cc4938c0f0922178c10480e50ad624bc2898417123a06d40118e47041e01fc26b89350cb6167438f84cd0b4a134c44388490d52137c274893707b2003473f40238ad624bc38b87290e5a24dc49a86a900464522289caeb12460dec23989270bc615ac4979031215e3dd449b89350e2e1aa42ce87e08047178c10488150f7e1fe43bf83b115d6248c1bd8022892f419c0ee423d8bc608f2118ccf719a1088624b8965017a08c208cc22102310b7e0a882de8a2336bc102838e8a1f098c11340218bea0082284c0791575048e8d8812289ef188435e824c89a342dc18944cd8bc6454a0e0d2491251010e0e086f700850c5e2e981630ece0c5c0cd82690ba6013c1438b17073e0e2437e83fc862f0c5c2e981630ecd0c5e30585d302c607b414388a7062e430c0ca4317818e0c5c38185d3114e468402780d7067a0cd41ad84d1093a230c46243178ba6013c077860b0c1e058c28f831705ea0cf41ad84cd096906e66148eac800300040dc4021804217c208cc0010231029600080a489d70004632407d800201f204bc001012d0146010805089cb0004374419f8002067a26dc0211fa102ce01080b2899f000466d44c58002208a261c0010f1912f600087de812b000404a44af80021f0a253c0010a991286000890c892f0004369448f80021682246c00121dd00f6000803c891700843ed43a780020e9a244c001120d120e000889886bb00041ae448180022cc223fc00111bd03e600080f888f7000437a447780023c92032c00100c9071601081c4828700040a142c180020b02237c02116d911ae000916288cb00047f744558002422a210c0211c11105e0008cc8882b00042f6440b804237021fec00120850fee010902087bf008469d43d38042238a1e8c00124790f3e000906e879b000474843bf80423bba1dec0211c150ee6000924c855f0004157425d800209721dbc00124ad0eae0009110871b00045844389800234da1c0c021160d0df6000893a86d300044f0435b8002269a1abc00111c90d4e0108d7286a30084907434180022c8a19dc0211b490cc600088ea865f) (ReplayFast.packedGroup 6 0x19606780cb0252152c124846300c901566218d33032604f2020c011018e01040888011083e0a5c30680c700aa37c424788c71c7101563068011083e031c1508e670222035c092810d06ea0b248fc8313052e049c6f482d910fa183c02a412786ea123c1a488c71c3d049635b848f118e3172086c1110c1a004420f82a11cce0a5c2b4810d024a47cc70741259a66123c4638d44818f0044063844302231834085811105463ab2088c60d1a09042e3068db2818f18346d980c7114a0042063c0c70c1a3a246ce82a1052e399c70282730592401c86d8c5d1a8a0d141a48e1f0242042c17a8e8a818f004422282c9018d042e0fe80ec818f46c409240118022042c3068db319be0a8418b8e66802317ec063801123f200c4306810b1852049c90f8110824f049c306881f1a09049e3068ead006210cc3068ea8818f183475680310c1a031c68284331d51042e3068eac818f00c4063810a824b183444b40118062183401f801107e239ec24d81b882230fd45fa811a8217174c01f860d0bf6042c08d81b9103e2fd2085c60d0ba600fc1fa881f0371042620b8143051a22744e14103a372441c16240f1874e3fd41be40d5883e0442009c01304ee12b2009c0d5002612b203ac0f103d5004e6bd92071c7639646f582a1008e01d4053861d1c5234e40e6803f03da004c0cd802f057604c480f8e3281e3043c24340d5906e12b205cc42b194502c674684291d3101ce0398c13181a109c60b40738b3e02c475540339852341408484291d4900c600c81d900e640c44b280b9006220343ac803313ca01dc26f40338032119c00c807320622594018880d0eb208a40ab81d8806300cc4ff80d513fa1c7c01889f7017205ac00c807320622594114865d03b2429c24880f10fc627e40da810308ce27d407285e30216049458184e309dd04965e984dd1761042e2f180e507ee14dc78d8b0316862f8414e8aca820701cc01889f7017200cc4ff90a7092203c43f1818b1e660ec406a89fd03b2279424482cf114627d44dd80f50bee356c29b908881e30064039820d1ff1035605c803113ee00640ec846d13ea0b3c23e89e4817300640e08073806227dc01989ff0cba00640ec8073059211b44d189f501c602e44b280d513ca0ecc7f080bd1e510356039847d003102e600c88a700e700cc4ff8a010e3200c44fb80190a4a07644fe807312ca02743ff80b913ca122467e859d00ee14444fa845507c20ca412d83b1038e464a05cc01900e625943ff803313fe00c44fb816b03b208bc4fe8a010e32197400c846713ea03942f18019047207640b188ab13a60de4355849509de1d4c0d7893f020101ce0e681d90ba6217405e8d06806701cc01989e516be0062039c03113ee00cc4f2801903b626ec0ba837b0e5a076416489fd00e627d43ec80e50bc624a411780b914023fec7ba8964817300640ec90310c9228dc4b283c513f101ce23380188067006492781d900b200641ea803113ee24a416789f508da27f403b8a010e5a175c637827704e63ce42fc85c11b0100c600c81d9006603544f28073249e016482b8449067224a48d189a313fa00c40718277056e1caa039c0d513ca00cc33a801903b227fc0398aeb152e2e8412891b9134611b407187a113f901ce06a89e500e625941148033030e19d400c81d9125201dc05c846d059227d44d18e510bce1d4c78a84a104a20cd419240b98172035601980191a2e1244039896503b215ac2f789f91d8628040da914910321dd48db4073803242bc03940b993fa27fc494803303b2279424485110652486a039c03300e60cd490d40738066006457583b1114e27f48188a0113fe1c640ec8525013a24a411789a30912119c4fa90171fc100ce00c80b9134600cc8188a0100e62794233847d13ea27f42f380d5013f21244034073803200cc857801900660f54292809d0172229c2444033806627f400c847d13ca25940ec80b91346038c4dd856b13f206d40398059249227fc04f892880e700642b589f9006627f423e89e50172268c23689f50bce259411481d901c626ec1bd8a0100e61aa44ff850d0cbe1c643ac87f9021610bc0818fe110c20f6c5ce40338bf602e401980190bde492402c84888067259401980738cd2433400c4033803227fc0a589bb0cbe17ec8d18a010172268c2f2837b00321aa4269850d07fe16743ac803300e6279205cc9bb0032076416489fd024a1ca43968a0113fe02e44f288a30ffe25942b5839913f102e64dd8019024a1cb44ff872914021c5c16480f113fa0ab425d83d508ce27d40a585e30cbe0dec00c81d90d52143421783ff0ff21ebc019877f12ca1f5c84e87fe80670764072837b116e22ec11481b51ca204042048499006602e40b8816c824b0b2407881d9024a2594114812702af365c4fa4127824a259400c82c913fa26ec0ec846713ca049c4ff88a31252055c4fc9249073228020abc56b0031049e00c8127029715ac4fc412783b20164500896505920e644fe41259eea0062078c9fd0eaa1dbc3a9801903b215ac4fc80d512ca06d407889292492280476191b681e300642b589f9036a08a43a989bb06f607640b4842501ca27d423389e5114627fc33490cc81ab00642b589f913fa26ec1bd81d9215e40c43ff89ff1402468c32f88a30d520fcc4f285e300e7119c4fa401983b2)))) (q (q (q (ReplayFast.packedGroup 6 0x11da0b7c011058105b6008846a82cf00441fe416180220f420adc011101d056600883b882af004412e415580220eaa0a5c011071105260088544828b00441a0413780222172098c011138504a60089140824f004484d41258022066a091c01104c10476008823682230044512410f8022287a086c0110425042e00889ce81e7004449940e980222662071c01103d5037600881de81af00440a440c780222942062c011144d030e0088a728177004453b40b5802214dc1c48e17071902ce4c1822c8163036c04ec5cf049901e6131831e80cb1aac13f405b99fe33d46ee4055837607ca020c18509a100fe22185d2805b0dbc812401185920044016847508f2016c01f8041049607d402a837d041201941948335043a05a403c8829104a1da43f99085212501e65f78c5703e601640ea4065805a11d423c804103ea0154104837d0592092c01f817b0c1a47e41288b730f4a20b45f78c5703e6484c0ea4055805a11e402081f50592092c01f847502f6016c02a849f067a3b94062817d043a1b440fb40558c1a183c305802d08ea016c0bd803f059201041258065104a11e40fa80551fc21ff43d38b7304a20cf48fc405587620ecc0fb852f20461c840f94041807e00b423a817b00b611e4164860b0c1e18340728041135601540c5809d00ca02cc1d3875317c501561be84211d8a1d4c78a87f315763f8413d83b10dd6110c5474041807e0394016847502f6016c1648011008201e402a8feb205a02c42da88028163039406b8059126a01dc3958a8f154e1d4a03cc9211e921c8438e89af00b226c2020c03f01ca00b423a817b00b60b24020807912b21aec05e89b1215a01644d74079867a3b94062817d13390106119803f01ca00b423a817b00b6182c30780110c1a010402a8feb077e01943a98101017a25cc02c897080cb3c543f98abb1fc209ec1d886eb038a37d202ac82510561fcc3ac8fe107b64472020c03f0bce08cc072802d08ea05ec02d80110d761c7445a804114fe0f6c05d40418d8613ec1df896912d635f420683750ddd00fe016847502f6016c23c80410592091c4d28a0701c600fc4b38055141a1c747a483bf12550156020802d08ea016c23c8a070592269412380e3007e259c145817b0162016428e892b141601dc079403f848e1aec05e8a0d215a0164505402d80820b24307860d006200b412389a50182038c02a8a0d01ae019423e803f2062279c4b38c15045646c4804875302b2275435a80791106304c3e080770a6201fa03cc5011f562812032c02d0082015450682c9134a091c07180310182281c14581dd0ea61d6478a882b00ca23044ea827d056a1bb4297406580620104016824701820b244d280e3140e07743aa876f00aa28344b385071f2e0e3c4ea872103f6282a02ac041059200b44d2824701c600c40608055140e0a2c0ff40558062176c020802d048e030445389670ba603f2016c0310592004403287530eaa1fcc3f7802d049603040728055135611f402d807913520fe422683d7086a10dc4ac85db206226c203cc2c9005a01544d5860f0246031c60a4055805a00c4032875910560b2412580c1046603940ff89b10592092c02a918b1fd626ba02ac3730592092c11989590a0e14a2016c0650ea61fcc78a80310082179c0749157056a2dcc5968fe1203a09ec12883f700f2121c05a81f5005a0da40498054816b094403c80310c1a030405a823303fe305406b85d313be28740b08279062e0d7a05ac0b513b101e6008847d007e016c8fc83db182a0c5c611406580620b2400885fb00ca030c06080e501ba40fc07f822f0216043403c83db023611f4059c931013a25b203cc07901650436490809d12b102ce2f380b31fc1042e03280c30062030481f860f0ba602747ba837c8187183c0fa80c3018f3dd42e940c38592092c0188c1504f646141fc812303a102ce0a282b480cb00c40208525090e233401683a706fa05840aa805503e620943908527206e13e40ea81d101ae21fa016c02d01260154412845b03aa14bc39081f3068605da02ac2c9049603a42f3860b0c1e3c543f99157056a2dcc596901d04b209ec12881d107ee3f645ea91f90c5604dc19b820a805b0824164824b005a2fbc4128f150fe6455c596901d04b204740e8402d8592092c07483d5002217ec299883b1de63b440f98055104a3c543f9915716e62cb47f0901d04b207446d0802d07ee1afc1cb405588b602cc0ea404180ca0154231846d0592031c60a810b03ea075408688c10436030c2838040821b46c42348ec90269042e306846308d2016c0bd82c908da015403280c7182a03040858ec916fd042e164846d08d2016c231805500ca05ec06388bd018226c451180e3046607743ac882b0a52421c447812310fe2a3c03b8936818f035c2da81d51362288c4648a288163035c2af406982563232032c46300610156231803108d2118c236860b00d201548d08df9050e430c2e981ed03de065202ac5db00ca114c6838c9900a90196008846900b601941ed85db02f60b243068df51db646c4058406988d2016c008806507ba176c74140658bb611a40bd8c6e80ab176c755404181ae340a01fc273021d0046085860d1d5a031c008860d0ad20a847338297022201040e6803f0196033c0f781e703da47e41648069005e047c03280551be1) (ReplayFast.packedGroup 6 0x26e2fb80f5104101fe2e98443097101ee1f6859480470bcc84b400981e6082400480230bb22474498802d001a24da016c71b0a160dac0e240238012008c4988239068d008e0048023001a24c2011c925001224c483985d9004601fc734820901821764092807b083e41cc49b81610652026c04f816702c61bec016409f8652107c8c7816102ce1bec37e920d02da0bbc8d084b88137049433c905b08ce09ec02e82a90b3a1e6c425916080ff008c19a8106804701ec0929073126e176410480c100fe026c493859d22c2008c4968b451099026e38f8679041200e42ce916111222254491884d10a62124425865f10c21d6c24a879b0d0203fc2f085df055618dc31a90a501d9021e233861280ff176403d8379126e1aac03f8467125501fe38f85e3010e136203dc009126242bc49a4009841203040928525083e03742ec841f001206641e08d5b07ee08248d78209104e20ac3f78759109e10dc07f8603072a01c40844009925a082420f81990012202441291ae801308242ec80b507aa002428284f900f60fdc7db894d094601fc04d8957235e209c41587ef013e10da04dc4a308220b340e08d0680ff1044104823309d2255c1668453038233e203dc2090466356c1ec83b1078613a403d81bf20023efc18689570c9a43e203dc94d1da6252a004c5d9207608cc3918f7701363b341c79255104e081c06f80e100121bcc2f085df0f361fbc03d843b0872158403f83f70f8e131a05ac5d9083e08242e980c11a0d027e11987230eb2213c08080ff0c0600242cd84e0810f197c491407f871640ac202407b8482091415340738c922fca019c1a5010d00b64c48ba2802f2a0402b8cac801b195c39486dd0d5e2fcc006802d0bde04b400b83e5074a11bc1c0825f024900b63948e47041e2fcc372800d01c600b417984b9096a00cc36e86af07020ebc4ba8e2e80671ca4818802d001a391c37282f30972005c07182110dba17745f99249075a02d40a5827308ba412c00e8d310062174c01985d300e6046c1988a6f083101ce039807f00ee11942ce811c805b003407187292062391c108820f0dba1abc35a86b10bba3d5c5f986e50ba64924859807b005a027c2a0816b02c20c920b5c0e3017e12ac26a8dbf08ba480c20d8107244237d402e40bf95b612d204fc351075e3864785402d8e5217747ab8bf30caa00b41c0407b81c6174c00b84b909620c8c26b8453026a2f9c083402d9c8e12c410783c8801b1ca4818800d08c200b4012832f1c2500b600684b9013e1b94179807b001a1ca436e802d0aee11bc3588a35070209ac04b409f8dca0bcc1368473001a027c1bf85dd005a059451a89930901027e22790b080f71b94239846123720034924807b003a4884546818e80f711840068729206212e48f78e12803f162c00f8cbe8033051c51481f3017e288400c86bb12e100660a38a29017e28842618111013e006403d85052082209c3f7885902d602dc21c83f71f56164c4ee416b822202fc04f801903e6051c5148a210a0a01ec0608d0c813f06fc08880bf14421c8c0f9809f1416101c7f88fc104021c0c3828491093a086422e8a1308be0ec4552902d1052202c1ac84c1138a05ac54b8934813f06fc0a38a29017e288426181f30222027c278849d142641ac4f8900f036702dc29c409f8222178c0a38a29013e07ca0a3c0bf144207cc0888147036625c47f9900109fe282a0d9c147017e28840f981110366051c3598111017e288439181f30386071c49a80bd16ce27c422f84e51415071e10b820d067a136c3c041b39f223ecc1fb86931415051e05f8019017e28840f981110cae3aec8c4897106c6141c7d040bf83e6044405f89dd036627fc0e38971028e28a43948eb6838f069c49a81f3045e04440d9903100f628a40df89ff02c61b5405b84a51416119c4f884c500ee31ba04fc3f7013d06ce0d9893508c2282c0e381f308e60b3c4f841b38222118450585e303e6069c4b8822b03a228a438d80e5017e27740d986ab0ad614c450986f9132a418c4e2833708150746818897103e608ac08884611416178c07280bd02021d4c3f9845108e627c41d981c78ad6284a05fc1f302221afc0e480bf08c2282c27a80e507ee3e743fe875d038e40c44b8822b17c5071e08880bf08c2282c0f981c90d7e13d41fb8f9d0fe621242f18807145102fe0e3811103e627fc8188971017e174c2ec81c91f221f8c3668a371a1a0bbc254800b236a33bc3e790ed08ce3bb44f841c793fe1afc0f9811100f603040e382391f7e341c054873b009a22aa0e3c11114521c6c0f9897118c6142c0e2c4b710a621d47d4409f9f3a1fcc04f410d87e212e2074c0e9017a04320e0c113103e49420ddc005024906e6189912b090506de1489179045e3d6453e90d91512039432e8ed723320402053c6cb0d923aba04ec125014e032c051837506360d2c1708515013906d619e81b0835706dc4f941a3855a04920cdd16b0e8620c20ccc52501ad02ee11680bb14ea1c8c0cc41098b2e0fd2066c5e301990046008810881a300440684197802206aa04bc011012d065600882c6800300440004187802213aa0c2c011233d00ae008802a81b3004406c417d802212f20bdc01105b502560088094807b004401e41778022295a051c011014505d6008835c82e7004423f41718022)) (q (ReplayFast.packedGroup 6 0xd241a782810706136c11d811f02720dbc09282bd224e067428f8627185a2f047d380e901660c541f4813c80eb111406b4049802601741398125005e01241ba800d032a048c7a3905b0cae0364139908f096901260458273024a00bc024905b0246038c21e8293022d01261fd827305760d24140873305fe136c25481388027004c0458125009201b60d3812301ae17dc07a8821064220ca024c01304e61522009c05d00260124025836d08f6488413b82730066041c092802f0a3a014c82d8453051e152c6df8f230f1604d45f3405387620f2c0988871051a027c3094033824a00bc0aa812301c6151c222861f00a61072009c05d08f648841b1827300e200bc872806303ca01b417f80790c6630546aa837306da05547a18fbf002604c443886130bc600ca009c013072a061a036d0e500ba01b41b680630c2e00ac01782e502aa43843148c6d00a901b6872805f00ba049430b88ad00c609cc015802f1e460c9438582c50692055402a406581f20bec1818625008e00bc5a5832f0626120c910870b0e0a3f0c2c8405d8c1201740da861d1bf10176139860901f20bec1818625008e0494017898d0c2e4884189805d227e1c2c3828f2724c501760928609131a0c64031809b04e603e417d83130056017411c812280bb09cc017869702663c8c02a405b8106013e6c58cd905463972015c04f0056016c032806d08c200342628d7900ea42bc02e407583562c841988ce080db016c027807500ca016c13b8125055a00ac00689f30356046c20f806d16423db405789e7210603240d9406d805e36447338dd10106158c39c8e5c80cb016c13b8125055a013c015800d13e606ac08d836313e2054c0368aab011a0194927847a80cb1c6c0178897195e0f1c55b857d152603343c88ed10c0a1e6441d884b1e2625fc2d18859193635c4367853501320192046c06d005627c402d827b06c601c400689f30356023405780bd215e258a046c11b05521e7c3cd875b109603fc11e880680db00ac4f8805b04ee0494156804f001a06ac01785f701ea416c23084c500da1994333923108ba3d4c857855b0662344464d8e6f195501b639686a080b7013c015805b00da27c4046800b001a42bc87184b90ed63b643118926811b16c42d5872d00160494006802f215e0b7c0b2830522720dd2036c05b0016013c015800d03560c0c7348125005600340178b211eda27c45c6815f029a44e400d405b805e09e4027c33f13e100ae4f8833f13e2013c02c8125055a06ac0e6802f0056002c13b816305fe0c0c1b6805b011a12b46e58d391cae015c0368ad11c921e0c05090e0811b27c402c81ab0056002c757804f039a27c402c81ab005609dc0b1805b0b2e15b40468c21166e1e243b28b53027d02362b68125055a00bc07687831da202346968193042a09ba046c11b00ae45a412b857f0f8a27b202dc02f186a357c6c28d2b00ae064c3b0402b809e058c4f8804f19c627c40278059024a0ab40d5808d00b608d40159127016239bc0308e88816300bc0308dd680b7023402789f100b200bc13c836d024a06ac23d81ad016240547ac8851229e15e47e98789078e376c5e387cb055e016c5878dd68163185c44b82bd1e8602c402582af007902c674483e314f5023602789f100b200bc13c81ab1abe36f4695857d011a36f40e6818b046a00ac893879d0b4502366c2802f1abe0494156808d0ca23aba046c97f1076210476887cb1526257c6d382af1b3d013e4f8808d0c9227cc027811a811b023413982770d3e27c2046c9f1005e060c2cb800b04ea02340d580bf164239b44bc80b110d902fe08d89f30e3606ac0178375016225e44b18dbb18e6379475980570ada1d1c90a904f146502c60608faa815b416c091404f92c60fa44f6403393c600ca017c04f005e305204bc473016901a60348cd8809f0ae40924033922a201a017c0b1009e00bc005809707aa3d9c092826902c209ac15f82b904be0fd41d880330ba611cc22f80ad05f206a2056c0f10ba6107c05b82f9015a03cc104917b125502b62d783df052e2d4c53d8dea806742dc0f680ad03de00cc44687ab031102b640b80cf017d025e017800b04d609a40cb826b04d200bc00580df015a43a404b82d0815b09ac017800b04d2013c06f80ad176e053c4638108815b0174083404f816209a4027802f01be110c2e980ef218607b410f816f02c2485c1ad80ad028902fe0658284805f00bc058c125057237e2017c26b04da09a4092815702b20ae405881ef216e0bfc09784b90352013c01780cb016a16bc1ef829716a6041a058c5d3088602fc026883504da47c42e981250572097c0b0815702de037c2bb809d0162036c0fc800d1eae0402084ce831c063662080c15d023102fe09282b904be09b4134816102de037c17f85d31d7e02fc25a905f0696173a06fc0df130a10fc60a40e1835202d206fc98501be174c60a40df820209ac13480df130a0384054881f03de07b40058179016a16bc1ef829716a637ac68e8060820309ac134898518460a646b080a90e76174c026829b032606c405a40df81be03864c28c1481bf02a48e5888d0e760edc5b780df009a0c5c0f681e7024a0584136924b079a1be445582ff21c22b342798e9e81bf02a439d804d04d20c0a060c123080e035a05ac0091251027e38d85d70f99) (ReplayFast.packedGroup 6 0x129c23d807d073d00ee015802f04f200ec1798039097100ee015802f007609e4023c443062d00ee015802f094e11ec1cf86fd0a620612015c02b0c12011c03290e50632110c037802b0c12011c03290e500c6008401d855280cb00ac139860900ca011c036403b805609cc0378021008e019403690e500c62f041508d80805701bc010803b224200ac69040738262147408a403b807647d4304403b8c1201cc139806f004201e43e9803a80f301cc139806f004201e4690802f2342110c82d80e280f301cc139806f00420a845db8075a34237e2039c06f00062b540e5877a80df182413a8df900160c0c59d8ed92359016600186791d1e0042029c2f30b0500e617a8140806701dc08e402b85422eda010c2ad000619e401c8021005e041c6f1827504e63ab42e88c6e804300847db81aa8043258c0d5800d13da00ac0d5800d0726000c05783a70042046c7d084fd13d605d41d884e913d100ae0d5800d072602bc08d8033018200ac4f64033835600347de89ed03560e4c057811b005745fc7d0402183563edc193401b805e32846ac401387362a02001c01300a60494001800d0e5a00ac1ba833f0036193c019401b805e006c0098003001a014c015833f04f20dd439681250c9e008424586a1182a1334159402b800642bc009401b8006004c8578003002609d40a985b104ee002c396800d024a014c0158375077a00cc0dd806701c601bc7748059087e0bfc17085150b9e006a037ced9182900ce00782830565000e0018013063a0c2a00fce8319d2366200cce2705463302001c12500a6004c0018019001609d413b85ab0066016476c801f178e30bc62c8391118d016601791f11c7e0e7a019c01904ee000c7fe401980a6004c017833f00b209e423d861724420064039806f05de0d2457e828f0a9615441728f230cd623746df84cf006501ce009833f00a60be434f406f8aaa004a035ccc115de329a001c071002600bc19f82790006007e0dd81228007004c19f8ee100260cfc017807104f2050400f8053020e0bb42cb80031db212e2001c2430006064c07989370bae36d4757856d0665007e017807100260cfc0a0827900a60bfc8f9801f0e061be41de90d31e8601d200fc013067e00bc038814105fe01ac037816300260cfc0298375047e1c940398e6b003d01be092802f2326048a035c013005e0cfc13c812500a6050417f91f3057616c42d5802b05060d34246801b0566089c31884ab01020b5a02ec02f04f1014e30480530026044c0238277024a09cc032916f00da0254743898c80a7014c3044055825601a41528d9e80a701540298013231601742e98313221e0cec05181a1067e193a02ec05501a6004a02ac0130c12110c0c290af0ba5014e0298df923421822029c013005600bc89087bd001609d42c38e3f06060494304805320b6040a029c2bb00d62cea00cc019024901260178140803300bc056401380320cf40099177003300ac02480188077448440d8608803300ec00c91888077004c00c812500a617dc07a8c5318c6015401d805c80d707a4388806b0e1901762568c53024a00bc2768141073e0c0c388804d18e6098c053887080ab004c02980550032004c62984ed06520494017805320b600ac06b841f2342232c02e88c718690176150817b18621b2c05d405588c205dc63740538032004c6298125005e01e463180e30246014c61184ed0576401c05b80cf23d249040d782cb037a0cd40378367126a0bc443183b1045e03948bd845902d2042a029c0e30032004c03c802b09da314c6318125005e032c0678c2302820aec18187110302015200cc01900f2014c0098c6f007704442eb8a288033049401d805300260064017905b23260a0c2fb80f508ba02ac20d88211ff9014e024802a807700ac01d804983e601dc49a403b80263ff402491a100760c5c20f8275002600ac5db88c718b1012601d827500260494015802f20b6038c02980490ef22eda024c03b005609d4092802f20b6048c0718053001a05cc0248d1a80a7110c60a40498bae05ec03b822c8077004c092802f04f200ec024804b805e47cc8f8905b1fad0126009802f04f20f9c0a084b880770494009802f04f20dfc00e83e70b2e00ac01d8106803b00bc79180671fb6007454587e680770ec4098828d126a01dc11790590c26114c44f8be708c21f745d44013824a0ab4017827300ba004c024922108f6014c15e82bb0096020c1ba8349050602140458063055e0f3c01d8461044205dc66b8cab198e326c5778c828117118422e80190835021602e80530026020c1ba834d0096049415d8049082e11ec910861706c609dc139802b047e067434b8289044e29c4267876b14622acc3198bc1185a030405983150546140c55440838096014c02e804908f600bc00680d706de3d0c0aa82af0889012e0258079801a048a025c12500a601740249221002609dc139802f06ea0d24141808300f20994171804b1e75020e139805f8022041a029c05d009211ec009827704e60494015802f20b6225c6578123001a0dd40298ab707ae322c267805f0e0e0042024c013024a00ac017808b0092120c03ec6fd0a620342024cc15010a09cc09282bb00fa0124009805d04ee09cc015802f011a0d247ad8082811b004c02e83751e86003403a4083824a0aec045818b04e6))) (q (q (ReplayFast.packedGroup 6 0xc0401e80170aea18cc5ae8785107a1e243a587831de6158c01b80b700760ca420f90c307aa080c0db8e5e807b110c0184017802e00ec683829f1cd1005e01d82a1002d00ee023803b007a0014637403d80760a8c0028c1080731e0c76880388077008401d8ead00760bd401082f3000a2fec38a87831da209a401c8de280770bd401082f3000a2fec38a87831da209a409282a3055a0e1c66f403983462a02012c039004a01d40128021007200ec1348125055a0bac00282e917f61c543c18ed1000a108c2768a81194100ee01980248073009417380338042003a012c03304ea00cc0058025024a00041ea830302c60184013802c806b37546308e808067003c17582e9097100b602a804e804b0bb417784b88027001460482a318bd003e002805c8013114c0714005800a057400483f100310026012826b0012049400785d31f6a004a007c019024a0c74139810701120f541358277000a0cec0b18f4100c2001c007805500b500ae8d98c14804b0494012808904d60024002833b07da037420a80ab20b5009606b8009803211cc00c83a1083e00641ea8a7b000a04941398107011209ac13b833b02a2058c75f8007047e0fb40049007073e1fb416e85150cda43ca004c00702c614ec1ea840f001e46240ce8009000e41f423882dd0d821592007c2ed05f21cdc1a98142800b09cc00c83f10032024c00c800f016a09dc0868633020e0f5413583ed00c20012009c39f1dd50016740912700e244c46a08e731d063754002824f0e0206442ff832b0fe9003e00c83ed04d60f5420f8a7b04ee449c09282ad22623cb47114005a26215ec87e4003839a003c2e980130036009400c802b000a110c1db817d000600bc13c82f7039a174c189832f096637e48ba802d196a1324346819d0a3e073c32c84f6805b3cf45a7854b2399000e00980190036003c01581cd02fa00bc13c85d3005a01340cf812500063f1c265832c805b003c0e6807e800b00bc00d802b04f20734007800505e601fa015c1cd001e009400c800b0b6609d4013807f0ba601348f8883501520272013c303167637e2007c013017a006c0128019039a037420f802f024a0ab40138275001e0bd42dc84ed08462a043ca87cb15c605c4034400f84ea04941ea8609182a0dd417982bb069a0cf419f823f033a089c007810507ea07c47d580330446342a013c12507aa00bc13c81410d3616dc2d98609182a2bf41ba82ed05060d4c64487bb0011004e05e80270036009400c802f039a0494156802b1f1e0dd48c98ce118a60fac1f2801319b100ae01581250bee03d400c80bd004e117c00d802d028a04d4018402d84ea00bc092905b11b2494425480350c1100ae017812520b60a0c00c80bd004e117c015801b004a073401c813b0092222c01d81c9005a099c1188efd07a500b60128019003602f4013845f007204ec0158485024e288c01689fa8077009405e8403090a049c686403997da0382015c019039a45cc012801908be00ac35d80c48057009405e80c3024e03f40634027803207348b9401b80e2009405e822b003604a47f4401b803209cc0388093020e006c4458633004a07347b780bd01fe1d543ad885910a6288c8a3810e80370494156802500320f5405e802f0456073400d80091e4603fc3ab8759101620ac2978a231e96043c29c83bb0bae378a012c019017a00bc0e68657024a46241b1802b00e209cc049808f04ee222c07f87550eb21dbc41585dd090608c41f88025004e2882015d189024a195c00c80bd0056177401a8021182a0aec1b78f432422111406e4035982a04940298cdf00672fec6088125055a00bc64a87150f063b441c3402b8cae177432b8019039a174c092802b005e120c1d184b8805700bc1cf91ee804f2fbc22581471435009600c80b501e6111422f83f712561a4c498402187de006200ec0270249006e8918803144100660008124802f39a41518cdc8027399c009801a802300d400b400992ba0a340988871164e2ea2002c02f0071000e01781b8800300ac01082ad000a00240018cdf0022041c017867f00320bbc00a82f9048606b409080011b6a0ddc6f14001802a090c09081ad000600bc13c8cdf020e19fc00c85990b3a305433c801d1aba12fc64a82550f2a1e4c3f487ad05aa0b4c896834509523d0c5e08da91f0e018c2008131088e000200ec02f054601aa00cd03d1d5e0a8c11840118006004466f4015803235da008c2731ffa167419e803301e500260028c150022058c0ae8021000a09d413b82bb0056000c33c837f05da00540838ffd003e0b5c00e828d028601dc64a8009118d0056001867906fe09d4017857302ba0d4c0b180030cf20f9c2b98275075206540ad800d00bd004601580030cf20dfc5dd82bd0016052413b8275000a0bfc1a4828f002a0094172801d0972000c33c814904ea002c17f82e506fe00bc2b990c1041e22e4006803c800b00ac0018679007609d41bf800b000a47cc0f08618800b00ec76c803b001600ac0178005073e47c425c400580760194002800b04ee09d40158021058600440258a8d0082019a025c6fd1722048c7ba85dd00b1004638286fd0e1609dc13a802b000619e4010802f009607bc0118ab900222e42032c00b04ee09d4015802f03523cbc7bd82c50dfa1c1436e8364807700ac010802f0076) (ReplayFast.packedGroup 5 0x142e483bb07da004a003c01904ee09ac00b817f0122001c7a0801f003a0c2403d401f8a2a0492003c0070249006e14a8124802f41f4092401585060492002c0051abd004e0028da680230a3400d807312b9003e08a813080070a34001895c801300146da400184e6001400082e905e60bdc2ae812504d20ab46d98db5185e35dc6c58db71aba1b1c02b819a800304941348009000200141568c2f1b66357454087950f9636d48b38d2507aa003c008841f0886489c6cc4011800a0f541568db31aba2a043ca87cb082a03741cf81c1050e36a41da8d98801f00141ea8c2f1b6a11cc2e9831701ee36a41da80751b3100260028009067a09a40928bfb001e0df46ae8db5185e349464a818d0002001409282ad185e36cc540829d1ad63b4441d87950fd21f2c2be916716360f545ba863b10be168c07d85ff0bfa36641f28da30fae0eec32e8447044a36c46d484930171003e0928001000a0494156826907aa35746d98db5185e3254540847308ce1e543e5885f053a36646b58225217600c2004c005024a0ab4134800107aa35746d98c2f00223492002c005001e00840048c5900320f5403040098012002c00740098012005c01282fd002a004c20f918f0fed005600b8015118e3a0a00ac02d083e005c01b915d0f063b440098009004a00140178049054609e417e918f01aa00ac00a8ca7055a007a016c017001e09b409282ad118e00dc8ae87831da2002401281071baa387400fc057060e094a007c009001d005e004803280270014004802500920bfa004c0050012004c41f87890f9601142b78017073a09d46904013802e00140048c5f006e09d413491271d12375c01c824e80130024179800500760024009802d003e107c05282750c2230a2016c27504d2004c01b915d0f06002417b8017003e10b42188385006e15a401282411cf6330c6548d0f07ba15f430a88850e01007e4638013802600241798017200e2eca009c00905e6007a004c00500260024016803d004a00d4180403d85ea00ee1508c528013005c01682751f0a00ec45288c7185201841ea800901cd00ee308802c806b229418b402d84ea001400b804322ba1e0c7688269024a0ab401a401f802e00b2009c27519be007c002801706aa007c1218005002e010c8ae87890f96234c009401f802e184400f40178076005c01e803f000a314c0108041054231d2020c025000a158c1508c4901d616f201ec017007e008401d803d1cce3ab42b48021004a38946a880411d5100f600b803f007600f473480250ac6389c6a980411d5500f600b803d007f058c01f403d854200f2020c1d3108900f600b80250076)) (q (ReplayFast.packedGroup 2 0xc0c304802703d2078c026801b0a1d00462d685b30042005c1e9801d0972008c17687030fce0c7c0288217002a0d82002c02f000a09e2003cb85003100160388019020e3004002800d000e0a34098800f10e21c6c04b822f0b92021a002cc010032041c1ea826b00e2068c1be800717520a3409880110e46) (q (ReplayFast.packedGroup 1 0x1c00c802f000a00842d9800b0b5a003c28e90a10006005c008801d005205943a2401185da005c3f3801d0675003e00485ad0b66003c00b8011003a) (ReplayFast.packedGroup 0 0x488080188003000c13a800080070064001800d001211cc09b4003820e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28358 : (runProg 6 (evenMask 217) (s28358,get4 s28358 0) p28358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h82 h84 h86 h88 h90 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R (R Z5724 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,Z6716,Z1894,Z1894⟩,⟨(R Z2880 u40 40),Z7444,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z167 u20 20),Z3884,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1063,Z5943,Z1063,Z1063⟩,⟨(R u104 Z2075 104),(R (R Z6896 u44 44) u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3092 u44 44),(R (R Z7760 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4856 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6176 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2357,(R (R Z7022 u44 44) u108 108),Z2357,Z2357⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z551 79),Z5161,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6514 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z7234 u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R (R Z5748 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R Z6746 u118 118),Z1929,Z1929⟩,⟨(R u113 Z2943 113),(R Z7595 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4326 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1094 22),(R Z6015 u110 110),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2113 106),Z6921,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3122 u108 108),(R (R (R Z7810 u44 44) u108 108) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4955 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7044 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z605,(R (R Z5454 u32 32) u96 96),Z605,Z605⟩,⟨(R u106 Z1749 106),Z6570,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2670 u20 20),(R Z7256 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5790,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1957,(R (R Z6788 u44 44) u108 108),Z1957,Z1957⟩,⟨(R u106 Z2994 106),(R (R Z7662 u44 44) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4524 u32 32) u96 96),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1162 88),Z6066,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2211 u44 44),(R (R Z6966 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3175⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5027,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1436 90),Z6326,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u79 Z656 79),(R (R Z5604 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,(R Z6624 u118 118),Z1796,Z1796⟩,⟨(R u49 Z2717 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),Z5832,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2058 104),(R (R Z6851 u44 44) u108 108),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3035 63),(R Z7710 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4610,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1268 90),(R Z6103 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,(R Z6990 u118 118),Z2304,Z2304⟩,(R Z3226 u110 110)⟩,⟨⟨(R u106 Z503 106),(R (R Z5127 u32 32) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1499,(R (R Z6430 u44 44) u108 108),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z7190 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3413⟩,⟨⟨Z697,Z5675,Z697,Z697⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z6681 u44 44) u108 108) u118 118),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z7389 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z739 15),(R (R Z5729 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1900,Z6721,Z1900,Z1900⟩,⟨(R (R Z2885 u24 24) u40 40),Z7458,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4006 u32 32) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1070 u86 86),(R Z5962 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2079 104),(R Z6905 u82 82),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z3097 u44 44),(R Z7766 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4860,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1349,(R Z6194 u82 82),Z1349,Z1349⟩,⟨Z2364,(R (R Z7030 u44 44) u108 108),Z2364,Z2364⟩,(R u127 Z3256 127)⟩,⟨⟨Z562,Z5167,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7240 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R (R Z5752 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1933,(R Z6753 u82 82),Z1933,Z1933⟩,⟨(R u113 Z2953 113),Z7633,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4470 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z6030,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2170 106),(R Z6928 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3127 63),(R (R (R Z7843 u44 44) u108 108) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5003 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z6222 u82 82),Z1394,Z1394⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7050 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z615 u108 108),(R (R Z5459 u32 32) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u106 Z1755 106),(R (R Z6584 u44 44) u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2681,Z2681⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5803,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z6816 u118 118),Z1989,Z1989⟩,⟨(R u106 Z3003 106),(R Z7676 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z277,(R (R Z4536 u32 32) u96 96),Z277,Z277⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6080,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2229,Z6971,Z2229,Z2229⟩,Z3196⟩,⟨⟨(R u90 Z488 90),Z5048,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1478,(R (R Z6332 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3355⟩,⟨⟨(R u79 Z660 79),Z5620,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z6659 u110 110),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5860,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2062 104),(R Z6861 u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3050 127),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4757 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),Z6139,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,(R (R Z6996 u44 44) u108 108),Z2318,Z2318⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5142 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R Z6442 u118 118),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z7194 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩,⟨⟨Z708,(R (R Z5711 u32 32) u96 96),Z708,Z708⟩,⟨Z1848,(R (R Z6686 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u127 Z2834 127),Z7420,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R (R Z5740 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z6726 u44 44) u108 108),Z1911,Z1911⟩,⟨Z2912,(R (R (R Z7481 u44 44) u108 108) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4077 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1075,Z5991,Z1075,Z1075⟩,⟨Z2083,(R Z6909 u82 82),Z2083,Z2083⟩,⟨Z3108,(R (R Z7788 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u88 Z391 88),Z4874,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R Z6202 u82 82),Z1366,Z1366⟩,⟨(R Z2374 u42 42),(R Z7034 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨Z577,Z5185,Z577,Z577⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6552 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u15 Z765 15),Z5776,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R (R Z6760 u82 82) u110 110),Z1943,Z1943⟩,⟨Z2961,Z7644,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4514 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),Z6038,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6935,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),(R (R Z7849 u110 110) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5008 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1419 u20 20) u32 32),Z6234,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7077 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u15 Z620 15),(R (R Z5463 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,(R (R Z6609 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5811,Z917,Z917⟩,⟨(R Z2002 u40 40),(R Z6827 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7681 u44 44) u108 108),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4544 u32 32) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1247,(R (R Z6084 u44 44) u108 108),Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R (R Z6977 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3200⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5052,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1483,(R Z6342 u118 118),Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨Z689,(R (R Z5653 u32 32) u96 96),Z689,Z689⟩,⟨Z1815,Z6670,Z1815,Z1815⟩,⟨Z2756,(R Z7351 u118 118),Z2756,Z2756⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u84 Z1006 84),Z5868,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2066 104),(R (R Z6877 u44 44) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3061 127),(R Z7732 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4827 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1324 90),(R Z6154 u110 110),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2343 u110 110),Z7000,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z529 15),(R (R Z5146 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1536,(R (R Z6474 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3455⟩,⟨⟨Z718,(R (R Z5715 u32 32) u96 96),Z718,Z718⟩,⟨(R u104 Z1857 104),(R (R Z6695 u110 110) u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2847 127),Z7431,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z5744 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1920,Z6730,Z1920,Z1920⟩,⟨(R u49 Z2929 49),(R (R Z7573 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4142,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1084 22),Z6007,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2107 u42 42),(R Z6914 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),(R (R Z7792 u110 110) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4901,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R Z6212 u82 82),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7038 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z590 u44 44),Z5190,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1734 u42 42),(R Z6563 u118 118),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2655,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2655,Z2655⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z5785,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1948 u40 40),Z6781,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2986 u42 42),Z7649,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z249,(R (R Z4518 u32 32) u96 96),Z249,Z249⟩,⟨(R u88 Z1156 88),Z6050,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6942 u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R u127 Z3163 127)⟩,⟨⟨Z455,Z5012,Z455,Z455⟩,⟨(R u84 Z1429 84),Z6298,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2514 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R u79 Z645 79),(R (R Z5598 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R Z6615 u110 110),Z1787,Z1787⟩,⟨Z2694,(R (R Z7287 u82 82) u110 110),Z2694,Z2694⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z5816,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2009 104),(R (R Z6843 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7689,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4552 u32 32) u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1262 90),(R Z6095 u118 118),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,Z6982,Z2241,Z2241⟩,Z3210⟩,⟨⟨(R u90 Z499 90),(R (R Z5091 u32 32) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1494,Z6412,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z7177 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3395⟩,⟨⟨Z693,(R (R Z5659 u32 32) u96 96),Z693,Z693⟩,⟨Z1822,(R (R (R Z6676 u44 44) u108 108) u110 110),Z1822,Z1822⟩,⟨(R u22 Z2769 22),(R (R Z7365 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5879,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2070 104),(R Z6884 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,(R (R Z7743 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4851 u32 32) u96 96),Z353,Z353⟩,⟨(R u90 Z1333 90),(R Z6164 u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2350,(R Z7007 u118 118),Z2350,Z2350⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z543 79),Z5152,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6492,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7227 u82 82),Z2594,Z2594⟩,Z3462⟩,⟨⟨(R Z722 u110 110),(R (R Z5720 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1873,(R Z6710 u118 118),Z1873,Z1873⟩,⟨Z2855,(R (R Z7439 u44 44) u108 108),Z2855,Z2855⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),(R (R Z5726 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,Z6718,Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7448 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z173 84),Z3885,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1064,Z5954,Z1064,Z1064⟩,⟨(R u104 Z2076 104),(R Z6899 u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3094 u44 44),(R (R (R Z7761 u44 44) u108 108) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4857 u32 32) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z6182 u82 82),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2358,(R (R (R Z7027 u44 44) u108 108) u110 110),Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z555 79),Z5163,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6522,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7235 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z753 79),(R (R Z5749 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,(R Z6749 u82 82),Z1930,Z1930⟩,⟨(R u113 Z2946 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4328 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1095 22),Z6018,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2115 106),Z6922,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3123 u108 108),(R (R Z7813 u110 110) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4980 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R (R Z6218 u82 82) u110 110),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7045 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z612,(R (R Z5455 u32 32) u96 96),Z612,Z612⟩,⟨Z1751,Z6578,Z1751,Z1751⟩,⟨(R Z2671 u20 20),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5791,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1963 104),Z6790,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u106 Z2997 106),(R Z7663 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4530 u32 32) u96 96),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 Z1165 88),Z6070,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2212 u44 44),(R Z6967 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3177⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5033,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u84 Z1440 84),(R (R Z6329 u44 44) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),(R Z7133 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨(R u79 Z657 79),(R (R Z5605 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,(R (R Z6654 u44 44) u108 108),Z1797,Z1797⟩,⟨(R u49 Z2719 49),Z7296,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z952 84),Z5853,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2059 104),(R Z6854 u118 118),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3037 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4634,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R Z6104 u82 82),Z1274,Z1274⟩,⟨Z2312,Z6991,Z2312,Z2312⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5138 u32 32) u96 96),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1500,(R (R Z6431 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u49 Z2545 49),(R Z7191 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3417⟩,⟨⟨Z702,Z5700,Z702,Z702⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z6682 u44 44) u108 108) u118 118),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z5730 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,Z6722,Z1901,Z1901⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7459 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4008 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1071 u86 86),Z5970,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2080 104),(R Z6906 u82 82),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3099,Z7767,Z3099,Z3099⟩⟩,⟨⟨(R u104 Z383 104),Z4865,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1355,(R Z6195 u82 82),Z1355,Z1355⟩,⟨Z2368,(R Z7031 u110 110),Z2368,Z2368⟩,(R u127 Z3257 127)⟩,⟨⟨Z565,Z5168,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z5753,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R Z6754 u82 82),Z1934,Z1934⟩,⟨(R u113 Z2955 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4472 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z6034 u82 82),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u106 Z2171 106),(R Z6930 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5004 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z6226 u82 82) u118 118),Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R (R Z7051 u82 82) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z616 u108 108),(R (R Z5460 u32 32) u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 Z1756 106),Z6590,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u84 Z2682 84),(R (R Z7270 u82 82) u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5806,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z6819,Z1990,Z1990⟩,⟨(R u90 Z3004 90),(R (R (R Z7678 u44 44) u108 108) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z282,(R (R Z4538 u32 32) u96 96),Z282,Z282⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z6081 u44 44) u108 108),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6972,Z2230,Z2230⟩,Z3197⟩,⟨⟨(R u106 Z489 106),Z5049,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1480,(R Z6334 u110 110),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R Z7148 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨Z669,Z5623,Z669,Z669⟩,⟨Z1812,Z6662,Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z7341 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5863,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2063 104),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3051 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4758,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R (R Z6150 u44 44) u108 108),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,(R Z6997 u110 110),Z2319,Z2319⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5143 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1520 22),Z6454,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2549 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨Z709,(R (R Z5712 u32 32) u96 96),Z709,Z709⟩,⟨(R u104 Z1850 104),(R (R Z6687 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2837 127),Z7423,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R (R Z5741 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z6727 u110 110),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7483 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4078 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1081 22),Z5994,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2102,(R Z6911 u82 82),Z2102,Z2102⟩,⟨Z3110,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z392 104),Z4879,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1367,(R Z6203 u82 82),Z1367,Z1367⟩,⟨Z2401,Z7035,Z2401,Z2401⟩,(R u127 Z3261 127)⟩,⟨⟨Z579,Z5186,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6555 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7247 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z5779,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1944,(R Z6761 u82 82),Z1944,Z1944⟩,⟨Z2965,Z7646,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4515 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),Z6042,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6936,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z7851 u110 110) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5009 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R Z6275 u44 44) u108 108),(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2509 49),Z7079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),Z5465,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R (R Z6610 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u84 Z2689 84),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3582⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3831,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z938 u20 20),Z5812,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2004 104),(R (R Z6834 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3008 106),(R (R Z7683 u110 110) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z295,(R (R Z4546 u32 32) u96 96),Z295,Z295⟩,⟨(R Z1256 u26 26),(R Z6087 u110 110),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2237 u108 108),(R Z6978 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3201⟩,⟨⟨Z496,Z5054,Z496,Z496⟩,⟨Z1490,(R Z6344 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨Z690,(R (R Z5654 u32 32) u96 96),Z690,Z690⟩,⟨Z1817,(R (R (R Z6673 u44 44) u108 108) u110 110),Z1817,Z1817⟩,⟨Z2761,Z7354,Z2761,Z2761⟩,Z3645⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5870,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2067 104),(R (R Z6879 u110 110) u118 118),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3062 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4838 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1326 90),(R Z6155 u110 110),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2344 u110 110),(R (R Z7004 u44 44) u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z530 15),(R (R Z5147 u32 32) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1545 90),(R (R Z6476 u44 44) u108 108),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2570 113),(R Z7201 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3456⟩,⟨⟨(R Z719 u110 110),(R (R Z5716 u32 32) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1863 104),(R Z6698 u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2849 127),(R Z7432 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R (R Z5745 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1922,(R Z6731 u82 82),Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R Z7586 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4146 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1085 22),(R (R Z6010 u44 44) u108 108),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2108 u42 42),(R (R Z6915 u82 82) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3119,(R Z7794 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4903,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1383,(R (R (R Z6213 u44 44) u82 82) u108 108),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7041 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z593,Z5192,Z593,Z593⟩,⟨Z1735,(R Z6564 u118 118),Z1735,Z1735⟩,⟨Z2658,(R (R Z7253 u82 82) u110 110),Z2658,Z2658⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z5786,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1950 u40 40),Z6782,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2987 u26 26),(R Z7650 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z256,(R (R Z4519 u32 32) u96 96),Z256,Z256⟩,⟨(R u88 Z1158 88),Z6054,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,Z6943,Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨Z459,Z5018,Z459,Z459⟩,⟨Z1430,Z6310,Z1430,Z1430⟩,⟨(R u49 Z2515 49),(R Z7114 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3324⟩,⟨⟨(R u79 Z646 79),(R (R Z5599 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z6618,Z1788,Z1788⟩,⟨Z2700,(R (R (R Z7288 u82 82) u110 110) u118 118),Z2700,Z2700⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z5824,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2010 104),(R Z6844 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R (R Z7692 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z299 u86 86),Z4578,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1264 90),(R Z6096 u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6984,Z2295,Z2295⟩,Z3216⟩,⟨⟨(R u106 Z500 106),Z5092,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1495,Z6414,Z1495,Z1495⟩,⟨Z2541,(R Z7178 u82 82),Z2541,Z2541⟩,Z3397⟩,⟨⟨Z694,(R (R Z5660 u32 32) u96 96),Z694,Z694⟩,⟨Z1828,(R (R Z6678 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u22 Z2773 22),(R Z7368 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3652⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R Z5887 u82 82),Z1023,Z1023⟩,⟨(R u104 Z2071 104),Z6886,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3075,(R Z7744 u110 110),Z3075,Z3075⟩⟩,⟨⟨Z354,(R (R Z4853 u32 32) u96 96),Z354,Z354⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6170 u82 82),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2351,Z7008,Z2351,Z2351⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z544 79),Z5153,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6494,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7228 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3463⟩,⟨⟨(R Z723 u110 110),(R (R Z5721 u32 32) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨Z2859,(R Z7440 u110 110),Z2859,Z2859⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z5727 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z6719,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z7450,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z175 84),Z3886,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1065,Z5955,Z1065,Z1065⟩,⟨(R u104 Z2077 104),(R Z6901 u82 82),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z3095 u44 44),(R Z7763 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4858 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R Z6186 u82 82),Z1341,Z1341⟩,⟨Z2362,(R (R Z7028 u44 44) u108 108),Z2362,Z2362⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z556 79),Z5164,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R (R Z5750 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R Z6751 u82 82),Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4426 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1096 22),(R Z6022 u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2116 106),Z6923,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,(R Z7815 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4991 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z6219 u82 82) u110 110),Z1392,Z1392⟩,⟨Z2454,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2454,Z2454⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z613 u108 108),(R (R Z5456 u32 32) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u106 Z1752 106),(R (R Z6582 u44 44) u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2672 u20 20),(R Z7262 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5792,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6791 u118 118),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u90 Z2998 90),(R Z7665 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z269,(R (R Z4532 u32 32) u96 96),Z269,Z269⟩,⟨Z1181,Z6072,Z1181,Z1181⟩,⟨(R Z2214 u44 44),Z6968,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3194⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5044,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1447,(R (R Z6330 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z7134,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3351⟩,⟨⟨(R u79 Z658 79),(R (R Z5606 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R (R Z6655 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z7305 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,Z5856,Z961,Z961⟩,⟨(R u104 Z2060 104),(R (R Z6858 u44 44) u108 108),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7723 u44 44) u108 108) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z6110,Z1287,Z1287⟩,⟨Z2313,Z6992,Z2313,Z2313⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5139 u32 32) u96 96),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u22 Z1508 22),(R (R Z6432 u44 44) u108 108),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2546 49),(R Z7192 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨Z703,(R (R Z5708 u32 32) u96 96),Z703,Z703⟩,⟨(R u104 Z1845 104),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2815 63),(R (R Z7393 u110 110) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z5731 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z6723,Z1905,Z1905⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z7479 u44 44) u108 108) u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z182,Z4018,Z182,Z182⟩,⟨(R Z1072 u86 86),Z5978,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2081 104),(R Z6907 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3101,(R Z7774 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4868,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,(R Z6196 u82 82),Z1356,Z1356⟩,⟨(R Z2369 u42 42),(R (R Z7032 u110 110) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨Z567,Z5178,Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6550 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z5757,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1941,(R Z6755 u82 82),Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z7639 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z6035 u82 82),Z1129,Z1129⟩,⟨(R u106 Z2172 106),Z6933,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5006 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R Z6228 u82 82) u118 118),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R Z2478 u40 40),(R Z7066 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z617 u108 108),(R (R Z5461 u32 32) u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u106 Z1758 106),(R Z6594 u118 118),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2683 84),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5807,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1999 u40 40),(R (R Z6824 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3005 106),(R (R Z7679 u44 44) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z288,(R (R Z4540 u32 32) u96 96),Z288,Z288⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z6082 u44 44) u108 108),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2231,Z6973,Z2231,Z2231⟩,Z3198⟩,⟨⟨(R u90 Z491 90),Z5050,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1481,(R Z6335 u110 110),Z1481,Z1481⟩,⟨(R u113 Z2531 113),(R Z7150 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨Z671,Z5643,Z671,Z671⟩,⟨Z1813,Z6663,Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z7344,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5864,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2064 104),(R (R Z6875 u44 44) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3056 127),(R (R Z7728 u110 110) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4766,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1320 90),(R (R Z6151 u44 44) u108 108),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2338,Z6998,Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z524 15),(R (R Z5144 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1532 90),Z6456,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2550 49),(R (R Z7198 u82 82) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3439⟩,⟨⟨Z711,(R (R Z5713 u32 32) u96 96),Z711,Z711⟩,⟨(R u104 Z1851 104),(R (R Z6688 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2841 127),Z7424,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R (R Z5742 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1918,Z6728,Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R (R Z7484 u110 110) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z189,(R (R Z4079 u32 32) u96 96),Z189,Z189⟩,⟨(R u22 Z1082 22),Z5998,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2104 u42 42),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3112,(R (R Z7790 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u88 Z393 88),Z4894,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R Z6204 u82 82),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7036 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨Z582,Z5188,Z582,Z582⟩,⟨Z1712,Z6558,Z1712,Z1712⟩,⟨Z2645,(R Z7248 u82 82),Z2645,Z2645⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z5782,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1946 u40 40),(R (R Z6762 u82 82) u118 118),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2966,(R (R Z7647 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z244,(R (R Z4516 u32 32) u96 96),Z244,Z244⟩,⟨(R Z1153 u24 24),Z6043,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6937,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),(R Z7852 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5010 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z6276 u44 44) u108 108),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2510 49),(R Z7080 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),Z5503,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,(R (R Z6611 u44 44) u108 108),Z1783,Z1783⟩,⟨(R u84 Z2691 84),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨(R Z939 u20 20),Z5813,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2006 104),(R Z6837 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z3009 90),(R Z7685 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4548 u32 32) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1259 u26 26),Z6090,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2238 u108 108),Z6979,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3202⟩,⟨⟨(R u90 Z497 90),Z5055,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1491,Z6346,Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z7168 u110 110) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨Z691,(R (R Z5655 u32 32) u96 96),Z691,Z691⟩,⟨Z1818,(R (R (R Z6674 u44 44) u108 108) u110 110),Z1818,Z1818⟩,⟨Z2767,(R (R Z7357 u44 44) u108 108),Z2767,Z2767⟩,Z3647⟩⟩,⟨⟨⟨Z154,Z3878,Z154,Z154⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5871,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2068 104),(R Z6881 u118 118),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3063 127),(R Z7737 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4849 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1327 90),(R Z6162 u118 118),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2345 u110 110),(R Z7005 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z531 15),Z5148,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6482,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R Z7217 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨(R Z720 u110 110),(R (R Z5717 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1868 u108 108),(R Z6702 u118 118),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2850 127),Z7434,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),(R (R Z5746 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6738,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4148 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1086 22),(R (R Z6011 u44 44) u108 108),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2110 106),(R Z6916 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R (R (R Z7808 u44 44) u108 108) u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4910 u32 32) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1387,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z602,(R (R Z5432 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1736 u42 42),Z6566,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,(R Z7254 u82 82),Z2664,Z2664⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z5787,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1951 104),Z6783,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7655 u44 44) u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4520 u32 32) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1159 88),Z6062,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2203,Z6960,Z2203,Z2203⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z480 u26 26),Z5020,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6314,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2518 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨(R u79 Z647 79),(R (R Z5600 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R Z6622 u118 118),Z1789,Z1789⟩,⟨(R u49 Z2706 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z949 84),Z5828,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,Z6845,Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z7695 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4601,Z300,Z300⟩,⟨(R u90 Z1265 90),Z6098,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R (R Z6987 u44 44) u108 108),Z2300,Z2300⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R (R Z5116 u32 32) u96 96),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1496,Z6426,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩,⟨⟨Z695,(R (R Z5661 u32 32) u96 96),Z695,Z695⟩,⟨Z1834,(R (R Z6679 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2774,(R Z7375 u118 118),Z2774,Z2774⟩,Z3654⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1025 22),Z5915,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2073 104),Z6889,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3084,(R Z7746 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4854 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z6174 u82 82),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2352,(R Z7012 u110 110),Z2352,Z2352⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z545 79),Z5156,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6495,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7229 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3464⟩,⟨⟨(R u15 Z726 15),(R (R Z5722 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1892,(R Z6714 u82 82),Z1892,Z1892⟩,⟨Z2860,Z7441,Z2860,Z2860⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R (R Z5728 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,Z6720,Z1899,Z1899⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7451 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z176,Z3978,Z176,Z176⟩,⟨Z1069,Z5959,Z1069,Z1069⟩,⟨(R u104 Z2078 104),(R Z6902 u82 82),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R Z3096 u44 44),(R (R Z7764 u110 110) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z380,Z4859,Z380,Z380⟩,⟨Z1343,(R Z6190 u82 82),Z1343,Z1343⟩,⟨Z2363,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2363,Z2363⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z557 79),Z5166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6539,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7238 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R (R Z5751 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1932,(R Z6752 u82 82),Z1932,Z1932⟩,⟨(R u113 Z2952 113),(R (R (R Z7625 u44 44) u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4428 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z6026,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2135,(R (R Z6927 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u63 Z3126 63),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5002 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z6220 u82 82) u110 110),Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7049 u82 82) u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z614 u108 108),(R (R Z5458 u32 32) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z1753 106),(R (R Z6583 u44 44) u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2673 u20 20),(R (R Z7263 u82 82) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5802,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z6813 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7673 u44 44) u108 108),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z275,(R (R Z4534 u32 32) u96 96),Z275,Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6078,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2215,(R Z6969 u118 118),Z2215,Z2215⟩,Z3195⟩,⟨⟨Z486,Z5047,Z486,Z486⟩,⟨Z1471,(R (R Z6331 u44 44) u108 108),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z7135 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩,⟨⟨(R u79 Z659 79),(R (R Z5607 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,(R (R Z6656 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z7330 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z5857,Z969,Z969⟩,⟨(R u104 Z2061 104),(R Z6859 u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),(R (R Z7724 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4740 u32 32) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1315 90),Z6130,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2317,Z6993,Z2317,Z2317⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨Z512,(R (R Z5140 u32 32) u96 96),Z512,Z512⟩,⟨(R u22 Z1509 22),Z6438,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2547 49),(R Z7193 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩,⟨⟨Z705,(R (R Z5709 u32 32) u96 96),Z705,Z705⟩,⟨Z1847,(R (R (R Z6684 u44 44) u108 108) u118 118),Z1847,Z1847⟩,⟨(R u63 Z2826 63),Z7413,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z743 79),(R (R Z5739 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z6725,Z1906,Z1906⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7480 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u84 Z183 84),Z4034,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u86 86),Z5990,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2082 104),(R Z6908 u82 82),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3106,(R (R (R Z7787 u44 44) u108 108) u110 110),Z3106,Z3106⟩⟩,⟨⟨Z390,Z4872,Z390,Z390⟩,⟨Z1364,(R Z6198 u82 82),Z1364,Z1364⟩,⟨(R Z2370 u42 42),(R Z7033 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3259 127)⟩,⟨⟨Z576,Z5183,Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6551 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7245 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z5758,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1942,(R (R (R Z6759 u44 44) u82 82) u108 108),Z1942,Z1942⟩,⟨(R u113 Z2958 113),(R Z7641 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4513 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R Z6036 u82 82),Z1142,Z1142⟩,⟨(R u106 Z2182 106),Z6934,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5007 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),(R Z6230 u82 82),(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7072,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z618,(R (R Z5462 u32 32) u96 96),Z618,Z618⟩,⟨Z1761,Z6598,Z1761,Z1761⟩,⟨Z2687,(R (R Z7281 u82 82) u118 118),Z2687,Z2687⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5810,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2001 u40 40),(R Z6825 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3006 90),(R (R (R Z7680 u44 44) u108 108) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z291,(R (R Z4542 u32 32) u96 96),Z291,Z291⟩,⟨Z1235,(R (R Z6083 u44 44) u108 108),Z1235,Z1235⟩,⟨Z2235,Z6974,Z2235,Z2235⟩,Z3199⟩,⟨⟨(R u106 Z492 106),Z5051,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1482,Z6338,Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨Z688,Z5650,Z688,Z688⟩,⟨Z1814,(R Z6668 u118 118),Z1814,Z1814⟩,⟨(R Z2750 u118 118),(R (R Z7348 u44 44) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R u84 Z1004 84),Z5865,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2065 104),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),(R Z7730 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4802 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1321 90),(R (R Z6152 u44 44) u108 108),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2342 u110 110),(R Z6999 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z525 15),(R (R Z5145 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1533 90),Z6470,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),(R Z7199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3452⟩,⟨⟨Z714,(R (R Z5714 u32 32) u96 96),Z714,Z714⟩,⟨(R u104 Z1856 104),(R Z6690 u110 110),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2846 127),(R (R Z7429 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R (R Z5743 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1919,(R Z6729 u118 118),Z1919,Z1919⟩,⟨(R u49 Z2927 49),(R Z7486 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z194,(R (R Z4080 u32 32) u96 96),Z194,Z194⟩,⟨(R u22 Z1083 22),Z6006,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2105 u42 42),(R (R Z6913 u82 82) u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3115,(R Z7791 u110 110),Z3115,Z3115⟩⟩,⟨⟨(R u104 Z394 104),Z4899,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1377,(R Z6210 u82 82),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3264⟩,⟨⟨(R Z588 u44 44),Z5189,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1733 u42 42),(R Z6562 u118 118),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2647,(R Z7249 u82 82),Z2647,Z2647⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z5783,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1947 u40 40),(R Z6763 u82 82),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2976,(R Z7648 u110 110),Z2976,Z2976⟩⟩,⟨⟨Z247,(R (R Z4517 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1154 u24 24),Z6044,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6941 u44 44) u108 108),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5011 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1428 84),(R Z6286 u118 118),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2511 49),Z7107,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3319⟩,⟨⟨(R u15 Z634 15),(R (R Z5587 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R (R Z6612 u44 44) u108 108),Z1786,Z1786⟩,⟨(R u84 Z2693 84),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z5814,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2007 104),Z6840,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7687 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4550 u32 32) u96 96),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1260 u26 26),(R Z6094 u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),(R Z6980 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3203⟩,⟨⟨(R u106 Z498 106),Z5056,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1492,Z6410,Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R Z7173 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3394⟩,⟨⟨Z692,(R (R Z5658 u32 32) u96 96),Z692,Z692⟩,⟨Z1821,(R (R (R Z6675 u44 44) u108 108) u110 110),Z1821,Z1821⟩,⟨(R u22 Z2768 22),(R Z7360 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3649⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5872,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2069 104),(R Z6883 u118 118),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3068,(R Z7739 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4850 u32 32) u96 96),Z349,Z349⟩,⟨(R u90 Z1330 90),(R Z6163 u118 118),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,Z7006,Z2347,Z2347⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z539 79),Z5149,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1553,(R Z6486 u118 118),Z1553,Z1553⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3460⟩,⟨⟨(R Z721 u110 110),(R (R Z5719 u32 32) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1871,Z6706,Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z7435,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R (R Z5747 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,(R (R Z6743 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u113 Z2940 113),Z7594,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4174,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1093 22),(R (R Z6012 u44 44) u108 108),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2112 106),Z6917,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3121 u108 108),(R (R Z7809 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z406,Z4919,Z406,Z406⟩,⟨Z1388,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z603,(R (R Z5443 u32 32) u96 96),Z603,Z603⟩,⟨(R Z1737 u42 42),Z6568,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2669 u20 20),(R (R Z7255 u82 82) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u96 96),Z5788,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z1954 104),Z6784,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7658 u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z262,(R (R Z4522 u32 32) u96 96),Z262,Z262⟩,⟨(R u88 Z1161 88),Z6063,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2204,Z6961,Z2204,Z2204⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5024,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6318,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2524 49),Z7129,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R u79 Z648 79),(R (R Z5602 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z6623 u118 118),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z7291 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z950 84),Z5831,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2057 104),(R Z6846 u118 118),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3025 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4606,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1267 90),(R Z6102 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,Z6989,Z2303,Z2303⟩,(R Z3225 u118 118)⟩,⟨⟨(R u90 Z502 90),Z5122,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1497,Z6428,Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨Z696,(R (R Z5662 u32 32) u96 96),Z696,Z696⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6680 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2808 63),(R Z7386 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3660⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3883,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,(R (R Z5934 u44 44) u108 108),Z1049,Z1049⟩,⟨(R u104 Z2074 104),Z6891,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,(R (R (R Z7759 u44 44) u108 108) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4855 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6175 u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2356,(R Z7014 u118 118),Z2356,Z2356⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z550 79),Z5160,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6512,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2607 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3465⟩,⟨⟨(R u15 Z727 15),(R (R Z5723 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨Z2870,(R Z7442 u118 118),Z2870,Z2870⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28358 ok28358)
