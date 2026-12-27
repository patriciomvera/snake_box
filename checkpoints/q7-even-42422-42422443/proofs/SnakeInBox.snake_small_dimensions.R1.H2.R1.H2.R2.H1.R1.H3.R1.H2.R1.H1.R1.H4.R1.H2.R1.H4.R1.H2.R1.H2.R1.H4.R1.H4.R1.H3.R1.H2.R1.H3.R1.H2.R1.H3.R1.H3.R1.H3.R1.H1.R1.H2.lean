import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33497 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 801722102230433812) (lf 90117)) (node (lf 6509830173) (lf 79171279978512) (lf 1098986069003436100) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 981890278326222912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 134153237332038) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 118759201587236) (lf 2885787659)) (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 12765696389844702937114) (lf 909801897895477256) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050869) (lf 1098953083653816328) (lf 17249050869) (lf 17249050869))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 882796791127900198) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 837765192095219752) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 118757188689940) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 990899679288393736) (lf 3440913) (lf 3440913))) (node (node (lf 7969822190145161576584) (lf 112163273048140) (lf 9002956961756329164850) (lf 7969822190145161576584)) (node (lf 614467) (lf 927837187193028654) (lf 614467) (lf 614467)) (node (lf 7449960495) (lf 860288695843356722) (lf 7449960495) (lf 7449960495)) (node (lf 3211591) (lf 882806686598234124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3506559) (lf 7453367392674450538516) (lf 1335435)) (node (lf 319523) (lf 9150449830861283524624) (lf 8560235117180634153034) (lf 319523)) (node (lf 16107798672) (lf 8043744298613848326220) (lf 16107798672) (lf 16107798672)) (node (lf 13872528070710259515448) (lf 120960372695122) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797112474236461060) (lf 107212853379100) (lf 945863679390810148) (lf 9887797112474236461060)) (node (lf 102816619585683) (lf 1116976278525444120) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766861) (lf 1098983321566609416) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 801715503818375176) (lf 2105591) (lf 2105591))) (node (node (lf 702645114753925252) (lf 1080971125167358006) (lf 1098999266498478118) (lf 702645114753925252)) (node (lf 136901614297241) (lf 102261024309288) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040927463) (lf 122607894986788) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 9002956938666584981512) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 13087014996) (lf 9002893914660080746552) (lf 14698373275)) (node (lf 6912860231) (lf 864791189650931766) (lf 6912860231) (lf 6912860231)) (node (lf 1657395039200723052) (lf 1004410481391730744) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539279) (lf 14764523532) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000343173) (lf 878301992559493136) (lf 972892978165727252) (lf 10000343173)) (node (lf 1035927981531652258) (lf 9298275985030361579536) (lf 9003056058540317540434) (lf 1035927981531652258)) (node (lf 981902380672499858) (lf 117654187327572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956185305) (lf 134154915668084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892706439) (lf 107215269134376) (lf 118761349333028) (lf 13892706439)) (node (lf 1387172460663029796) (lf 7527055294175667142684) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827023) (lf 12818366476) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8560036922513145774088) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 918841539252813888) (lf 1044942872669356074) (lf 14429642899)) (node (lf 1581243) (lf 112156629106728) (lf 1581243) (lf 1581243)) (node (lf 7584161833) (lf 127556167467044) (lf 7584161833) (lf 7584161833)) (node (lf 3260715) (lf 81368558239756) (lf 3260715) (lf 3260715))) (node (node (lf 14832345237) (lf 131954482479200) (lf 1044953873154637880) (lf 14832345237)) (node (lf 99739700883462732043010058) (lf 864793388674187322) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 122608700407876) (lf 7718199347) (lf 7718199347)) (node (lf 3539291) (lf 127550597431308) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541129293831) (lf 1116999919636250640) (lf 882796790993436708) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 1134990677302902808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311441748119) (lf 127558314950719) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 1099005867393450088) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 878301994572759086) (lf 1044926379994726438) (lf 1319057)) (node (lf 135802102669479) (lf 9150449837458353291292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 122605478952980) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 990889783683596296) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 1080969474624847936) (lf 7453367409167124955186) (lf 119307280507017)) (node (lf 1564859) (lf 138546787385384) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 91266713640998) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 127550328438796) (lf 3506491) (lf 3506491))) (node (node (lf 1564833) (lf 684626314640162832) (lf 972888583340376132) (lf 1564833)) (node (lf 8634058123378647646346) (lf 927847081992372288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 1098986069003329604) (lf 8389599349) (lf 8389599349)) (node (lf 3342697) (lf 747678904822841364) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 801722104780570644) (lf 155659)) (node (lf 4362346513) (lf 6862972500923845558288) (lf 120960372588614) (lf 4362346513)) (node (lf 16040714383) (lf 1080969471202164800) (lf 16040714383) (lf 16040714383)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 1098976173398310948) (lf 13624270987)) (node (lf 1581201) (lf 9150503878454858579992) (lf 1581201) (lf 1581201)) (node (lf 138003542139083) (lf 1004418174752014344) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 6567707497755597504520) (lf 1056891) (lf 1056891))) (node (node (lf 46731190509587) (lf 864791194952532022) (lf 9002893904764476096550) (lf 46731190509587)) (node (lf 4362543145) (lf 95663954444328) (lf 4362543145) (lf 4362543145)) (node (lf 6778560549) (lf 122610311659540) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 909801896486158344) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 113262784577614) (lf 1044956071775240242) (lf 3959660571)) (node (lf 1728707) (lf 1135002771931168814) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 909824987639660594) (lf 16175194343) (lf 16175194343)) (node (lf 3424585) (lf 120958627545100) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 107215269134371) (lf 882786898073387028) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918813495263854608) (lf 118760812675146) (lf 1466531)) (node (lf 47834460741651) (lf 1080976068271931468) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905775554793) (lf 1044957723190165586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 107759387836452) (lf 3154255887)) (node (lf 1089973376418857106) (lf 864776894657396764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138553297944780) (lf 81370235961356) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056439) (lf 909801896485879816) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 878307492936286266) (lf 828760191729549354) (lf 85771907383428)) (node (lf 1116998273120780440) (lf 918839882200645672) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781927) (lf 12818366500) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1098997065461956616) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 138551552344148) (lf 120958627659832) (lf 18143888187405)) (node (lf 7047012421) (lf 9150449851752004452406) (lf 7047012421) (lf 7047012421)) (node (lf 16175194345) (lf 1004413779926663224) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 118760812396556) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1044953870738718740) (lf 1105927)) (node (lf 31338833174565) (lf 7526974227183351070744) (lf 127557845221480) (lf 31338833174565)) (node (lf 64327135158341) (lf 138546787385428) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360920) (lf 127558315901032) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9346855575561) (lf 13086916648) (lf 127557845188644) (lf 9346855575561)) (node (lf 31339772796951) (lf 9297942725255005323292) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922144) (lf 14496292876) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969249) (lf 882780298319052808) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 105564055699520) (lf 127557845188650) (lf 1253401)) (node (lf 2072763) (lf 113255335444520) (lf 2072763) (lf 2072763)) (node (lf 136905372803301) (lf 14966161444) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440943) (lf 120956211331084) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 136352529055840) (lf 120958627971128) (lf 270351)) (node (lf 120410416455883) (lf 9150449853951027707962) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 81366679322644) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677860873) (lf 107212584583192) (lf 120957419438116) (lf 1677860873)) (node (lf 10994736874783047434250) (lf 783709903683698712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568621101206) (lf 74773166325768) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16846250203) (lf 74769206706184) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 878307492130979886) (lf 972875387187380262) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 8855355975473992138780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 1004403881905946644) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 7231952413996934955016) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394325) (lf 1116998268757762112) (lf 8560172053591711318066) (lf 119307817394325)) (node (lf 1441187619047669792) (lf 9297978763947629002798) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 68727060930661) (lf 105015306240042) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 828753594659684364) (lf 3408193) (lf 3408193))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 972892981386952772) (lf 1564827)) (node (lf 42336231399437) (lf 8855365002464456196160) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566549) (lf 115461539381318) (lf 8389566549) (lf 8389566549)) (node (lf 3342701) (lf 7748380189865518874644) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 7453313349478921994260) (lf 1204357)) (node (lf 10805813393) (lf 7084387473004291375120) (lf 14496399430) (lf 10805813393)) (node (lf 13893214353) (lf 9298239982621621616704) (lf 13893214353) (lf 13893214353)) (node (lf 16577781975) (lf 1044946177043005514) (lf 16577781975) (lf 16577781975))) (node (node (lf 42332338626571) (lf 837759151358033948) (lf 945857082320945188) (lf 42332338626571)) (node (lf 131954281660560) (lf 963853888913047576) (lf 131954281660560) (lf 131954281660560)) (node (lf 120410684874907) (lf 120955406639112) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074117) (lf 927848737836482614) (lf 1098969576328708134) (lf 46730922074117)) (node (lf 8120639529) (lf 100061195714600) (lf 8120639529) (lf 8120639529)) (node (lf 134155989721284) (lf 81371108990996) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490073) (lf 74774039019528) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 113262784675918) (lf 1098976173398786098) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 1116988373153349678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 120958225211442) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 107756837699596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 120956211740692) (lf 2483101701)) (node (lf 25841275035655) (lf 1080943082922999824) (lf 1044946171472969802) (lf 25841275035655)) (node (lf 102158438020456222141603906) (lf 963883575726997582) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775456441) (lf 14765719647) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 107214061027368) (lf 14764523556) (lf 5301985295)) (node (lf 7852204083) (lf 963856087935942684) (lf 7852204083) (lf 7852204083)) (node (lf 138553297830044) (lf 14965571596) (lf 138553297830044) (lf 138553297830044)) (node (lf 2023647) (lf 74774038741000) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 107214866645050) (lf 1098976173398310954) (lf 5838675991)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 7584161895) (lf 115455096930340) (lf 7584161895) (lf 7584161895)) (node (lf 3211559) (lf 1044909887589253128) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 1135024766928781398) (lf 8560199078488010473528) (lf 1279038238836817932)) (node (lf 180326886850568) (lf 100062001266742) (lf 180326886850568) (lf 180326886850568)) (node (lf 1974505) (lf 1044940129259290680) (lf 1974505) (lf 1974505)) (node (lf 3359063) (lf 120960372588556) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 927848735286345744) (lf 120956212051988) (lf 4765048839)) (node (lf 57728185999399) (lf 783709901133512728) (lf 1099005867192123496) (lf 57728185999399)) (node (lf 1531287650685304900) (lf 1135024762163822678) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445854497302006923448) (lf 134155184103540) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1224996691971784716) (lf 10939531304) (lf 14764834852) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 7084387479601361141788) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 127556167467020) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 1044909887320309768) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428900450345598996) (lf 981890277923356707) (lf 828760192669122610) (lf 10330428900450345598996)) (node (lf 16980123805) (lf 131948912214056) (lf 16980123805) (lf 16980123805)) (node (lf 136355080093924) (lf 860288695038050342) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424565) (lf 91262015537164) (lf 3424565) (lf 3424565))) (node (node (lf 778267) (lf 1135039060579942512) (lf 1098979471933669432) (lf 778267)) (node (lf 120410282221707) (lf 9150566947541339553850) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315699) (lf 120959433171012) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 81368558370836) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432583) (lf 918823944382414872) (lf 97859890659364) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 819738700702728216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564376728) (lf 860288693024784392) (lf 14564376728) (lf 14564376728)) (node (lf 1711438235534573684) (lf 828737101985054728) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10403094675) (lf 107214061338670) (lf 9002812839971183280166) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1080949679992766492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 81368558592020) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 972878683709046792) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349897) (lf 927853686511222860) (lf 945853783786176562) (lf 101715631349897)) (node (lf 1581241) (lf 7896071250339426730030) (lf 1581241) (lf 1581241)) (node (lf 13429788193594314408012) (lf 111063492804650) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522881) (lf 4697964556) (lf 3522881) (lf 3522881))) (node (node (lf 1826967) (lf 8855139796094808195088) (lf 1044953873959944260) (lf 1826967)) (node (lf 1495254455082844172) (lf 105559559405632) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1135043461982863588) (lf 14967046214) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3482023) (lf 747678909252026388) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 8560117993903508357140) (lf 1204359)) (node (lf 12953329809) (lf 7896071233846752313360) (lf 127550597431366) (lf 12953329809)) (node (lf 13826097296) (lf 963882476215369804) (lf 13826097296) (lf 13826097296)) (node (lf 70926621122665) (lf 122609103372362) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000833945388945089052676) (lf 918841536836894748) (lf 101162317971492) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 963853889584152600) (lf 3959840787) (lf 3959840787)) (node (lf 8191345281055680184474) (lf 1044957718224109576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 666607518889443336) (lf 974943) (lf 974943))) (node (node (lf 5704425477) (lf 981891933365026870) (lf 120960775929894) (lf 5704425477)) (node (lf 66524816023577) (lf 1135007169977434152) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 12818137124) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 909801898767892488) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 972885284000137272) (lf 14698127515)) (node (lf 1026932878448541828) (lf 9298276001523035996206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855513644349823500462) (lf 97863783407666) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408207) (lf 1044942872669356044) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630618117) (lf 107212047712272) (lf 972888580119150612) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1080943082923098128) (lf 1098997070428012626) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 1080977167783559246) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 127558315868264) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 107214866432040) (lf 118760812396580) (lf 13892722831)) (node (lf 3825508373) (lf 1116978477548240924) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 101161445556236) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 7231871349203642138632) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 1080971125435793466) (lf 1044936275599491114) (lf 10268893319)) (node (lf 16845856947) (lf 1135012667535654952) (lf 16845856947) (lf 16845856947)) (node (lf 62129454227497) (lf 14967046180) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457321) (lf 747678904554258444) (lf 3457321) (lf 3457321))) (node (node (lf 14832345243) (lf 1117012567442522202) (lf 990907379091128376) (lf 14832345243)) (node (lf 58829174317131) (lf 981884780768084022) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679219) (lf 1098983324787834936) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 14496399372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 981891930814890000) (lf 1098959680724369428) (lf 11208351879)) (node (lf 57727112224777) (lf 918817891967893528) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 1135039055815114848) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 127550597431391) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187983) (lf 136350381572136) (lf 134148204101668) (lf 1187983)) (node (lf 101717107957927) (lf 864776895999770652) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 134148203995148) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 801715505160667144) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 105559559241763) (lf 8560118010396182773810) (lf 84122774184073)) (node (lf 516155) (lf 1135024762163740712) (lf 516155) (lf 516155)) (node (lf 8255283307) (lf 118760074952742) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 107756703219724) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614215221262) (lf 6420151563962208682000) (lf 120959432966212) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 918839883542921280) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121131123) (lf 1044957722250641476) (lf 8121131123) (lf 8121131123)) (node (lf 3309923) (lf 120956211462164) (lf 3309923) (lf 3309923)))) (node (node (node (lf 83572078723204) (lf 963859940656201752) (lf 134148203560996) (lf 83572078723204)) (node (lf 16040452239) (lf 864774696976515096) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 1004410478170505224) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 118756382703624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161207443) (lf 107214061436974) (lf 990893084231794726) (lf 14161207443)) (node (lf 3825655833) (lf 1080949679992864796) (lf 3825655833) (lf 3825655833)) (node (lf 7852597349) (lf 909808494965243924) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 9002839845076273135624) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 963882483530252364) (lf 1098976173398474802) (lf 6789122479188201341064)) (node (lf 12953526433) (lf 9150449847353957941294) (lf 12953526433) (lf 12953526433)) (node (lf 7584211051) (lf 14967078954) (lf 7584211051) (lf 7584211051)) (node (lf 3260741) (lf 118759201587212) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 837748699420753936) (lf 120959433277508) (lf 1318945)) (node (lf 14832738501) (lf 8043744292016778559552) (lf 14832738501) (lf 14832738501)) (node (lf 138555110105316) (lf 127556167467078) (lf 138555110105316) (lf 138555110105316)) (node (lf 3375481) (lf 81371108556820) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 7748434233061047418900) (lf 286725)) (node (lf 2214797329) (lf 1080943082922639376) (lf 1044946171204288582) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 8855419045659984740416) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 134148203995206) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 1116999920173121560) (lf 120958224842788) (lf 5033271307)) (node (lf 1974447) (lf 9298023787849274884120) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 1004413776705437704) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 666607514057605128) (lf 17249050845) (lf 17249050845))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 7748515307749944885286) (lf 1220629)) (node (lf 31339772715033) (lf 864786790262095912) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 122610043224084) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 8560172030501967134728) (lf 3457297) (lf 3457297))) (node (node (lf 7969822190145161560200) (lf 1080976073842098252) (lf 120960776028210) (lf 7969822190145161560200)) (node (lf 680003) (lf 9150512897748741242926) (lf 680003) (lf 680003)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727)) (node (lf 3227975) (lf 101159767834636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3539327) (lf 972885281584218132) (lf 1597579)) (node (lf 352291) (lf 9298023783451228373008) (lf 9002956974950468698186) (lf 352291)) (node (lf 1728595) (lf 963882476886474828) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 122610312167506) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1171471) (lf 963877533110681628) (lf 118760409694244) (lf 1171471)) (node (lf 837769598262853778) (lf 1134990677303361560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733389981) (lf 1098953083654496264) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 828737101985251336) (lf 2105583) (lf 2105583))) (node (node (lf 702645114753925252) (lf 1135007172595253302) (lf 1044926380263669798) (lf 702645114753925252)) (node (lf 136902151184537) (lf 1080966172666970152) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577798375) (lf 107764957872164) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 120960775684104) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 131954482479188) (lf 909828284765225016) (lf 8043618171440365453450)) (node (lf 5839052807) (lf 8043645207327418089526) (lf 5839052807) (lf 5839052807)) (node (lf 1657395039200723048) (lf 105015709057080) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162451) (lf 127550328717324) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 990907376675209236) (lf 13221568645)) (node (lf 1035923583015338118) (lf 702645107438092312) (lf 127558114541672) (lf 1035923583015338118)) (node (lf 1089988771729391762) (lf 1080981565829988436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185273) (lf 134155385634932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 112163272884264) (lf 120960372588580) (lf 13892968591)) (node (lf 1387172460663029780) (lf 783712102706954268) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 193522637217886) (lf 6375915532) (lf 193522637217886) (lf 193522637217886)) (node (lf 8658034801) (lf 747672312182259720) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 127550328717354) (lf 12282159239)) (node (lf 12953542813) (lf 1080976068271767592) (lf 12953542813) (lf 12953542813)) (node (lf 8121032745) (lf 127550328922148) (lf 8121032745) (lf 8121032745)) (node (lf 3309867) (lf 909808493555515404) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 136347495694371) (lf 118759604715576) (lf 990879889489084564)) (node (lf 99740291179273090748661770) (lf 8043645209526441345082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 1099005860212703244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924423) (lf 1134996725959720976) (lf 91264163037220) (lf 1140924423)) (node (lf 32438747488267) (lf 6862972505321892069400) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568621101266) (lf 105012487356424) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16980599003) (lf 134148204101727) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 837765199141748782) (lf 1098969576328478758) (lf 1204243)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 860285395295158292) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8560090965708674318344) (lf 3285391) (lf 3285391))) (node (node (lf 119309428007063) (lf 1080971125838446656) (lf 7748515314347014651954) (lf 119309428007063)) (node (lf 1564855) (lf 1117024657037197352) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 1098983323579875366) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 7248052236) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 8855121781696298680336) (lf 990902981849858116) (lf 1826977)) (node (lf 8634058124478159274122) (lf 7896134310629814681664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121131109) (lf 1099000917779185732) (lf 8121131109) (lf 8121131109)) (node (lf 3178861) (lf 6567788569145960087572) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 9002812830075578630164) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 783705506442493968) (lf 1098993765584617542) (lf 6509830161)) (node (lf 131405532717199) (lf 1116998268757999680) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 118760812568650) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 878297595318222876) (lf 882806686598234148) (lf 13624369291)) (node (lf 1974465) (lf 9298077831044803428376) (lf 1974465) (lf 1974465)) (node (lf 121510733373595) (lf 118756383383560) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 6789068426640514777096) (lf 1056887) (lf 1056887))) (node (node (lf 5704425491) (lf 864791188510081078) (lf 118758396444710) (lf 5704425491)) (node (lf 4362543129) (lf 1135002771930857512) (lf 4362543129) (lf 4362543129)) (node (lf 16443580645) (lf 1044940126843371540) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 118756383178760) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 120958225317938) (lf 6107144219)) (node (lf 1613893) (lf 963865984212058158) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 118760075051058) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 1044936275599491084) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 105564055560256) (lf 9002893894868871446548) (lf 1089541)) (node (lf 10773348921001831055364) (lf 7896134284241535614992) (lf 1098997069891141706) (lf 10773348921001831055364)) (node (lf 63228026200147) (lf 1117004865827766348) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905775554777) (lf 115455969452114) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301739535) (lf 1080971123422527516) (lf 1098986069003108388) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 918820090991149084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510666272924) (lf 122605478772748) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056431) (lf 118756382900232) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734596) (lf 918841538850160698) (lf 882803388063301674) (lf 85772108734596)) (node (lf 136351858475160) (lf 927847081589604392) (lf 136351858475160) (lf 136351858475160)) (node (lf 1108016365787996326) (lf 14965850148) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309861) (lf 1044956068956667912) (lf 3309861) (lf 3309861))) (node (node (lf 10477894764999764770828) (lf 981902379597906006) (lf 1044936275599605816) (lf 10477894764999764770828)) (node (lf 4765294601) (lf 918834385984782390) (lf 4765294601) (lf 4765294601)) (node (lf 1974511) (lf 118760075100216) (lf 1974511) (lf 1974511)) (node (lf 3342675) (lf 120959835652108) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 864770297789153296) (lf 118757188796436) (lf 2617319431)) (node (lf 22542605918217) (lf 702645110390882328) (lf 1099005866923688040) (lf 22542605918217)) (node (lf 46734814781461) (lf 1135039055815114836) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 14765514860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143082815497) (lf 117660831105064) (lf 14496399396) (lf 18143082815497)) (node (lf 65424767508531) (lf 7084369465202851627036) (lf 65424767508531) (lf 65424767508531)) (node (lf 1585337444088922144) (lf 14765514764) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 74771488653320) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 107215269298240) (lf 1099005860212703274) (lf 31337759285257)) (node (lf 16980074653) (lf 113256140750888) (lf 16980074653) (lf 16980074653)) (node (lf 1117024664621465828) (lf 134148203995172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 1044916484389896204) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 138551552344160) (lf 1098999267706437688) (lf 778273)) (node (lf 129206509478091) (lf 918836585008037946) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 118760409915460) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 801722100888141844) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2751602697) (lf 878297595049787416) (lf 1044926379994693668) (lf 2751602697)) (node (lf 10994736881380117200906) (lf 783709904489005080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951382) (lf 122604673597448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 747672307484426248) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 918841538044854318) (lf 990889785696862246) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 927827291588378652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 882810540257738772) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 828737102924939272) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 1116999922857476160) (lf 882803390747803698) (lf 101715094446217)) (node (lf 1441222253865320504) (lf 837765193840148526) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727060930637) (lf 105015708942378) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 909818389160312844) (lf 3440961) (lf 3440961))) (node (node (lf 1826971) (lf 7526974222785304559632) (lf 990907379896434756) (lf 1826971)) (node (lf 59928551710733) (lf 9150512907644345892928) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028083) (lf 115455096930374) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375473) (lf 972868788909555732) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7748461254658811691028) (lf 1335429)) (node (lf 12953329821) (lf 837748701165731856) (lf 134154915053638) (lf 12953329821)) (node (lf 16174932113) (lf 9298276011418640646208) (lf 16174932113) (lf 16174932113)) (node (lf 16577781943) (lf 1044946171204460618) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559941) (lf 878304192388087836) (lf 118759604289572) (lf 15944059559941)) (node (lf 1466419) (lf 83569326850072) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 122610311561224) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 972858892499451912) (lf 1007727) (lf 1007727))) (node (node (lf 5704458261) (lf 100066497560630) (lf 909818391442309158) (lf 5704458261)) (node (lf 8120639513) (lf 100062001020968) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 122605479493652) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1098953083654291464) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 1080977173353726030) (lf 882806686732550200) (lf 10537361555)) (node (lf 125907840311429) (lf 1135002771931267118) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 122610311905330) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 945863679390810124) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 734172510832263184) (lf 1044916484390305812) (lf 4630585349)) (node (lf 56628540153895) (lf 1134986279256752144) (lf 9003056054142271029322) (lf 56628540153895)) (node (lf 102158438002440724053245970) (lf 113256140800078) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775325369) (lf 14967079128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956875) (lf 100066497314856) (lf 127550328717348) (lf 9731956875)) (node (lf 3422855189) (lf 981870486713860124) (lf 3422855189) (lf 3422855189)) (node (lf 1826911) (lf 122606686879756) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 1098953083654012936) (lf 2023615) (lf 2023615))) (node (node (lf 5838659603) (lf 963877535123947578) (lf 882806686598234154) (lf 5838659603)) (node (lf 11585104751532957909018) (lf 105559559241768) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032807) (lf 122609640030244) (lf 8121032807) (lf 8121032807)) (node (lf 3309863) (lf 9003056017858387312648) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 119857706958938) (lf 909828287046959160) (lf 1279039888305586188)) (node (lf 180326886834184) (lf 1080963973643927606) (lf 180326886834184) (lf 180326886834184)) (node (lf 2105585) (lf 1044936275599810616) (lf 2105585) (lf 2105585)) (node (lf 3408215) (lf 1098993765584617484) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597689991) (lf 107212048072720) (lf 1098999265290518548) (lf 9597689991)) (node (lf 57727112241161) (lf 819738698689347608) (lf 134155183489132) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 1080983764853325914) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854496202495295672) (lf 134155183489119) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1224996691971784712) (lf 13087014952) (lf 134155183489060) (lf 1224996691971784712)) (node (lf 93694038668630720082395158) (lf 837755299040804892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942187) (lf 127550328922124) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 1098953083654062088) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428896601853558792) (lf 981890282822516800) (lf 7453313365971596410930) (lf 10330428896601853558792)) (node (lf 2072733) (lf 136347495596072) (lf 2072733) (lf 2072733)) (node (lf 136355549880550) (lf 1004403883113906214) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359031) (lf 2818867212) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 1135043458626453624) (lf 909834881834991684) (lf 188431)) (node (lf 129206375243915) (lf 918839882737614912) (lf 129206375243915) (lf 129206375243915)) (node (lf 16309182643) (lf 122610312052804) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 909808493555646484) (lf 3162467) (lf 3162467)))) (node (node (node (lf 684626317392527492) (lf 918841536568459288) (lf 101158828195876) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 9150404799263056248856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354006220952) (lf 1004403881100640264) (lf 136354006220952) (lf 136354006220952)) (node (lf 1711438235534573676) (lf 882780298318807048) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 12013707411) (lf 963877534318641198) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 1515577) (lf 1134992876326518812) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 105013293137940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 990893082218528776) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394313) (lf 112155823800355) (lf 118759201751090) (lf 119307817394313)) (node (lf 17248559289) (lf 8043645202929371578414) (lf 17248559289) (lf 17248559289)) (node (lf 13429788191944845590604) (lf 122609103093802) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 127550328487948) (lf 3547567) (lf 3547567))) (node (node (lf 1564815) (lf 9150287701274697891856) (lf 118760410021956) (lf 1564815)) (node (lf 13758980293) (lf 1080969471202066496) (lf 13758980293) (lf 13758980293)) (node (lf 138555110105330) (lf 14765514822) (lf 138555110105330) (lf 138555110105330)) (node (lf 3506545) (lf 9002758786880050085908) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 828743702544842772) (lf 1335431)) (node (lf 864779649611399312) (lf 8043645186436697161744) (lf 1099005860212703302) (lf 864779649611399312)) (node (lf 131955221430416) (lf 981896874993287244) (lf 131955221430416) (lf 131955221430416)) (node (lf 66528306077753) (lf 1098989367538212938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797105876965343236) (lf 927831143905607708) (lf 1098979471933243428) (lf 9887797105876965343236)) (node (lf 7718002739) (lf 8855401009271242670104) (lf 7718002739) (lf 7718002739)) (node (lf 9224371956933029675162) (lf 105012488142856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 9002677715489687502856) (lf 909407) (lf 909407))) (node (node (lf 83418980732527781374738436) (lf 100066497658934) (lf 1044953871946678310) (lf 83418980732527781374738436)) (node (lf 66524279021593) (lf 864793387331960872) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986798663) (lf 14965620772) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 972892977360420872) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 117653516222531) (lf 990899682509619256) (lf 12550627475)) (node (lf 125357547602052) (lf 7084387493895012302902) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 1099000916571226162) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 107759387836428) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 8560199058696801173524) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1116971880478933008) (lf 1044956073922723922) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 1117005965339394126) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641238745) (lf 14497079404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745222795) (lf 105557411561507) (lf 120959835652132) (lf 11745222795)) (node (lf 7852204069) (lf 1134992876326158364) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 122607894986764) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 747672309632122888) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 1116999922454822970) (lf 1098979471933243434) (lf 12282175639)) (node (lf 16845856923) (lf 112155823800360) (lf 16845856923) (lf 16845856923)) (node (lf 66527500738601) (lf 14765514788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506473) (lf 801722100888010764) (lf 3506473) (lf 3506473))) (node (node (lf 10805813397) (lf 1135026963804553306) (lf 8560235107285029503032) (lf 10805813397)) (node (lf 58829979639883) (lf 1080963973644025910) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 1099000916973879352) (lf 7986896979) (lf 7986896979)) (node (lf 3391835) (lf 134154915053580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 89619862126608) (lf 91262283989028) (lf 11208417415)) (node (lf 57728185999369) (lf 83568521183256) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 1135043453861691488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 127558314983528) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805715081) (lf 136352529055784) (lf 801731996492840998) (lf 10805715081)) (node (lf 101717107957911) (lf 7896071240443822080028) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 81370236092436) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 7453286321284087955464) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 105564055797824) (lf 828760195219259442) (lf 101715094462613)) (node (lf 516151) (lf 119853210615848) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 122610043371558) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 111055640756236) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 7084234350616960499728) (lf 1044942872669372484) (lf 1319067)) (node (lf 8634058124478226456770) (lf 8855355995265201438784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727329415253) (lf 107759388057668) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342691) (lf 1044916484390027284) (lf 3342691) (lf 3342691)))) (node (node (node (lf 83572548509830) (lf 963877532842246168) (lf 828760191729549348) (lf 83572548509830)) (node (lf 131403384938639) (lf 7896071238244798824472) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 105012487831560) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 120955405959176) (lf 16980599029) (lf 16980599029))) (node (node (lf 12013756563) (lf 1080959579020197934) (lf 8560118003799113007142) (lf 12013756563)) (node (lf 8120639543) (lf 1116978477548699676) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 7969714099905612644488) (lf 981896874993221667) (lf 8560199075189475590194) (lf 7969714099905612644488)) (node (lf 1597507) (lf 918829987938271278) (lf 1597507) (lf 1597507)) (node (lf 7584211047) (lf 127556167467050) (lf 7584211047) (lf 7584211047)) (node (lf 3293509) (lf 120958224842764) (lf 3293509) (lf 3293509))) (node (node (lf 2214830105) (lf 864770297587630096) (lf 1098999268511744068) (lf 2214830105)) (node (lf 120960038027460) (lf 963875879816708160) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023543) (lf 12818677830) (lf 2023543) (lf 2023543)) (node (lf 3408249) (lf 1098959680723828756) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 972875385979420692) (lf 90119)) (node (lf 4362346521) (lf 1116971880478474256) (lf 1098989367538040902) (lf 4362346521)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 16712130803) (lf 134155384815686) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 89620666974236) (lf 1044932977064558628) (lf 2885902347)) (node (lf 16174817455) (lf 918817893310365720) (lf 16174817455) (lf 16174817455)) (node (lf 138003542139091) (lf 945860934235734024) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 6124985639985762959368) (lf 16980549853) (lf 16980549853))) (node (node (lf 46730922074131) (lf 837769597188259894) (lf 972885282792177702) (lf 46730922074131)) (node (lf 66524279136297) (lf 927837185984806952) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 120959098060820) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 882780301003620360) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1044953872751984690) (lf 1269787)) (node (lf 1614019) (lf 95663954755630) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 909828284765110284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 13086556195) (lf 990899680093700116) (lf 1335443)) (node (lf 417827) (lf 918813494458548240) (lf 120960776224842) (lf 417827)) (node (lf 50033618231379) (lf 8855401037858544992332) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259417144) (lf 1044950575089516626) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973579) (lf 85768349704220) (lf 120959432949796) (lf 1140973579)) (node (lf 1089973376620322978) (lf 783712100156768284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103053766813) (lf 1099000913752653832) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 882780298319003656) (lf 2105567) (lf 2105567))) (node (node (lf 85772108734610) (lf 1135014320695902262) (lf 9003056034351061729318) (lf 85772108734610)) (node (lf 105565532897432) (lf 1116994970222805032) (lf 105565532897432) (lf 105565532897432)) (node (lf 15638257831) (lf 107758515421220) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1044953869933412360) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 136352529055828) (lf 945857082321059896) (lf 1286173)) (node (lf 47834057990151) (lf 864791190456238134) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200706664) (lf 101161445670968) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195219) (lf 7248330764) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221666949) (lf 878304191582781456) (lf 8560235087493820203028) (lf 13221666949)) (node (lf 1035927981061849222) (lf 6420169582758764707864) (lf 14765719660) (lf 1035927981061849222)) (node (lf 1089990970752647314) (lf 119853210615892) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956054201) (lf 127558114336872) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842263877932630150) (lf 113262784528424) (lf 1098993765584617508) (lf 7600842263877932630150)) (node (lf 1499191) (lf 783712103512260636) (lf 1499191) (lf 1499191)) (node (lf 193520556818464) (lf 14965850124) (lf 193520556818464) (lf 193520556818464)) (node (lf 8658034785) (lf 9002758780282980319240) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 927848738507571264) (lf 134148203790378) (lf 14429642887)) (node (lf 16980123835) (lf 1117004865827602472) (lf 16980123835) (lf 16980123835)) (node (lf 108807751488355205487820840) (lf 127558314950692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 945837291111350284) (lf 3326251) (lf 3326251))) (node (node (lf 270363) (lf 136350381572192) (lf 1098997068683182136) (lf 270363)) (node (lf 99740291233316286277107722) (lf 864793389479493690) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 134148204101644) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1140924421) (lf 1135014318145765392) (lf 945847186716147748) (lf 1140924421)) (node (lf 58827831894059) (lf 7084333434206809341976) (lf 58827831894059) (lf 58827831894059)) (node (lf 999917878962176150) (lf 1004384089891045384) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980598971) (lf 134155384815724) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 878304193596047406) (lf 6789203551122010554406) (lf 3422724115)) (node (lf 135801968418983) (lf 918820091528314908) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 801722103908155412) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 801715507710803976) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 1116998268757737507) (lf 972885283597484082) (lf 88520954912905)) (node (lf 1564847) (lf 1135039055815114792) (lf 1564847) (lf 1564847)) (node (lf 137454927306954) (lf 1098969576328912934) (lf 137454927306954) (lf 137454927306954)) (node (lf 3350935) (lf 134148203511820) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 702640709391581200) (lf 8560199085085080240196) (lf 1269911)) (node (lf 1679437) (lf 8043708263219759530048) (lf 1679437) (lf 1679437)) (node (lf 8121131093) (lf 111057050353734) (lf 8121131093) (lf 8121131093)) (node (lf 3244397) (lf 6789149498030877360148) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 7231952420594004721684) (lf 1106053)) (node (lf 6510092321) (lf 9150368766067990708240) (lf 14765719622) (lf 6510092321)) (node (lf 1071978770998050958) (lf 1135012667535917120) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 120959835824202) (lf 16577880279) (lf 16577880279))) (node (node (lf 111061010333835) (lf 819744752848519196) (lf 101159767834660) (lf 111061010333835)) (node (lf 1974417) (lf 7896134288639582126104) (lf 1974417) (lf 1974417)) (node (lf 138003542139035) (lf 122610043125768) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056879) (lf 7231790284410349322248) (lf 1056879) (lf 1056879))) (node (node (lf 1946361877) (lf 878307492667850806) (lf 1044926379994955814) (lf 1946361877)) (node (lf 8120705081) (lf 864791188308672552) (lf 8120705081) (lf 8120705081)) (node (lf 15638241477) (lf 1044916484390510612) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 120955406434312) (lf 3424537) (lf 3424537))) (node (node (lf 3959644179) (lf 981897981551394894) (lf 1098999267303784498) (lf 3959644179)) (node (lf 5704884293) (lf 9150566940944269787182) (lf 5704884293) (lf 5704884293)) (node (lf 16175194287) (lf 122610043469874) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 101162317971468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 113260637044803) (lf 909808493555925012) (lf 872488965)) (node (lf 1368103) (lf 927820694518611984) (lf 1044956073385853002) (lf 1368103)) (node (lf 50033483997203) (lf 1135019264605683788) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905775554745) (lf 1099000918718709842) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301723147) (lf 1116999920441557020) (lf 111055641034788) (lf 5301723147)) (node (lf 3825623077) (lf 927827290380107804) (lf 3825623077) (lf 3825623077)) (node (lf 138553297944732) (lf 12818087948) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 120955406155784) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 927848738104918074) (lf 909824986230177834) (lf 1237015)) (node (lf 1116998273120780440) (lf 105558753935400) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1908841) (lf 111057050353700) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 120955406745608) (lf 3326245) (lf 3326245))) (node (node (lf 1279039888305635348) (lf 117660831187030) (lf 101162318086200) (lf 1279039888305635348)) (node (lf 7047012361) (lf 9150503894947532996662) (lf 7047012361) (lf 7047012361)) (node (lf 17248952553) (lf 122610043519032) (lf 17248952553) (lf 17248952553)) (node (lf 3375445) (lf 1044946171204288524) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764803079) (lf 878307490117713936) (lf 1098997066267262996) (lf 4764803079)) (node (lf 57727112241189) (lf 702645111196188696) (lf 134154915053676) (lf 57727112241189)) (node (lf 64327135158293) (lf 981902372954128470) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 14764834911) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10035172900632860393480) (lf 119857706909736) (lf 134154915053604) (lf 10035172900632860393480)) (node (lf 65424767508503) (lf 819740900531290140) (lf 65424767508503) (lf 65424767508503)) (node (lf 843877) (lf 14764728332) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 909801896485928968) (lf 8657838145) (lf 8657838145))) (node (node (lf 84626873552489231146975240) (lf 963875884313002048) (lf 134148204101674) (lf 84626873552489231146975240)) (node (lf 1581213) (lf 117653516222504) (lf 1581213) (lf 1581213)) (node (lf 1117024664621465828) (lf 134155384815652) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 81371108376588) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 1117024662070427760) (lf 1044936275868319800) (lf 221207)) (node (lf 113813212455051) (lf 102261024522298) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 122610043617348) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 828743699055018004) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2751668233) (lf 878301993096364056) (lf 91266713174052) (lf 2751668233)) (node (lf 1433647) (lf 9297942723055982067736) (lf 1433647) (lf 1433647)) (node (lf 136903762043033) (lf 1004393985495842824) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298289549712696230074) (lf 74769609359368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 8560090982201348735014) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 981870486714220572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7453313342881852227592) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 1135012670153392192) (lf 9002893911361545863218) (lf 119307280490633)) (node (lf 11806492703664705568800) (lf 7527136368864564609070) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 122608700391466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 1044926379994693644) (lf 3473729) (lf 3473729))) (node (node (lf 1237135) (lf 702640712344371216) (lf 8560235113882099269700) (lf 1237135)) (node (lf 59928551661581) (lf 963875879145603136) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028069) (lf 122609640030278) (lf 139104933028069) (lf 139104933028069)) (node (lf 3441009) (lf 990883187419037716) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 972878684514353172) (lf 1597573)) (node (lf 10805780625) (lf 7527136352371890192400) (lf 127558113624134) (lf 10805780625)) (node (lf 16174915729) (lf 927853679062138956) (lf 16174915729) (lf 16174915729)) (node (lf 16577650871) (lf 1044957722653294666) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 120958627545124) (lf 42333143965709)) (node (lf 3959873587) (lf 1080947480969510936) (lf 3959873587) (lf 3959873587)) (node (lf 138003407790235) (lf 1044940126038065160) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 990873291008933896) (lf 1007711) (lf 1007711))) (node (node (lf 1946329093) (lf 107214598209590) (lf 8560235097389424853030) (lf 1946329093)) (node (lf 35737953443865) (lf 1080963973643681832) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986815079) (lf 1099000914557960212) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 972888579313844232) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 7453367412465659838520) (lf 10537361547)) (node (lf 125358017388738) (lf 9150666020136072118318) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040911023) (lf 1044940128856637490) (lf 16040911023) (lf 16040911023)) (node (lf 3457357) (lf 118760409694220) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 878287698908119056) (lf 81371108786196) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 963849491537641488) (lf 1098989367538319434) (lf 88858040197222780681601030)) (node (lf 102158438020455122562727954) (lf 963883576398102606) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283625) (lf 127557845901416) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956871) (lf 107214597963816) (lf 7248330788) (lf 9731956871)) (node (lf 7852154917) (lf 85768349745180) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 105015306240012) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 747672307753074696) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 107214866743354) (lf 118759604289578) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 1080969471201902632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274537) (lf 14497079332) (lf 7047274537) (lf 7047274537)) (node (lf 3326247) (lf 1098953083654602760) (lf 3326247) (lf 3326247))) (node (node (lf 10537361557) (lf 119859854442586) (lf 9002920936257845018680) (lf 10537361557)) (node (lf 1663051) (lf 1116992771199762486) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1044957721445335096) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 14765719564) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 1044916484659019796) (lf 10134560903)) (node (lf 31338833158153) (lf 837753097467265048) (lf 1099005860212736104) (lf 31338833158153)) (node (lf 1531287650685304852) (lf 1117012562409160794) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056315) (lf 134155385667700) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971768328) (lf 131952334995496) (lf 127550597431332) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 7527136358968959959068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 127558314950668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 6789203534629336137736) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330428900450345598984) (lf 981890277923381312) (lf 972878686527619122) (lf 10330428900450345598984)) (node (lf 138551351525532) (lf 138546787287080) (lf 138551351525532) (lf 138551351525532)) (node (lf 136355549880548) (lf 882796792805621798) (lf 136355549880548) (lf 136355549880548)) (node (lf 3408183) (lf 97859890610188) (lf 3408183) (lf 3408183))) (node (node (lf 778263) (lf 5756068777307456864272) (lf 945863679390826564) (lf 778263)) (node (lf 129207314800843) (lf 7896125303430559924288) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 1044942878508122180) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3195235) (lf 945837291111481364) (lf 3195235) (lf 3195235)))) (node (node (node (lf 684626317392527492) (lf 927848735823216664) (lf 4697964580) (lf 684626317392527492)) (node (lf 11745419407) (lf 7527136356769936703512) (lf 11745419407) (lf 11745419407)) (node (lf 136354006220952) (lf 882810539452432392) (lf 136354006220952) (lf 136354006220952)) (node (lf 1711436586065756268) (lf 74771488407560) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 828753595599355942) (lf 14161191059)) (node (lf 4362543159) (lf 963856088607408156) (lf 4362543159) (lf 4362543159)) (node (lf 1876069) (lf 81370236370964) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149))) (node (node (lf 119309428072601) (lf 112163272949836) (lf 120958225006642) (lf 119309428072601)) (node (lf 1581217) (lf 864786792409727022) (lf 1581217) (lf 1581217)) (node (lf 13429788193594314358860) (lf 14497079338) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178821) (lf 828760191729549324) (lf 3178821) (lf 3178821))) (node (node (lf 1826959) (lf 783705503087001616) (lf 1098997069488488516) (lf 1826959)) (node (lf 14832738507) (lf 1116998268757901376) (lf 14832738507) (lf 14832738507)) (node (lf 136355885498596) (lf 14764728390) (lf 136355885498596) (lf 136355885498596)) (node (lf 3539313) (lf 801722100888190996) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 9002839851673342902292) (lf 1597575)) (node (lf 1335331) (lf 864770299735310352) (lf 134148204101702) (lf 1335331)) (node (lf 131955221430416) (lf 112156629172300) (lf 131955221430416) (lf 131955221430416)) (node (lf 13872528070710259515496) (lf 1099000918181838922) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887797112474236461066) (lf 927848736091652124) (lf 107756837699620) (lf 9887797112474236461066)) (node (lf 63225878437907) (lf 981868288093667352) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 74774039224328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 747672307484622856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657363) (lf 107214598307894) (lf 1098997067475222566) (lf 86321931657363)) (node (lf 106115288719513) (lf 102260219002920) (lf 106115288719513) (lf 106115288719513)) (node (lf 7986798631) (lf 122607492284452) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 990907375869902856) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 117660831105108) (lf 8560172056890246201400) (lf 14698111123)) (node (lf 1026932878448541828) (lf 837769592691966006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13577380161132323242088) (lf 882806686598291512) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457359) (lf 1098986069003108364) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 909808495837659156) (lf 4630683653)) (node (lf 100617059360903) (lf 1134986279256850448) (lf 120960372801618) (lf 100617059360903)) (node (lf 133605361344659) (lf 1135020364117311566) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641238713) (lf 14496399455) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 105564055535656) (lf 1044946171204288548) (lf 13892706443)) (node (lf 7852204053) (lf 6862972507520915324956) (lf 7852204053) (lf 7852204053)) (node (lf 1827035) (lf 107758515421196) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 972868788104249352) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 107756837699626) (lf 14429659287)) (node (lf 138001260109979) (lf 963882476215304232) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121098345) (lf 14764728356) (lf 8121098345) (lf 8121098345)) (node (lf 3162411) (lf 828743699054886924) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 9002956965054864048184) (lf 121506840682645)) (node (lf 50033081278475) (lf 1116992771199860790) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 107764957888580) (lf 7986896947) (lf 7986896947)) (node (lf 3473755) (lf 127558113624076) (lf 3473755) (lf 3473755)))) (node (node (node (lf 747680011046158471) (lf 107212048171024) (lf 801731996492808228) (lf 747680011046158471)) (node (lf 10920724715757726105608) (lf 83569326489624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104422856248573974) (lf 9298276037806919712880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 1099005865245966440) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715081) (lf 138549404860456) (lf 828753594659717158) (lf 10805715081)) (node (lf 135802102669491) (lf 864776896805077020) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 122605478903828) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 7748434226463977652232) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 105559559266368) (lf 9002839868166017318962) (lf 119307280507029)) (node (lf 516143) (lf 131948912312360) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 122610311807014) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 14495809548) (lf 3440955) (lf 3440955))) (node (node (lf 1319063) (lf 7526956208386795044880) (lf 107759387852868) (lf 1319063)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389566579) (lf 122608700719172) (lf 8389566579) (lf 8389566579)) (node (lf 3211625) (lf 81371108507668) (lf 3211625) (lf 3211625)))) (node (node (node (lf 83572548509828) (lf 89620398997528) (lf 882803388063301668) (lf 83572548509828)) (node (lf 1071961176664227982) (lf 864774697781821464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12765696389844703002698) (lf 122604673875976) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599005) (lf 1044909887320064008) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 828753598149492774) (lf 14161240211)) (node (lf 35737953558569) (lf 1134992876326617116) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 1004418175557320724) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 7748515291257270468616) (lf 3375377) (lf 3375377))) (node (node (lf 7969822190145161576596) (lf 981896882039767116) (lf 9002920932959310135346) (lf 7969822190145161576596)) (node (lf 565315) (lf 9150503890549486485550) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 127558314950698) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 1044932977064558604) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 918813493921382416) (lf 1044942872938086468) (lf 2214830097)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7248535622) (lf 8121147495) (lf 8121147495)) (node (lf 3424633) (lf 6789203541226405904404) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 8560090972305744085012) (lf 155655)) (node (lf 6509830169) (lf 1134986279256391696) (lf 118761349333062) (lf 6509830169)) (node (lf 13893197967) (lf 9298140903429819285568) (lf 13893197967) (lf 13893197967)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 107212853018652) (lf 97863783039012) (lf 5033517067)) (node (lf 16174669969) (lf 8855355973274968883224) (lf 16174669969) (lf 16174669969)) (node (lf 121510733439131) (lf 945830694914506760) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 666607514460258312) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946329107) (lf 878304194132918326) (lf 8560172046994641551398) (lf 1946329107)) (node (lf 66524279136281) (lf 95663149137960) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 120956211945492) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 9002893888271801679880) (lf 3522833) (lf 3522833))) (node (node (lf 1946378259) (lf 1135019269370642508) (lf 1098997068280528946) (lf 1946378259)) (node (lf 1663171) (lf 1080959575597416494) (lf 1663171) (lf 1663171)) (node (lf 16175194347) (lf 1004410480989077554) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 118759604289548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 10939293736) (lf 8560172037099036901396) (lf 1597587)) (node (lf 1368227) (lf 7896125277042280857616) (lf 1044953874362597450) (lf 1368227)) (node (lf 63227757764691) (lf 981896875395989580) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710125199416) (lf 1044950569250971730) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973575) (lf 107212853477404) (lf 1044942872669356068) (lf 1140973575)) (node (lf 1089971177395601554) (lf 819740897712603164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053652125) (lf 105013292728332) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 74771488604168) (lf 2105535) (lf 2105535))) (node (node (lf 83572884127876) (lf 864793393975787578) (lf 1098969576329019430) (lf 83572884127876)) (node (lf 136352328261814) (lf 1135009369000722472) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 122608700391460) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 118756383490056) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 138549404860500) (lf 118759604404280) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 8855301946572114755638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194345) (lf 122607895101496) (lf 16175194345) (lf 16175194345)) (node (lf 3277139) (lf 134148203790348) (lf 3277139) (lf 3277139)))) (node (node (node (lf 107762072748165) (lf 864770297587589136) (lf 120960775782420) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 7084252369413516525592) (lf 134155184308340) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 131948912312404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136904835801273) (lf 127558113624159) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187857) (lf 10939433000) (lf 14765719588) (lf 1187857)) (node (lf 31339772796967) (lf 9150368772665060474908) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 14497079308) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034753) (lf 828737101985300488) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 105558753935395) (lf 118760812396586) (lf 14429905047)) (node (lf 1532061) (lf 1135019264605519912) (lf 1532061) (lf 1532061)) (node (lf 136905372803303) (lf 12818677796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 118757188075532) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 136347495694403) (lf 1044956072177893432) (lf 270359)) (node (lf 99740291233317385788735498) (lf 8855301948771138011194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 747678904554389524) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 89620398538776) (lf 118758396182564) (lf 22541666230281)) (node (lf 10994736881380318601250) (lf 7527055291976643887128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798002144061571222) (lf 105012487553032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 666607512983797768) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 7231925408891845099558) (lf 5570207763)) (node (lf 135801968418967) (lf 918820092333621276) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892515) (lf 1004400583371014164) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 9002812823478508863496) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 1116998271643877440) (lf 990899682106966066) (lf 101715631349909)) (node (lf 1581121) (lf 1135043453861691432) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 1099000915765919782) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 801731996492808204) (lf 3375425) (lf 3375425))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 9002920942854914785348) (lf 1269903)) (node (lf 59928551710789) (lf 927847082797678656) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389566565) (lf 122609103093830) (lf 8389566565) (lf 8389566565)) (node (lf 3309933) (lf 7231871355800711905300) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 828743699994705940) (lf 1138821)) (node (lf 10805813401) (lf 9297942718657935556624) (lf 127557845188678) (lf 10805813401)) (node (lf 16174932173) (lf 9150666030031676768320) (lf 16174932173) (lf 16174932173)) (node (lf 16577880247) (lf 122610312101962) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559947) (lf 878301993364799516) (lf 909828284765110308) (lf 15944059559947)) (node (lf 16174817425) (lf 927825092565123096) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855819) (lf 120959097962504) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 666607516339306504) (lf 1056863) (lf 1056863))) (node (node (lf 46731190542357) (lf 918841538581725238) (lf 91266713436198) (lf 46731190542357)) (node (lf 3825541145) (lf 918834384642424872) (lf 3825541145) (lf 3825541145)) (node (lf 16443547845) (lf 1044957719029415956) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 1044909887320539144) (lf 3473689) (lf 3473689))) (node (node (lf 3959644171) (lf 113260637192270) (lf 9003056040948131495986) (lf 3959644171)) (node (lf 6778691653) (lf 1080959575597514798) (lf 6778691653) (lf 6778691653)) (node (lf 16040943823) (lf 120959098306610) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 1098979471933243404) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 117660831105059) (lf 118757188485140) (lf 1409359877)) (node (lf 30239724216359) (lf 79171280338960) (lf 120959835930698) (lf 30239724216359)) (node (lf 50033618214931) (lf 9150666036628746534988) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775456473) (lf 14765719743) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5301723143) (lf 1135014318951071772) (lf 14496088100) (lf 5301723143)) (node (lf 3825623061) (lf 85767544438812) (lf 3825623061) (lf 3825623061)) (node (lf 1135028616763637916) (lf 6375637004) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 1044909887320260616) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 102265520816186) (lf 1044932977064558634) (lf 3691192343)) (node (lf 136352328261784) (lf 963875879145439272) (lf 136352328261784) (lf 136352328261784)) (node (lf 66528037642343) (lf 122609103093796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 1098999264485212168) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 1080981571400237142) (lf 1098979471933358136) (lf 1279039888305635340)) (node (lf 7046995977) (lf 927841585239539766) (lf 7046995977) (lf 7046995977)) (node (lf 17248952553) (lf 120959098355768) (lf 17248952553) (lf 17248952553)) (node (lf 3424597) (lf 1098989367538040844) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 927831143100301328) (lf 1044956069761974292) (lf 4764917767)) (node (lf 31338833174537) (lf 8855139800492854706200) (lf 127558113656936) (lf 31338833174537)) (node (lf 64327135043605) (lf 1080981565830070358) (lf 64327135043605) (lf 64327135043605)) (node (lf 9187586568371679461560) (lf 14967079020) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1224988445433233416) (lf 119859854393384) (lf 127558113624100) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 14967078924) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 118756382949384) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330320810210796666888) (lf 963877535526600768) (lf 7231952437086679138354) (lf 10330320810210796666888)) (node (lf 2072769) (lf 6443139112) (lf 2072769) (lf 2072769)) (node (lf 131957033582820) (lf 860285396503117862) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277107) (lf 1098959680723648524) (lf 3277107) (lf 3277107))) (node (node (lf 221199) (lf 1135039058432458864) (lf 9003056044246666379320) (lf 221199)) (node (lf 129207314784459) (lf 1080966172667183162) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315731) (lf 120959433957444) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 882786895388770324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79790579942186610048679940) (lf 864780748853870616) (lf 1098969576328445988) (lf 79790579942186610048679940)) (node (lf 11142112669538808283150) (lf 7084369463003828371480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16644776150) (lf 105012487602184) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 801715503818178568) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 95668451049518) (lf 801732000385220646) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 85768350105628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 1004410478975811604) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7748461248061741924360) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 1135014321366990912) (lf 909824986230341682) (lf 119309428007061)) (node (lf 1441222253865320480) (lf 864786791604420654) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429734148749317144652) (lf 12818366506) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506497) (lf 1098969576328445964) (lf 3506497) (lf 3506497))) (node (node (lf 1564823) (lf 702640713149677584) (lf 120960776175684) (lf 1564823)) (node (lf 1495237412451287052) (lf 981890277923520576) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1135043461982863588) (lf 14496292934) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3457393) (lf 8560036929110215540756) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 990893083023835156) (lf 1138823)) (node (lf 12953329817) (lf 864770298930003984) (lf 134155183489094) (lf 12953329817)) (node (lf 16107815116) (lf 927853679867445324) (lf 16107815116) (lf 16107815116)) (node (lf 2039929) (lf 111057922941002) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 878307490923020316) (lf 1044936275599491108) (lf 9887580933094851559428)) (node (lf 3691405331) (lf 1134990677303263256) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675210) (lf 1044909887320743944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 8559955857719852957704) (lf 974959) (lf 974959))) (node (node (lf 5704491029) (lf 981884785264377910) (lf 9002956955159259398182) (lf 5704491029)) (node (lf 66524816023593) (lf 1116992771199516712) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274567) (lf 105014500835364) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 8560199052099731406856) (lf 3440925) (lf 3440925))) (node (node (lf 12550643867) (lf 1135020366734786638) (lf 7748515317645549535288) (lf 12550643867)) (node (lf 112163408068740) (lf 9298239972726016966702) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040714415) (lf 1044957721042681906) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 120959432949772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 89619861667856) (lf 1098959680724058132) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 981863890047156240) (lf 120960776290386) (lf 88859811120685952419553314)) (node (lf 102158438020456222074355730) (lf 981897974907617358) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283609) (lf 127557845188703) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745239183) (lf 102265520603176) (lf 134148203790372) (lf 11745239183)) (node (lf 7852154901) (lf 1080949679992406044) (lf 7852154901) (lf 7852154901)) (node (lf 778331) (lf 105015708942348) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 6789149491433807593480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 1080966176089964602) (lf 120958627545130) (lf 10268893331)) (node (lf 12550824091) (lf 1116998268757737512) (lf 12550824091) (lf 12550824091)) (node (lf 66528037642341) (lf 14496292900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424553) (lf 81366276538380) (lf 3424553) (lf 3424553))) (node (node (lf 121506572230805) (lf 1080983770423492698) (lf 972892980581646392) (lf 121506572230805)) (node (lf 50033081294923) (lf 963870382258569270) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 105015709368376) (lf 7852679251) (lf 7852679251)) (node (lf 3473751) (lf 127557845188620) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208302727) (lf 981874338628845584) (lf 9003056024455457079316) (lf 11208302727)) (node (lf 57728185999397) (lf 864774695634141208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1531287650685190164) (lf 1117024657037197408) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8389615707) (lf 127556167499880) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 131954482479144) (lf 1099005860212703268) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7600923335263932383260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 134153237331980) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 7231925392399170682888) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10330428900450345582600) (lf 981891934036115520) (lf 990893085037101106) (lf 10330428900450345582600)) (node (lf 532543) (lf 117654187327528) (lf 532543) (lf 532543)) (node (lf 7449976939) (lf 1004410480183771174) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 101158828146700) (lf 3424567) (lf 3424567))) (node (node (lf 778255) (lf 684626310882066448) (lf 118760409710660) (lf 778255)) (node (lf 120410416439435) (lf 8043699256020504772672) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 1044942872669577284) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 118757188206612) (lf 3228003) (lf 3228003)))) (node (node (node (lf 79174032212100) (lf 107212584943640) (lf 127550328487972) (lf 79174032212100)) (node (lf 16040452263) (lf 7600923333064909127704) (lf 16040452263) (lf 16040452263)) (node (lf 16644776088) (lf 882780300131205128) (lf 16644776088) (lf 16644776088)) (node (lf 1711438235534524524) (lf 909801896485683208) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 12013723795) (lf 95668451147822) (lf 972878685722312742) (lf 12013723795)) (node (lf 3825655849) (lf 981870487116922908) (lf 3825655849) (lf 3825655849)) (node (lf 7315726437) (lf 122605479182356) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 828737105475076104) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 963882476215304227) (lf 1044932977064722482) (lf 119309428007049)) (node (lf 2105537) (lf 8855301942174068244526) (lf 2105537) (lf 2105537)) (node (lf 1957999) (lf 14764728362) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 882803388063301644) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627507527822) (lf 819734300642836496) (lf 1044956072983199812) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 1135012667535818816) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554908754148) (lf 14967078982) (lf 138554908754148) (lf 138554908754148)) (node (lf 3252619) (lf 1044916484390076436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 882786895523250196) (lf 1204363)) (node (lf 303139) (lf 8855301925681393827856) (lf 990907380299087946) (lf 303139)) (node (lf 16107815056) (lf 1080976068271833164) (lf 16107815056) (lf 16107815056)) (node (lf 113643749955258445950943288) (lf 118761349439570) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887797112474035109892) (lf 89620667334684) (lf 909834881834975268) (lf 9887797112474035109892)) (node (lf 92487031319406406267060242) (lf 1080947480969609240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956382669815962) (lf 122604674187272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 74769609555976) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 1080963977066709046) (lf 1044956070969933862) (lf 86321931657349)) (node (lf 136902151184567) (lf 981886979388424232) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912794663) (lf 105015708942372) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8560235080896750436360) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 119859854393428) (lf 882806689282687032) (lf 14698111115)) (node (lf 5839118407) (lf 7527136373262611120182) (lf 5839118407) (lf 5839118407)) (node (lf 1657386792662171752) (lf 882806688410271800) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490127) (lf 14496088076) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 819744752043212816) (lf 9002920916466635718676) (lf 4630814725)) (node (lf 819750800901554310) (lf 9150666003643397701648) (lf 1098999269451268178) (lf 819750800901554310)) (node (lf 1089990970954113218) (lf 981902372551442516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641107641) (lf 14967046252) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222791) (lf 105557613084712) (lf 111057922768932) (lf 11745222791)) (node (lf 7852040213) (lf 7084333436405832597532) (lf 7852040213) (lf 7852040213)) (node (lf 1827031) (lf 122608700391436) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 990883186613731336) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 918839888039215168) (lf 118760409694250) (lf 12282159251)) (node (lf 1126004372998078618) (lf 981896874993221672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 14967078948) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 882786895388639244) (lf 3195179) (lf 3195179))) (node (node (lf 14832378013) (lf 131952334995552) (lf 120960776077368) (lf 14832378013)) (node (lf 99740291233317385855918146) (lf 7527136375461634375738) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 107758515437636) (lf 8255332435) (lf 8255332435)) (node (lf 3490139) (lf 14764834828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 828753594659684388) (lf 1122313)) (node (lf 10920940896786378440740) (lf 1116976278524985368) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 135804250415315) (lf 14967078975) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 1099005860212703327) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187977) (lf 138551552344104) (lf 909818389160345638) (lf 1187977)) (node (lf 101717107859607) (lf 8855301932278463594524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 860278798225293332) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 972875385174114312) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 107215269396544) (lf 882803388197666866) (lf 101715094462601)) (node (lf 1581247) (lf 136347495694376) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 1044957720237375526) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 14764245004) (lf 3473723) (lf 3473723))) (node (node (lf 1319055) (lf 684626313834856464) (lf 1098986069003124804) (lf 1319055)) (node (lf 8634004080183119200394) (lf 9298077853035035983936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867093) (lf 1098986074036666436) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228009) (lf 1098959680723779604) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1006739467) (lf 107212585041944) (lf 97861232902180) (lf 1006739467)) (node (lf 1581231) (lf 8855301930079440338968) (lf 1581231) (lf 1581231)) (node (lf 12765696389844703002650) (lf 909832137216704520) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224719069) (lf 74774038544392) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 9002839861568947552294) (lf 14161436819)) (node (lf 35737953558553) (lf 819750793317302312) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 118760074805268) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 972885280778911752) (lf 3408145) (lf 3408145))) (node (node (lf 7969822186296669536392) (lf 112161125564492) (lf 8560235103986494619698) (lf 7969822186296669536392)) (node (lf 581699) (lf 7896134300734210031662) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 134155384815658) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 1098976173398310924) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 79170474672144) (lf 9003056050843736145988) (lf 4362346525)) (node (lf 61028197556295) (lf 9298122889031309770816) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 14966161478) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 7231925398996240449556) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p33497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74121535586c6182c09d82eca3d312d436684c6a20b1b34087933b259e4d52820d041089a11248115041a082113c8f444438712110a881d105089e3faa7f4d3571fd2113c8815357889a11247f3535583fe4d4e0c481aca6a311348f5534f889e11348f647b38d8a12e49a284250f721eec40d880f0f8a1ecc26381c708b54d36362934ba67608049a4c7d1035a1c763b9871ca68f0834997534583221974212847ea6274c4c85244cb896a132a1cdc04307354d0e25f846e8b1314942a845878b12161c279534186c604ec174533f896a1b14263861d267b1f243fec7ff0ff94cee25a8201098d4ce6460932f11a54cde5f98bfd084a300a99ac5250a994cce02b804100e53ebe1f383ed1f5d48fe82991fb089648fa998c6a10d521a1a221c5d30885445e7f9911708964422221c0ff08854cbe25a86cd098e4b045d4532d83b607940bc532b8aba020426a82690fb61d163b28744a653078c0f88178a64f03d42225325802a00740395323a6324c72990c01900e54c7e25f8472a63b015c122531b897a12fc21f53198a52149c35b5317841e05e298ac38901ea110a989cfd90896430a988c38908851bc63e186f0a61f08540c0530d918a21d418a8944a617089c2928240a51f02a41ad857f0d924b143a3c5a30b7b4a3c3a3451d815209ca167c51d0b7a0b3c984c4d504761bac3ed53038d7617843384595a6064c1a2c8c5950b2213ca983c223010209aa7dfcfbf23e20eb48eb4fbf875e0eac9074fab9f563e5c1f38fbea50f02041f59286a60b10141f15303a5161bca980c6a90d3e194297fc6bd0ce14a1e1c0855f250e4be28fcc3e923f14bf601c92f6a5f7076c0f2817aa5f3088c043826aa5ef14041c852a187da14042ae837d0446020401c826b25420e423bdc7c30ef54bd60ed81e503014bce2d785a90d6d4bc6114813901ee091427182a6a5df18fc0b7807d0be60d4419752ed8d0a17ca975c77d0e131d9438452e99e3a3cbc2248f00a5cf1384271866ca5cb045c0d652e38afe0d74054827086df1afc1ab820d06dd4b86360836ca5bf12d436484c8a5bb4a2c39252db8cbe1b3c35b52d98c62190c35b52d7a5ae09541279060a5af43cc125908a8307060c28385032401060e85484ff215505fe0bf81dd03054b5607f844685ab0d6c16a525786ae495a969c76725a3206c3a341ab896a13240d592cf8f8e4b3640787148cc304f40c0465f8cc2197c2794243844e090a965c1cf01a14b260c58480a58f15fc2d152c58afe08bc13952c3896a083492b84c925831dbc3e6c7cf0f994afe09d8217063a060295ec65d03220cca95dc4bd06c219ac35b4399808a0e6295cc5d301fe0a9a956c5c309e6181c2fa47e589aa1f942b948098e4e1bbe40486ee845708ac8e0850d2332142c8e192ad1f0d194e33286b68c9f194c350864e845708ac95bcef1075a469a95ac5b90e514ac61d79198872f0964930422b84564ac429683970a211f963f188070fa508ae84992b1238a08ac3f252b38ab615ba3f2c4df09ba0afc15a901522aa010407980288e7b15742b7472f841e05f2115c22b212600dc7c346db8eee16e63fb87e4845716e402b90f7044213d4849824d045516e684980190092469c8e187250db61f4c39e872f00ae43dc110851706fe4ac48e284f509be136c126823b058a44d42ae84d50b724554155833104d602047c352a1a5421cf2958c50f23320ea48d352af87da3e1a956d093006e471410f84f509be136c1be838b07da144495682bf22aa405407982a9066244d4040855d04d61cf436d87750fc60e442f48572a55b142c84992ab856a4712954c615028e0bb2953c0df00ed4a9693092a38a8215ba3c5c78b2543201c3ba43978046003c1cb91bf87f246fa0b2c017001e01da0acc16502b207da94fc5d10cd60aa294ec615028e119a94dc20103b2131c38f881b0f894a663c588070de5200e31486350d6d04ae38887cf10050496331849a80fb04ac008812480f701f4006807aa52f152c94ac62f0c821ada2bac52505be016c12245718aea133c2b8529381e203bc0fb52658982165c206473584524992375c6eb0e691e163e18784a5231a742d18819251f206c3f5528d900e1e2a1cec38507391dfe36d877e8f2b1fc43ca527f870a49fa945c8070e794a261c283968fbb0dc41974003800600042ae82688f4f04f40fb46e38dc61e9a36fc6df0fb91d3e371874e8f031b7c3c0528787861b9c3a152858ae64a0e3c588070fc54a062b9856f0d7a168a398c8090e6149fe287839ca4fb16c42a7479181e604a2373c6e70f211cfe39888090e7d49ee1c2839aa4f33d642868f60a4ef201c397527581ea04a2939c0d524e31f2c381c7f10e0549be0a08145005149b60a1813f005149ae09c8137005149a633181990935499e05480d297530d5c1b745f981e60a9a2f9c5f909b617ca58bcba9061a0bd41848b169753499c5d482f7166d499e17d8311161929ce539926706260bec537526794e62ea417c8a8094e70c3417a830b14e5499607985c9054d498e0ca819907c146ce93191b307da4652931c3eb07d2467a92fc197032a497a785c3a9075e3c2a930c21f0455497e079802909de0aa292ec05900b607da92dd25b24ba00b40188f36a4bb496c74180371ccd496e0178035007639a292cd24507da3ed292bc20d06d9) (ReplayFast.packedGroup 6 0x4f12a1dc13b02f950e60b6807ca86f136427485f4a86b142c2fa54338f761f1aa18c06701a550be5d481af285b1c6c3b7542b81560342a14c5c726291e663dd8798a84f019c0989426a70315040359380a84f0554a12d3fd01a5508e28785f4a84315cca0fc6fb0fd15076a07936ca837183435b5419876e161420054178b9a1adaa0ac58504e1504e36f8726a82300e404f540f8f961fbc38187c525a202a42bf92c70a3a094c069540d8a1e49ea3d3c4bf0f4d19ce5d4867328171fdc3b45409823e047401454078f6a1172a02c06901a5500e331819927894e4e9c985a0a803082c03493ff89964d7c0aa53fd8e1a1c029fdc72d0ef94fe603480d527ef49c426553f583da05e29f9c65d076e12029f8c0b108054fbe0ff932ea7db19ac24f53eb830e06b29f4c39f0c0604d422e53e782760bb29f2c0ab08060eb42d153e397524edc06853e1a7421682389c7b90e251c7638e8816a7bf06bc9be80d0a7bb077c0f6817aa7b704ec17753d98a4a4f5e02b8242a7ab0f2424c53d38a4a090a9e8c17700f54f3e3608ba8819b4df406653cd833212729e5c57d08014f2603580d2a78f195c24053c5879212729e1d2b50ae54f063f985a2a77f0f240d0866b0939169608781ac8b3f1694346859ea77b07fc9ddc6cb17514ee60558ba901a64ede382876ea76b1b345d453b38a821b249c992c6a76305fc9d7c13b064d4eb638180d2a757142c2a853a98fde168a9d3c1af259e132a9d2c66309394e8e2be839f08054e863b887f48e231c443b7539f82c207da9ced32b00ed4e6e0c586572733109423f53978a824e562be85a2a727132c9c8c7cd0fe54e3e97b80d2a71b1e5c37e538b9d264e2606f807aa70f150496353858b0a09ca9c1c52526394e0606992f70b454dfe0d780d526fb1c0c38c537b8dc61de29bcc65708fd4dde0f68180a6eb132c9b9c67326e31fdc3e3536fa6da4d6693880d28e431d1439053458faa1f12995c05300aa07da991c6e50e3d4c160e980d2a5974b2c0d75273a4e64db297ec1d90fad4bde38387f4a5e3005c03952e18cae1efa964c0ab01a54b0e35f84caa5373a0c2268eb2a4cf03fc2e982a8a4bf003400c8128a3f319c427f8672817f0d9405f482384464caa410c3872609207e25a929a8f6717fc3d942cf84420b3a40ec227264506ae10081aa9037089c9ac44c78d8a131a40cc3572585203e114925e901b12dc9a2480787d647e23ffc3ed25f914761ae851c8fe304ec97847cf86ae4b823e1c37d25ed1efe25b92c884e30d7413842678446099a135c22304d509a61118268878f0e041e347738412499a16bc35b05ad08ee110823a846f088411b4239844208e211ac221046909ce1ae827284df0d7413743c387020f0a169c35b05a50a7e112829e86db0d5c1b6436b86ae0daa1b4c35706d10e461be839088670e0c21943a786fe0e9a218c383086110de1c18436890312dc24044018976100223ec4b708f91c563b987148ee31dcc3b847638ee61d8a3acc7730eb11c1e3b9870683b31f3c0ec471b8f9e1c6a3cfc7cf0f3d1d963e787be8e0b1f3c38247118f9e1c42005c76500151cb63b2872c8df71d9437d46e58f861b9237cc7c30df11ea63e187a88fdf1fc43f7479d8fe21e723a5c7f10e951ce63f887388f5f1ffc3d747518ffe1d423dac7ff0f691e263ff87888fef203c40647bb901e1eea3eac81b0fa91ba640d86e88f73206c3dc47b190361ec23cbc81b0f2d1d6e40d875a8ea7206c3a9478d8fee1e3237bc7f70ded1c8e40387228db3201c36c47a3900e1e8a34ec81f0d391f6e411869c8fb3207434e47d790421a723eac8190d3913563eb84d48fa71f5426a47238fa61352390c7db09a91c7e3ec84d483b31c840ec47158e460762374c71f03b1002e374800a8dcb1b9400546e18dc2002a36ec6dd00151b6636c800a8993080425a84c90f8e203c38a8189035a203432c86710f8a206c3ad82b706670d64199433586b20cd223fc4b708fd116e25c845a88bb12e422e44038976100a1e0c38107810f161c083c4877f0e041df4435870610d2261c4b50985131625a84c4a3d308348f4439b870a0e6a092c4bd02494c76113931ca64f0e24993536d84164b7a9b5c6cd24ad4be62af92f8a5ab174c96a529f84524a7a95ec35925790e661c28398a6d3143493d5269894a49a29b3c045251109f61b2827c881b13042064497897a125a1cac38507290f8e1c383e287bb0e1c1ee43db870e0f6a2fcc2290bf10bae1b182ea85df0d8c17742f186c60bc221fc389087d0cfe1b0833e848b089c1224241844e0902123c227048d0a8e11482a2854f08a415344478712111a220c389088108fe113823e88d712fc2354469897e11a2233c4bf08cd0ba61b182e885db0d8c17642ab84520aaa152c22905490aa611482a887bf0e1c1ef43e1870e0f82222c3890889118e25f846288cb12fc232449f897a127a24dc4bd0935126625e8498893b12f424e5263870e498a9aac32126a94c6e1c4931aa53b12fc94e52b984524ae2954c363255115d61138574a6cb011493f5363838201f29b0c15126bf1f24386c7ff0e194d76845844f2135440e881911ca6b706d40fb511789c617c239bc7ff0e6d1d5e3ff87569fd33fa488b535980b202ec121427b8a52149432540bf8d6e09ec0fb40bb817e02ec014535789ca)) (q (ReplayFast.packedGroup 6 0x4b74769553585720a9c16c8ef8aa67020c1f586d900c6026a888c4db09ea44448a2c3ad216d4446073802b0022087c12c926105721c9415991450096013488843c387d60f0a888d1af22f24444a98c2d9054d451601583830db202041d69144a9c30eb48bc505589b613d4015801107063fdc073905524f3435c7e18f33043e00ac00882b3057254c48c791cf05b24494125804b2296538493050558056004482a82bf21a9415626d9055057e49e282ac0e707060afc75782b7057a421484b82a705520b64198906b20ee0884025855d010251149834ff7a0aa415c7ed8e971e960ad415d9533200e406415482d906623fbc7fb824b25bb157493092dd260d54ce15a82a7200d54c615982a7231d48be30a922ea50b020c2ad83eb250a0f0aa97c037006239caa96c509007e4982a92d525199554ae3988726aa4b0d841af81c12a4953ee2e38483264d32d665694fb196a0acc65355298c7e4bb2a17c1ff285d549e31e8326aa4303b4a9055258d0a0d52a91c685096154862e08434a9d353a43eb551f8c7e17ca402c77110095476363836ca9f753ec6565517a4ee08e2a8ac4e309b61542a81c3910db615baa7dd4f3194e53e415f8cd6a9f30d841b194be8297012c0a5806ea9e70d841b1945ca56b004400c94d89b7b0d941af829099bf4ad42b7474799be1d1c1b183652a291d1e66f94f329f636f43a354f3a9f21d1e66f94ad29e61d1c72b4df981060f0a3a3d4f32a2e334466f8d7b2a0636543a382b31a151d1ea799517192a00c42818df907ca546c3a3926106c609546d8835f064a05bc71a474781021c94395872925161be42dc8269013615bc2b9857f0d7a1d1c28e551b8aba35eaa8cc7e70df253f2a8bccdf29e6350469494ad075a319a63acc751b7b0eb46de55158482135c11f800d24f5544e3a186f9297553e6a7c8cdeaa23171c98854e38ab6538a6fcccdf29be37e2a87c63b0a954be62af872125f131ee1d483af18f5538e2cd856e9bab375427e84fb1a4537566ea85091a8137e6a718df919bd543636f8544aa1701040b68074825704ac0a84bb585fa2ed2a84c1a50961541e27485f0a9c30204a705505801a006409354b386c60d7ca595413a8261512a7cc3af29f1540e1b0836306ca0a9415184e30032091aa7bc36106c6377ca5f8d849bf353dc6ea8df9295a0eac64a5501825253fe1a985f6a9fb020404d54f7a9ee53e4a7dd4ad18e953e61d494ad18f553de1d683af1b79538e66f836306ca538c26b8240a9eb157439154f3a9be337aa78c00d073953be1b1835f14e553b62af83c2a9d700441ce54e3a9c6337a404c80924c153a625d80b103b1539e1fe94e5818e166c20d54e386c60d941ce800d047d5386372872aa9bf0d8c1b2930aa9bb50b40d654db8b62105aa6cc0df00e9535e043855f0789535628794d0a9a7020c04f54d187f20e52a67c50b0c7617bc2718550a99b14341ca54cb86c20d8ca64c0ff0ba60aaaa63c50d298b010c1ce54c3808a4da2a60c36506be3542a5fc5c9054952f6a0f809ea977020404f54b98dee1ca2194c36306be05bc31f8328a96f15bc2688544a95f14340f781e1295d52d607a8126a967345c19354b18a1e0e6aa57d27b1ac601140bc4d638a1a0e6a6acc36506be037c6a8c5b10521353e2e393269a2f1a9c1b186b306be192c324816f0649337e68b8cdf1a9e0d8c1af82ad056a35446b183270c7e356266fc36106c60a94a2e85c919be358c15f8d16a95b0d8c1b294ab80ae08faa54c57f0b41529e1ac86590fa9529609a8603052a0bd416a87cf29471d4c3b353e38d9608249f153fba7f6498221dc43b08d5505e2e89416a94304f40bd5469839e034a3dbc6570d7e0804a2b47b1841602aca3484ca8d1b02ac3db87b10f3a1f14201868d2921527e0d0866b0935527635f9456a93702cc05a8028a9334edc1b654978312196419954958c260bc2a49c6cd292150ae105942aa923082c265548f8c0604d416b548d8eae1d72a45c57d0b414e563f78718a6eb14fc9ca522f828e11aa914c65726e93eae2ff8620900f3eac40391e307da48ba07cc0fd01f207da7dcd2291f720fa48f954898a820ec2a43c04300f1496692c91eea90b1b149ffc20727fd520e1b0819703ed514e09a9452a903011409353b5841a4ed2a01c4a1280515560c592e48aa7154c26b8554a8ff1af4a0ec20b28394b2e0fe87050e364b2aa3dc09528f551f60fe86c9283951ee0fe92c328f349c4068547784164fde9fb80d2a84b07f40868069284a055aa35d46b033a0a8aa3ac04b047551ce0348154a8d74ae4a3582a4a8e304340fd81aca8df0804961546da89a06b2a35c5d109354a7e354929f05d951a620094678f3a1f2aa32c2e90c1e0aa2a31c2952579518614a8332a8bf081ca2b4759826a1d62a2ec0f30545516e0a38468a8b304f4234545789964dc69b886708eb312e41ac8603052a0b543ac87daa6eb1afc9ba545587120e1c24c54538c060b52a28c0190241501e2f4811720a51e6ea03879aa89f4e340694bd18cb2195c5e8537d81a64df40d6544d8e361d82940c16f00f91f4e36f87d28a2b1bcc37c87230fce15ec94085150fa9512e04d94498df61df2a23c26b009651163728742a7d7041c9f5544380824cac014544182d601049958072a87f010c944543d8e1a1dac1b653c58cc6) (q (ReplayFast.packedGroup 6 0x264630c20117c72a6c2654a7b8b3612fc2608c31097a30fc1db8e5b19aa00e474a4a19897e29ec50c8e4907f237645f1837117da4d1c6204be397c62dc46874be382de38e25bfd2eb0235286650c828d16fd2ede5db8e151cb60fac66a4bb7897a13041ed83dd17161364007839d1bb12e2e66a83ed1cb52dfe260841896e3113c2258e611e8238a2515c4c1082d286653d84bf14320bcc515837117f928ae25f9063189d286617984bf09820dc45c586c914322f8c92b876f0eda1f343f7936d14560a045bf85a294331b241b882f3097e15f42d187f50ee24dac5b890ad14312dc6179857d0d92168c3fa877126d61fac9688371097e0a0406f8b2f16e232640588273049635125c5c37105e612fc2608c3517f6481451a828116ae2e2c26084bf186a02c4365857d18c2168c3f592d1258a2edc71c832126854816365857d0412451682a836c96ff12fc260857f0afa2dfa856c6c926da2a6e9c885a295331bdc3704a8d8d960daa53dc4bf15320bcc5468a9b051629ec831c6cd10312a3625f8a990d921304546857d05e6168c3fa877126d60dc453d5055a7521db281ac0c7083d40b6a0586709ff3015c020816b29b13fde25f84bd1e5d3d062e3931a9e5f03d42204ea987124b52339c6c10cae19ca74ac55b1d131404a814cf1a67a1882398c6d30ca1194e36886528e4303e498846f18de20ad415b8e828de33a2415f8ea08b7f16fc2e083328dbb010c36e855907f23cba375c2bf1d611b7636e82bf0ab2010c1fc8eac8dbb15641fc804500863a522acc005072913d6331849687471c94930400789c60912002c043008a00ac008800f071613d426d850f072614341d18007089a15640028f3525364b747404005801e00440158007089a156400287308c3312a41a984aa8abf1084337859b0ad9001600780110056001c2268559228a003c008802b000e11342ac8005075a4872002c00f002200ac003844d0ab213d400283ad04b200ac93087290b721cac37c8725251a481421ac55b07d60f0c21a8556800b096401584f524c21cac37c86f1089a136c26c8011001e0f841ef84bd075a001406384051c02485c24484210b661adc15982b922f246bc16e82a6800b00ac089811700de001404b455981ce136c27a838324f1155e04183eb0135001e26d84f5000e3fda219c4771fa61b4c35b40078706001c21940e982ea058c0fb400789ea3d042af87210f56136c26c84f50dd6001c75440c9895206642584091895212c4004c199093d001e12c92610e561be439287a30b6e0f841ef8479097a0eb40048005000e012c21b874708b240bc8188489080a11bc04884b1034a018c04b40918d9e1adc15d8633201d002612c92610e4a0eb423c87a3043e16dc1c180090db210dc22c902f04b2498439386df0e5216e439586f108de11c430b814900de031c04884210b3652da004c25924c20eb425e87270dbe1ca42dc872b0df21bc400480ed01d203ac800902f206233cc2458489080e1014064806f0dba05247e986b6819340c48178cf119e633d406380c9019610840ec859b0b661adc2fd8fd31ff212c4337856d09a2155c2ac85450c321f5a7fcc20f03ee0b9c1534fd388ee182423846dd812e01bc0d2814909621b3c23b455f8dba41647ee8fd30abe3fe27e9c3970e4a087c2db83830e46145c81a46dd8dba1baa7a9c66f2a111b761f5855b0106096493087250e561ca494686f90b720f0c04d8435a9ce15ba1d1c02b0022003c82a83a3086a1b747a0c3ad1e811b7636e8721875a40d236ec4db09b213d436e86eb0e421eae1d690368e43096493087290b721c9410f83830b6e1c843d58ea9875a40b23d5c55b07d61c8c3a2c5310add1c862db825924c21c943d183e108f210c422c83ad205e11bc23882bb054e0c8480746dd89ea1b7439283970dd70eb47e846dd89b20e0c3d186dd1f960894076952108f20f847e98fd10106013436c46dd8f46136427a8383043e0964930872b0df21b7480580ed2a4254cc23c83e1207d1b7615a83ad20010f0e041855b078510d61c184339d323a0c74d8e670b6e087c26d84f5056a0aec7448e8b054e0aa416c83311d0a3a1c28c855d0e4251d21d1c4db09b213d40158011001e003407386dd0b6e1bac15f8eb11cd20e8c3d58745056e3a84154833128ea3a7a1d1c383086610d423c83e11d4e3aa428b80830ab60fac4b983a326451bae26d84f51ea61bac15f82b7075a41fa375c4d7057e1bac12d825320c642648a6906ca0c716dc07384db09b213d48569063055142b626d82a6a0c7094c12d83ad070642b43a187a9086a11e41f09062a15b0cc4a3a953505b241ca375c4f5057e16dc07384db09b20e0c15e82a705521bac3d5843508f20f841d690638662423485a90ad05b20fac831907512e6146497c46eb86620b143a286eb222254d416c909928ea41caa9ac33120da416ca3ac55d260d4c261d690ae9f4f0eb49084f538b6e0e0c7a98fa6a29b0b6412251118a3251d27a9c2bf057a0a9c7b18f57058a0b647a88f5304421464129804b0aba4c227d3c2b7057e3d5236ec6dd1d021cc61d68fa68dbb039c26d802b00220e0c88890d91e6a087c12c82b923a20acc8c882a7058a0b64893914d0a32012c040823b0e621b72888c4db09ea00ac00891111d664b761598ee72a6a0aa47628331049a) (ReplayFast.packedGroup 6 0xafc15c8e052816369a655c2d9064d327e16c82a70032453263ec17718f932260578cc492f718fc4bd4c7d80ae521a515c0af1955289e1d48dcc8fcf082c9394535844613dca7a4515854e0cfa1d1c30b02a350f40a840af813202bc1d18535258a33ba057c5150746026469f80af1a4e34e466a83a9075e31f228ac0990a2a344c6ff83ad193e335471f4515874614542608d0907ea28ac2dfc28d083114d61d48cf68a2b32242ae83a3006e026427e84bd098214d46cb83dd07b6003c00b801f09c2136428a87e724c20e5c12b824d0b7e4a8a3f3c55d09821cac39486f90b7253f4a72856e8a2b0fb41cc803709fa087c6e085151b920dfc3f3872524c20e5c12b824d144d1f9e2ae928b0e4651d42e085b70662361c96e8de28b7f02043f187e725161be413494bb04da0694121812118da05ac6a9453587ca32242ae8037013213f429a94bb0df61be43f4872b254914d61d18c8907ca157401b809909fa13041f985350ade166c2df872b0df240d4a7e45bf806e13f42a092608a6b1574040803709fa087c3f187e70fd24a2c37c872d28ea09a4a7e9261072e062405481fd04ae093451380d306fa1bf41d485350eb63fdc6f685bf0e4533861b8829099130e8c6708c891af20fd425e84aa991307046bc4c2582d6048260dc0f3024130560d284aa92ef0e44a24809e874b07f49be43a39ae60e9460a83a312ee0fac2ad80830702376404c84f71a5e309493082571912037c66a8c1b02d636b2644c397043e13dc7fb84bd191232942db8c7d0382145c256866f0fc930961d28c15097a36a46358c251c2a349a6d4ccd51a7135ce1d28a7b182934be25e872b0e521be470c4c1b80824c840934a2798f236847fc8d5692ef37641d18d2f14f6026425e81c112ee289c60d49779fee382470e85b7043e0e0c04c897709ee38e46d4825724c235cca7a87249c730704714c16b00f938662dc809f0ae6069493c4e15875e02626eec5190096094c11c4dd9806e00b401c8d2718d6320e1fc943e87470e8c01b8d48872f13f41cb43a39bb2327c70c80991a92096427e83a31906020c1c0821f09fa1b6493080e30e561be470a8045075e377270ac4c10252069404b809f018e0f9420c4de789fa49826ecc0411a1e00646e2c1c10251343e02092a6990701346ff4c5f8c021f52612c1c1144d306e6418dc498331b341b692c123d130561d28cf7182a33bc1d48098982b02641fc83ad287e3192513c3f909550e961d28d0892f705bc98f49778a2e379a4b9c16d27111d1605594768a2b145c6e0442d81be4cca1d2c3a5085912ce06f841e885b38cc35286b1253648721d2cd0927f6383c6e983fb07d200e404c84fb1e82388c0418381097e12f4260842d1832306c60a8973072210bc3ba86d9074a37da216c3e90072026427d8f411c46020c1c084bf1c66393c2ad874508f61094215842d184625dc2598c250ade1f8c66a828d0db2324c59e8061144d12ce2ad8c5f070212cc260859b0d92130c20e87c50f96031c3f785150aad1d162ad84fb070212fc25e897b18420f14213928d0dce1f8c3a2871e99ab12fc0b6847099070ebc6414bb78a1e0e6ca0a921c96e303cc1544a19a97651243e1478d897a1a141fc84a88efb2cb417f8b108eef1c543e884c48e131b843c683c2813302640a4925682374cf431240999c9202646ec84bd0eee12b408d8b710382343a08dc4bd0eee12b40d280991bb2335401c8a191c2a396c1f384bf0f861df438481c11a1e2dfc08d8e2901c611023bbc0991bb2335401c8a191c2a396c28083e70ab619bc3428e61176e1f0c3bb85b90ae52ede2278449240a343a04cca191c2a396c04c84bd263638a47248bb7084a33541f583f9095212ac60e8351268e2f4a5dbce49263638a4a5b8e6124ae1a943588bb7089a343c94d8e38976f12f41fc8bb718354c6e25f84bd08824c6c00884db24f552de28792571c720e6c9fd9415a652502e31f9342a7f7143c9d4c04524f54bae1f48390a53705bc32593429b6b138c1534d97897e12f426083dd07b6007c2748446943312fc25e8a191c5213046cb83e3003e11026cbca191c5213a498d4a19943233526a2c33106a9286650c8d449afb0fd42554a19a536343c25e8a1907ca266c7244a19a536343c50c81c11c91286694d8d0f1cb6140c6be855d14321bcc37d928b0fd251d42b983311b2d286601b929b1a1e396c26094fd018e28646ec83f3083128661c184bd1b6a112450c8e489b6b157428187ff25421ddc19885b90ae6365e337835506e236d415d82ad1cc2365c96ec0f325ab1724154529b9cb64a6c5bf92c51bb102be1fb80aea58b0fcc0574b7f806a039c1c1844b16fe1ffa50cca191cc14a6e72481a5097a12ac1fa8e48a4f319bc25652579c72487625f8470a40b3fdc71440af897a13041ee83db001e13641ce40ad815a02bc36c4e95897e12f47544c99807e4fec1c84c3f81e6049a618c0f3068e0aa25c5c5c90bed2a4605894148c330bbc15240999c9218641fc8dd901322dc46878ff71c5211247308a7b897a070450cc6850959186625e8618933707042554099943212fc5488e49013237644cd943f26ce4ca24cdc3f91c91026604c8e1507ea12fc5c58c18813312f425f8c3f18821304618899b076e0ef453d8c430afa396c66a87ff00721df437d90ad0d92)))) (q (q (ReplayFast.packedGroup 6 0x1eec3ec546da92e0624a36558d8a42152a6e4c5931b91562e35d85df0c41562608784c526bf4d7c0a755878bca045c04a8f4ea55f470c957919882a308140a85585895a0feaac1c53d2afd05460868150ab030e24231557f86020272abec38d233955ee09d8321261d420615b9080aaf319740c8847ea16742cc1d590a68d17140c9304627a4de11a2311c6270d16188a901cf0924060ebc8e95577860a0272abac199038555ce2ef8670aadb1784362956caae308044f44cf18d8a1794678556f8942127222ac5e9022e1152ab6c4c30f921f1c3fe87f70c421a4498152cfa59e1312ab5c2012691554e234955308c555a69f2879927e5559e24f81e508d555960898aaea6c3081c0979360997f4b3465f479b816204d43cd55638cae062c38ec6710e3a06b260cc31918311e6e1cf86030f35558671c910699e333c4261555f894a4f3254cca99013d1fee3fd8620825704ac3105349a6921312aaec7c90f5e1152aadc01f003203129b0d361098955660a382f0aaaf38fc3e983ad036553d609a845aa10b04340898af09e770ad479d4e49840e080c5004e3f9c7e392484290d6a59f4b3c0d741b3836653d2842c2b7057e42123cdc79b08055556108887aaaa705042225551871a3e52811d023205e0ea4824554f825e4ffaaa6c49d092e067498843f1871a0fc23fdc7f70ff542de36484c29c9338fc7ed47d39c9242da1dcc3b90fa5427e29e909e9f7f074c2014f0b9f7e3c2a84ec3af075a4272aa5c03f0721427e364909f0995552636693fea36703ec0fb4f8d8d924ffa7c2d1b31f1a3e041f38f84aa8f3cc478b83eb1cf9344e26f84dd1a25545e28f83a6a4230f9c3e14f738342066c2224f71828e0bba736ce6d1ee20eb47b94fc1aa2e1c927d2d1f3075248427cdcfc11f360ea47d247e99e6247f41d5921880071f8c3f4928b0e5a000c93055458ea60b5aaa1d2311f820fa48fe55419fc60ad47f9553f8f9a130aa9ed04905664612a73c0fb29cd54ee0ff87ceaa7303e422254b9806e52e4a7e5537806e0004a5cd4b924c152de32394b68de33c9c8f983ab242107163238552829b04340a641b38de23a6c1598ee6836306c40e281b282af00ec930415382ae071c0a9534d822e4d32264c6bf09912c5659a8301162954d602d8244aa67473477b83af233d54be191807aa17f0adc7e450b7a16e3f4415b907e9ec742a47b183e9217d5486362811aaa131284343550383420cfaa7ac6f11d6553ae1b688050c493c2e7928f0b1dfd3c4e7898f3307523c1aa73c3370551494e2f49252a9cb1aec2f08620a96f18fc28854ad8d8a521e10384caa87b422ca1e8ea2a16b435485a83a9215151e67e3945f856e417239fc6db0f8508e639f8238a5e3003c978545b9d660eac85b54499d56428c1d590aea87b0eac8464c19840a3062a0cc3ad075e4772a0ac61b249948d632e93448237046c26540a18c7e11da04ec6010c4900060508001013948063fe87eca13f1f2c3f7859c9eb73d6c84f83eb1eb13d6e1f683e71eb53f16900923507d23f12037c03100dd1c867a08720a5f30e0497c53f984064fe2410c561104139861048e608297093c0a5540b8d7e517a40ed4ad1039387607d8e1c9b83082c6e052eb806e498263dc03925d5194e1b0865298eb31ec63a53f3816250629f2c19127e54f3e105932e898f12d4263439780620e5a888c25322214f1601f952ea6fb07fc9e7526989424f123ffc37d0ffd357e25e926898db31b46af5333a0de3f1c2279060a63f02042ae8268a637120c1f052d3a52604a2952c04102da049a951c61528b54a6e29085230d6d49e630082d4a4e7132ca338402a4af066424d521d85720af4759520583ca07740e1443b828210ea886c56107c539861b492d30a39396e227904e9c93392415a82b3206d392680082bf22f138fe71f918f057e401a71fc2b50566415a71cc3af07564432404c747049a09246d8406f849620240374e1d83d607a470cd417055121ee26080b903ed21e643c887b09e5385670a8117021a29e270aca4702262b62704cb91015228ea6ffc425208537b614a82c29bb315f4055876f0eda1c143cf87ef27ca034a6e4c58f09e53706054947926d936a6055857d080535ce2e485ee9adb0fd46b3c08b09160f826adc6a30d561a1a6abc6cf0c9134be2be90ac9a2749ac0bc4cd5901a50cc2624cbf840206b20d7c201035d02b605580ad0de6026a659c6c51f55322626d94ea98fb0afc15b8d1c92f725ec63e878d1c6531f64bd8a27944e322263cd34716bd2ede18e817c92f734bc5db8cbf1a5e2edc644837f12f6349c27e8cb31ada00ec7a08dc924c21c94073821f01021b640268c7d18f132ce2968a2b19aa344a5dbcbb70a1e14b49d48a2a976f040c5db497b9a5e355c4bd8103176e355c6938da104b218fc6598c7892f714b40578a2b12f632ea6abc25704b6349ca588c6a996705dc3ee4c6d8a5a31b40578cb298db322463683a91aad31b60818d5b176e356c64486a5097e1ac4296921d08de192c0bb83ad18d931f635286b10a5a0afc15c82b31ae6378c6b38dbb1b360b6463e86491b2f0dc41934d7385660ae46a994b11aae36846c382d90c7e05dc1954d53a9623732697c3a91911001e00c80069a270eb463c4cef87f24a223c2c7850e55331600f83e2991334ac2968c891be2) (ReplayFast.packedGroup 6 0x4dc42614dad81624e126d5cdad1b5607dab42d2cd0ed20da240cc6cb10315a0e303860509e55a061b681d30ed61c34a39549984125262b3fc32127b559f62ab929907855266a4c80d2a8e7080ca39567b87ae1032b3cc6cf0d0d59de36194910f921f2c3fe87ef0c3a59d634b85a2a17f3cdc15b8f54a0e342fc83856738a065082b38c5eb1aad59be3a38d35049a38d2b36c60908d159ae21e849e94330fb450c56698afe02a49c05667a5f6070aae8d1f52ba23ca2aecd5d9235d529610494a4accb089c13e56638026006c03b53a184124e82acfc53d2b3e5802b30c2091751597e29e92c69bb308243658dd9175158063619600829714f40a5565d827605e2af4c2092bd1596e271854aa48349048ff414b8296168a900d2010b45580e36196028a8f15242a3865eacb304ec197497b92f602629f0c6cb27c20daa630c6c918c1595e92583ad2425595607380e522c5543e290950eaca71b2435f8c10abc315042cf414ba4021872017c02f029547f628491fcab931b14ae455bb84065782aafc6c32b754fc62c293f08877183421d4f718cc6557a056c6151ee101fe03f80ac975b3e2c7c183a91f012c3e5878bad2ca62f725d6c2fd062e2eb2b29c305173d59460a38470ac9f4704849824d21ed587eb0f825704a2419ab0fd0c90492446a544d61f2c9e2a245ee564f862e0c6c53a535f840e4d7ab26c25104ae41a2b25d0ff049a426a87cd0f9238e093484a4a89862a2a22b24c5210a1a153ab23c2610e6e1daab22c9af136e10944d15643849a4902b20c5210b3158fe0aa87118e220da2b1ec0571e4158ee045849103453e4e2268f92a483490422590569fab11242278fd5049a4112b17d62f049a58e69a791fea18b3f548628fde9fab11242278fd4ac6f47fc1269108ac5f3f3c7f3824d204d2a8618b8aa0ac470c045884b1f8316062458f4bbdac5e0bf418b8bbc9d7f3afcb1182590496447ab1ac52704812c3e5a28b2906022c3a761cec3213258d47584ec3ac6e58d41248ec2ac6f3bdc12590fcac6b0954127906cac673c9475e824d1d555876594906316814eee9dd912321aa092c79853bba7763ac41268ec2a7770964b0e53a1a7424eeab18ce71075e3e02b17cc0b060a2e92b16cb3316260c045af55fb841a080455454ed80da055273ace75075239f290dc3af0756486a9d0d3a12bf5021e04394ec9d7f3afc756824d1e5558ae7b0824b1ed958a612a824b21fd589e02893229cd739ac1268e7cac4b3d841298f50ac47433c1299068ac43430c7ec844d21a558567f4824b2c29587e52c8b4506322ca2b0ed06d04a64352b0dd00d203a11248095339a672234c10688c0a4ab13f492a4e9dac323adc7578e9d04a23a8a75bceb704ae09247604eb79d6e3bd2b0cd61904b6093c12a906aac33585c82f8253212d585e12c824b21f547f628084fb21a946f627e85030a1247f2790c52704853ade1268eb69dfb3bf4227844b23793bf68d0844d232d3a4677e8e8d1d22112474d4efd9dfa113c2258f209dfb3c1c2268efca18b112c8624eb59da2093475a56159fd2094c86b934f1fb542868508fcf089a42aa037c04b00dd584e7789093049643dab08c47708de04f42354b15962a2d8a5f1c6c917c5583e9a38b34985f150c2a08c2eac1b5834129825920b5583683b824b21c103fe2e980feac170854ac856098a1252e2a10c55d0102508404d56078a02060aafbc93b126a241cadac30120c5291eafb8a46a59f080496750558d9641549de559182f205fc09e846e860f0c1cac84a47948e56d2af4c6c72bd20db2b02c0f90881580e96f853d1535580629e85a2abff0834102887ca087410c2249024abfb13f4a5c55fb8d961682afcd3910b3d3e8e1d58fa2a7271b249c953b5a5824ed2afbca47040a07fc52655f58cae062c23f55f383fa1f645f8544da57a51342aa55f187563e52af7c1e503da023493555ed8ac210141ed5279a4f2073419953a784164e9aaf5c5df293948ae7dd83eb24554e9e04a93a6abd3201431155e7a4ce48baaf2c0510475572636395c8abc7564c22255e1840a07ec4f455df8cae2f0aaeec20d0995576e36285ff023503fe07f8444abb33be41d591a0abaf180418094eaaa2f0144a8b55d58d7e49caacbc5e52b2d574e1059520aba30eac90955cf9f3e0eb47db55cd892e068aab3c6ab0d5e559a967c189259d572e1d487d2ab931aec606468b806e1a2aae3d1a723820ea48cc55c5a39a3e2c1f6919cab871b2c1b655c181ea048a814c3e9205156fe7ee82b7210d56f62e482a6ab771b143638c08ab730ad480454eb8d8e53aa523c20d0402081c523553daa7a4322adbd1f5056a4592ad9c4d72b6556069069243075a3c8a313d5810c4d442e28c910aab6b29f40fd8adc82a304c40a855b389b21662ad8c117204956be2b083deab5b14f47959215a42a0eac8fb55ab801a003c06255a981f60cdc1514fbf8bfe0e7c7df845cab4f0a54a2955a5822e2932ad1c3af1cf1568611489532a06249aa05c659281548d625a92352675567e9008622ab3b08bca475599873e5664265559b8a42153a65fc10f040601a426295890f8e073465f5599a8ce4fc2acbc7fd0c4556561869062ab27138c27485988f7712ec9f2865d0f75564609786010255050e17682eb0286090aac7c76106651f660c492e48f77)) (q (ReplayFast.packedGroup 6 0x37c1488371229e0ae483e4097acaa120c04b86f581be108204bc09708411bbe2e58444812f3b5c01a80c7182a025c37a86ef005e453c0e29164a7cb3b6c1f685b122d14ede76d83ed07ca536c8b4499b87da3b6c4cd916887bb022420383dca6b7092c345499b9db60fb46758d8722ce0fac8b083e5133612249ad917f252a45929adc5a7080a105a962c4e309b6152a4cdc3ed1db6459c1f2899aa313122c0db84aaa2ff16c42a9517b8b62108276dc3e51db645c60089288a2df143c2fb4edba58a3b6c1f5916f1db60f94a66839507ca4a24002917f075a45c28b7c3e522de462476e94cd22f54626a669188a2df0eb48ba8edd22dd4b161f284db07293b6e1f283eb1db5484e1f2943ea40f171c76ec48308893b6e1ca943f251213647708edb001e001498d8edc9c83142c286916c9c77182cb3f4e35a76e033a717d5e7255135d610092df286611fa69ac6cf0b4e5aca663c4d909d217da3deccc71c8238ec6ba80811a6a481c01b87bd0e561be47178097018e1c9c36f87290b72140c909874703de0d840f981e103d20d8c1b2835f0522166c2d8856d1c6a19bc28c854506aa185c0e083271b5605f45394e419aea020469a9207006e1ef439586f9012e031c1b2835f1aa259ba3decd351c761d1c0f781f303c207a41b1835f0f7a1a2c72082492cde549c6d55207a40e38ba909c55d1ae9481e1af8361034a0d543428e410f7a34d26c5c3f926cd1ef61b083630f7933fe07184448f7b0afc15a8cff28ba362a3cec4bf28350edea0b82aa83930edc32e819127ca12043de81c90f3a10028dbc275048506369498127025205749ad40d580820632067c0cf039203528c0c6c30ed61db43fe87ef2cea1892801c6c1031650ba54bc2090156513c6d44481899650cc24049dfa006296c8c0828913be0d3452581fd069e2a5c8d9c6bd2cd1460613f8a68a0070a2c54a4fc189ae138c2fb4e95abf24db272ac0c30b9654e2727c31726d538ce18f860b0ca1388e2bf90ac9c3b121421f4e0f9dfa586a49fc0ff245d21ce4a0893f005121c64398871005137de29f82609bbf1abcb1e82ee9ba71aa42354dcfa27a45b4159902a985f142427e919c968730bc5a2853d1685364e8cc91b708964052267c4cf23ad361627384df0a9935e627084d90a9535761b1813f2366348e30582ec99d73574691836106be0acc15a8ceb1bbe35e41aa86851b9d35e60e08dce9abb348c1b083631b0a53dca2e82bf19d534fe2818cdf0d15342631d93aa999f4a4c02092d3024e06dc0ac47f9840a08244f041c782760d8c35b82f1067a387208dc5850f3502763628543060a08bc04e811b0ff2071caa24c938aba15ca37bd41f29751b8611180810db101360268d3e87b70884b13404d87b63f042d884c1009a12cc64943db809a324c25e84c10dc2374c37b8e0f199e0f6c26c94c4999f1b846e986f707e6383a37bc6f70a06393a37bcccf009a324c3708dd3006e498439587290df216e437b94b1057e395237bc083098202bca6383e50136031c20f94e31c9d1b8666780370a124984395877b0dc21ac437b8e551e82388c22580af1c6618ecb0846f7889e11248018d088dc31ffc727404d809a383c9628d78809b1b8472a8507199e01347e0824b1aba149437b8d79a302374a37bc50d24f901360418381009a00dc10f84c124c24604392872b1ba61b6437c8e951a1202bc28686f7018e481a37bc09b07ca0e62370c6e1009b01346fb46e1999e1b8437b8e0f07d6393a37bce4f07da4b146e946e1999e35e404091811ba6143c7a08e2307061b840718e9501da34246c9804525ba1724094834b0bed1b8601b821f09821b94370872b0dee0e5c04d80c70132481e2d8841ea3030eac6fb50039fee388a74ac0e701ca3a527e0c099049a25ec72a82bf015e333a74acd931d2a388a267d2130892481a266c4cd2016112480144cd889e112c8c0423981023f0426784cd047209a27e0d2611f821c94268928b04d13f067e09260a4f30bec14a86010cb249e43fc94e4a4f31d4c3ad9278a5834db496095c2ad9701a40a747138aaa1c4c40656b78c12118a737ce6f1d020ad4734419f833e5adab64c30316955b1e107817aad8b0a2c1aa56c38a7a1872b60c8170ee22ea2b5fc50f07295af628585eead7706dc09156b986460a42b5bc19d0051387e6e584491c3e120c71856b58b16566aa16d42d06d95ace2a386b6ad6307b423556af83ce127ab56c663093d4fb60d093ecad57199c33484f2ad5312ec25a8c32ad4f1b4c3048648ad4b17a494256a38aba4f0a1e0c4bb096e0f029bdc4b7097216dc218530f896e12e422485b70f864dec21843bf897612dc2ad83be8783020c1e0418d81ea00a2042d28b010a09ac0c686d880e301c498743c58ab60f12b36c46d2cd95a862f585ed1b915a7e1b1860b0d6d5a663659668ad2b1824325525da4ba091a89ed695057e0ad47ff4ec9a27a45041d68ec8a1673e547cf83a91f6d4276b4c909d21655a760bb969b82de555ab4cceaf1d4a0ea475356978c2211a2b4acfcf056e41f2b49c12902f55a46a0b82a4ad1f5a3c4d485e513a55a3e2f485e11349172e2e785cb0d6d5a3630686b70b9e11aa861c44921855a2e2928244a89b0a54a2645c38b8a170c35b56898c7a4bb2b43c50d29a14f2610493c8a70b1afc2f4865926e3) (q (ReplayFast.packedGroup 6 0x15fc2be89952c3623fa44bc6a90d3e1932439c7f50ee22a32414d3b52bb9196e28f95e48b330e141c483bba08247d4826844b24710e86492922f13610276b3f801d0046027406281a5109a06bc1af8027003a1374011838509ca005403b85511e1611dc23782170f4e0d140d1409d835e59fc147809d11fa23fc2be9602813b13143e2879727e20e7c04e83a10a8214f446d409d871227344d7922f1242027446b43a18b0a31820d7d67f004e007426e802309d60dec1c284e5002a0e2441488e906ba515c4b781af12be12d4b7488970402243443996e32dca104442688c1082a25144ab89630b321b2496f92732b32207ca9f87c50742253c0968797097e119423584010bf61aa4359860907761f5c94b896b0cb611ec84f853d23da14043f2490dadd2225c0138385002a0f94486894b095604a41c695b0921b257cb748897040213143e392cd070e0e249f689290fb2252a460d45712de21344ab818b0322225c1a58928909b12849e54777ad6210320d7d67f052259fc474884d0152515c4b7835d004e0074011801507121b440d788732dca250425384a1112e255c4af81fd031612dc2078945098a1f143cb86e9080604b41cf894f097e48bc235890d0d521abc3bb896b013a23020d7d45712de25040d789452bce079cb7596ad870e0e24b5656eb87ca5ba425541af909a257ca2b896f2cfe23a40d789572ad20d2449441afa8ae25bc1c3838927da357c44b8095285624a40c486ff259a06bab74d45706a625baa2bd4570bd2252ab2ac40f0951515e4af86bf2caa5ba4426820b28ad5ba64af86bf2caa0a344b1953f102a4bfab73d53f0fad4dce9b984c2acab0e1c1c486592ca95b96b3f88e90afe16144b1840f12895b8eb3f88e9015202c44268411128950ce10086bf273650cc26556e18a82168ab6fc4711fa611aab3fc2812cfd5b761c28387094e0fea4a0c385070e0fec4038940ac5709d40fb5625ac4a0964b1556db923a48bc4d656d9908248bc42a56d58d8a130ab3fd67f050a5b5254dca9b09855b5e3f79600adab586c20f56d3ada6272436489ccada71b0c36289c0ada3223c91788a2a71f5784035938ea107434c84182b121294f2e1c3838909e91e669e587990f7d5b3e09e84648eef5a7c304890d129e04d43bb56cd870a0e1c403567f850659fab59c1170bd21c72b3fd67f118104ce099842908b559fe426806b12c6586c4a280ab26de257ab3ac01d002a01dab37c4a328a9586e2cb961aacab24a432b93ed12ad589e055936f84164dba346c39f0d1a4fa2b0dc38701861032afcc385071255d2827d23b0896413aaf3c3870b161032abad23723de112492355598c7650d2a2ac19928a955168fb8f0123b30eb48ec5539870a0e1c1fd880712e954d61c4812f0262544aa93c0c324c9544e48a922f1339541e96a926701f60492a7bc60b05d609ec0a154e58b9e10faa1dc32128753d8e2b593929eb73d6c7b154e3841e55d2a6dc011001e06e40d1548d8d6e123c3775489a032467422591ba813b180404e54679cae0fb4668544fa51212ac403544b8d9e11c4328513d81160f8a60ad13d182950be18582f91619506e8268fd7056a4012527d085022e293aa0ad063188d4f963678650a76f1364a8350c1a14643042258fd6a3fb171c22251bd8d5e1a8c32850a9a37a47f485484f7214d4e7e2f585ed09e54e46a0a92489c671b54719432b8c12185419551638ffe00e4a2551618c160bc253cc0830135277e4ef8a78a2bf499c95445598ab24a22233c13d0c1211b42334d75831635d2895c0ab2746439ea33936c9db73b6c6ab4ed79dae4b7a76dd6a10bda4b6a76bc7c90f125222720d391258d373e10584c69b0f04eca9a4cff8c2a556260acdcf2155266e24180fe9047544ca3a4787842e5972376c29528c65234a29455f81f2120cb028edd08c213a460a44198916068a017c3ed1db645941f68edb07d6458401780890116005c0078ceb1b0e266c76b841903ee0584a6c441981ba05cc978402f805e0fb476d841909ab3b5c1d6915e88330f9406f841907da3b6c06f83eb22c2459c01786ed21ce44ac2ae80810a3208841f2809709ee33ac6c383fd080a457c1bf80510f0e458c411848b0abe0e9c22c91650842166c2d986b70f0645b42db84d50b7215b433781b9095d1e0e315846e8abf0fb476d9167005e44ac2ae84f707ca1e0c2dc855f01911e1e1bf8483263613a49938fff006a39043c38cff001539061d38459087d208e76d83ed07d6458420380df00f633ac6c3916502e64e7a376cedb07da0fac8b0915f07ca459c04b802f19d6361c37693190b66108406f83ad1dad1bb60178edb07da0fac8b0915f0a2e0dfc27b8ceb1b0e459c376928b0e4a0eb476b805727ae037c03d826d04ea01dc83e912b00821a2c41182571b9e16d48a7868502e24c749aa813b0be2136460acd6d03ed1bb61f68edb0dda4f5c76b899b9db60fb48af83ad005d1bb676d83ed0dd900be1f68edb22d2266c7ff802f21ce14942d8854f1c820afc83e46eda25609b498f40978ac612241f0402f9db60fb41f5916107ca00bc20393e501b2106a017cedb07da44ac1f68edb22d216c41f283ed1db6459c8b4899b1ffe00d48af93b701020fac8b08405045a09f404b805106fe088436c86ed182a3b5c8b281c50842453c063802e982b) (ReplayFast.packedGroup 6 0x1fbc41788ab0a865be4312482fada214fc31292c7062e3fd2414c1c90712357c4308829114e2284b688cf10622221a414c1c9109a2184414882f13021b141008537267520be41481c9002a0e246af96ad030a2184277802709ba17d40949587269a2172414c1c92d5a06144268861134225d442986c5274d1eee10295c28bfb21841c4882e839321840e485fd136a1b1414688590416132c3e8877112be393c46745fd8bfa07249a3895e8bfb17f40e4898112be1eec20989912ad25bea2fec1c90662009c00e8023081e10542fe967f035e03141af835112c6068c2378477042e1e9a2fec5fd082a1eee42e8861071208244b1846f245e2474aeb854311a517f620785fd2dba22844c49347013b080404e45fd89de13741c485fd094e258cb0885f5266117f643087b30d8a103c32e84b706b20e242fe96d1113a228c917888f2b6a59fc44585852dcd1a769a3967e8bfb080443097090a6f1f1c96687d8839321841c496d30392268c4e089b70f6626bc917892109861f243e587fd0fde56d4b3f88fd2aee235a0e4c1c92da614dc4da8829069e06ba29bc3590cba14dc25b96d329ba2184b6d869c8b431094a7a4537ada6218429b85a1082217f42be857f131223b43d9967f2b6a24422fed6d310c20e242fe87bb105f17fc30095128f77197425b83590faa48d43e288a12bba5c322fed6d30cba12dc1ac88610f66130c3e287d50c022a6c29f96f28b43197425b835910c2214c3d996d90c0216843ea87c52da916862be857f10a2586c41e45378322197425b835910c2082c9b687c50a6e17fc66a85a08a6f4db43e284b710c20e2429b899d245e245430085a18faa15f42bf93b5131114de9b687c50f72082c25b83e50cde120423f842b0f7620bc29b86010faa15f42bf898b2c3623ca29bd36d0f961fbc3e2837b11b61f542d090ad0bfa156c29b87e48f774db43e887c504160e243dd88db0faa17ec235812d0e2a02a405588c091b715f42bf88c19222586c47047bb8c02082c29e85e5267d07260e484208d3b5b5c34e41c99182236c3dd8281039223fe2be858511f90726b6981c9115a26d2474c3890bfe1804b7747bb89765b4c1ac8861071225d44c0898311d225f43d9865d12f242dc91787c518be243a0e4c1c906b22184b6d87ba91b75b4c1ac8861131226444c9898d096a1ecc32e8911098618043e687d70afe23b4ada967e91830e24b8586af2c22253a430c9c910c222b614496ec90c324ec47f88611392082c26287cb0e0622b40d7877300d6236a456c861115a2724105828b139a23049c9493b939259fc366961b132a2184456820b098a1f2c3f7948b2de122b6430893b139a22b414188fe915b24ec4e689c9115a261410584c50f961c0c1c283870152034c06883ed07d6474c2d883ad23c9125e1c38389093e032424b493b93921b2446088ad130a082c26287cb0e0624ec47f961b132a1ec41f5942a927742b410584c50f961c0c1c283871b8202a41f683eb01a60eb48e948ad939212d49a487c5134a5b4c4e688c12cde22b43ea85fb07123c32456c9c92dda22b44dc865d1276195c1a289d2acdf0d5c1ae967f11fd4d264e489a52da6130a456d3492cde22b29a4c9c9109a274c1c4838727da24ec32c8359134a273446096d3096a4cec3e287d50bf63c36b088962934b27244d2838707123c349f6884d1276274c32c86bf2692128c45682012bf30624b5953499e1a21344d284ef09ba17bc1c48387092e5c4cafc4f0d9e1a0e141c383fa9e1b26e478684a7115a062c4e48201134a045c9a457138d525842786c9b913a6105432b89c910c2082ca4e85e913493c067808f0d07523caab88c7050ee5574e2a183052ba51dde1c383890d521aac3bb570f870a0e1c1fd880713015c361a881aeae170e1cb7257098d8a4ceab83c07512193fd6b3f888a87430e242ff83a09f933f247fa82b51ff55c16186936aabcb0e1c1c487d5294e195caf248839106236c1898868ae0713bc26e84eb09ca0e242ff860110f248bc4364883861e0c444415701835e13bc01387872dff0a9caab56fd8afe580aaccc5852b3155de2a192c72aee2482b7dc28711f15be618b96f7851e06bab6dc3890bfe1804b6d49ab897212dc4d55203870a0e1c901553b863254ea488c389122248bc4c556d987125b62b7ac289035d32ce36283890c4232cc1d0c601074123861c488e1245e23cab79c389119648bc45a56d1871217fc30096d0a9d31614a7456f185062732b77c9ab245e2462b76d347035d567617b959cadd7503ca3756e9870e105c21096e581721032b71c6c1293159d61ab835d2cfe23e2af2c9b527da24d2ad8c6cb0b4553762be857f1322586c47c54578156214a9e5d3571c754ed6b0d88f0a557062c9a55297a9ba598291cc57f1325478618e83672cfe4d5c9a0509f8cae1b043384fb986e206ba7d4c28700ed337e0f586b685d7182c1754c99acfe23c221bc0df26490f1e25c84b7086d03360d881fd0199002e0058793078d25c603b890c92df142464c496b850e4d5a4b1c90d01be59d4486495f851606ba4a2cfb9128a47841f58f9492af4aac8aa494587ce25124a7c0df1219252e018850319be49824a2c3ed1f512506465839f118924a62ad83e70add243626e838509ca49f478548eb8d0a17da474c57f0afa23acb0d89709183))))) (q (q (q (ReplayFast.packedGroup 6 0x562c18888ce88f70e8443083892daa1f243fe8cb308f6249491784ce88f70c1446f43a190c20d5c2ef83890356261c23d841510ca133c91783a11249133e20e835709de13742f78385071226c4237839f099d0e861d095d311bd11ee43096d50f961fbc20e89d10afa580220ec35710c210742ef89990c42272a20ec1ab004621841c38389083a11ec4c089352cea5b6c4e5840f27da1aec4e089b529ba14f425b8657252111ee20e847b0c43586c0d58861130e240c208840f10ca27442fec53d1c4511ee43086c5083a586c1c383892daa1f243e587fd0fde11ec24b840f0bfa4fb447496c3136d17f601188611272597c47244978356008c1c3838912564fb44be447b90c25b543e387f70d8a195c338441d86ae008c430838707122664496899127da5b544c687c90f8a1ed43fe87b9083a24442ff81cd884a116c0e69378883b1804ac5830511890d5e0d5802310c20e1c1c489750bfa24c44d493ed0d76267c25b865706ae10744c48497134110761ab89a907120e1c011893127da267c32b84b710c21aec2fe89a12daa1f143e887710faa161447897052cfd0d5e1ab835d193106ae1c38389083a4fb40d5441d87ca107425496cc883b0d240d5c1ab00460e244b1846f245e57dc4af41c9a45e11ba0d5c3e5004621841c383890d3a24e49f689b7096e5b4c4e0841d2c8a48bc490835b0c02130c3e281ab08f61f542bb96e88357072434e8389070e008c49c93ed071a06ac1f2838523c60d2c254441d8d3a2704b6981ab0392008c49c8861083a130c3e487af071a114220ec5df069627420d5c69d13821a741c48387004624e49f689b71156062c0e483e510c20e14362933b09561f143cb841d11fa4fcc4c9877710be188404a8f97089606aa3bbc1c907120e14b8586af071a58448f7441d87ca107234ec3e500460e1c1c496cd0d3a12ac9f68893126a1ddc472841dac360a0420e477790c2008c2bf8c610a7e22e234ec3530392218427784dd070a0e1c2f7869d0bbe091a34ed6cd07ca008c1c38389127a4fb42544621870a0e1c1c4921f23d60fa47d843ff871224cc9178906858f4d3443041c9804624c40e4834913510726011893107120e1c9f6866f07ca0e1425488068047072427784dd0bde008cb478385070e091e7e28faf23ce0fac7ce40238046091c43082c7114e22843bb967f111606bc14582891156221ca3f88348047008ca2a83ff0d3a26021ffc02328aa0b1c43086210f660ffc93c89148f67218440f82c68c4351541638861071225d44be87b312f248bc4284023870e0e240e486210952002443082c712ea26043bb81af004e2154011813b063a4a7a011c2c710c225d42ef8981004e00740118015281621c242ac62110c20b1c428d279121d188643082c70d7619641ac84a307fe21442fe89a1122a12d4310485189462184163881f0d3920a647f923911d9207e32c85df0d764dc23bbc659041a57aa34ec2c710c20ffc93c891c8c43125c4c4953f0ede1f5c2c2862111e10ffe43082c70d7619641ac8389245e26ac1ff85fd1342125c4c4953f0fae161434e88f0892f586c208840f11e2214c4d1936d0afe4d121ffc389245e26ac43082c70d76196427784dd039217bc1ac83870bbe125c4d696db136a203421287652446482c3eb83ff29ba264420789c0892f0e249178497058e196443095eb04160834b7a8854892f26ac16388610f6617fc2ef86bb0cb257ac338820b041a202c42c967f294e104447a858513190b1e0e48389103e48bc4d8886113520b1c4de87b313950b1e0e48247115e0e2440f922f136212e4163886107420d643bb89cb13321b1426187c50fa21f543b885851206125cb3f481f8392249412388af058e21841d08359103e272c25a86c50eee266426187c50fa21f543b885850c42240a3bbc1c9048e22bc1c3838900121ddc2378962903f07244e581c9137a249443096d50f8a1d6ca314621acfe0c049b542c7870e0e2432a865d001226f2123c4ef09ba07242f78861003a0e14272838903120b1c4d489cb0d8a080426587c7259a1884b3f8903103e249412381ad02063fa411788de903f0b1c0e488611352272c10086c509961f1c9668389245e062427784dd0bde06b4081846f0b31188643081c9058e272c10086c509961f443b88497a6d60c5c46f42c790c21aec32c81c9066213bc01382c70bfa125c43b968f055219c493c8811122a1ff4310830d23c206ba24bc2c70bfa218435d8659092e06241ac81fb2a6a20a447888511312207c20880a910a5207e40f89a090a312eca744829aa6a07ec430961b2cfe2624a9d84bb0ede07641409456858f21842ef82c70d76196433888150e3620443fe818928e2220cb818620858f13bc26e81c90bde196443086bb0bbe19c4405875b292e20443fe81a5066220a41aa83672cfe21441c283891c1e0a4c9ab93411fd20b1c18888b490a30d9cb3f8599070a0e2417981770c42188c7d58e9126ae180429696152de520be18b88d29053069401380150251125e24b86591051125e0e48497137a197441444978392125c32a8829839206942588861070a0e1cb879539100e0804af589868393218441481c9105e0a3414481af03fe0c5c9a396db138214fca75482f90520a2499c41c9905207241c48d5f10c2229c44386c52da2130c3e487cb0ffa) (ReplayFast.packedGroup 6 0x3cc41c48f1f089216dc1c38f170a0a0dec2ad87230eea31ec73e40eb80c6005400e80c700ee139403a84dd070a3ba477583a924fa3bd2032c063003a01e400a88d7116a019441c8077004603ac43488d3268e06bc19185fc81d701d4097947304061c3c38180d32592028caf388c480cb0a1c458806510d204bc03a88d32a925bda032c413118a1614011838908ce1e6c465406380f2008c1c483b908ce105446b88b511962324469806308260a1c462811b1161018e09a860309720d6c412807506f60e1c1c488390d1a0194031820b118a586caf388b10146079c26287c90f8a1f1c3da87570dd21fdc22e845b0b420b5c075851f084e233c9f6849f2d5a22e432a88df031e1afca5386e523f2160438f44158772007403c84e5048a10542758515092e177e02f890d00460e141c4863f0c8e05bcb0a451580d6214a24bc07500d6125c42e822f107a418cb3f44eb80d6210220ac28d00be007403c84e5048a13741c2854f09d6092c84e43b9803a01e4272824500ea0e141c383a10772145414384970c3a18048c991a3082a177c4614601803a13941228287092e187402f834b121a01d4011838507560eb48ce863b0c02576224bc075070a43d41d590f287730e8402f890d0046191c31f801d00f213941228075070a0e2424b8413050e1054275861d10d2234c45a88c311920e341dc9361075a58e230ec06d10d608bc436460180ea21a446988b5119211349b043b980be24340118647003a01e42728245070a13ac110863f0c2e0dec1c4920323aa476c8ef85b704a6146427c88c511860ee42a244ebaac238e41d69100892f220403688d687431884275886880f3008c24b8015063e06bc1d08389245e01d400e8079121a18fc323861d040a18044d7865311ad180600a801d00f21802329c13100da58fa300c28d00ea0e14300876b0e1a18840a9909d057e3c4a300c1af040a1802310c06d00d220e230ec49700460e8418f81af00ea2204434828d050620c4435820900d61dcc381876d06d1180603a8368892f0e8424b851591ae220403a801d09ba0e14272801500f2153c036847b1dd1125e1d0828d0046125c04e93572c364c941c4922f0a2a17f403684eb80d620c224bd325071248bc03a84ef09ba13ac27281ed2bce14543008879106221d403584968c0301b42fec075070a3ba477583a90b623bd228ad32500ea21a441c89410a29177e1f391ac8a2b01a477544cf80ea552224bc39f1dd511ee77583a91de9107603a83ff87560ebc8d543a18046007400a8e3b07420d441ff890d12d601da1ffc0231c764d5c00e80151f520ffc0118e3b26ae1634369860b06424d541b184ef004e4ca435b833905510ffe01380150252008c190816d069605a471d93570b1a182c9aa813b074208b41b1807509de009c00e8385002a203c15483ff2bb210742248da12c55107603a906313410ffe01184ef09ba18ec4bd86530bed0e86b3f935686cf0ea48dd4351a68e27021a5c075070a0e248d2919707563bba03ac47b069601d401193cb08390d2e1a8834b041a4b7c3e587ef0d960e84011807506ce11ec14893571c760ffcb8585770b46150417a88b487ff11ec1a8834b041a4b7c3e587ef0d960e841ff88292dc111ee1d0847a86a30e84011807506a238ec9ab847bac360a0420f441d87420d2c46b82fd12410ffe1a5807500464d5c71d83510d9a08341c484671162232cacc88c48743008c03a834b05064d5c71d934706a30d2c46982fd123901d61a8807510fd0d469a3834b92be59fc03a82f3003a1374272801526ae153c1a580791d3a21a21a5c01d002a4a9c26e895f09ca153c0d782f309de009c26e8015069e0d3409485f72e0101d61a8807506965bd21a8c351121a05241c48357a45e11c21a8c0df00e90d2e17f8315116901d61a59357003a00540a4807505e613742728351035e0a2c2a78e9d051620e445888d7040601a405480d30e061f2c9b688d286a30d2c9ab814905e6008c1b382ff062a0a44b798839116222d422c8069013a07b4af3930d12824fc49c6877286970524b0d967f06ce0bfc18a930d2de620e41cf8069152e0a0c46b42c7875e450a0d5d2710ee5027630582ee804706ac1a58023058e2262011c3a10696008c43084152da62704a6e853d0b462184b6d89a10fda1ff42f2861c80470d5c0118345083a2182011c41106ae008c4308935112624b4b8487c90f8a1ed43fe8797013a0d4420a893886a3008c49a88610d8a15f4ac18fbf07fd0d2e1ab802310c20d2c1a88935083b56540d742c7892e062c0d58981058e25d21d0c01d002a0e84237897087430e841c38389245e04f423586af0d5211ec20f961b081a10740f384ef004e145223dc28b035e0d5c01188610692565449a441d8046218449a8939108a17f447243a1803a005423b970686af0e844e5835710c2177c35d83a1083a12ec0118387071224d4b3a96db27da26d432b86711022202c3fe95e52b16161447c882f2cfd0e86430835708f65b543e887710f921ff41d08023070e0e24b8281af099e166448393ed12321edc1a1888e8b33180417d958a899f2184b6a87d10ee25c140d784ef004e0e1c1c4922f0b32133c9f682a923c116661ab84ef09ba17bc013801508e6049c2cc44cf90c20d5c23d96d50f8e1fdc3e487fd07421b1433886910cae)) (q (ReplayFast.packedGroup 6 0x210605593c8907b142ca87482990523ada0a8c6c702a10a860cd82a08b9f173c70e483b8cc655ba3c3c31d0f0d01c609c80708ff308343fc4839833a59aa41ac6052ce120c63669652817700541368497017520be0fd958882a30c640a845a583f61692001c50300051c862e387208447088c97c482984aa585a412c1ff0aa9207e363957e902f0e348b5802f1eed203e10092de8f671dbc1b4479bad6625223bbc6550cae1964ad042d185a20762267c9230eee133c4464777920a427c0d7891684cb0ccc13283348e9357fc4ad820710dd139601c94ba859f08a4113831f05d5099613282ce892f125c14084e48d3b587cb274677849e419a33ac867268222ca22ec4e708b9197e29f85a28ca704f4b3646219fba0abc843461d8a5a168a272c4e50506125a272c49709ca107a301c189274d180605594988bfb43f48e6824d2131177e87b824d2381168610283150045153610495c28a2b58947358e6889df3da47ab824b1ce113ae0f6827c89cb030c2cb9664892f23dc2728497265e239a272c49711ce083447b44dd821a019c0a944cf902e1dc49be44978682238c1a7828b069a0a2448088fb111220ec32c86bd031207f4b5988ee88bb16c42a6445b84523ff415a8fcc835f06840d7443789be13c42fb44278d8e526220ec6770d1219d220ac0151a69104e3e692c2835706aca4942a185420cfa1dcc57d00450e86129825920cd0e2631586370d6d0e1e22591b8850f16346ef41f38d5e1a8c3244005802a001414384e309e213040f986d30b16170c2e594170c0a175426d865f018202f4a0483672d5659521b3c1df03ce070a143c0050b16030c06080b909820a1c207840706420d9c1bd94cd26ce4a24b5f80112dfd0dee021807686cf0c8419181f303be079c0518367288205dc03b801106f6070a1c2c6c1205a0daa1bdc05f0da60bcc988837b0d6e19f425492bb070a0e1c4a28bd8870f0e1c51a96e318a10e1e4a28a2917562f2ca528c2c870b418c1c2894517a50e164a28bdf270a2efa1bdc6a900120d4c25443678da60c8411f81f303be079c1a886330c7e191c0b7852b06ce0d4c0e184a9002a18cc35b94b72d550d9e114955686a316c4785428783da59b2002c1ed2cda001203ac6cd293100162c586d3018202e40f981ed03be1304143840f080e16c403a836706a20d24257837b02f618cc35b94e5095e513c4038395000a48f47d883eb243d0dee03b8043100d0d461a4816b0da612bc1bd86a906a10dee0b786d30c924d94403436780ea103c14380c1017207cc0ef81e709820dec19182f3288201dc0088349095e11041c28367183a309c61181171bfd0e1656a906315cd0d9e831836686f701d42d8840f050e030c19080c1047e0dec1a484ae86f70c8c1798ebf2c390d4619081f303da077c0f386b70c0a18cc0bd85f9067d01d620782870b161b4c19181f3098201d435b862d09561a1c1aa4075898207cc19086d30b165a442d880c3018208fc354852b00ea0d440bb863f2d350d4600a80b903e607b40ef84c106a23b6a1b3cbd717be2b545e9943317a90d4600980252cc65a4a143c407050e0d44191835b8cd60d521a8c407050e079c24e834b881e12c2147c20103fe07f450e42878b161b4c05c80c103e607b40ef81e70982198c24f86b70b9618cc3049311262a004403b817a835f08a4335833e831f07fc0fe884880eb0c8c1aa4063969e418c596402788ee4a8a011c6cb228900762358470802b258c00e89a100ea008c27784dd070a0e1c1c480150226045c43f88a708ce26b40c781771dfa18ec2fb8f71136a10948d28367232d00560118027002a0e240d789ad08ce21fc093843700c6166c26e84e511a6153c2a0806d1d2d06be03a8023070a0e2422c8471031e05dc0b68e0f201e403431d83a92031063e0d7845908e2018c2cd807509ba0e1427288d30a9e15040c784171302586c1c69357233a177c781418f91a6008c1c28389031e0a0431f816f26ae08ceb0a8e90835f116423880630b36008c20f84212c365ae40c7c07509de13741c2834b084a26d442689cb0bee17a4aec401d80c6166c011801d09ba139400a88ad083e586c9a381af0a9e4d5c03b8233031e20e441e85411d3a3b0418f822f1081063e9ab84dd09ca018c2cd854f0d9201d4011936d04161f2c381818f01a602a4458886b06463a72119c4dd002a1394031859b0a9e008c2778027070a0e8471d8323054e0d341a7841d025217dc60a418f841601a4982940081d70eb48c94079982a572c71f40659f160ea47c14063846603ac032806300f20a3c0c7934710b9063e2098287031e0d6c117835086b74d1c47c4351a68e23e403a8023071226446d687490e1a1d5ca4789ad08ce1824235887f025a08140aa428f835e59fc00e84e5048a008c1c28015051e210403b883d121a17f411786471d763b041d48eb8846703ac032801d00f21394122802309ba217c2a7823306a206bc19182d781be3a72119c0791242018c440812f046606bc26789c0846703ac144885e81d7031c031801d00f2005403b80eb124217f47dc818fa68e2472075c015003a031c03b890d00ca018c03c84e5048a008c1c280eb0c7e191c7898233031e3c3c75d824d1d4d08ce48680230c8e0e147818eb9049a3a920c7c06300ca007403c84e5048a0ea476082210466) (q (ReplayFast.packedGroup 6 0x249c2c281af0692254c4b6818b28de1afc3bb8107245104560d783491375041eaea87b70f8a221c9a5855b0faa179c2ee8749077a0454083851b07b522a60d7885703160d041a4884910c61b3483187b7057a4d2a453c8a7051622a400d88d091534d1c45048a7914e22a4455834d12c122ae9a389be914f26fc45389cf069e4d1c4b048a7a68e25841a084c9126d228e00d88369143006c45e489f8afe008a44ec29f02f522662518199111d225628585f69127025496548918b0e070a447c211038522360608028911712f4250880326621ada444c6592bf1221e0c582010901183623192a30c1a0a9a441c33b06a92206281806e90ff2f9c5ba8ba502362fea43ecabf15962b5c08d8ada90f31abc351864a90ef0114a5a486f8a4a153a00ac015273d035600a80d490cf0054b55419f802a067a2a3c0150a8d206e00a96828e9f0054b504741802a57ba312c0151b91187600a949a8b7b0054a044591802a16422c3c015288513ce00a881a89db00542c344cf802a4b6a223c01525590b4e00a926c853f005493540e5802a49ba014c015005101d600a84f280e742fc7b2401b803601cc1b88075058a0394193829f086e13c401284df044e004c34295011fd90a7e14f82d3086e0d2408b892e85a710dc1a4835311210a7e113863d18da18e431682f30e8e125c114829f05a610dc33783530cf6227c35b8295023215dc7b390ef20ba00bc86d8e612ce50b4e43c8894853f0cc43a381a506aa19ec35b8577053e045c4a4429f892e07fc1b4876b0ece1d5c968827303a60a5416940e58036219c072801b004a004c094862481cb006c433801b0c4a0704114822710de006c113912080eb01cc1b882f300360094009807501ca0c84484829f10ce18944898129068e0d4c48289230cb217a41c2429f80ea01cc07283210036089c14f84471f8e244c21b811706a62232223c07500e618f40728321003608a411384cf056643b412c844706a6223408b8912899f0a7c03a80730c7a006c1138fef04b2111c3428fec888f01d403985d706e2039419082f3088e18741468541123d111e48483550662133a14fc4f1004a137c009950081cb006c114822701ca41b487784ed05663fc2072c2270036009400980e5053e049c79c429f8036089c1148f6705663d42072c073003621ac113822919fe0dc443b84ed01ca13c426f85f7044e08a434290eb05663fb2072c229044e41747e380e510f20a7c2de8354853f089c114905d20b613c40128331035e51d4223874120ca1d3c14f487989e2137ca7f4877803600940098867024e1892437d0eb056a41a2433c229044e1d2483782b321e11d261148227057e517a312c229044e55047e344ed804a004c093407580ea01cc179837112ce13b414688768b7b1a14834407580e60dc4193807509db13b40398371092e09b46a844ed89be004cb31927b00e60dc419784f10452137c78585f52d3901d61138229003613b41468d8500ea04ec10a82f10d5e037c06c88670b7a10346b68ebe8b7b0a34039837105e6557c43b807306e2006c24b8961128636b42de937480eb1f74039c07300ea089c114801b20ba13c401284df00260abc1588fc72a0241ba03ac01b09e208a401284df044e004c15d82b9055a43c4a808fe280e7006c113822921ca417c278802509be004c15982b51fca540487f401b844e08a40398cff00360dc4179849700ea25344ad8879051a2584364862510de1d2409893ff0996094c720462580360dc403a895b10f20a344b086c9092e15fc113822900e60bcc09d8e3b05e2259c2fd853f2402189243cc01b06e201d44ad8227045201cc67f894d05e6125c42480a9041621e471d89670d8a576c265825326b121e64ad88490416125c054894d05e6509c4374859830a06b203ac01b06e2125c42c822700e60bcc43e8e3b10fe21e40548075084e271243fc073044e08a400d837110b221f409d82f10bf638ec179825310f208249a394eb138921f6179874906d21dbc382887f268e21f243fc49710f2019c3b94879a68e216a42cc07300360dc41798497051a21e4197874910b20da4096876d0fde4d1c43e89bf10da094c4294879851a089c039801b05e638ec43bd347137e2714546883f8a7e4602039c01b06e20bcc24b822f121201cc146891f151a1db43f784970a82214a039c01b06e2125c117890905e620fc10483690ede1da438d87f700e60d1c1a9890512461964360891310eb17a43384073921220fc104888d1226155448b81af120a215448d401b892e08bc00d8073107e21d41848909069a0a2c1a0834f111a247c482892303fa1af40c486592d66244a43ac01b092e08bc039822708ba586430e8497045e223401280130252244c08b9019049a3f3230ec497107e02a41a6835312125b8c491445d8b620b5e26f887480e7006c24b822f05122424184822705ae0a24484828d123e1b2c1b5876d0fde125c2bf861c803708a411382eb00360a346c282d6803708a411393410026006c0398e9d09be0bac22e487589ce153a438d60d1d6a3a7a436c2052c7d21ae1b8832490d3094483b429f8b820a7a433c74718da07da432c7471a82094468f4861a1ba093489c485f9ed209347c5485d83d2337a42cc229044e458242ac2010fb1214e2bf95b090a3081c9d9484d841a4b02422c2092d31) (ReplayFast.packedGroup 6 0x1143a48df083e302bc25e804d03d6363468180f30382010461241eb83c6390c15f8d3883c702bc026952903d602640f881e31b9a0ebc64641f1815e0134a948d5303d60264057804d2a520e2c51341eb809a5a2405741e38f1a0132057c221098236ec69082bf19d212f46c180f3015e369c0f194c3254a36841d58c7283c707d40f881e303d636aa057c221098236ec69082bf015e32ea2b9c0f31b89130611084bd1b06013426080990d0a2e2c287860d1b41130611084bd1b06142c2e488eb009912f625e82b30442348425e81030526013426095290ae512f61498221009a12f46748a2b2d12130225ec04d0b0a070425e45e3801a51422c2c2b5009a29ec0e082211b764a0472144bd8442161403e4221809a08843cc84bd01e6178c0e086a5254a04a402286cc8d4b08843af45e384421e6425e80f3057638143af804d03824a940948ca5008a0eac6f144bd8e961d346cd4221844225ec2f187730e0d088602682210f321a1425e82b9055a28ac673850b171512f61798221097a01343cc868519ba0abc68e85c90d4a1ac42f988950ca112f602687990d0a3d0425e92ed0c7612b451581a505720abc6588d331a3a00d42e485f70a1e35246938d1b089628623ccc7991a9a0af466e479985720aec68a422185e61ac40f8822d05de088402686a5097a3fdc3b9874b0f32192ca61879b057638b46cd8e051bc60e0c079851f0a12070415384ad095639942da8d7f0cde0f942ae87e48f371dcc3a58ff71a66353468e8d2728ba11241988cb11a364a846a44799a6861dcc3af4777808204a23b9ca7b00991d7e72182bb1a711d3615d8d1c8e970ac41568d4c8e9332341d58dcc8e0f34e415c8d02867f0cfc1aa46cd9a5631ac1d58d268ceb191c0b7832c8ce705ac03d451b897a12fc2608ea90a3633f2306c3a91b4d179e18b8bb48bc718ec9a145dd85062dea2ddc2ff1755161669c8cdd02de34822b9cd8d056634e228dce2d057e34ca260c4c11a2a337415a8ce6898331f46cd82b31a99116e5b085e116bd0f6e15482f0877b165c26083651ca90cce12b82552a8d0b464048864839b1afca004121902a1d9440887b50399041eadf82bf2b710346306814108c9021695c93ec80375964178401380260214179801b0516228417a830b020d021600d8013010a0a2c4508353068e20dc46e88b704121f3c3b487f70cb21b0443a88c6810b006c009859b010a0ff414588a1106e221410483690ede1da43b287f701a222dc0d78349119a2374801909f25c219cc04a85e707864a0c95940d18e36082400d888503124b944634013892e09b400d88a30242004c459829101a223541a0834d11ba15fc45b88850d7a196414a818903fa0b4216ac2bf1ff90b4624b80a906ba0ccc3ae87610ebe1d8c3ab874b0a3a0b440ea869905a90b4616887da859f198ca8442238de652ea009c0130036125c13688d9059e0a42090c013003608a411382f302420bac46c41218242125c13682911146006c1a7834d11aa237411186bd03fa222446341218036048417a88bd068222da1ccc6090c99048600d88b28027006c00982f305f60c4c083c229044e19d2009c49704da338400d810704520ef400985e10bc604847ab80130bc6178484c822920f60adc22d822720be041c1de801b07321f8c945927728ea0a5432d908c8733157426f857307ca0fb41cc908a82430ad48ad8f75004b00bcb51868a8027041c24b826d0452457484d82b3203a0a4400d8229004a089c009834d02424d041a088b3052a22da1dec229225241cc15a913a843b062ca384107820e0a2c00d84f109be17d40428107106e22f410e86cd11a1087636988bd0b16175c26096610ed61d4410e88dd0cf60d4c1a4969f110a22dc46388b3022e0bd46f6421d8cde10da0c7c6c90b450456054936e820f10dc068c49704da063a042c8a7022a03448739347114e02140688107022a36a424b80a926de0eb46974107932e0d3c4a140d1810a218c1de834f1091021608a8085268e21241a68833115213244214085822a229c1de820b092e02142bf9392810b082c3648497010a51bca07810701a2250a083c497015202149b7857f28de1f14968827300961d6c10586c9281e1f342b484b506ba49cc1bf821d0eee1f5c083818904c9087624b820b0d9251bca0780d18682132445b4085892e15fc36483db0a364f0424b80a90afe082c7b1851b0e9a09cc97185670ad21b2425a821d0f421c1c06980d104a6012c4138084843b36a41d69626810b1d8424b835d043a00b412988232976196437987d7010a099228dc20b08250f6e44d834d12850ef69a38115914e216c08a898f1bb2256a08ac115069a088e00d8884822b216c24b88a70b3609b408a818f869e0a4208ac8a7022a07f400d88b711ba062432c86bd2d66231a08ac8a7031e088c1a08349022a25b436596610ede1c6c41289a684470d24431418f914e1af40d78331092e15fc1ae8341031e0ef44278857109212ec058818b0cae19cc5d487990ad21dbc3b387650f3e4b443ea937927e22a4428d8222877b1af40d78331077a254c3bb818b0f35088e2dd8222877b125c05486bd0afe08749d093e32cc2159c04780930ede1d9c38d87050f3e4b449f5877325c609cc02593070e861b941bf8da91059041e10584b5092e02a41ae882b1286)))) (q (q (ReplayFast.packedGroup 6 0x268e2e489a282a329645948b45167a05445554a4f949e29f41878b32949f0c2c1848a5c873f2cbc1cf8b2a86370c6c527494f929e0c341848b44929f2ca41888bdc8637253c18a831b1815293e5998b5f063229722e9c5d31ee6499a51ad22b249928ae8cd91a907563bca513d1991de20eac8d345bb8b762a124e9c2ff176127465a996231659273e07d81f68efb1df452d49cd99d6392c1f68cca93972d345a48b1102362c1a45ec31505fa29c2459c8b305ea22f24e4c6d30c95271657083051595270658b89bd20c62cdc5868b1b24f22ce24dfcee907da3bda4decb1316c22d7c93c8b2088770a8c21d82a493773d741f590b893731aec2f0861e926313b449849b7840e29d24dac9b51cee0f9c73f49b587da0fa478c48f5965e2cac586811b1605208e91f88f526a2208a4d8c229086e01e24d7c0f90ddd26b635f9372935718249f249a988ee1ef24d3c3a9238d037606e80d703ed1e763ce85b6934b151c35249a38b8e04024d0c3390549267e4168242933b0ce43cd4999890a12a24cbc2f320c526562e19434874358cc1d0911b049643224c9d5190e792646363836a931b2124a73934093171d1c4c5824f0492319a4c5c74718e2092c68f4989a5ae3ba24c3d09323820964778498584aa092475e49838c2a11ba41ac22d04821ade3a386b6882b0d8c30584151aae20d433d85ed09da23f24c0c489095122be0f488ae85a7079404682d292fb549465a497b9de6471c12c909482471834091497997a64d1c60e49758c9605dc6ab4971807e3d5a01ec03d1e6d1846187830906222a02295c6110a5525b6879908b049a46724b5c25104ae41824b3c2492249217e42f8f56887b10f409249638b1a58f24b0c36103ed0c0655c8aa706022aa24afd4b10c95009e013847492b7135c88b4953853e00a4306817c929f2a8453e494d96c24d1c59c449382760d8c30a922f0f4216dc07e84929293295c1868a5e9287432412d8eaa92833c9c7d39248927b090411f84d729e1124e0f2846b0926111249dcb41268e2ca249cca5916822d1460c8b28926f30748318bd2926b23649f349338aea05ea498c56500e924be0f081ef02f124b6590865916c124ae36286bb18b1249e28285092c0e4362492c7d3182a0eac0d949239cf257c47cf49218d5e1a8c32649198d52246248fc81b0c91247619d848d29b5246e7d292489233159446c49178cd6540a48ac5cb2621244e8428a4f152924468af929c921f007c062490d905a08fa484c6b70f311a0e33e8682920f553421f490591b216da481c6a906720bb215bd09b20f60adc7e648f791ee39d41d78fa292030cbc17748d5a132235480d48ff9e4e47cc1d7924891fb1b3c3b9441d8fee107247dc6b7048923e610081fd140123de7c88f99075a39ca068d2b901a123d6411844f247d1e763ce861100e9218ea0d886321024332479c4772d2a11c2478d5cf1cf123be10389da91db11c4367969491d7112c2278fb291d3172c473c0f92621239679f8f4f08923d12341c6830b6d238e814903c91c33cfc7a683e71e85237e8cd844f2395237622791ee91b7236c8138e97075640ca46dc8db075e0ea474748db9d1a0eb480f48d98c26183c03a45638ac616da46bd35f290d2356159915a91a718b431c85b691a3432485183a9215d233e60a81b3075e38fa466c6330c8a16da465c3af1d9d1fa63f494191e0a0ea478842c79d92232c1638eca91970ea41d58ed0919305740b481f6918f3edcad18f94918b58c47c548c38d521a7c32548c1841e1e9a45cc17102be07da45bc16102e607da45acb031656566459745958b2a53f2458c211032e070a397c29f0e5d152e04e82ef0a46152a457c6ad093922b601b8a7891571acc353864c915353f437086f2914f1d2415348a3892a22862b183e29137124c42e4891ac8e0db2442c6630345067e0cf83d1011921962db868706c20d52431d41b057e0acc8c3485b85660ae48aa48578c9a1814153484f83be4fd2424c363027607da421c3d50cd25abc20648378a12552a419c0bb04f920b602d805903ed20ae0568442904f007c09348258c1211b43264823a086414a40ec0ab0afa4e022f7d65b0bdd01360268890882b013420a4389809a0e22404c04d2d21200e026948c8ddf0134377418d809a06323ebc04d252903a602680e8876f01341db455f809a157a0e3c04d038d1f560268cce8f9f01346ae47b7809a58123d0c04d2d191e6e0268e188b9701342e545c3809a170a3ccc04d24b91e36026939c8ee70134b4f475f809a4b4a0acc04d02b11d36026929a8e9701349794433809a10ca3a4c04d282d1c1e026948281f3013407c4587809a161a366c04d265502fe02680be8d6f013498c46b1809a2072352c04d25b1133e02684ce8ce70134401460d809a4a4a2dbc04d0d6d07de02681f68b0b1aecab9451b83fe5a1441244c1841e48140be44bd903619320fac037006a3f320f8c0df0ce507ae27184db0a9d02be2db85348133138c2fa404d815e01340f5809903c70704940409983d6078c057804d0a3607d40f884bd0c8e02641d48d27097f0fe42ac44bda68607aa110c2c51b2d07c60fa81eb015e12fc110809908e205dc1d681f0844312fc323846e83eb34ac0f18cf7057e38120f8c1e3194a0afc63241eb83e212f40268d8d03d6340c0e080f30252) (ReplayFast.packedGroup 6 0x2aba6d0c22d047e1d1c6d0925e9f7f0b6c16e8f9710ba07da7dccf33049644927dbc259049a3b127d9c24d1d093ec611f963500b210327d7c0510dc1210e42186bf0d923172446c0bd11193ea6144832e9f4f273c1db401b80360c9a582c57f0afa2c12787cd671e1d3e962bf93e09f47199c1514f9f837a06dc0fb4827801e209a7cec08d01c93e5e0fb833d1b052a9e55382429f2b172c98a4f93a1a6430c8524f83aa4e0a427bbc467253a0c9a7b9c19909313da68558f07049644227b2c5f9054e04dc0bd40fd81fa58ea7b1ceb321ae094c8374f4d812a033a71ac0df052115362a680951c693d0635486af0d661e7207dc0fb054d3cfe734825b1ec13c7e1f483ed2461221612086b70cca221249ac4d709c2138c5b88934910b08b43a38241047e243435b80170032221275bc25504b6433a175c5ab05d60a2c2d88eb70da63a7478f8e3b1c963d042cd8f4d19d60e3479f893a9e9b20243f4909d11ee0b1c2ae8d3f055a00ba7a2c1b526593d061a483470b560bac75b85b106a20a2c78f8e3b1d3a3d047a1c9d1057642727a0ce4b0da60d843158389257624ac2568f3f12760e3485282ad22cd3cfe2cd83e5213a23dc3f48e399c720b1a789c51928252b3e920934f208a112481349d19e26486c8ef83ad23fd23ae433849e91cb083cac84089811216f2180c8e511d63e4c7ce42fd85fa0c02182c30513a12716554809513f50bf64e2831705fa2b3a798ca0505f627da75bcf1f06a20a2c75b8b169e3f16c40754f1987ea12c268dcd1b1a11017614f805c91b323649ed473f8e7e15c275bc0ad08dd26fe079879a89d713ac04e447b8fd223dc1ffc3ed2a8903ae07583ff08f5261e22f880285d726fc75b85b1130e1b4c1754f11803203144e742f996260be452e42eb85d60274305813f0c964b5419c85ab0ee53c3e20381f69e1b4c447074ccf8cf60e224dfc5b11d3a0a34786828b1d76333c4628069137d3c362d88e9d051a166c1458ccf1d7654cc03488c51d8e38e47514eeb80d2082c9ac94868b7716ec5ec4e418c0e390276ec06914ad3a261f68e889db73a4c2278f2891bf237c80b4ed1937e39c2075d19d01d63ba2744c0391d1129ce2ae8e88930f0a2c4c38a73015a11d41a849878b6211dc4c3460180d21802767c06914b90b4e0f682d29d972d84764d06316713b068cd8f8907da47224eac20b0402275275ec5b12b8d3aee4fd906314013ade14588e291974524465913e9d6b0bac4714ea78506090a750cef9057e3a2a74fc5cb087d3a3e15d95d09cff41f415890aa9cef39dc15d82b11d4139de77382ad1d6539d68a7908b056a4682257c917095d238e53788e29cd72d7c1868b329ccb41cc86e824b1d8d39869b3817e9bb300646ec499f8d6e267a72dc9cf054d3956022875e9c9f2c4c17d8b5e9c972c4417a8b2c9c8707840f781809c831aa430285e69c73157469f4e2d83be4dda70ece711f1609647ab4e199b924ba244dc89b03ed381606093d29be31d3403a46778cee584a6f1c5971bc5261e77892b1238126164c389439286095c4c24deda6123aaa6f1c0c304f9376600b81a3105937360a1930a9b930954127906894a713ec28091cc905720aca64498584aa3c92471c8e314a519de4c286769b8b15dc8564dbb8afe31826dbcef91b5758a484d4da7905a4f4a267c6350c52133a6d0c1b51059366e08792aa9b1b182439844cf899e170c44a436f8ee20dba6c2d2a3047e09040a296968cef19dc7554d83939e0aa2678cfc919e20acc15f91309aff460c82382b3218d34ce31c85c31a65357638292c89a9b0d5448b84ac99ab527c66a4d399aa63fa469c8d4c9aa743148504d4dac5e3fa26a4d5b7214534d669a90a49a733f54b214d35a3f60ad48b34d338cda234a695c7f725fd349e16d833703ed348636486bd189134760df81b903ed346e33d874c92331abc48c4d158552564c3cd49cf81ee273a306c60d024d340e3058648999f333c52b4a5394a60bd452b46a78d661a9c3254cfd9eb60ae44704cf7821a4d2a678d07120f1317e19b81b906a92d165a28c5e99d3406484b82b322b1238e187942e91c3238447183eb07da4082673c5d3245d337e98d84e91db9226e44d89ae92c356f42e480fb81f603dc4b082a499bb15841f04cd5a4ae0d52537c30f06120bdc5374ccfa0c62972665c6cf0c95309661291f699770c3c1848a74996717dc2b1d5930b8515862b08562996322848868772994b04340a94949890611022cac55d0b290c4e308894906160c4c59b4c9991fa0c92646c67b117931f63b988fa98e717b42674c6d8ee60c92635c309061e277a632ccb707da36da5e5c03f17952d162a18b45181d317e5a28b34984b396c928490586c6241260cc61327ad2f5627084d90a9d2f4e8f89049089e492a01ec03900792f2e01b803b1e7d22f6354869f0c91175635786ab0baa18923bec77d117a2e8418189de976b285c8318a2e9717490c8f783a924192d162a0853d166d2a9e97386b69543004499043db82760f6a54dc503192528663659396934300e450c492b8ba22682421c6c3125520e62c788428ccf199c41c4a9789060fdc26c83e1003e136c22246b7845a1ada53dc5290b6d002e1c0800a94f307f494b43a3840a0e8a498c20f2ccd179e146801312610c162f38ba1060a2fd2538c0110f19)) (q (ReplayFast.packedGroup 6 0x1d3c43c4859851a0a2407e811b1276105c06c80df042a201c202847b17aa18bc3208495139a07da24ac08b092a21722b1c0df07fe085406c80fd02360a3417e8563060b03ac46d82b921390bf6a6696bf26ce219208dc3ff042a046c06c8849219e11ba08dc0fd02364d9c14685530512037c1ff82fd213a03ac12a8257060a2c3c1c68f0285fb03f408d93670206036414483ff051a21f41828b0f177a0bf458a838d2bf6203c67587c711924b3442c487d8aa6396cb0e957d00c5046e06f83ff2c1503f606c82150236212406f83ff01fa38ec9aa965d0502497c85c8242823724bc07e846d02360a0414480df082203641ff828d131a07ac31d930b020617e445a898b1192061445a8ce7061221fcab5887c9b570c2417b8ba099cf50f4aec82b521ca092c76a498d925e03f423682810512037c20883ff051a497c11f8e9d116924be07e811b01be036414083ff265a0854497890d082211b4144828d116a220674e856383d618ec07d892481fb046c06c83ff042a11bc2b18927109248bc0d080fd090e0fea2b1c28d07fe037c144811b162e154c075411b81b2037c1ff82150ac6046cb2e87cf008a04a208dc56308da0fcc1fc82810512037c20880d907fe085414688810a5a07aca61863b261652bc473932d093222d407d811b1b9239da08dc11b0366425415f8daa9103037c2b18281051208541ff8881082211b414688b5a10257ec87793470d9222d2440ce9d13162434120932d09ae4ea22b1c3f90512037c06c83ff042a5644022856306c61d7a2b1c3ff162e0a342a98e5b238d123624684aa87ff05dc1ff863f0c8e05bc2b189d11fca42722b1c17702de03641ff863f0642191c10a856310cb0e5426d80fb2aad1ad61d68e248ac7036414083ff064618fc19086450c660854146841107f2158c4c6892b0d6a21922b1c3ff0c7e191cb4e43ff82ee0a3467385630aa6031cb5f95290be619bc1ff43c581060f122b1c28905021044673828d064e17cc1b186810cf611bc2b186152b662174440505d91425612673cce711030a24146855302ee0bcc0a480c701b2396c0748747192a395c4408d4099cf0a2423790f519ce0c9a72dd05d1cb543d60bb816f051a154caab50f39c1e3fa41248d52927f3fbc88a844b220d249e49f92a8820f041c8c890d9056641620c1c92703052b965728c1d18c2307a877d60f16b943aead9959a870f466c1c390169d6f022c1ef4799845a1d1cb2e932d0f310ffe3f488f707fe3ada83ed08502f13ade854907c92f73adc4bd4495892a0f8286ec0ad1c7611ba6ddc8231b75026626b8098a0fb42749e2907ca10f19ac84350db8cc65532867cce72551421ea4f8f19093d421602387409cb7421c8424dbb900e25e269acf4108d526364e78dba863b0c749a093db0b9a2632439c8731cee0eac69a4dbb9cb6564c4534b8197024d1c5548b031b762cd2861c249220d3d0e7a180ea9e3f3c7c1f591e4a0f72b9c6148bd920f62dea491c9451246512437895d1278a4a1415a9421225942fe1d088f4a173138ca7350af9f7a493c1f691f6a1430b1c47b85950fd1117622e8f0aa0fb1fa447b9421058d3b9683e90f89dbf471c77983ad23513ac675890d509fe435a758c4fd09f213dc86c4bfd9dca3ac415a8f34971f40845fe8b8f21912ff66f682b51dbe0eb48b94b8f856a46125c0cab516122ccc83d8b5c90e745d485882b5242d046e47a887320c62ff443e86c925562f945b98ba302362fe2439c87f171e21cc5c0508da2323c8c03790c6a10f418c5a2508596be2ccc5ae8991189f14f48c04bfd97d22ddc5d3811b17f92e3e61c8b8f1776046c6274b818d964b1c50c8b8091eb420483188f4a1032c245ab8b1302362d2a82ec5430a824172799cf331d2e0afc757507da19e092488f507b8afe415283cd0d120a20acc8c548ef8ff223ba7fbc7f91fee080c50e507196ba2d042b58b60820307b4080888c93ab27547248a5ca0d316ac4534ff78ff223bc53e4efb942a418c5144e739e0a3bec1f58e7281a34a8c06848ef841623ba453cff7114d419e1a392dc9f77179462d408da5ea38b404644af895e0d527bcd1a1056a453a755cf291dbe0ad47554f5d9f763de415a8f5c986b12d425c84bb186941961a6832e94f70904b1a92e714f53ade75b8f2b04ae3ab2078c0f12d75267634f899c887b1b249c3419d833a10f2295c5930a55228e2d881c48d23022c45142658d220992445c6cf111541860fe93de804b140c012499d8d5626725decbbd2c5925d63678974a0bf15e42bd87229f3b07940f68f9ca0bb315c8318c0e9e831a847a05045841655c2821c405130d3bbe77c8ee908923bba7d0cfa11f7a0eb473d503d81760a42819c9cf0545275672489d49d0339a473382bf1d0140b602b837a9f63549c7d84feb9fd60afc88e5029a08e491c2269236a043595c7944a71ab5229c4151501faa62138c8a65003837606d4366489b88c2117c44d40cd812a03327fec2dd067216da7fbc3610545220e1aa836111053fd6054842686e70dcc36b4fed9dbe45941d591729fcb0afc46d4f179bb2090a76cc3a91db13c267848f1707523bea441c1f7110616da7f1c3230aa5021604282a49e373ca42248f1a80bb01740144fd5887e0eea487d25f0ebe243c0944fc99f3e178a2b1c5630be93f165a78b2d27de) (q (ReplayFast.packedGroup 6 0x33ac65b8d1f2c1235aa42ed19912de424a2f7c50b0bdd1bc6105949c8d6b169c33989948cef49c4067467581a61c0c3e584c48cc3190c2d685528c3b03e490345bf8b6e0b7440445bd8b7e105a2abc3c30aae0ff481a452b82ee4e2203bc011003201da27cc05301890246048910b241d124ea93840d03ce077c0f68dd3121104060f38100886f14ac43343db8dba3c721ebc2e104810ca623b8f24860b150462e42d780e201f2134c57f2b3d08ce34b9520842b2a7428d8a9283d301c4238418d9fca274207ec07108ed038e3048d56816b3e448e983eb23b902ce23088e68123145c28f911a80e3037c0718071051a063472180b300e2038c048818d27f625f4675898b01fa0d8c1af81a5018e375405a8e4b071a54dc6a083af18cd063603880e301220ca43de807081c701c41b08363012251741af80e302d605b44558b171b0236e415a8d1e81c701c40c680e30122530c07e836106c651740e0818310e602d20c6c07106be02441b180e30cea1ef2071c09100e20d8c1af94b31a2e2c5c6d88db909f202d6038874718e20524063806f1a3d02ce31d85628123024403881ef042a037c0bd409181be01c407e81e9111e07bc98b9529051a07141798747045a0d8c1b2835f034a031c193846d24b602441f2841111320fe447a8ceb196a21c49dd837d000202044d0855d0de608cc945844104d2038c11888a881230d8c1af832708da0bcc04894d12512156426d8011262237a435a8c8481231d1c116835f19d632d404893bb07da0c14a65887c8123018c1c6961c80e3037c14680910aa607ac16b80fd042a0634abd80b3016a05fc038866105020d341a98347298607045b8968b11ce2254aba83d7082219dc4e543d78de235247ae83ed12f102d610a80fd051a024416b818d01660654048828d03d6154cabd821510b902ce07e80b3016a16f49ee418d851a02442a982d701fa08543238f4501b223240fb888f2d0e0d4c83e804707ea0a7c20b8405082e59ec254409181be02441ed93a909be0f5c0c680fd0122047c1ed93a909be4d9c1f982150e8206021ebc0fd023e047430e83d687b7063478543d7842a06560ad8880831b03f4048811f042a03640c6409181fa08540ca817f02f624c404884a707f20fd44d8848c812308540ca80fd12620f6cabd809129a2535426d8f652aad02461468417042a06540bd80fd026e24c49ee94a10926544434284370952011c14f83d72cf61aac0484493842a065407e83db27ba55ec1a3903310c50c16b0e8233126d06561ed828901fa0a041a3846d042a0654427932d2cba40cc447890d1d3a0c1420883f907ea23d4459907c860b555cb5f8304832b03f41a983db05120a041a3846d042a0bcc19086330c8a18fc24994e3038629ec0f381950f6e22742088ebf11e9227666e8dbb0ab222721edc21507b605ec0bf8371275d0f6e10a83db2b21124e07e816301b234721edc16301fa08541468281069a0d4c19386d701b207dc68e819303320f6c208846f0c2a5844af1849287b703f40cc8193032a0d1c1408353051a0d3436b85f308de185466e88b5072a4a2426b84db001a090c1ed48b5900e2d0c6128978913b482478e83ad247522060da81f685d30ba460c93e688bb144448f40fd88ba03f43de445d81be11723d3c8950cf219ca22ec0fd08ba0854140818100e21e9c09d968b05120a34296867717011e9e10a80fd08ba05fc7168e551e15117607e828d08ba1e9c6b1850d03d64ea493d8553002255ec31e82a711011e9e06f828908ba03f410a87a703ce395497d47a788ba0bcc07e8215050203643d381f7109204e411f88b51eca136c44e8394916b08540fb8139109208fc22e8e550f4e0bcc07e88812d7e227620890be910303f4431487d836638fc12c825328f23d8a22ec0df01fa0a3443e85532af608540f58f6508ba0a0432186310c7a2f547f1815b05e62204208887b10fe10441fe80fd0ca64c5444e88072aea24da44ec183018e12c4337892291030a342a9815b082e43ac352821501b21d7c0fb8691123a0fea43ec0fd1e15117607e821502f60a2409d8327051a11740f5885d8c7a3d94431445d81fa08540bd804708ba123444e813b05024bec4868149018e42a442e841107ae12ac846485d81fa08540bd94a102760a0497d890d05120bcc85f485989c6539ca4a4563a58a50d2246c15b21090ffe4da8e7285fb140c758411b9ac6257a07ec28d01fa046c20b846d01b20a0406f83ff042a0bf4b2e87cf26aa38ec3058849088612342b1897b17aa19049e9886510fe005c19b86ab2b991236258848d11fa497c790456381fa0bf410a83ff01be59749b3813b10b10bf614680fd02360364144828101be0ffc10a82fd10ba21f42b1888109621b3c442898b119246247c28f5b1b560954124838d1d71220617e8417131623244bd8bd50c5e1904403887f880a125243ec85d042a0ffc06f82810512036407e811b051a105c17e846d131621f4464887f231212347d88e9d0a5a1f5c2bb907b268e2f6c6308ad490ff105c4bd852d03d62f5431d862f0c824c2c98a88650aee28ac70c8ae490fb262c10a828d265a24344404865892a103242ec28d05020a2407e811b1276158c0ae821507fe037c06c841705fa216425584b110ba14b45c0485d81d623dc3f488b307da33ac464848b081a) (ReplayFast.packedGroup 6 0x32d41b1836506be05ec4c58805103e166c14880711f59207e3a3881f049634644c98d46903f31bc4c98c9a82f731940bd8805818e53020bdc52d03de07841b1835f05e63ef4038817b13f627dc3238a051322201440f4fbd86c60d7c7d6c32d0c8e1ef2632c35f06ca16c41488071018e0d8c471886799d631944334da7a9be369a7ccc46f08e216f44be858b071137362928dcc9f2f1d343284cf780d601b44ee48dd91ba491a16fc2df12191b0e364818919ed09ce2bf827286070c0c11782608cbf1b0c32f4f1fa662355a66fc01900224a9a54bca9729a10e7654b839d001e004466f4e119c220f9c1f58f991f2e3c7c7d68d8b1e953eb6a6a82bf1f853e5e70883eb1f793c7e70883eb1ec138469168e1126c640ec7d6922d1e3e42f4a6a82bf246538460388fad245a3c7c70883e5244e534494485590b7a108426d80112442162c988844508be12142d985b6926b16ac210402189623f4c34140178042005a494c501125121660f28858863b085c18e46ad8d5a24d26f4c6af1bd1016602c91b6807b0e2c01e40bd817a59ea477c8ef1fed2676356899c9e1f083452380712089133e28584ce930f261c48a4d1b87ea3c3a0cfc6811a35005e00b819e9117198c44544dd861e137249ac5d11f2d139e273893488fb195c23e4ffb802a59e27f9c205061650b49724fe5839e4e9a7f1c20725853f7e49794849f57011493a4fa3ad3a2e3a0c7c0d325ee063a7c8d0c3214d3d3e7f283c29d3711bc0be4e19857e47fa27ed301237a1592259c4fd2056416425983ed1e9d12ce2598e9b09fa40ac1d5903689673d3c8298fe3096640fc1fa86f4896741647ef84fd205600fc7d590571fc63f941e183fd096513f67c884fc8f57021c94c8e1889fb53347a787ab1d3613f481f83f3287d13f67ef90591fe61a2c39485b90e561be4392928d006e415c27e8fa29fe71eac74d80df0f563a6c7ef9057049a40b47f94fe589fa1e4c946872d0fc6379c2a092b28f571eac82b499387da14044c94fe38b62415c7f187ab1d353f8e7f18f4f1fca166c82c8fdf1a7e15747fd4fe59f56415c7ef8257203a14ac8264fe3a42640ac7a783ed20b13ea60388fa89f7f015c9534fab9f56358c8154fab8b62037c82693d11f7e40749ec8ff320b23eac7a74fbf84da16c42a981eb01be01ec03b838b12fa11b4988841f2a4e0fd482c8f4f10461ffc3ba928b1f7d3f561fa95269f7f4c7c7fd4fab9fbe09243458725251608b406f807b00ee07ac2a98e3b055a026c155833128ea3fea7d1c4351f230fe482943f7855a026a042c4b1095a0fdc95c808527da3e8a7bfc58b08650026ab38009081a1aa4b584f6587d640e221bc4370f393d761f994cc8bab17542064f45a39646e4224919a9e531b4c32649afaa36395a2f7c63b0bdd25de01c897681b726bc22280db00ed034606884429e4b01c4b5c4f1d9f824c72773c3091dcb0bd4589493f8492095c49f4ed5945e4d1c50b4eb587d63ac695980832979215e39a885684f73f0413d496b92d625b2739c197041e070a72ac0770551392e14993549c870f249f64e2580e20cba3a4cef9056a3b5207dc74901f5386601b94fc9be30434ab246a19f824b540a143d78d521a8435b83d69bd31a8416e88a69ba71b1403593f69b774c048de8c7c9b73077c0f6817c9b57015c68fc043254d18f631e85528aaf011461f409b813643c48448557049209348ae8d1f231d155e8448dab0e4a1cac94686f9232236e48b6803f1ba645f46dd8ee7075e463c2d885571efd36ee6dc916d1b76463c1d491789b77037c6d5872b0ef642246dc916d1b760f9441b85b12712154c0f58077230e25cc23693110999374e6dd83f5231936ee6dc916d1b763b9c8bc83a9231e37262d886f49b770eac8bc4db99b7636e4a1f8ee69b770fe48c64db9a2f20eb4a66918e9b5742247bf868b232136a6020816d2b81026e8c88da91dce026c7bf4d498aa64d5403d409b9a92463c017809a9a9335246d4c0571b524574953908900820ae48054da98a56461a6c0c60b19953526a708ee69a3f228c8c3409b8a4a026c12093d31a92016c691917e813742248c880311a3e44c43a1928b01021be4392809b00d61a2a6a4cd4906e235426a4c0711f52191c8c34d1f84da4c7c89844d18d1634fc39384d12a19345e79491f5075e492a21dd267245e10ea673c82d2d153086285863b18425af266eccdd003e1bba223c5b7071250dc2234cbba7120baa65bcb1b20c62c8264fcfcd2116112c8484c739f562fea638d01122a60acc8474473865e11ca17bcb3305ee2e92612cdab1c95308633f86790b8637c260cd5531fa92e0e3bf83a688e70c4c239822a970301a44fe4b438a1a21ba58ac4b9096e3082059c0b303ed2c3e1f9936695cb507c2724a7b91861a1a515d4bb283e324a4e8d0f92c9a3b924e6c57d0afe2e0a4e5cd03064926de0388324936b378c20f40fb9f7e03ea4d8c4db09ae327a4c6d2b9293e51aa057c383015d25f6038842092bf062c9cc4937845a1d1c1138c7292470a3403d41cd8d7e248c0e6492f8f96074c9d6492383a651da48fc13129d9242610180690d8e0c6445ad681293122ce1d68da8915732ec594830b14b109ae2ae826a91533ad4189489d9242563201ecbcb007922064408bd9040a2a12440c20d136d21ce1f491b490cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3454a1f896b92d63e4268acd1907ca14aca1f896c9a17342c68a4d198a5633ca685c24904ae448a682cd0b0492095c7b64cf39a0a33cc68583ed1a2b4354128906c9a173d841288f509a0b17f41f6885e99e7092412b8f6d07da448a675cf391e6e09347a5401d803a3e6216fc01d05bd008600e802099cf00747cb48b9803a22e221bc01d086d036e00e80da99c70074aaa4cdd803a3dfa091c01d0245335e00e9002888f007422340dd803a0372610c01d1841334600e8dba999f00746734cc1803a33722dfc01d0b7d03ee00e80fa996b0074693461d803a1872249c01d09251ad600e86b4832b00740ca47a7803a1e9a659c01d206532b600e8ffc9137007444d4ca7803a410a650c01d1e2d29c600e8a70993700747ca4c95803a3f22647c01d1f3d243e00e890e990b00747d34987803a261a63fc01d1a3526fe00e89be98fb00746674c75803a3a7a0cfc01d033d267e00e899e98df007469944cf803a133a48ac01d1229319e00e8d8298cb00746ec49cf803a273a631c01d1a39239e00e88e69837007468a4561803a1582572c01d18f9269600e89a48f3b00743ce4953803a254a341c01d0d05232600e88c8916f007445b48fb803a23ea469c01d11a5233600e88cc921b007448648c1803a2302416c01d1059222e00e888a809b00740264389803a0e22404c01d1011200e00e88028ddf007437747d7803a1f5a074c01d01d10ede00e83b68abf00742af47d5803a1f523dbc01d0f6d1e8600e87a08f3700743cd45cb803a172a2e1c01d0b851e3600e878c90f7007443d475f803a1d7a0acc01d02b11d3600e874c8e9700743a54721803a1c82219c01d086503e600e80f88b0f00742c346cd803a1b32352c01d0d4919ce00e86728b6f00742db41f7803a07da4fbc2772c7923a600e88e88167007405949af8792549a4d4c01d0da2198c3a64995aa2a5af24c9c01d2b26172a4c8c2ad0572401c4c5cfff075240024a5c8db057203aa475c2ad0572401a0cec01f286e17d40ce83e2915f0aec2594867803a345400f8f10903f080ca024805803a01dc154879b12c607aa3f0c0410f211f7e0b986ac8c1b0074a8280c50c191ef653a806716511b8610381fb15cd08ceb01853d0465088e37082228e8f007465947098b7a1ace49a840c8d4f007403881730f1915b61e4840c873b113c74b436583ce101c4754363803a34cc2f943618b622d0a1afc7750ffd0b4600e899483df10142de41e184ee4f4a084c0451835009608b8a42803b009400e82d102120d84168836503de0d8c0f0835e86cb0094641810886c704246c5802486c35354353435f82f226a2084c35f05a200940f781e11b5e15b41b0839d296204221b0c35f1a0a34ec168801d06c20d8c35383650bd60a922b6c35f1a0a34ec00e82d10ada1a9ca7c83648adb34ec012839d0a1e35cc2b6439d86be34141688daf057a39421afc02505a200749fd86a706c60d7c58b8dae85a3009416886b32962319c00e839c8d670b44a7c802529aa15b601293fb1a0a0d961598d8e85a30d942b682d1194115b600e8e5d075a38021b2c365004a0d841b182bf056a15b467182a51a0a136ca68456d804a53cc6c58d8e86cb0d9469d8cef00490d961b280250086007472b8c9b075a37ea1b2c01d004a010c1b28c67073b35041d68d2886cb26443de859b004a011402186b3073a0d943f0439d99ae0afc6534365804a010c3ef802b0a06498439485b90e561be4392928d251615b4022843528ea1c241b2839d18fd1c2628192610e4e1b7c3929277003a1c243a382bf1cb91d1e3a385190a8a49e488847e1803a1f846bd456d8fbe140c00e92610e5216e42b689af0aba1f8663783ad1add1f7e00e8747049a092c64a47bd8b360094022804307ca0fe41f98d3b0f7a156c2ae8d708f7b00743a3822d0f7a318c28a894a8f7b00743a38d3f049a092c7994709803a342c1d68cf28d6700940218c8f003a39141d68df28703418c55a401d8f7a0e04a60807103de1acc00e43818702530414680250a1a49ec7ae8011115e07ac2224381ad0e00921b2c0250dba3212041c38101061c22084c17929dd027e2808ae50e790096012809f021232546a083651a1653cc0f88d95055a36c21b2c109004a350415f8e5d29f20acc6ca4109821231d4168c52b0f7904260848ceb0752368a084c02505a204240388ceb09f636f42cd83650fc21f7c39685b92a5a32b46a38d1907da1cf21b2c59b0e8e146467584fb06c60d7c2a28617162d04261b1835f11c5027e6758025013e0ebc668409f99d600946ea83af0e8e012c019837d1a82092c1b280cb25d635eca338e570e4a1cac394808112de4a2c37086f90b72027c084899286cb1d1c1259467297235ea0bdc0711aa1009667588050a1200fc0bd85b113220d944c592610e5216e439586f90e4a4a2c40f94f3020614b44fb83ed004a219c63784e529fa07f44c9486799d6142401f92610e561ca42dc86f90e4a4a2c1568d6b10ce032c4c9402587da142401f92610e561be46b4802509ca07f4a7e49f799d6318c1d58cc093270fb439e931f28ea139464986bd26a64e5496340258a1200fc930872b07da1be4392928b1ad20094a3a946d09c90d961b2835f1c6926461b1886b00e236f240fcceb19360eac6fd48059ab233ac63383ab1a5105ee6ac8ceb007a) (ReplayFast.packedGroup 6 0x8406a803907da4c3c249844d1c0e38841fa8448889b008406a83e701e213fc1f68493096e12d422684bf14de33e47058c45183a128c65144bf807213fc1f683910eea4a2c69e82b51b22499c19894751aed11361f382bf1a7a0f9c078802101aa13fc1f682bf092629bc6964449896a307206ac0d5089211341fc83f31c191136226844901aa12fc9b38d0707ce0354224844d08460afc63444bf952e5334a1f8e13097e3202226c44901aa0f9c2268e0d07f24d9c67c82bf1a59113622483f3299a50fc2ac8e271936321a224c3e71a4a374415f8ced0576367c0f18dca81ab00841f380f109fe1a6c25d81cb03ae1a3c2ad83eb07861e4c94686fb0e5a1f8c06a84491a4903561f584bb07861e3c371937b096a03541fc8c1c889322b434593810add03567108d3d09760f0c3c986fb07d600dc15f94d31a0e06947d54021804238c401080f101aa0f9a0dbc4ff2d49035606a8dcb07f24d9c69b82bf1a01035634d84bb0396075c347803901aa0fd470583c32cfa24a43c993810e5a54b469b40d587da00e41c584ff097612dc25a8c271c3e382c1e187930df64a147a994d280430f9c07884ff0976112463d80d5127e06dc5518dc7089a33b46478505127e12dc25a83f5080e10148c48c2d184e23246af8020991f03c449f83e50ef2101c2029189119207040104aa395460f943bc8483080e12ac0df855e954712ec5378505a50a370a0dbcc7b01aa0f9c07884ff097600e41f6930f089e2a8c53781b70a092a8e6f58cfb075625cc643479d896e12e425a8c2318a2128462641bd897612e4a8b41b787ce113c07883ed18f603542248a6f037a06dc49f83e7191e1e742048aa2991f01c425c84b50b661084647846d0d9e3142647c4b5191e12847dd4c8f896e12d42f28c54954705bc20688c90b16121c797932708da4b147a141bd927e11c40de8461191e01f249fc4bb096e12d42de8c3d094230da0dec477039607540eb84b501b210243ce86cf1546053c51e41b79b5205b402081bd036e1b34a6c40d588920f9c0788dd1127e00e41f6930f1c4203546988c9081ab037c06a4d31875637d206ac0131b5205b49788cd701a9349e51b8cd998a64e045ad4ca39b5232041d58de498f717a41f3477987d60fb46e146dd916e4e22224c3e70bd2112225fc3ad18f511261f380f109fe12ec25f8449250a38341f98f5d287e37d472383ad192111261fc9687152e50fc27f84bb250a384c2248de4897f03c41f384ff0ef212fc2268e2107f25a1c944943f1c4e1b7464dc3ad1bd512fe68384bf19f51de625d8d8b161e4a147064505a50a33e2224c3ad190103c60788ddb1c9a0fe4b43943f1cb232741d68dfc81e338f46fe803907ce14141d48e590756327406f80f11c5611249bd86e30ef20e441f2917a81e30eac64e80df07ce14147268c9b089e34440b68da92a16010407881bd0d99326e25b84b5092631142418e1698f7379454b8df498d334b469e8a971a6129be25b84b509060fd461340b3890e02ca3cec5cb19364c9c22f84850b6d1b7636e8c8689270fa41e0878b18f510de3ce8437091212142494943928631a412d8d429287095c12a8c96927f113c68343e787ce398a494c3c3250624a21f3cd4b127e250c6f083ab1c050efe1f383be928733644a18e5f0a1a29bc7ae8e1a94df24fc25d83c30f2616c4437872d26b635924a1c93f075a380a49fcca301be328c66c80370a061a5425d81d103961a3c49f83e51286397c6b18de11ca60fd470d83c3250a1e4c94686fb0eea534cb598c7a92870f9466c80370976394c1fa8f4f1c3524fe49f917b1cbd24fe651893f1bc20ea4701493f99b200dc28194c71cbe380c3c2902d1ac91e1628b84bb0972093402892610f0a0e9a356c6a90d5a0bb2249d22f0925053e034881f27fa053a384c4b517b110e632c95de842310e4108917a887310e41798b850e120a2c4a187090b3610e410881a505e6342c4b5885f013e587c4a786d31c760bcc4b5816d08da01dc6128a6f1392544449f9075075241da537c6af0c56245469c4943842201ea384c2110c230d341484439842201eca62837b041e136402986cd24c61c22108c0df00e208441448a6e84230a24693828100e20bcc308860b1286084469181ed087108461798d27050201c4308860b12860d1c10882e31a6603646334d3385e6138c02c8c6312f5250e108828d1b4e37340f594e68873250c108807108e2249c9178439033202ca693c2f3042201c414688a90c2202740f6834718ce07ac74e4cf3995609dc3524c89a8b642aa168c2d10be52e261518c8905492e1e9d896c686c7331c1b1485b9b264304156885b20092e16679896a96df09ec6c3415580d2080c3e487cb0e1a1c0c0aa8b6b83a6207a561cb8515864d1c5b74ac3869a0d3c1a08ac317122dac2648b8494d307ac3028f288c5318a444a850b0c6a1714b5a85b68f7715dc82a4563851a01c42b18d27050229a45c383150f761dbc3e691e9170934a6549810d15dd349e1408b069a3b08341028a9293a7274c54948fb905a23ea68dc5e1239d158e144828116dd0b462b186d105a118f62d8863c9a0b19ec2db42d58a064f0c93042b7856e0b5425982b301350b5615a82d492db0b64495485f9a0a217a4b5c96b12d91ace2de8d670d6534662de855f0d6534561f2852b1a32)) (q (ReplayFast.packedGroup 6 0xfea05ec0bd003a052c07a93a51ee204ac03e8071126904ae0f384bb096a103460b40f5896a040c01085d70d2a07440e5868f185a050401081250b8e052c25a897f0976305c07a9315017a007408181cb03aa075c9e6819902561aac54296e5029e28a20a5c3c1038212c2095c8c1023e2232092c0bd003a040c01084bb096a04940958c17029606f433c849f03ce559c20641bd8206007405e812b096a052c25d8c17024a0024258414b896a00842eb869503a2072c34784f51ee630b40a0c71d15cd04ae00e83e707160fec05e80d507ce00e425d84b50942128c0958aef114a2bac57e840f15f20efc1f3838f004202f400e93ed25ba0df47038e171b1203b42e085671c161ea438f94cf0a62384a095c0bd0942040c01085d70d361a5425d81d10396075c34784b5035a1c6c40a8671187a10442078a3d18b24e045b041258042175c34a81d103961a3c25c84b5184604ac3ce84a3024904ae25a84b90042175c34a81d103961a3c27a8f7318a2049638e8af4817b12dc25a80bd153a311425d8c3702060f9c0e581d503ae0e346138411029e28da05ec4b7096a311425d8c37097231340108d4f07ce175c34d86990d1e119c62a838d184e103c0a58c52803b04ac25a80bd097600745d784b7186e06f42348c17079e0f4421683e70716008409292ef028211dc038816d05d6107a0a0c02125de12ec25a8140825712d405e84bb003a2ebc25b8c37037a11a460b83cf07a210b4010812525de04ac0a0c63b0ca62a3c0a08da5097e36ca0a0c4bb096a5b22095c021037a11a421680bd096a12ec25b8c37182e0f441e7801d175e04949778c3b08ee01c40ae816d02d2107c0959611091e1244464882d018a02fc36885f2825712dc25a84bb186e11a460b83cf131e10b41f3838b00423d0428582fb01d5049625d84b5131e0f9c0108125151e51647a0850b1bde12fc71b4125897612d44c78103024a18246f78627075601046454125896a12ec61d80210bae072c3478306803b06f4234842d003a008495492ef254502f60de8469085a007401084b7096a101420380bd024a353c9178bb8824b10b408180210bae1a640e581d50d1e12d41e48bab245e4a8c954848f09220e2446482f3185604ac54240bd880e10140de8469085a040c1f3838b004212d40928d4f091e124405e83d5079225fc224846302821824339862700823c2a231c4b512fe10b4010945902b23d042858f0a828312d461580210bae072c34781408893040c01085d703961a3c25a8389119230ac0a0c307150904961628405037a11a4216810307ce0e2c01085d703961a3c25a844908c602f41ea83c912fe049469a846b0a1618246158307150a01c40b7816d084203ac1458bbc824b06f423484b512fe040c2168449058a0f9c1c580210bae072c0ea81d70d1e07940ee813d0282161c0928a85299e0c1c615863f01d6053c2dd82891451118e0de8469085a040c1f384b7039607540eb84b5184e104420783cb146e314c231846b027a053c54e4463896e12d44d9838b004218247e98f4118aa05b428595ac889300842eb84b703961a3c25a84632d6e1194b6786a903ca126c62a8307153910b625b84b9096a30d461183c9189906f61fa83e70aa206f401094fb0ae506f61fa91890892101c202856f020623240de80210bae12dc0e5868f096a309c5428bab09120c1c1c48c2a837b0084224840707ea462446494fb003a0f9c06a83ed1bfa38ac6cc80ed0f4a1e041d581bd193a10b46b04573ad6e4bb22b7c02129f60fd41f3922f0aa312e425a8c23071a3102234c3e701aa0fb4726401d803a00841f3838b25ba172439a822908d201042a8860b0ade17dc33286cf11fa158420284ed0b2259043f4456f8042142c72c83af193915462e494350fd111a696e83470f21007601083e70716007496e8735096e12e425a8469293e48bc626446980420f9c1c5801d01aa0fb423480f30452353c2e983c907a215440ef85870042172425d84b501a24bbcaac80eb12862d2a2a8c0210e6a172498a81470ba607dc2a8807d02d203422a8c0210ba61cd42e49315028e14160dd81f688d3008496e87350a0a17240798735262a174c30a81470b7a1014203880303ee11a40b4863708ed1416a4f922f162900762e4873507ea53ec2b9800f0082025c282922f003a3c2a282c3f5286a07bc3d344bf87520f9e06a83e7097e0f941f98504878f33e468883c719b5141601094d51c1a34f41e38e4c897f0084b5f83e787ce3742226c67b11a50f9e6ed80d507ce0a3422683f51a4a00dc28184bf18ee059428284052b5d14161fa828d02ca025c6df80210a0a375c3c285b31b9635542db801d0c2a1ac2282c50b0b5a19cc3a68550897f12fc2d88dd6897f0eb46df43e781aa0f9c69284491b861de41e3444987ea16f21f3c0d507ce0f941fa84491b850f9e06a842107ce11366e1877908930f1c69243e780e200842028dcb08ee0e2433c8980878f12ec1e1928d0fc61e4c39686fb0d36072c0eb868f0a061a2c456938125650f063428020877f0f0494c94d281db170407683c681ab333401080d529aa32f206ac021199203546698685299d03561d48cc2804303540108ccc81ab008406a8ca900420f9c15f8cae81e30efc3c5921081ab00846648caf00420f9c0f182bb197100861f380f109fe) (q (ReplayFast.packedGroup 6 0xfe0e5895a806700e4019803f1cd112ee25d81511d4112ee751921d1d0512e633c867f0b6d12de30a922f0b6e123c660447395ce12e452486e108e62aac25b8ae90d924b7c144827f13d6503c56044b980e2108425bc28b08e711cc56a44b58a5a125e06f80ea8927082c1194473a68e2b9a235d64b239d11a6872824d22b1119622180ad257110b6128906e85e3011c216807c827f11047548c75003204fc79082f088c7015c687444b842e04ec5db405582da014c02a8c94866b1f143e5875b0e0651a419a444988423f5420f444782a23f6415e90d2886f239c1dd4431888e0a2414685770a5a10c4b2484050822251421b44478862104420288a3051a20f414485770a5a592421b8f5b048e0aec7c2443780e20a34440893b086e2f6461485a1150907be1fa81ee886f2f8c9a38bda88630a3414090ea87b30f642de441b8cee373a20bc5bd095219a421b847088131034a938e0487cf192c46183dd8c1620d21e8c5ab0b6d0f3ea58864e877f0fe42de434580a61032173cfd7089e4332114c9bb2195086614a809a83930df41bf91d6833b101c27c4151857222ba07bc5bd107212aa078c63b107a35e49628c2081bb1b6c54d40b78b921a14340867b045202dc2f683bf0ee613b4312834905520674008927b07f6105a05bc3bf0b92539c34283e70a1602dc0e582e705ba03c41a4834f25ba0aa406e80f700ee05fa07bc3130455037606e9580816f172405b85f5079e03c428583490b920aa403b8f0a816f054434080710b9219ec05b83490d5e0aa400c80f707820bbc1b88900816f01c42e480b7071e11cc10c834518cd0546078929d0692499a078c0f1077e1724a7383e901c2036496a81f7196a0b9c0e5814700e20a3441e944b08e903c62e48349055207243429507069e0f3c1a983bf0d0219ec11483d10436273c1ee8807154210243b981cb0b7e159430a82e50c2603c474e8150881316ac204827910cd0f462e48349055200440e48019003e1a14a83834f079e539c340867b04521a9c1e884310522549c20d44318b560a0c2df83c105d510b646488b7008d0fa607080d9139d0f461f095ed09b2111a0e4c1c9077f0d24a5f41c9877e17b42e494e707a249a407f81c887a30f3c34283fb0692067634286810b920aa4a83819c877f0f3c34283fb0d0219ec2e4822907a20efc1f3877309da107a1f3c5c90be90f461e7868507f61724340867b04520a9c4c6801f1042111a1e7c5c906920aa4008940c878f142c3a6854e87831adc121419d803e0f8c65884d903390efe31283cb12090e8e146801309d90e3e13684970b21007600e92fc860f0074a5341d9803a0762109c01d0dd1075e00e871483a300743ed41cb8d0234120dec04324fd067e9c18932829720b41224141a396425415a9156824b237482340f585b220d2078c50b0b8601d2076c2172941035645b8476817b0fd424183dd0c3900860cf94ce803b008400e84b7096a0f9c1c68c27097630dc2088a370396075c34d868f081e3362010c4b7096a311400ec0ed01ea12841fa83e5017a008425d84b5003a2bac20781250bde050200ec02101da03d425083f507ca03541f380390bae1a6c34a81cb03ae1a3c25a801d2d523124208840f145e311c9c0896f0ce2204c3f78d2d01e2124c27d859c803b03b407a83f507ca007406a8117078d03d607680bd2a460082076c0bd096a03d407681bd029611a457341bd851a12d42348a288297035407684b5012a307408b84b501aa025407680bd01ea0a340a581bd0972308c2c5801d0042175c34a81d103961a3c38e8c2d0b663404331845f0b6d06f606a8095003a12d460e8d07037a0f9a0a5c4bb096a2bac60b8095145903b607a859b07ce035425b84b91c9a052c07687ff1d121dd426987a308623882076c14b097612d405e80f5081e2bac72683e50b3600741f380210bae1a540e881cb0d1e03b461e871d037b112c71040eda93e008433785712a0e1f8c08b8ce50f4603b467d414b87ce0e2c07a84bb081e12d405e8aeb07f60074010848f2d52052c61e86d10d6a045c68684bf19e9052e25d84b5017a2bac34a81d103961a3cb5940f5817a0f9c25a814b01ea2b9c1c68aee81eb03d4038814b096a11a40de8a8483ab01b45a041bd803a0434683414b81ea01c405e84bb03aa1a3c25a841115d62a3c1448be72d52043c1d140f5884203d41e4841e81eb0f9c1c583fa817b03d41f281a5004202f41fa84a7024a533c0a0c0d507ce00e41df8e13097e3792092c0d507ce00e41df8e0a817b02f407a8411081e0f9c1c5869b096e072c0eb868f096a0fec1e48d2681eb02f400e84b70396075c34784b501ea48142348c270332538c67181c3150a28a4109870917521dbc382881e81eb069425a80f5094a049460e8141003a03541f3803919ea112c6f58483077e37920a0c0f5094a0f9c25a8125183a12fc1d581411c6e3724645414187ce154400e8021299e343464b844b01be389c49a8421090a117c095c5b30b6d04961f380d500420fb46fe83a91cb2533c71e40f587ce12dc25a8c27071a311205ec5bd003a02f41fa8d07096a12ec61984b7186e0074a718113151d02f625b84b5097630dc1f3838b01ea16f200ec3e701aa007405e83e907da385a05ec01d07ce0e2c01081250b8e4c5405e83fb26c6194c97640f58946) (ReplayFast.packedGroup 6 0x35c0ce409f87da027a353c6a727110b7e0f282de8d1f181c67344958ac2125200bc00f002d00f601e868e8b731b2c2dc45a78b4e59223bcc2892a5d19de146867681b7172c06d448d82be12321edc04307b51d360d090868e93079c432472d87ee3de22fecd0b0bf91ca606f8d488e470bcc454471f8d9e29ea38ec56110fd0ba609d82e88e2b226c474419582ce0652384c46b04a2113c4b546e3914e0b942b9446b88d61b8c216c25708590946078870904ae09447e347099fb609247f746ff8966026c15782b683572c1c5968b4f035627fa37dd04f23ed1bde20388b68de307740f68c668dc7259c86b46e19322234236ec9d7012a290a29bcb5f0dba14dc5b38ab90dc2132459246e186821b8229bc3490dba2ae41008b53164a1b8c5b186f1140a14dc9b646f196a62c9436e8ab900e20a2452f9105166d1ba61a489108dc70a2c370cc79166d1b761a69347166d1b1e03689e28d771b1c35d46db814e020a363c289069a277423981fd0d8d1b661168de28d8f1b1c54386d915161af413f8a592cd2299a36cc34f0d751b1e14586bb94ea22ac8318a848d6f50fc7304245848a1ad6145893a848b53342d9943f0b5619c474e898508ee50fc9b39289072a16f40bf884f001a004426b840d08de329c9178244824701140914671a99a50fc35a96bf26ce0e5494484db00221adc369897d08e2555c15394e70b7a10840a386708d6f230c43c8773114e555a35ad4cd0d375afc3274699857a0aec7ee466b926e332a31dd3410c1e2dc2314cfed056a574227dcb7107ed0bb63548903137e0bb20c0c07d24be03cc3f087f1203e06020fac1f50c8218d409484fb01be01ec0fa86a30c82190c2d88421083e04a43148db90d9e3c6420646299b7213041fa840c89f7411c92382bf218d07d62d880df083e07d41e3867b0c5107d62d880df083e07d403d812909f6177c0b8819f1bc65ae227dc1290b62037c20f842103ea01ec03b8db9112e24843b988a7081a0fd40a0412981be01dc02092a719ae04a20fac5b103d6037c03d80771ac605b431d864702c2154420f81f50b2e377c15386b527b2037c2968ac3056e13ec4ff8b4f1c462d420fac0df00ee01ec2d8863b0fae07d43358665068e12b420f86470d32101c2048e3b114e050234cc33b0db907d63eb80df00f616c403b81eb0aa225f4323863b02da2f5415481f526aa1a6c3368d63069e1a6234dc0df00ee07ac15483e5083e0f2420680a31ac61a6c35ace0f07ee354a34dd3831ac6037c02f8c15056e041c67884fb14e627fc9b78b4e8d33305415b8151218a3092018c69903ea049c019869b0062362c7af469b8d3207d409380331b1639ea34cc02d024e00dc0fa80331b163ab234ac15b02ce07da019c033278a3a940168f58824f337c06f801303ea00ac446812702b206d409441f5a4b600f43478c830d2900ee07881f500763d5a34ac695007600dc7a446959ebe00d47ec468f97963d6401a8fce8d1727f45a086f1168d05060e481408d0311d4028467f81f219e64c984448cef16342c5955a8ce3038443d43a9a35a0ea48e6466982aa5242072c0e503ed189e36096c1213d187635d87fb0ce1184e0c494608bef0fcc2de44d18a0613422fac5c322dd01560b6804100aa53622f7d3690c9d177e19093888bb701c44a985d3883e10841e6840c8aaf172405b85f6850b090414283268a6b18ec684899523fa26a42a945318c76342429196108a27085c2258db912c114260b78556899f167c97b8f4c85ab01f470a80f085573c3c1478adc853b01f4078422b8be617a425941c985e60fdc8414051a1263e1c01b821f099e3bc4115913501be004c16a91c10b624e246b18077084221bc2a781eb17aa23648cc83e521ee144c8d381c90a1201448e1829d0eea1f8c41b8c930bd219bc44a91c4853b1574040928b0e461b64a3a829d06620aac8aa42d5899e3bc406f91350a5a0b547c384cf1de208ac8e1853107ca531495745318aba424c2678ef11a7e177c02b8d1f2b8d0b567c391350b3610842a091c30aba0f948498037099e379cafe87250e564a2c37c94bb03fa46fc16a9475263e466442e865901520df429880d30a6a1bfc2ed8d2a8b8f01dc3bb4575a4be343a267c05f099e4adc8e044cf944e46fca6642d1883e26bc21042278e923a8a02dc52500b6091417193d30aea09dc11382b700b64f4c13b82270a4a09141718d870aea01f40e08140844f149411384cf05a114160da85048b8333dc5c08a588b7f4b9c3a645bba40a4c5a2dcc6c70d8231721afc2bf02a20d7a2d6ccb518cd167632283728b23384492745738b6e0ce43cd45719086132a2b7cc99065d0fde15d83f68acf3194122418f8416063a2a8c46d262113ee27d81511f8e0af483744fb89f612cc157809a89f7092427ac2bd05623f2a276c6f70e7912fea58835f097e134e15f80f0897f320c84a4435ab7a11a21afd1cb07f20d7ca1f8ef886bf5a1c8e783ad235d03c680d8fcd06be3cf480c84f7202e03c480683f9287e00dc74583970e4a1cac394928d0df216e421a9011152e1564809435fa02e03c4b43900c81e3406c79e80f109a64062078c5b101e212fc74540f18aa64e24329901503d6037c03b80130716405c27680f1251a3c341af44eda02e107c21083fd07ea0f0c80844d38752403a25fc3ab201d)))) (q (q (ReplayFast.packedGroup 6 0x83c04483df0dda191c190819f04f91bb6044820f2cba4cb4667827c86070c0c59646778d121a4c2d143038292031c33b85b10aa6080c033852d05222b0c05480d30e021c1438687370fe60c0c6358261045a1bb496386c91762247c18f80ad18811bb65d9891f063e02b462146778b6209fc6358677282a107c29680c30b2e080c03386cb11221afe116827c8cef2fcc4ef8bf10d9219a2335c1cb06a9199e04487908c4721dc0448faa8c3b3194553448f930e123c66245ff96663e94584422b8cde08aa1e6c60b03960bcc335879316860bc617984bb02a2322415e8fd107563f3a014cb4307f60f343c9801303460bc401445998b3225e22fdc541113d176e36c88908b8f1ab43b9459996760a24145827f144a307c561806b0a8202a42bf818f183916160448930897b1b5425e412b884224d40954583890a1d2a2c0c5811db23b8a2c0c3ab075e45da29dc0ab0afa063a28ec0890eed13ce2798808868714ec55b835316ca43bc5a8853b156e2d7428e8a0304160d0c59186590bd2527229dc51d140607f45a88b5d098a1f1c96687d916460d04b0744c18112130228ec51d05122cd228ed34716b913d62be86c90f6113ce15186771965135e0b3821a898f188c99e84c6894b0224b63447f809654ac11a4439811201c42e3441d85d252aa00ec1890cb20072205d0d9081649349c4817702a24742205c97324990f7e2d8879286cb1e14327853685ef140c92a42c19d06113c75940259be2009215bc5050bc50a6e79f825704aa39f2137c2d9125633ca12ec2b70dfe0aec27a42199f723d8a0e9d4ab0dc60ba20dec08929c506564848a5c82b71474a23827082971afc7f2947a827320bc0e9936e826f074c41741219c5e11ba00fc089041e2fc409b81210f821d8c09c8347178a052c600819929c6128c2528c0d0bd2007a0a5d2bd28c60a4c9aa8ba48273302c09087b910160d4c60682192605048609083531819048609b8bf10112083c33785e9027206e40908347178a056c60084a3003f007c7e08195029604f4236817c829719bc7e08bd9068e2fc42f48137041e2fec0a58bc5174a52fc14a95a71eea1d54017841c832b06e417b820f029738ec02c8848803f128c1a3813717e202241078071002612cc0a58151055e026c933801f2cba50fc6a9401fa4ce0a8c65982a5003e138c27484db0cce0d941ef415b901a55e45fd842308cd052e04484b3068e2f1409b8bf102962e9414a809b25722e24707414b868e0224107813b2cba348ca1f92671df9048609c8bf10bd219bc09b8089041e302c2f984b30242128c5ec8347178a49e45d2965d287e052c77e8f8f2342120c439414b86222cca090cc0b17e2300432b930310221ff40a58bfb0bfe04820a5cc0b17e204dc2cc8927174904e65f885e90cde04dc044820f0386538c0c28197180210e4599847f178a20342118bfb08ce302c2f98311239504de5f88089041e0d4c60685e9026e070ca718193032e300421c8bc5027212cc0ad83211816161440a880b0eca1d6cabc92bd08460accb10413985e617cc1908139174904de1a982f30112083c0dc81950be63f04a949689068e0c845e28ba5297e2ccc14a814b04c606f4b6393bb026e00bc09c84a317b106f61a981950be60c845d28347178a06e4179808902be09740de916f0946268c09c42639ece3df41268f5484bb0654a94968906a617cc1a38321297e2ccc5d28bc5052a083c0dc8fc102960e841798bf100e201dc09c84a3102e2f6209ccc0123fa04e20cacbf106a630342f480890966046408581b905e601c410781950946102c19088491816028c160809b0566135c1168347178a196414d85851022202c39b92d104ea2ccc50e895912ba2dd428e85830b02097412f826f00c214ec131932289af302c2f482f3003617ec30e82198cb20862160c347032a128c20582d905260d4c1908c0b2b922ccc5f88c0d0bd20bcc5e292670cb2161440887510ffa0b0426b8f7718e5135e17981771f6e188a205cbf106a630342f48089041e2e941938347178a0a5404d82a319664ae4152892b1712007c274866707760f7c20588cc832b2fc41a98c0d0bd20bcc6008195174a0c9c1a38bc5052a1bb404d8bfb01fe119a10cc347178906561a98c0d17e2300432b83211816161440a8765068e2f14406957917f6108c917415b974a56a410c413988ce1bb45fd411f86aa3b0c73283310b29047678d8efe81771c1c6594089869a083c08f811d068e1d04044813903ce02ec27984e7121904e609c87410506083c282813b1b4104e63a08089023a047c1078071002640f414882770a0a057409c85da81131d0408e811f011249ec26b84f3032902260ad87410382083c03880130f3a0fec3d1882d01121a523d1c1e70a091e760ca811d023e01c4009879c8e83047c3d18071041e06d43c681c10e8216c475f47418e820bcc1a98347129a018c65b86590bd24e141c28b328e8301c4009811d023e1e8c3a0888d03da163410781b50f1a0d4c0e0834705d618ec9fd936928ba3a744e08653039223d23a0c071041e047c0da878d002614140ca8741161e0baa3d1c071136a0a423cec88d0b791e4e0fa85528f1f4fec175463ba8ca4f6a177c63b05dd0836106820b14411e2e71d83568f0b4e44028458d8b1a20ca3c0c20b1ba506761fb895681af) (ReplayFast.packedGroup 6 0x1c4039848f08220d4c03e834905aa26dc712860b03de418c0bd8e1520a240941f68f4883df0d24038807d08220a24341906302f607bc70a84fa891f16f41a983e500e60a24038807d20c638542478b2d0a9e277a247c28900e616f41a980df00e20b5471290631c2a26dc305807d004a123c341843111b5123e3678d5b07f659e441181250ac2123a16ad06305a915be1dd8647159d05ee1448071051a1aec239906317b61b0c5df407380e20d4c26f82891c4a1b3c1a9807102f60b3c0398a4d042a29f2039c28906a638941a4807102f6100403e86cf059e01cc146854f06862ccc5a78ab5163e1b2c7f9454f8966037c3378025018e01b47338e991d1a00e427f94211d0d05ee039828900e20d4c523828d17b230a40bd8b4089f70094470407386a60a2403884df1c4a1b3c200807d051238944db860b09660f9401280d901c223842b084fb03ee0b6c0838c1507da3cec039454baca207da27dc71d1d6d137e03e80f10803100469443e986a60b52196cc2920c62f6a0e2c61b0a6d05ee2fd828116f5048e77b8ee9065a39c205ccb4f268e2cb2059d0d11ebe0fb4852402580e202cc1f980b9004a01149d484df08e2036407081231f3a1412050c43110f100961408025017202847d4864501660a340e2807105120c9406f84112aae051607080d9051a0fa465a8c1a804b028405c828d04ba0fa401284310aa619043178572804b028412e80e101b20a2405c80b307f201c423884fb2b52223c0fb81450049028607080d9051202e4059841100e20a3428780a1281a05ec006847708e218dc3a38353004a13ee0a390cf03ed009606f8071047e238c74e80f1004a018a17fcb31268e2d6a05cc4fb01720a2495189b6817302cc27d828900e2153c31e80b9148e19849b48011298610c429682f307f20a3448a90290ac60bfc2bf802317c62fc227dc05109f60a2403888e289f702cc1fc83f308220a3495187410512153c2868b430a9607940ee81ed078e225c24e856f008a13ec058456fa6d2153e06f80b301fb0fe4ac040b98a1a0a34059854f0cc20fe49d488b111320d4c2df40b3ad7e03f40388289299a02cc2ff88bd03e615bc179828d0e960d0c34d80b92196493415f936720951d2e07e80710512533405980df064a0e8416c80df171d1a6e5a08819165117fe7d480fc816701c4059847681730d0c2b58ec920e102ce34d80fd0c8a5afc9b382890b7a02e4a668071064a17fc07080b28bff01c414480df064a0a341a182f30b7a02e407082812aae0b6c07d887b1ab60cdc65b893b129a15ac32c89ad0bfd1a6ea6680fd2d7e4d9c07080710b7a02e414483250166037caab82d91d7d02ce67794d10022136c238922f0166111207ec67101fa533434d80510e8301c414483128a7b14f42a085368e67060c1e390a88ca30f1c32847299c22550a383cded21910c0e03483028b1314342c446678cce30fa37fc081288a4c7a376cedd13f51b1e85d90d107d63d7a1ecc3ed22c50f4e1e983d88d0317a4aae8fe28ce716c45ea465b934e46a2310c621213118d615c82ad2011159ea1f8549ad7e4d9c25d429b8536387229acc6b14b60c2c5964531962e0c9c028450b8d8e0d0a27dc7b720510f1e8bf85b1078d063e2bf80a9031d13be5288e2313ad100608995a4823f047c27743c78c6a142c2a783c70cf63f021e6c8930f6507fe10481ff13e10cb64d08ec6847b0084028417ba81a14c40088534805300a411e834f02f60cbc2a48291086200a41a7817b065e08f41a9930b06921524148852511fa198c0708ca082f708f41a7817a847b00a44d8850d06a608f414185530e520c8403e8924847b00a44d8834f06a60c9cb45864724be218a014c5b10aa60cb43678029069e0d2428684db0a4a0d4c11e8d5b266259e4326866305020f341528567043605a412e43cd8aa6016c1768d2301e22014aec82bf287908f62a9832d0502154c224832c80530d3c1a983490b6245fc196827705021b3c29280590a1a136c210841f11161124b3c84010052361c412843f047a3e4c61282ed079908f627d81508053238c10d823d0f9e00a2196c4db0d9e4f4c98594f700320d241544027804e0cb22d0c3130d01151e14680130a8e19ca201c207062a2fc43658a2f04122d3c4228541103a01ac5618c331bc608b41848890862b081c18a834f04fe0d345578ac315e627b435e941d15dd0c561038315069e09fc5198ac303fa2d54690966888034cc43264315840e1af41a0827f15860c545e68a13163a082cb754315862a13245a7431584fe2b0c103831503fa46ca18ac4c9145d081e18a834f040d0c56103831515e2312c62384c906822f3a1b7c47100a10c5618a834d17e50c561a98c4718960bfc518820b25860dbc3e843038416521c49788d685ff0a24103cbf3268e311a0cfc089262d02c62b18071033e16c429680b1152a214c3f987cd23d22a4a058c19f0b6202c46239063062a0d0a058c19f040a158c038852d10a615fc3f987eb0b42008c5f1879f25a20bcc17f8b490162100420193a3152236b432d87330dce081ca6b847913a6249c620420787ca16f20cfc5b10a5a2fcc0cf8a1700e2158c4ef857f17e2081c5f1419f8b622fcc5f886c9018e14b420f830313be0a442cb80c3033e2b64a9382d1076a2fbc443869318c1067e2d882910aa6)) (q (ReplayFast.packedGroup 6 0x383c1b8806f0162031c05f8fe900f6032c06cc0170521032e0c1803d1aa649843929277077609b42958e910096377411a856f044102fe1b882d919560c9449595a90c8a18cc0ba8163017e3c92063c4cd182902c615a80c680df354c0a88e0f07760a0c03783d701625842037cfe905e6166c03d8d53030600f403792610c2e3c4c2b7406f8a6e0dc419382c5065e179425981170232031c04d82d91fd205241dd852b1d220bcc6a98183060249840378725019649dc88895e9098e007c55440c789660acc6a940b18776191c5678371077614ac7488283075a1f4c16c8cab2c6a24ac4664019814201ec063910301a209645e983bb024a037c06c801905c24a8c058827703c204fc243882d06f203e46a8401981be03641dd930b2d1609dc00c80b1122a18c419580ed0a61037e29285af0b5202c4170863105090366321933500520dca068cedb1dfd028629580a081630eec09285cb0b6e121460c40a187760344431407b845a036412580a100f602c477f80df07be58da06fc24b01623bfc12682bf07be409a058c24d049614ac4518f0280f702841168e0f00a2237c384807b016226242d485af00ee037a050c0d9049a092c11680a101c22f4c295839d0431038645185b10f263b6a06cc0e1018e14ac06c825301ca228c85340e5818e14ac06c8253045a0394451821881cb031c29580d904a6113c4518fda81c34d7407840df922a1bbc22f8582818f0b9c85140a180f61c24879917f05d60a343698cbb00ee20942d4891480f71c2403d80c70f26028406c82491d72113c74240d985823a92050c0c701423da2063c255049e4cca050c2c104923b1203dc70921e6031c0f580f100a202c4050807b00ee1542063c5530e1102c607880df014326242278db680e72e7c9a38baa804b38bc238401780e603e4050807105120c9407080d9002e0094064854a804b005c2de80f901c201cc14680a10b3a036406387150162191c17980170512009406f8071080a201c35d832d0d3601b42a08f2a818f01c414480a1064a0d5c07c40a181620a2403880c711c6038406c87cf050204b408f80a129ee1dcc072833d0f35047e01280710512005c06388ab023e201c05888e30c16038406c87cf050201cc25883470d4104b600b811f0b7a1a8cb72411f851201c4063801711c602c407c80e101b2009406f811f0c82050c2af8356823f005c2de840501620a2403880c711c6182c07c80e101b212542a540e581f201c414480c711c6038406c854a818f02c400b80f900e6009408f86410c5e10c42db80c705aa260476040c7802e03e408f85bd07fa10c4058862f0c820a0407080d90512009406f8071051a031c44086bb065a1a6c0368ef71ce23ba401c967d1dda12540fb812d1f1a2f642fd8b7a81630a24038831322fe3ea400b802501be0a3472d95c51dea1aec0368938802f07a414080e101b2005c05882d70a0a06d40a3890c8163005c06c82d70a0a0a2403881e901ca02b447180f9002e4d8c208802508c2047c1e38f450161047e012849681cb07a420880f9050201cc1448071051a039200bc1e9082203e41408073051201c4146811f002e03962ce8325028a33fa00bc01701ca06bc08f828900e60d540d280250e6607a41f280e101b2037c03880c7015a238c659819a835f03e4039828d22fe07ac5ea84310cda1f5a0cdce9d118a33a4a9b8ea3075e422a08fc28901ca005c0f48281004a01c421d811f064a238c9858496823f07a420880f90502038406c8073051a4aa4917859d0cfd039600b81e9082203e41408073051a0d1c072819b066e047c954922f0b3a19e208fc11f0662037c012803307ca0a04063930b2141047e1a380e5066e0a240388a47002e037c012803303d20f9403980c70e4633fc192811f129a0bfc12e86570bae189ca4e8b3281cb0a240388a4701be009401981e908220f9414080e101b201cc14680c703ee051c19288e3121a047c1a18b05096a008c5f18b32802f037c012804703d2038406c80730512226400b8355034206bc07241e983d203e607c83c703dd03e60f780f901be00947f695d1056a512207cc28d03d603e407080d9004a037c2fc8c67066e07dc16d8a27004a037c169ce8f289103e626f80e101b20a24038828d01f2014416988e3254607ac47340f9804a123c09280f909bd0b4e327831300a103e606f8025008e036407080f900e60a24038832509f60d549518c6311ce252427882d289f701c4144832501c203640398347196a3532247c28900e20a3410385630a6a15fc27d8d1d091e008a26fc0250776137c14682070ac615fc03882890a6a01cc69085a30fea1dc454684fb8ac60a34103828900e22fc44ef88511659137e01283bb091f01c41448535051a081c2a0806287d3138c2928618828711ec455407382863ea403981430c7e18f40f7c02501be3c2a0a1c28900e2050c189835303dd0b560128f8483df0a2403882d509bd050e03985eb0bda07bc1c7807106a60a241f480b711c61abc0a185270e4507be03985eb0d9e01c41a9828901b203841e381ef0b6e199463383e911c64aa4a2543e987d2418c26f41ef8c1618ac471805080e701c40398289062607bc33e807100e60bcc14480a111fa238a0f7c6cf00e60bcc1448071051a4cc4326847111c605ee38f80ad005221ba039c289004a) (q (ReplayFast.packedGroup 6 0x4c14f40c5802e03121bdc017083d086e00b821a86f3005c4f14373802e28221afc01710950d5e00b88468697005c4fa433d802e2792196c01713f50cae00b8a108647005c4fc4319802e279a180c017141d0bfe00b8a0a85ef005c51d42e7802e285a16dc01714710b5e00b8a1e85ab005c51442c1802e2802154c01713ad0a4600b89d8851b005c5064289802e2782143c017140d0a1600b8a408503005c4f44279802e27ca131c01713dd095600b8a3e84a7005c4ed424f802e287211ac0171441088600b8a148423005c51e41ef802e288a0f4c0171435004e00b8012836b422c0d7c2bf234100a643783c7005106ae18c85368337235431a862081eb25b407a419787f203820c1c6d30e624c0414183dc82f3497c273824282cf0c241868536828f01ac7fa41458b0213548b4414395ba2f9c0559424824f3f7ca564101827600ec0cf40e1802e108206ec4ad1d7d032e4768476813f25bc84b407793020e22026c0dd0f8500ee491820f051a00ec1f2804d00ee065c36685bd06f63e1420388b71d7901de01d83e50b7a162c048828d00ee01344918089097e16cc3cd8ec125da0972026c03b07ca02441a38923051a0134141841d27ae138c72a404d92460a34026813b00ee18ea026c28b162d00ee146807700760d1c15189230112083c09d817d051a01dc01d81211246083c369834709e61e6c09d82868077027c01d828d06a6024403b81651246083c009804d037a103c06594b1198e44f41fd40cb9246022412e403b8076248c1458b1705060ba204fc03b1246083c044809f01960a2c58b813b25523a6a065c347051a01dc49182a3055204ec31d84e300ae3a9a04fc03b0122128c1468077124616c432984410da6103c065834702ca022409392d526aa06e414184f9116e216c1458c248077248c04481a5051a166c04f807700a2038425384a302021b4c2d8834701960fd409392d5007642a446a8c711d622eb2093c07704ba21e43cd4101924605841468077041e02242f9807b04ba03fc91782a701761734b5840e1813e0144146807702ca248c04484bf081e248c1078089051a004c1a38353009a06f41fd869110420f8c27482a904ba0e249db409f851a01dc49185bd0b160594048820f01120d1c009809f009a4bb412e85b30f35027e12281a50372166c8cd8f892392027c89b40df8da20b3a064c4a121b502462d88015a87e16f44918101002a05840b98091095603241ea8c7e81930a343698935002a040404884ab0962198c1c480bd0b6d0246491801502021b4c2de8353019222dc20380910c9602f62888e40812316f41468923002a04041a980c9024e22dc061840702da0d1c048859908da24d41c486550b9e175c146807725aa107434590a9034a166c10885fd193e5224070824d01bd0056080809112461b4c14689350b7a1cc4327860b002a36e42068143068e083c64280bd10b6166200ac64f1b1a0224a14801482030404491828d00ee1472080c0911246040426084730b32045c82341018122248c2cc846d02da1b4c14689350b7a01dc48a81010df6208c31581452626095c0a381e70819051e2cc816d09322cf459f82b91bfd0516203871d116d024649186d3051a24d42de805f05160a0c03b8091100e101c329814502da22dc48a871d0d52182c31586b1104634540d54145a4b2024614686d300ee059449189350b7a185c00981450e62193c980860b02ce481c358801503821cbc0158090828b248c2de816d02c205cc0a281470ded059e1a28d0f0289051e2de84070abe31fc07b83530191051667e8f84828712ac2418015a6021b4c347864f051a004c2558839002a0d2a080c8df2a220e1a05fc3870b31024646890b32152166c5c292610e4a1c9c36f80bf07da02442a29248817f04048ed910723da4504813837f017d04fe4fd93471401047e413860c823302242dd41018a8a145c28c9100818f3c0490a83af23b102fe0738fae817301c40b38169017d01c605c832300e20306210813f083d02e6060808501724fec0a040bfa7f601142f740b9818e03040388085083e10841f980bf08da0e2c0099527081a1aac2c785931ff604042eb802129621c840bc932d0f32126c9028e9d068602e408c87ad0f5e1ee43e490b7156a2d5c5b0939b16b5046622b8119022e2ac205cc071062a02e208cc45708a2045c2128ab282030214038842107e6107c06080bf081a1aac2368013023e04642ea932d093a1eda05fc46d010a01c4009884f00860e6ca588d630202136c05f40c1818202240228790827f0fcc7c140ed92561a1a060c0c10a1e155a060c97d07e601c420f80c106463e0a060c0c112fa01c420f83f301da169c206412d86be03c2076c07101da107a08fc97d00e2107c08c850d072621e42e98d1282330fcc0bb8d6301db21e420640c180e2107c06080c303da3c9468f8178810b0394076407581ca01d40658321010a18cc19086832b5203a413c8f2481cb03940088cee81cb1b4c03a80cb064241a203ac3f926ce01c400980cb01ca01d4b438c832aad01d631686390a1e12e42e18cc71f8201d207cc50705ed03b61fc897c81cb01c41fc893481c33ac467582b304c5037e7b5911309da437a065c3f90ce1031e0bf8d63079d02fe461890681632b7c5e38ba7289a300a03dc46f00a101be1dd8d5302a2) (ReplayFast.packedGroup 6 0x2f64113838d012a1c5c38c90610f5e1e542de80a70156029422983f107de00c4214855b001506c60a98353055606c41a489df1782131496787c5012a1d6c1318bef0cba0a8a0d8c15306a60aac26287c7259a1f641a481b086c732fc08683030d92081a0d8c1830d9e2f0408b855503622f0c04a82cf177d098e0c186cf059e16620a9c353055619bc1a4815304c60a04568836315be4db455487cb0fde1c0c3e4878900d61504af080cf076619dc28083ed007228ac19a436382a60d4c131828105560a0c55f80a9155201ac33a4263a68e054e1a982ab15ba098c0a9835306c61d4c3b3836706d10d8e1a9836306cf0c2455a436386a611b457a834915a6060c36783692b4e1d9c566875b0c164d54190829319964af42d88af7059e03820a9ca4d00d20c2c1b4876b0e1a10040a9431586f603841f9952685db01ac2634183878e060c1bd83d718fa0f5c0c185ed0d9e19ec46985b707ba13f41e580e0830717ac2f683a305da0c542a386cf191a060c469868f07e6179a176c5ed072a060e18a85eb0bda0e8c2a382ed191a234c0c182ea862b17ac2f683a318f90bb61768c7d0bda17ac1cd83a306f50bb6176831505da17ac2f683a3071e3c949c4435182e201c2176c3c7089a0bb41a989ab016e52c42ba8cdf2a22216a18ac3c723790c16a18834283cb076c0f281e702fa1f5497a42ed8cf61b3c17682df0ee6309433d82ed11a60e2402842ed85be17ac2f6838f0746081c561839b0aee100c9a3849521ce045485688b317c10b7e145831485472f045f782a3257a392c5d042a38c26518c576429f827618ea089c1130d01073634f81cc847b18f411e41dd83ba0b7a142c40b1e69089eaf9824e829f080c0a7421181e6215a0fdc1e70941073635582ec829b07ec0a641b99cee089a0c9ca692a29058e3de8220817701a40e640238012038405d80090112008c1a98f2502c6218c09584e9068e0d8a0b1c3470642083c0448cb30546337c9ee412b8b2e0dea011c353004503960448b8681770d4c01180090c8e0dec31f820f00e20c840bb816301123c9406180bb119d008e050800905e6008c00f85b906d61dac3b687fd0fde03942a1812b05b602cc108412b803e01ac1048891045a03646f1837a81cb16e41b5876d0fde315c17b853d108a286403582091722176c61d402381420024179883101ca0834095830518ba304c1428845004601aca4c8b990aee224405186be825708348318b45181e08d4b34806b103a2de45f58de3045a0984209873a81cb002417990632ada304424981ee81430d4c17983471d9632dc32c80630bd24e141c2801e801303140508047032606e40448371041e03946cb8b87109216f46cb846f0c2a101c0958485001103960c980c50b7a162c25486830142011c04483711b2e260c5c340d78a8657a2062c40f032602841df80c51e16064c02384a30b6616ac0dc816301d211bc6cb86150f420a0c25384452d610316050804701120dc44518b868143083c0c981b90d9a347c0b288b902ee011c0448353018a030c07284a30be6035c4a280a10b3103960c980c506a65952062c20f032606e4366816511720a0c0624047832606e4107804711720f5414180050739011e0c980e50372011c25185bd000a03a41a840478b62064c1a98089068e03941b3863f094a16ac023848718de0f4c14f4367832606e4107832106a602241b883470506243436984f305e612a4207836727ba11b443e88f486cf064c07281b9038703a478541938112083c1b38193038616b416e85d107a316cc1e841c383260c8429383530b6217ccb4e41938112149c295820f0386064c2d884d51b2e0a8c31f80892aad149e10784d50a4e16141908457011235fa293c5b301120d9c10783530be6218c2d580fa89ab022473942ab851e0aaa260c4c114b90aae78784d5055514761bb85728a2f0ddc28544438886354a288c16906ea06ec10d450b84ee1b8a04fc09f2339141e10d81f689f71b5432844b388c2206496f84b302aa277a27cc5c5118513c620093471c2913be0b788da854b05d403840078546001c15244e9894606f2273c34309ce0cf455a8aad155220c49dc44e789ce0cb459596271665139e9de93ef0ede2d2c6ae82c086bb485c85882bf2061075e1ae80a903ad137e430907281670c4429f865f0d2e26e2017d07909be02cc01783ed0566409226fcf7b1e920acc7af44d784ee036226ac20904c504fe7089248802f005c09f411f802e047a060c017018107fe00b81fe899b005c37644c7802e142a260c01709dd12f600b86dc8973005c26b4315802e0c52009c0130979100e00b8402896b005c670412b802e04aa259c0171769083600b820c80bb004c02e445d80261172255c0171aa10aae00b82aa894f005caad4449802e1122168c01705a1105e00984168943005c359449d802e184224dc0171a31125e00b8934892b005c76a448f802e3bea246c01709f1121e009848c88c3005c477445f802e275222bc01714e1110600b890e8877005c7984431802e2712212c0171d75108600b85c0883f004c4d24165802e059220ac013123110460098414880b005c47c428f802e0a3a1f1c0170ff10f76009881a87af004c3a743d5802e1e321e7c0172b750e7600b95aa8737004c3124393802e39221c3c0171c110dfe0098586853f))))) (q (q (q (ReplayFast.packedGroup 6 0x12c44bd40cd89fe17643f240cb839e06b2060cf151cf20fac79340bf855a051205ec1830c9d02c612282ea808f038411080bf00162f7c5ec820b008e11cca3787cb0e062ca403580bd01a5011e05f82210b7a1b4c00580b1041e02240238671020200ec08c82eb265a12a47d8848911f502fe5ec822117ba2ca43c080e1017b02a41418b6c81631aec1108bd90416058c0588bdd1512049a058c6bb04422f640058bdf115602ea04cc0a90312061c0ad403183ae1f4200ac09927ae00542f9828b0da250dc0188b1721ba02ae46882b9204500c6028817301aa1c540fd8ec1017d005603e84390f1e497c04c8ea6801702ac1a9802900fa002c00a82f30062060c36782cf016202f406580c10775032e54993cf13bd03062d8835304361b3c1bd83bd095502f60c186cf01c607cc63a83bb1526418c4ef40b18306002c0588d5707f24cc2058c02900164da4008835300fa060c36788632d0e267434340ab81c200a4005814280530054190800b06a600a40558add15522b2c03580b101822b7c2a0928f157e112405e40c186a6060c2d8840f01c62b5c3468ada81630054005802901560d4c554806b01620c8405e8085029e030205ecacb03061b3c998868701da192433280cb052a2b42058c35303061b3c33182cf15b259e42398085071a25148fa8eff090638a482040ab8d9e00a41a982ab030602c433182cf2cf202140558b3317e22f640358117012a03340e7937e8157060c00a86cf059e0d4c155800b05e602f403584c50f8e1f2c96687031e9a034c0558262817b2cb4b0e80952aa102c6014835305560054190800b05e6060c05e80b1161a2cc40a98b2f01c6119c29685b108460d0c63086931ae9054e26287c90eae0d24ad38b1a816302f4014835305560054190800b030601ac0588ba302a619f40bd80e317f21a345f284c50f921f2c3ab87032b3a3d345b98fd517ad05ee29685b10d4a3714601415385e6060c36793310d0e356c32486550cca107c2968bc31806184c0c7853b0eba2dcc5f2873700e902c603580bd0d9e00a41a982ab002a0c84005818301624cc43438d5b01da192432a8665083e14b4065822503164dfc04981531736242c5d382991d2a0454407936f066a029c37f4153844a024c14a8297178e3a5469786c926de1b6c44340cb87be3b82058c01506a60aac01480bd064219f40a98349019616c43528577215a02c2065c00b0195054e005852d0197021406040b18162081a060c18303e619f41a986cf08ba35f42b240bd8d9e00a41a982ab002a0c8400582f3030630045998ba5031601ac05e852d1aae22f40f99331010a4dfc04a8bd907ea159422e40bd85560d245e294630eba1d8439b870504c24b24116822f17ce378c5ba40758db20982014c3530556005417983690ed61d5c190800b030600a42d880e3268e01d405e8af5159a569c1a48ad2817b4d1c1b4876f0e0a1c6c1e680bd2c3a0a0c2079080817b01ac06980ab839e4b9203ad34706d21dbc3828b4f15de21041e68c33081e1662014c2f30052418c201402986a6060c36780e106f60b3c01484b901723c9406183bd06921d7c34a94db2ae900a61bd80e11e4a0304a9383f50249002e00a80310c8e00a403a817702de0a940a9800b02f6045c46d407580520384018800b002a0bcc831815303061b3c1678214805300c40058353002a00a452382f30506418c1b48a5d14d61dbc03597108053191c319835303061b3c0bb8321005201d40768fa2805316ac34180c6802b00c40c186cf0156032c00580291b021c7c04281b1268e005477380ea802b192c00a83f5017906c60658183015600a438f80851b0200c4005815302f6045c0d882f501e205b407541b182a600c4005817b022e4d1c5dd86cb14f206241a48b9c805316c4014417ba68e100a014c37b0052378c06c415583061b3c0aa40cb8156060c36780cb02ab16c4479411d80d61332068c1830e3d032e05580310306054c00584711fa6032c29680d10d0615dc08e9055153d04760189347001503461a9807d030605ec27888e301e102ae055811d03061b3c32686050c16193c44b868707320d4c03e80d1029f16c4070411d80be060c367864f0b62225c34389211c5a0dec20683f501c102ae0c186cf112e1a1c05580850c9a1814305864f0b620e640a786f502fe4c5408e8c25144d053e0c186cf112e1a1c05580850c9a1814305864f07320b3c21f8353055616c40a7820708064b7c9e787c517de2e843ad834928c62f020a7c183077604a408e40ab83061b3c32686050c16193c2d888970d0e0e64018835300fa02ac068c2cf087e0dbc3be83f9077502ae03e86bb0dea53340688a4b13be1df42a68206806300c4055806906a60524200807d271504c6098814e806302ac0348353079e054c018830b0e2232920a1c5b103061b3c4e5864e815701a41a98149030619bc9a380ab028632fc08683030d924e247938e931cf20254049873f1dfe04247554143a68e02ac0a4835315520c3c33480510d920c942088ade815700c4005814902a60d4c15581830d9e0d8c2d880ab05e623ca055c155098900c600580690292054c1a98b33149e1374a1281430e1e02a439c8b751bc608b4130854105063022005c153036229f45f8811708da2fec4ac83530556060c3678349178a06243898c01059e) (ReplayFast.packedGroup 6 0x3d0c342807725d90126007800512f6009c002847b0d69009e0078005009201cc08c828b068e3b7c0138e2f11c501ce024800f000a4d9c0df94d500e601440bf864f05160c4a039d367001e00140a780852b21012600785bd000a162c02480731d3a16cc14184b7127901ce0248073152e48bca6a9367001e12c41a48b8904b9012600780490d6e01240078005012a25ec024809500e7003c122828b00e50256042846e80e700147d080658862005c9a38095156901260078245000a0a2c0138471130a0144a6a88f10c9e12f40d58430804f16f4145800f000a162cac084752d7e1b4c46182830ee620d42b38e9d099a005c9a38ece801f16f42c580270da602d4024877300ca003c04b4065804e1b4c2d885bd0092182c38e80b505160a0c203800500e6077407a81f700ca555c31f8d7e80e716f42c580270da61dcc2d8800501da5afc5879557195a499c3c54049816a01cc2d8802705160a0c1798005064a24f400480851d7e01247d040b580e60a2c06d83250b62001405a847a81b716f42d8858b004e1b4c00283210ee63c2c23d94b70cfa105a039c28b008e009c14182f301b60c94004865305560da43b5875720c601ccb0e8b7b2b3a308a076d6bf1179036e1458047004e0bcc19084610d761084045c3690ede1c14831886d260a0b52013c0ed01ee036c2de8027080e5afc074808b072a4a2426c8d6d07c205e41ed40f781da03dc1d680db0b7a101c07480272d7e4d9c1ca84d91ada0d7207bc0db0b7a101c2d8802701da03a404583950ab213646b683e102f248ea076c0050b621c1c013958129aa362c81082bf20923a4c1d6902e8157011c8318b4105aa01ac05540db85160cba06bc11d01230cb40368252804f16c4145802705e602d4002847b0121009e00280271e1502d62de80050b623c2c203800901d205d46b3849b01ed0246141828b008e418c5a08b7b05aa051c61540658a0a12e2007c00f2511015629493d680931094218809507010106636832e802b16c4394800d875a0ebc05a400580be0014020800d009e015403283ed075100361458041000a16f4048803b002a010c006938902ca012406d8b33050616cc2d880d681b7017c14185b30b62035c218832d083614da06bc58b170a1074a5593d707820b94270874901ae3d6c12b872881af101c04b88b7215e095c4684049800a02440b34041800a00ec00a8041009203c402f804f01221664227828b008e123c8318c2b01ae2d02024c005012203b44a74005a71200ec00a8041008614ac2de804901b600141b88124800b05c4369800511721c7432986050c5a10dc2cc412585e6017c09280ab808e0b5405580a90bb904961b8804901f7265c02340dba7120dc402480470b7a162c179805f081a028c0029063015730ac21382d4809300ec00a8043009214ac4a240498b7a162c9c484070b6622e4024849101b501269c485bd0a5600ec00a804302be05c492c80f718fd00be05380d2802b16c414592a700a64e2400a8159116e4a2405592a700a64e2400a88b7005e4a24ae34015a54e00bc04885bd030e059400a834903420cdc25783e1276e050200ad2a70b7a061c2c580530b661c7402b8cdf0b1a00bc048928902ca4e240d1848b2d8a0054998402fa54e16f40c3858b00a616cc9c488b90e3a05c40b5852b2512015c02480fb005e18b46cb88d120460b1485481572a7900be2de858b254e014c2d9938902e203ec0c388b90e3a05ac295928902ca337c0c584b1024a00bc2cc418ba6620d2420c4157856643a41268519047654ac0ab41878b160d1201dd389001200ea0bdd06303a905e623b849101d1058e7a38f652095054e0048118803f29f400f8adc829f0d4c2de898119b9048ea6a8590823f06ec08f41019a464b7432740ffa712016a073c26d04fe351413340e380aa020632d804e80ff00e44b8405587be016a027c05b07be00460a1908b01c603c400882b3229d00460a1908b233e3e04008919701c603c4899855d009e4c1c1989266809f465c8cd87430dce0acc8a780ff133611e409140118286016c845919f00aa06947c080e301e244cc040919b034e06a401b821f1b3a0e0c073810107ca0fd48ca81b505661a148a78011066209ac94385950e8601fc96486e50dfa464c027821280231724a73835525aa004495a86a70a25040684581a501e2053c8cd40e38202016a02ac1431f02050c02d919b01c6015402840e3a11630bc078908b006e44cc07180e10076053ea9181ae81c7467c1f283f509da053c2cd80e2829f467c8ca8f8507864a64a5d4123824646520a1c05b097e04064b9805080b73a8c080805b1dd2535477941019df2134c02d8ee9008a0402091c3eb0789040633381b880b73bdc1c5805a81c70ff41bd405b80b63be411e80ea80b739c47638ee91da2175c0718eef1d46016c0a182eb04da03641a0882b0371038e0718ec71dd239c404087ff2542048c1ec877503124a2c98f80a90749038e15f8ea280b73ba47688e710202166c07583c700b6149477c8059057e03c4763814304da036498593d30aa6038c15b4143a63e1d0c945877b0fc620dc2f48a9a824f2dc40dc41019da239c47748ec700721404040873d09da29cc3f181a5022e4a2c078931f04d601f492f826d066205e411f40ed85160382071c0891c760d0413f817881ab)) (q (ReplayFast.packedGroup 6 0xdc40068d970052006c20a850f1f4500a60068d97000a4e240b2803b19be05dc0b58371081e0a0c24688b90052216400d86a910c6183c01585f70a1e179a015d38902d600346cb81650076337c002840f05061234014817710c600ac97683fa805700141fa8b8a80530dc40b880050b5a32d445c85c906aa037c0d14015865e02b42d0400d851600a401d81a5002a16c4006800507ca166c1418053012e00cc28a93bb10e200dc383863f00560bf42764037800a0f942cd80370a0613b2019c6d300a616ac2d88283012e0104014803b034a0054006800507ca166c4b680330bee022c38388f1006e250428184ed1d6a451a045c1a505e618fc039802b17fa166c17e808b1cda3ad4766408b800a0f942cd84ed1cdd00ae015811f24b500ce00283e50b3642a401987e9011623da04bc02900760d4c0d280150b5616c4369800507ca166c74e83e70536170c8b790a900661fa4045c4ed058d014e014803b06a600542d886d3000a03140cf8b6f1d3900a61418053005216c42d586d301160f9c46686d307ce14ac4b692812aad025607485068117014c01485b10b561b4c0c185c30c7e0e248b7808a812309ec120408b86aa0ce403b938919be074a03bc0eb017e4272039c06b00da0244831828880a700a400a85b10b5601cc74e88cd00a619f475f40538b6216ac00a805300e600a474e88cd01ba1b4c00282cf06b501ce0298029002a16c42d586d32712337c295846d1c762454461807700e61d341db8d4d19a901de453809480e712b44e84053805200542d585b1001a1b4c00281830c7e0e243158e9d0236059482e838903060d6a014c5b100523c2c2d886d32712337c03980050b6216ac02983f519be4e2436980771b1a4c04045891503ca127a045c183095901de0c180530bbe337cade8d4c80a7059401480150b6216ac00686d3000a0fec029807701160d6c450408b8ee6234c35889d080ef4e242d88cdf0da601ce327864902d637a4431405383063c7a014c029000a16c407e40298b56347c014938902e2014c2ef86d319be229c0b5815f10c6060c3168882805316c42d5800d0bee1b4c32793010b86143c34785e6804f00ec0a940158b6216ac00a800507f200a401386d300ca17d44e481c9088e182c30285f880cb050c02f8ede804f00a400a80270b561b4c2fa402785e616c400686d3004e340cb53828311e9009e1798029000a00541fc800d129a009c062816f00ca018ca038aa8805300142d8801507f200a417980d0804f01dc76540158b6216ac00686d30506009c9c4816519be1234039808b114e005404ac0bd030602544ba408b8da6182c174877302761f7c3984015804e00ec03985b1050600340b2848d19be4e2400a86d30b56185c00283e50b36229c04580952b8e42cc46882ad09a234fc2ae912e812b05b4315825c81171b4c398817302c2220a039c283001a009c9c4865305e6177c47a4027802a16c400283e50b36427471c88f6802b01cc00a8cdf00764e242d586d3004e36ac71d88a70eee066a013c5b1002a3e6c85490b525d61c9c36f828319be4e242d586d30c2e166c01392190a8a074c28c910e804f00542d8802705064e243298cdf0b560034369839f03a6246c9a390dd1dc9009e2d8801500be009a00ac5b10fd2001403985b10b560fe406886d3129a17d400a89c90c16494c612407385e600a40068ecb00e601de03b90630d822d2c52e8601058101de5998a5701760cb2039c2f3005216ac765800d0da600140628321055610940328b3316562aa458692290d1a13245988b2f196e182495d406585e600a41908ecb001a418c360836b16962c4c3b587b527d201263298b568053002c21240278752013a00ac05b239a0eb48d6400f9ec63edc10c400d881e00160078005004e00344a2852b002a0ffa002c0052d7e01cc006837100520c9c2d585b30b625a7416e8064800b009c2d8800f027e003411480050182096403983710052039403b8a3525da012203bc00f004e003411485b1027e01cc1b880290182039412c8077057e058a03bc027001a0dc46c5804880e700341b8832f0053009c01485b10da616ac002800d0c6618fc039936700ca555a039c00d001e201c7ad824703c60afc4704065a2e215ca014c00d06e2009c2d8800f027e00344a28229000a030412c82f3084a01a40148009010a01260328fb48053297483184cc804f0034013804906420dc402382f3001e01dc0398b410b7a3ec4014806b185a5b8c6f180a916f501de0068371008e0bcc83182d480e700341b880fa809300341b882f30155009e01386bb001a0bcc023817b008e118435d800d05e6022a013c371001b003c002800d016216f41228497004e0ff42cd84091e1223dc3f483c3251a24a43f18f0309ee4aca013c00f000a003405885bd1f62125c210813b081a549c0f381df109e16cc0e6899e801b0014007800d1f0a16cc2d58027299a5afc9b385bd081a213c479402780a200360078049001a16c4394400d801e012400680268093009c00794cd009201cc12d807729aa48947da83eb248901de51a864f038901ce02494cd000a003c0918e1121aa0ccc1b24049a6ce001400780490d8e16f42c5840d03da213cb6f843308ee05544cc4049ad7e4d9c0a84027800a003c2a483fe801f16c400785bd000a009c024858b1e16) (q (ReplayFast.packedGroup 6 0xbc1888111046a0c4402e802306a607bc2f9815682230aac119410f8ad6133a082c597002900be0178617065a036c0588b332cee00bc2f28b2c805f2cb406d817d167200bc594856b027a13349c4838d029500be5968b33021e06941f280db02fa2ce435e832d027a295c10188bb117e3f8c3e58703099a0c0c77593f9005e044408280a51531043e196813d14ae05ec58d8aa903122cb408785a50e2e1c64386870304062dacb65417d82f62c6c09e8a570a6e0cb406d86cf16660d4c3648aa903124e9c02381131662366c596417b82f60d2459c417b81b61af4599832d027a295c181810d068e2aa20a5cf0501c63cb209ec537065a002c59c8b33027a2cbc0bd8aa901b61b24a4887c90f5e44ac5958b2d28662cc4196814b099211540238b1b0846390a0bdc32d00162ce41a38b1b270a2cb209ec32d01b605f4599853708ce108c236813d065a05ec005805f167212945548455165905f63d787c926da2cca0bdc5370ca60cb429b800b1672036c3648b2f292244ac9b787c51656073c05487b91606549c05f83b5278e2cc20acc15102b1023e30b808e82f339d43968e7e82eb18ac37095c6828b236c07582af028900ce019909909a647420b1cde3012d056e04b83c9001104761f28008811b04743f987cd011a42dc144411d823a0a24046827f055210f4148411d85124d1c129406180c200ba089c183059d033e03580ce803b19640c48359003a0b3416581d92b1d007632c835903a200743b182c9292d00760fe801c8133378c006408f8a860472016cc0b02c6304c0898ae1005a13245e4402d805a2fd40b18c130082302c0898ae128de1f2c3f787c70fee1f243a880950d92245c2f985e9052621d408b822b058603cc2858677085a14da016c163182608d40208c0b02262b84a3787cb0fde1f1c96687c525a21b24106896912ca2de42bf80a9022a370413894a9005a023c2ae809906624fac0ad409980822de42bf8163182608d4605811315c251bc3e292d1022a25944b48dc1005a023c3e587ef0d9252a405482710aba02642b48273009651f43ad8bc904ca0c1a089c0090332058c60982350082302c2518bf502ea13d41da8499084606f40898a8082eb302c11a804117ea4db43e487af094606645f583c927aa108c0de83fb08ee0e2c7da9245244a06dc2284163981608d4020816302f22b84a0181751ee105e60208c0b0d9205e40c28bf5022e4d2a0bcc1630082302c11a883b24d205d61da84f517d5058e605804706a62b841a480410d9208d43018bc882b33f6c15e90d6824702dca5f92d505c64ad4091844b06a9055e29f8d1a82ab416c43484de82a743ec15c8fee829f38648134147abb20ad48a8414184ee09d498e8607110504fe13680148257081445a41258042191c12e4123841e02240be411f84fa005208ec53d01b5046e66f95bc800b001409540fd800a0bb207dc005054903de002835081eb001418240ed800a135a074c00509cd0396002831481c700140cb40b9800a02e2038c00500e1038600281fe81bf001410340dd800a100a06dc005068503660028912818b00142b840c1800a112205fc00505a102f60028f248177001424e40b5800a2272058c005168902be00281ea815b001441840ab800a557a04fc005266d025e002837a812b001436b408d800a0de2045c00516ed01e60028be880e7001461c4065800a0b6a02ec00505ad014e0028ade80830014607403f800a302201dc005180500de0028b94806b001412a402b800a315a014c00514fd009e0028c10803700145cb4015800a0362006c0050969002600280e0800f01cc29b84cd20c606541604005800e001400a4007850600140068477000a00240068d8505161682002c5b10506001c1b88009000a03140068d9705c20b642d985ab07a2006c6d58ff927ae00fc03c401b9f4619ac2e181cb067617c44ad850f00b2070a003c28b001a001c2f985b10b660014207801b004e001c1aa8283001200a42d5803504ba00ac03b40358dc60ce41508834800f0a0c2d9801b004e00a40048349006a221441a80070a2219ec12e403580520d2400681208067054434c90d8804f003401381c111c900a6004800d00a2006c0bf80290a4a16249d582d280533c2c9fd87070576408200dc00919be258c141805503a61a7c1e84009801a00a423b80290012437400d800905d616c4145800507f2003458b8064805705a4022844080530024028801b05d6001420785f7001a0a2c1898b1702fe38b40469341008a03cc02e401b8b62003400d85370516017c00280291cd61b142079595065a1d14595402980120144004802900be013c529807f071600ec006801b0a6e00141f2943925da09742328e0f013e0e444b785330eea426484d9073015e4242014c05f01c5006e01d805f0012003400283e50b3616c442f85fd0d3a50e412880350036013c26f838b14e61c24976865a803716c4004803b0d3a50e412893890516003458b82bd015a4f6c3c1846a801316c40044015801a1f72004c00d002a00248324015801a365c00d828b0029006e014801b00560514785909d056613ba015c00d1b2e0b7400d8283005200142078f0b0b6605d42d58573094e273a00dc00507e60a0c00d8029001a365c16e83710276001420783f90b560f442d9899d038e129c04a95808037) (ReplayFast.packedGroup 6 0x4ae4814877d00a100ee072800c802700d428683c7002500de0719620806b143493e88a32986008412e84e30a4200d419c87d722fd00d629186f107d1004e1b8917f0ce6004a018cb5916c22aec58c8287164e00dc99d8201026a0624018402d812e3a741e48fb0805303e4930400b801601f400580290c46520407796de8053002c9c48029005a228c063402d805a002c9c48035015e30c4008403580164e247a1802d80164e241e392ef20ce01da014d3630017002c0b7816d005200b403b80f31e8602dc96a83390be60d041c48105012d00b60b4815d02de0224292800700b2190492f968b03c2171a014c16d02de00a403b83c7002100a60b7815d00520d04015c163002900a6177945c802306e40bc83ab00220fdc0a34011991250f4158907e801702e4003d17f0056023c01493890652001c014800b0056023c016802f04fe117c260806905825bf41a54007805200ac047803b0636001c0084029805600d40008029062e418c015803500160aac00a802900020c5ca8e8041107e0192020c00105560c5ca8e876f0e0a02ac047806b1082109c44880a3045a378c13e80730f762baa014c0350002002c155802b061a00a4a8e4035801600ac01a8041009a0d3c06d804708b5013602080db006a002c015804d04fe09a4584404d81b6023c1199677080a0cf2023c2330bc2101455d4041808200d4015808f06e2017c027807f22fe00241f29097239a0d3c89c85f3239e17942f0804c808300d4015808f22fe0dc40048ef507ca01ac89c8097212e3e2c1fe87ab01d60fcc8d8403580560c4401a403784fe2c2a01ac02b011e00d401b82fb00820bcc1a081208083036c727843b04fe388c57f403785e6085c8bf8e2d257e0d048648cb3055a461201ac1290056023c8bf834f0be60562005c34d001500be035806d011900b607e80da802345fc9c48328801700ac8bf808f001600449c48007065100460d281490112008c8e683471f162394078805f00222dfc8dd926719d100ae29b802d002a00ac29e802f006a14dc015853d006e318410084c50d2615dc2bf89cd0f8a1f2c14687b90e0601ac7a6936f16fa028c206856d076a1efc5c640378a6e00ac29e838717220bdc4e189c70afe01ac0fe938101a64e3c34486bd0e021bf462d878925a21ee41d983b104e64b8c280851f04621574004809707ca0ff43f28c930b6a1f8c3bf928d074e021c22c87bf18aa056c064403584f22b1c7118afa805f00b405d402b805600dc01a80a900d6082c06987030f960d3c062402d805a00ac13f803a805b00bc016827f0a6e00fe184800080774d1c000402f84fe0004106820905ed00b629e8537005e09fc016402f8d960db483183b90ed60bdc61d873700d601d2014c0db189e14da013c2850dd63a6200fc1510259002e0b3800180020d4c155801f0016017414092df06921f1c19592cd10aa0b9a005c001001600b2000c047003e02b400082ab007e132c3e58703005a00bc014802715c6301c5fb8041150600ec3298bfe80771f2c3f787c50f72257c2a086768053000401f801f015a0aac26587cb005e1fbc3e387f7005200ec5f785410cee21d2014c047003e02b4000802f00520aac26580530f961c0c00483e50162033a014c657003e02b400082ab09961f1c3fb887500020aac00f80ad005e00fc26580470f8a1ee4afa802d084600a4233809f25c21f2c3f7870317da10bc035894700c24b243f3809301065782014c01f015a000415584cb0f8e4b34014821d13bd00a600f80ad00020aac26587c50f724b841da80470f961c0c3cb802f008200a4a07807914ee549c53240798e8a22cc697404180ce04e409b80f4800300241f281a5007e007c056802f09861f243e587890f6a1c0c3f780010076301c0f4895112aa1504053820b00d6207403080cf17c64dbc76b83b30d2e15ec052803912ee504454c86f302662e0a000c01f0002082c0204001803e02b426187cb0e060f940d2802f0002033c020c04103dd000600f80ad09861f2c381802f00020174013806b0cae4b2406980790146073c054848101160ed49324001803e02b426187cb0fde1f143dc802f0a8257845f1857d01620d7c1ab81ef0002029c379928d20be0f0c23e842b05cd02c62a08be30af215f426187cb0fde19dc3e4878900d64dbc1d981cf014a1204a0892991bf1029e29c85690b3d011e00f80ad005e01740f7854100820aac2658be30f8e1a4c3fb887505cd01061a3832b270a0b9a01fc0bf0029007e01680dd005e007c147824f007e002c60686bd103a2f9cb348b750a8201ac0878047111217a408b8bc52ac6300406093be803f00fc56e8353181a1af4127801f040600bc0a4966916ea293c2a081492712019c02d80c11e46228c795402d805a4e24058917f01ae0ca2016c0b1005e0524088802d01560c44053803f12b2257400f828f00d659a440e8b7517ce378c1168df70e761ce439b870510021fb47a680410b3d029e0168111005e02c410583110466373c3e4959701bd010618885a301661a5c2bc857b019a187a016c0b10222302c017820b00821b2440e806b2cd22de45f580a7005a30141a9834718262f245e8819109020ed4a9340a7805a301402086c904162594570933b26de1f9c6308e950f8e029c0498693259a221c9f58082822308d4127805d22fe)))) (q (q (ReplayFast.packedGroup 6 0xdc400a801b2b5221ac02a86948037005c00cc371002a0b640b14017800a002c079802b002e0ddc1a0827f069a4b745b8945d0f36011c27184db016a00d42f182431051005e00280170e6a17e400581030326006200bc0150002001400580f302060a4c010827504ee142c17186b90d3e14140c081f917521dac3b4876d0ea21fdc3f78023005a23f429680170612006a00bc00101b63f1433b8017279e21d45b0402d8056002c00093c5020642a432781010bae0cc4161830924c21c94945802c804700040b380950dd201ea010c01500420f1c8bf892109d500860158f0a803300ac68b82bb003500160118371000a32ac04c8096800b008c1b8801500320084495800511a5008601180190c7a008401582d906420e8401a402d91fe231ca3a88ca804700641e3802b004205fc4c280348043006405b951f00320084015894a803300cc1b8802d05e601048bf88a3002a008c13680190072092c0178321125633cc7f540398056009c74087ff0eea4a2c98f8e87057e3b4a016c033007200b201ec371009d00e61b8803d04b2092c00a814f04de010a016c0330082008e1b882f322fe00d40008321004600e4a51802c809f03b4655896d1199010e88482bf1fcd0106015818c807b00ac74682bf1e0d00ce0a880f1057e00acaec402d806a0a4c95c846700de2c44a298b4c805700ac021805300be00b49fd816b0286199c1fb402d8056014c020802b00be050ca5881508057014c21c80070066014c0158779005a18e40c180a10ef2014c05e85df0056057c0b8805f0282026402c402d806600b401588630ef2177c17992b900de018a019c0070056014c01683df007a193c02882b90066015c66886b9009e0ae41569004809f000402f8123068e0aac5d4876f0e361c1400b934701a6032c55a403d8c9e144c0ba84fa8067014c0168db907be46f408f402d800e0474029817707be00f413f802d006500f6019805302e605840bb805f13ee00540008275268e030404081511dce1ab41c44033807a00ac85492610e561dec37c805302ee437401980650236013a032c177055a0ae408d898b00b9013e015805f009e03c44b782b3022e3dd4272912880bb23ac674403380be09740a8803308ca013c70787c280b30aac0744053806a00ae1ef802b00b2014402c8cdf0056014c9c4816d01e20afc159805d08d611a4ade80b71c7617ca02ec16d002a017c02b89f704ea3efc45b805d0101018606f881901b9017648e800715ca0e243678c5f04b90166029803e805700ac0299389000e00542ef95a9117201560618096805700ac9c4817102ee05aca1d8006805700ac9c4817702d6218a015c053064e060c78e802b00a70dc466f938900a614b41268257087203c415f82b300b2015421a90fe80ab4e2402c8cdf00aa36d498e405984fe011a02ad38904fe1072029ccdf02ca4e2410b805506fe118c0f3831d2b520164124805280b3040c00d405580aa03c415f82b300b245641e3809a80b3337c1ef91cf06824b5202accdf2712092415682b902a20f1c1bb8fef200e27dc28b81d280a70ab41fb83c721d9010607b800680730da454680e0806b001c02080db006a2d843648052806b00e401a806900b2015402080db0d7a014c55a805d05e60c7c589812f068205344968b210e161d6c309405d81b61af4029803500aa0d0413f803900b22ad4086806901fe0be40088e2f015204c45ab4053806a015401c80531dd500d602a805900820a1c160833d099200d202cc34d00ab036c00080390d96015421280690255015601c830b00010106020800880a702a4024c27f002101061a783530072000418580db0d960e4cae1876f0f9a010419794870d9e044c0008ab516b6146c06e4041869e00e4000830b06a6010455a810d0035010601c834f00020c2c1a980db00820434426833c80830d3c1a9803900020c2c14e4039807229741a78a610082290c264834114a901061a6803980024d1c52e4025869a009413f802d008201541ba938900e242a45c2896b0d3a00e41be827f005a17f4008834d2872094416f810b022e088c27682310a82054c835402da956011c9c4402586820d3c36a827f06ea3a7430e80d5005a38cc023802480830dc442f403586820c8a00ec2c101b60d3455a80a90afe0d0458980db16c21af416081fd164224b44de801d0eb20122008c0110069006e028800b01e100460088015000e0d3c0298b9300361b24536804100b203fc18f954f16d1016600a834f00a60c3c536405380a60054535834d148a13241a08a6280a700540298067061e0dc407f4053802a0bfc1a78301069a0d0418c84c906e501367ed8fef04963a5a008c01506e201341e38015042e011c008800b04ba014c42783411965014e1a08456802301341ef8015008e01341e3801302fe001c36a8211002101360268053000e005401a86d5260220d434e405589be055412b824921c1014e00a834f069a00d400580070daa0d045618053022e0244128405395922af49c28ac4809b0054023c13b008e1e1c1748ddf19be013402a851c809b0d0414f404780164afc174834d0fc10106180806714d900d6584801515860d2c06d820b0d920d3455284cb0f8e4b3442a83411601004e1e3968722fe00d401d8921298609746b1817f00260d84020809d03da025c7ae840c8083) (ReplayFast.packedGroup 4 0x26002807d000a000c01a800d1d5e3a0c2a080d8800b000c84e8003000e0c8402087068007002400a8003000a14b41e380170016003a002c005005601da00ac003002600ac0038015006a0034012803f00b5005600980050056021403880b901a204640ed837504ba0cfc27c80148007000c451863d002600140158628800700ac001803b1e1500360178034800700341f2800b000618fc003400384da0dc4002802b036638fc07c8cf1020e09641cb80031926157401a80a10e4a19bc94580e6802f001412e83c700b9003e0ce8005802e003c0028371003e0d3413f83410212011ca2e400f801e005e2e48005002b45bc0c19422801f0084007801900020bcc00292b9064e0c9405c808520520182007c01504da0014009802101f200ac284803d24b60104162800f1e66005c15f82191f8644948a5804b0471005e00b8038801f00ac92d8013005a0afc007803501b600a407d87250a6e4a2c93b852f004e008c11b8032805b00ac92d8013002e00d406d802901f61c9429b928b24ee14bc01682371fe24c7c7f04041864e03ec19240399e963fbc23f92ea804f00ac0138ddd224d00ce98f90e2805b00ac74091111e71008e0158e8122223dba010c005003e011433340178056005a00dc0df0966037200bc04d04b23eca002c005002e)) (q (ReplayFast.packedGroup 3 0x85c03881f5003d00461ef813f000a36e400391bd002a36ac00f400385e2000a007c01701b90016015800506e200d409f80010a5a0bcc1f183690ed61cdc007822d002100ae00283c7015e45fc45183210056337c0f882a710c500ae00288a300260062008c163002100a61368046804f0394008402381820042010c0bf0021000e001943c803f000c468401b8006427200cc0032891005e0019312802b09f4008400f8006097a006c0c300210026001844304b900160028003000e14ac9c480f711a100161b88003213a000c006800f0c7e002c004800505e6006c1a380370016499caab400f80061c1a006c005065d) (q (ReplayFast.packedGroup 2 0x85c6598071024a0512001c00d00260f1c001400d804e006a004c001000e00140bf80b90031000602f8007000a0044005846d02e601c4000834f069a0d0402482df005200241e38025003a036c364811500624e141914001800204fc04b802300424d1c00687b7001d00460038015002202e41ef801e802b) (ReplayFast.packedGroup 1 0x38003000a000401a9389004a0d041e380af005e049c25d4003800200d4002802f007e03fa000c001000e0014004800b109e000c09f80290682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33497 : (runProg 6 (evenMask 217) (s33497,get4 s33497 0) p33497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h46 h84 h86 h88 h90 h94 h99 h100 h104 h106 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33497 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7098 u99 99),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z4780 u84 84) u112 112),(R Z7768 u118 118),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z5743 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z6598 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4112,(R (R Z7222 u44 44) u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5010,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2319 u46 46),Z5999,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u94 Z3216 94),(R Z6730 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z455,Z4366,(R Z7353 u99 99),Z455⟩,⟨Z1401,(R Z5210 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R Z6151 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R Z6844 u46 46),Z3394,Z3394⟩⟩,⟨⟨Z616,(R Z4608 u112 112),Z7622,Z616⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5484 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2821 63),Z6402,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3644,(R Z6972 u70 70),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,Z7129,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4857,Z7805,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z5802,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R Z3094 u44 44),(R Z6659 u46 46),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4164 u106 106),(R Z7251 u82 82),(R Z273 u22 22)⟩,⟨Z1273,(R Z5052 u112 112),Z1273,Z1273⟩,⟨Z2382,Z6026,Z2382,Z2382⟩,⟨(R u127 Z3249 127),(R Z6751 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4460,(R Z7394 u46 46),(R Z506 u90 90)⟩,⟨Z1430,(R (R Z5254 u84 84) u112 112),Z1430,Z1430⟩,⟨(R u113 Z2621 113),(R Z6188 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z6873,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4660 u106 106) u112 112),Z7651,(R u79 Z660 79)⟩,⟨(R u36 Z1771 36),(R Z5601 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6456,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3688,(R (R (R Z7005 u46 46) u70 70) u99 99),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R Z7158 u44 44),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),Z4903,Z7841,(R Z965 u84 84)⟩,⟨(R Z2131 u106 106),(R (R Z5839 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3114,(R Z6686 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z344 79),(R Z4212 u84 84),(R (R Z7278 u44 44) u82 82),(R u79 Z344 79)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5093,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6066 u70 70) u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6776,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4520,(R Z7450 u85 85),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5281 u84 84) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u36 Z2666 36),(R Z6222 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3522,(R (R Z6892 u70 70) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u94 Z716 94),(R Z4712 u112 112),(R Z7679 u44 44),(R u94 Z716 94)⟩,⟨Z1893,(R Z5656 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R Z6536 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3741,(R (R Z7034 u70 70) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z147,Z4044,(R Z7178 u82 82),Z147⟩,⟨(R Z995 u24 24),(R Z4936 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2219,Z5942,Z2219,Z2219⟩,⟨(R u127 Z3152 127),Z6708,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4320,(R Z7304 u85 85),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z6112 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z6814 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z600,Z4542,Z7589,Z600⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5309 u84 84) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6287 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R (R Z6914 u70 70) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z745 79),(R Z4747 u112 112),(R Z7743 u44 44),(R u79 Z745 79)⟩,⟨Z1922,(R Z5725 u106 106),Z1922,Z1922⟩,⟨(R u26 Z2978 26),Z6567,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3800,(R Z7053 u85 85),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7105 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4801,(R (R Z7783 u46 46) u99 99),(R u15 Z766 15)⟩,⟨(R u104 Z2013 104),(R Z5747 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,(R Z7226 u82 82),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5027,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z466,Z4426,Z7361,Z466⟩,⟨(R u26 Z1405 26),(R (R Z5218 u84 84) u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2551 49),(R Z6156 u46 46),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z6848 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R Z4624 u106 106),(R Z7627 u46 46),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2837 127),Z6419,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3654,(R (R Z6978 u46 46) u70 70),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3930,(R Z7135 u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4872 u112 112),(R (R Z7810 u44 44) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5811 u112 112),Z2087,Z2087⟩,⟨Z3099,Z6664,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),Z4178,(R (R Z7255 u82 82) u118 118),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z5062 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6031 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R Z6756 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4472,(R Z7411 u85 85),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1443 u90 90),(R Z5259 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z6198 u82 82) u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z6877 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z682,(R Z4672 u106 106),(R (R Z7656 u46 46) u99 99),Z682⟩,⟨(R u36 Z1821 36),Z5606,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u88 Z2892 88),Z6464,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3704,(R (R Z7011 u44 44) u70 70),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z88,Z4006,(R Z7164 u44 44),Z88⟩,⟨Z972,Z4912,(R (R Z7846 u44 44) u118 118),Z972⟩,⟨Z2144,(R (R Z5849 u106 106) u112 112),Z2144,Z2144⟩,⟨Z3118,(R Z6692 u46 46),Z3118,Z3118⟩⟩,⟨⟨Z354,(R (R Z4228 u84 84) u106 106),(R (R Z7284 u44 44) u82 82),Z354⟩,⟨Z1344,Z5101,Z1344,Z1344⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6083 u44 44) u70 70),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3272 63),(R Z6783 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,(R Z4526 u106 106),(R (R Z7480 u44 44) u85 85),Z565⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5285 u84 84) u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2684,(R (R Z6228 u82 82) u118 118),Z2684,Z2684⟩,⟨Z3539,(R (R Z6897 u46 46) u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),(R Z4716 u112 112),(R (R Z7683 u46 46) u118 118),(R u15 Z728 15)⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,(R (R Z7038 u82 82) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4056 u84 84),(R (R Z7184 u46 46) u82 82),(R u36 Z159 36)⟩,⟨(R Z1046 u22 22),(R Z4959 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2240 u99 99),(R Z5963 u82 82),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u127 Z3164 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4328,(R Z7327 u44 44),(R u1 Z421 1)⟩,⟨Z1388,Z5162,Z1388,Z1388⟩,⟨(R u113 Z2534 113),Z6124,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6819,Z3327,Z3327⟩⟩,⟨⟨Z604,Z4547,Z7594,Z604⟩,⟨(R (R Z1627 u24 24) u30 30),Z5442,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2764,(R Z6298 u85 85),Z2764,Z2764⟩,⟨Z3615,(R Z6920 u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R Z7754 u44 44),(R u79 Z749 79)⟩,⟨Z1931,Z5729,Z1931,Z1931⟩,⟨(R u26 Z2984 26),(R Z6578 u99 99),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3817,Z7062,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7110,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4838,(R (R (R Z7789 u44 44) u99 99) u118 118),(R u79 Z786 79)⟩,⟨(R u104 Z2060 104),Z5751,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3061 127),Z6618,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z251,Z4142,(R Z7232 u82 82),Z251⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5036 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2339,(R Z6015 u46 46),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z474,Z4440,(R Z7369 u99 99),Z474⟩,⟨(R u26 Z1409 26),(R (R Z5240 u84 84) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6163 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3437,(R (R Z6854 u99 99) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R Z4636 u112 112),(R Z7632 u118 118),(R u15 Z634 15)⟩,⟨Z1737,(R Z5504 u112 112),Z1737,Z1737⟩,⟨(R u127 Z2847 127),(R Z6435 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R (R Z6992 u70 70) u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R (R Z7141 u46 46) u99 99),(R u1 Z38 1)⟩,⟨Z923,(R Z4886 u106 106),(R Z7815 u118 118),Z923⟩,⟨Z2104,(R Z5817 u106 106),Z2104,Z2104⟩,⟨Z3106,(R (R Z6675 u44 44) u46 46),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R Z4196 u84 84),(R (R (R Z7261 u46 46) u82 82) u99 99),(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),(R Z5067 u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6036 u70 70) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4488 u106 106),(R Z7422 u85 85),(R u15 Z519 15)⟩,⟨Z1447,(R Z5263 u84 84),Z1447,Z1447⟩,⟨(R u36 Z2653 36),(R Z6211 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3500,(R Z6881 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4692,Z7664,(R (R Z696 u30 30) u46 46)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z5634 u106 106) u112 112),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6482,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3716,(R (R Z7023 u46 46) u70 70),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R (R Z7168 u46 46) u118 118),(R u1 Z104 1)⟩,⟨Z979,(R Z4922 u84 84),(R Z7850 u46 46),Z979⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5859 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3122,(R Z6698 u46 46),Z3122,Z3122⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4238 u84 84) u112 112),(R (R (R Z7288 u46 46) u82 82) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,Z5127,Z1361,Z1361⟩,⟨(R u49 Z2514 49),(R Z6090 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z6790 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4533,(R Z7569 u99 99),(R Z588 u44 44)⟩,⟨(R u94 Z1542 94),(R (R Z5295 u84 84) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6246,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3566,(R (R Z6901 u70 70) u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R Z7687 u118 118),(R u15 Z734 15)⟩,⟨Z1906,Z5700,Z1906,Z1906⟩,⟨(R u113 Z2956 113),(R Z6555 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,(R (R Z7044 u82 82) u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z172,Z4086,(R (R Z7189 u82 82) u85 85),Z172⟩,⟨(R Z1153 u24 24),(R Z4984 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z5982,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6719 u70 70),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u106 106),Z7331,(R u65 Z437 65)⟩,⟨Z1393,(R Z5175 u106 106),Z1393,Z1393⟩,⟨(R u113 Z2538 113),(R Z6133 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z6824 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z608,Z4592,(R Z7599 u99 99),Z608⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5458,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2777 u22 22),(R Z6318 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3619,(R (R (R Z6937 u70 70) u85 85) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z753 79),Z4765,(R Z7760 u44 44),(R u79 Z753 79)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5734 u106 106) u112 112),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z3013 u90 90),(R (R Z6584 u44 44) u99 99),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3830,(R Z7066 u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7115,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4853,(R (R Z7794 u99 99) u118 118),(R u79 Z792 79)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5796 u106 106),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3082,(R Z6624 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z269,Z4156,(R (R Z7236 u82 82) u118 118),Z269⟩,⟨(R u26 Z1241 26),(R Z5043 u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2343,Z6020,Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z6746 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z479 26),Z4452,(R (R Z7388 u44 44) u46 46),(R u26 Z479 26)⟩,⟨Z1413,(R Z5246 u84 84),Z1413,Z1413⟩,⟨(R u49 Z2598 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R Z6861 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R Z7647 u44 44),(R u79 Z648 79)⟩,⟨(R Z1761 u100 100),Z5508,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2855,(R Z6443 u118 118),Z2855,Z2855⟩,⟨Z3682,(R Z6998 u70 70),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u84 84),(R Z7147 u44 44),(R u1 Z42 1)⟩,⟨Z940,(R Z4898 u112 112),(R Z7836 u44 44),Z940⟩,⟨Z2121,(R Z5832 u112 112),Z2121,Z2121⟩,⟨Z3110,(R Z6680 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),(R Z4208 u84 84),(R (R Z7267 u44 44) u82 82),(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),(R Z5071 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6055 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6769,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),Z4504,(R Z7431 u85 85),(R u79 Z543 79)⟩,⟨(R u94 Z1480 94),(R Z5267 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2660,(R (R Z6216 u44 44) u82 82),Z2660,Z2660⟩,⟨Z3512,(R Z6885 u70 70),Z3512,Z3512⟩⟩,⟨⟨(R u94 Z707 94),Z4704,(R Z7674 u46 46),(R u94 Z707 94)⟩,⟨Z1874,(R Z5643 u112 112),Z1874,Z1874⟩,⟨(R u49 Z2921 49),Z6490,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R Z7172 u118 118),(R u65 Z126 65)⟩,⟨Z986,(R Z4928 u84 84),Z986,Z986⟩,⟨Z2189,(R Z5870 u112 112),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6703 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4246 u84 84),(R (R Z7292 u82 82) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R Z5141 u106 106),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R Z6099 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6809 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z593,(R Z4537 u112 112),Z7575,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5302 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2705 49),(R Z6274 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3579,(R (R Z6907 u70 70) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z741 15),Z4736,(R (R Z7737 u46 46) u99 99),(R u15 Z741 15)⟩,⟨Z1913,(R Z5721 u112 112),Z1913,Z1913⟩,⟨(R u26 Z2969 26),Z6560,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3773,(R (R Z7049 u46 46) u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4098,(R (R Z7201 u82 82) u85 85),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1165 88),(R Z5005 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨Z3209,(R (R Z6726 u44 44) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),(R Z4356 u112 112),(R Z7339 u46 46),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z5187 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2543 49),Z6139,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z6828,Z3378,Z3378⟩⟩,⟨⟨Z612,Z4600,(R Z7604 u99 99),Z612⟩,⟨(R u88 Z1649 88),Z5462,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2808 63),(R (R Z6336 u46 46) u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3637,(R (R Z6966 u44 44) u70 70),Z3637,Z3637⟩⟩,⟨⟨Z758,(R Z4772 u84 84),(R (R Z7764 u46 46) u118 118),Z758⟩,⟨(R u104 Z1961 104),Z5738,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6590 u99 99),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3858,(R (R Z7080 u85 85) u118 118),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z7101,(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z4781 u84 84),(R Z7773 u99 99),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),Z5744,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6599 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4116,(R (R Z7223 u46 46) u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5011,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2326,Z6000,Z2326,Z2326⟩,⟨(R u94 Z3219 94),(R Z6731 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z459,Z4368,Z7356,Z459⟩,⟨Z1402,(R Z5211 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2548 49),(R Z6152 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z6845,Z3395,Z3395⟩⟩,⟨⟨Z617,Z4612,(R (R Z7623 u44 44) u46 46),Z617⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5486,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3645,(R (R Z6973 u70 70) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7132 u44 44),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4858,Z7807,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z5803 u112 112),Z2083,Z2083⟩,⟨(R Z3095 u44 44),(R Z6660 u46 46),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z300,Z4168,(R (R Z7252 u44 44) u82 82),Z300⟩,⟨(R Z1282 u90 90),(R Z5053 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2383,Z6027,Z2383,Z2383⟩,⟨(R u127 Z3250 127),(R Z6752 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4466,(R Z7395 u118 118),(R Z507 u106 106)⟩,⟨Z1439,(R Z5255 u84 84),Z1439,Z1439⟩,⟨(R u113 Z2622 113),(R Z6194 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z6874 u44 44) u46 46),Z3467,Z3467⟩⟩,⟨⟨Z669,(R Z4664 u106 106),(R Z7652 u99 99),Z669⟩,⟨(R u36 Z1774 36),Z5603,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6458 u99 99),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7006 u70 70) u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R Z7159 u46 46),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z4904 u84 84),(R (R Z7843 u44 44) u46 46),(R Z966 u84 84)⟩,⟨(R Z2133 u106 106),(R Z5840 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3115,(R Z6688 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R Z4220 u84 84),(R (R Z7279 u46 46) u82 82),(R u79 Z346 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5095 u106 106),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6067 u70 70) u99 99),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3269 63),(R Z6777 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4522,(R (R Z7458 u85 85) u99 99),(R u79 Z555 79)⟩,⟨(R u94 Z1529 94),(R Z5282 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u36 Z2667 36),(R Z6223 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3524,(R Z6893 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R Z719 u70 70),(R Z4713 u112 112),(R (R Z7680 u44 44) u118 118),(R Z719 u70 70)⟩,⟨Z1894,Z5658,Z1894,Z1894⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,(R Z7035 u70 70),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4046,(R (R Z7179 u82 82) u99 99),(R u36 Z148 36)⟩,⟨Z1037,Z4954,Z1037,Z1037⟩,⟨(R Z2236 u99 99),(R Z5954 u70 70),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u127 Z3153 127),(R Z6711 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4322,(R Z7306 u85 85),Z406⟩,⟨Z1381,Z5147,Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6118,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨Z601,Z4544,Z7591,Z601⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),Z6290,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),Z4748,(R Z7744 u46 46),(R u79 Z746 79)⟩,⟨Z1923,Z5726,Z1923,Z1923⟩,⟨(R u26 Z2980 26),Z6568,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3810,Z7055,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,Z7106,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4809 u112 112),(R Z7786 u99 99),(R u15 Z767 15)⟩,⟨Z2019,(R Z5748 u112 112),Z2019,Z2019⟩,⟨(R u127 Z3051 127),(R Z6611 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4132,(R Z7228 u82 82),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5028,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2330,(R Z6011 u44 44),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6736,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z469 26),Z4427,(R (R Z7365 u44 44) u99 99),(R u26 Z469 26)⟩,⟨(R u26 Z1406 26),(R Z5221 u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2569 113),Z6158,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,(R (R Z6851 u44 44) u99 99),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R (R Z7628 u46 46) u118 118),(R u15 Z622 15)⟩,⟨Z1712,(R Z5495 u112 112),Z1712,Z1712⟩,⟨(R u127 Z2840 127),(R Z6430 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z6979 u70 70),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3931,Z7136,Z35⟩,⟨(R Z887 u22 22),Z4877,(R Z7811 u44 44),(R Z887 u22 22)⟩,⟨Z2089,(R Z5812 u112 112),Z2089,Z2089⟩,⟨Z3100,(R Z6667 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z309 15),Z4180,(R Z7256 u82 82),(R u15 Z309 15)⟩,⟨Z1287,(R Z5064 u84 84),Z1287,Z1287⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6032 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4480,(R Z7413 u85 85),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5260 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2645 u99 99),(R (R Z6200 u82 82) u99 99),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3495,(R Z6878 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z693 u46 46),Z4676,(R Z7657 u99 99),(R Z693 u46 46)⟩,⟨(R u36 Z1822 36),(R Z5621 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6474 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3706,(R (R Z7012 u46 46) u70 70),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R (R Z7165 u44 44) u118 118),(R u1 Z91 1)⟩,⟨Z973,(R Z4914 u106 106),(R Z7847 u44 44),Z973⟩,⟨Z2145,(R Z5851 u106 106),Z2145,Z2145⟩,⟨Z3119,(R (R Z6694 u46 46) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z364,(R Z4232 u84 84),(R (R (R Z7285 u44 44) u82 82) u118 118),Z364⟩,⟨Z1345,Z5116,Z1345,Z1345⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6086 u46 46) u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),(R (R Z6784 u85 85) u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R Z4528 u106 106),(R Z7487 u85 85),Z579⟩,⟨(R u94 Z1536 94),(R (R Z5288 u84 84) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2694 u100 100),(R Z6231 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3540,(R Z6898 u70 70),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),(R Z4720 u112 112),(R Z7684 u46 46),(R u15 Z730 15)⟩,⟨Z1900,(R Z5676 u112 112),Z1900,Z1900⟩,⟨(R u113 Z2952 113),(R Z6551 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R Z7040 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4064,(R Z7185 u82 82),(R u36 Z160 36)⟩,⟨(R Z1048 u22 22),(R Z4962 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2241 u99 99),(R Z5964 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3166 127),(R Z6715 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4336,(R Z7328 u46 46),(R u1 Z424 1)⟩,⟨Z1389,(R Z5168 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2535 113),Z6130,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z6820 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z605,Z4548,(R Z7595 u118 118),Z605⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5447 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2767,(R Z6302 u85 85),Z2767,Z2767⟩,⟨Z3616,(R Z6924 u70 70),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z750 79),Z4759,(R Z7755 u46 46),(R u79 Z750 79)⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨Z2992,(R Z6579 u99 99),Z2992,Z2992⟩,⟨Z3826,(R Z7063 u44 44),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7112,(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z4842 u106 106),(R (R Z7790 u44 44) u99 99),(R u79 Z787 79)⟩,⟨(R u104 Z2066 104),Z5752,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3062 127),Z6619,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z258,Z4144,(R (R Z7233 u44 44) u82 82),Z258⟩,⟨Z1235,(R (R Z5038 u106 106) u112 112),Z1235,Z1235⟩,⟨Z2340,(R Z6016 u46 46),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z6743 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4442 u106 106),(R Z7375 u118 118),(R u26 Z475 26)⟩,⟨(R u26 Z1410 26),(R (R Z5243 u84 84) u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2594,(R Z6164 u118 118),Z2594,Z2594⟩,⟨Z3451,(R Z6855 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z4640,(R Z7643 u99 99),(R u79 Z645 79)⟩,⟨Z1757,(R Z5505 u112 112),Z1757,Z1757⟩,⟨(R u127 Z2849 127),(R Z6436 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R Z6995 u70 70),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R Z7142 u99 99),(R u1 Z39 1)⟩,⟨Z926,(R Z4888 u106 106),Z7816,Z926⟩,⟨Z2107,(R (R Z5819 u106 106) u112 112),Z2107,Z2107⟩,⟨Z3107,(R (R Z6676 u44 44) u46 46),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z328 79),(R Z4202 u84 84),(R (R Z7262 u82 82) u99 99),(R u79 Z328 79)⟩,⟨(R u26 Z1296 26),(R Z5068 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2401,(R Z6040 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6763 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4492,(R Z7424 u85 85),(R u15 Z525 15)⟩,⟨(R Z1470 u30 30),(R (R Z5264 u84 84) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2655 36),(R Z6212 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3505,Z6882,Z3505,Z3505⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4694 u112 112),(R Z7665 u118 118),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5635 u106 106),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6483,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3718,(R Z7026 u70 70),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4024 u106 106),(R Z7169 u46 46),(R u65 Z115 65)⟩,⟨Z980,(R Z4924 u84 84),(R (R Z7851 u46 46) u118 118),Z980⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5863 u112 112),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3123,(R Z6699 u46 46),Z3123,Z3123⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4240 u84 84) u112 112),(R (R Z7289 u46 46) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1362,(R Z5134 u112 112),Z1362,Z1362⟩,⟨(R u49 Z2518 49),(R Z6091 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z6792 u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4534,Z7570,(R Z589 u44 44)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5296 u84 84) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6248,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3572,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),Z4732,(R Z7733 u99 99),(R u15 Z735 15)⟩,⟨Z1907,(R Z5718 u106 106),Z1907,Z1907⟩,⟨(R u113 Z2958 113),(R Z6556 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R Z7045 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4088,(R (R Z7190 u82 82) u85 85),(R Z188 u84 84)⟩,⟨(R Z1154 u24 24),Z4989,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5984,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6721 u70 70),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z440 65),Z4348,Z7333,(R u65 Z440 65)⟩,⟨Z1394,(R Z5177 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R Z6134 u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R Z6825 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4593 u106 106),(R (R Z7600 u44 44) u99 99),Z609⟩,⟨(R u94 Z1645 94),Z5459,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2778 u22 22),(R Z6320 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,(R (R Z6943 u70 70) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z754 79),Z4766,(R (R Z7761 u44 44) u118 118),(R u79 Z754 79)⟩,⟨(R u104 Z1951 104),(R Z5735 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6586 u46 46) u99 99),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3831,Z7067,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7116 u118 118),(R u65 Z26 65)⟩,⟨(R Z810 u112 112),Z4854,(R Z7795 u99 99),(R Z810 u112 112)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5797 u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3086,Z6627,Z3086,Z3086⟩⟩,⟨⟨(R Z270 u22 22),Z4158,(R Z7237 u82 82),(R Z270 u22 22)⟩,⟨(R u26 Z1242 26),Z5044,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2344,(R Z6022 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z6747,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z481,(R Z4454 u112 112),(R Z7389 u44 44),Z481⟩,⟨Z1414,(R Z5247 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2608 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R Z6869 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R Z4651 u106 106),(R Z7648 u46 46),(R u79 Z656 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5587,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2859,Z6448,Z2859,Z2859⟩,⟨Z3683,(R (R Z6999 u70 70) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,Z7149,(R u1 Z43 1)⟩,⟨Z941,(R Z4899 u112 112),(R Z7837 u46 46),Z941⟩,⟨Z2125,(R Z5833 u112 112),Z2125,Z2125⟩,⟨Z3111,(R (R Z6682 u44 44) u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z340 79),(R Z4209 u84 84),(R (R Z7268 u46 46) u82 82),(R u79 Z340 79)⟩,⟨(R u26 Z1303 26),(R Z5072 u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6056 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6770 u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4508,(R Z7433 u85 85),(R u79 Z544 79)⟩,⟨(R u94 Z1483 94),(R (R Z5278 u84 84) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2662,(R (R Z6218 u46 46) u82 82),Z2662,Z2662⟩,⟨Z3514,(R Z6888 u70 70),Z3514,Z3514⟩⟩,⟨⟨(R u94 Z709 94),Z4706,Z7675,(R u94 Z709 94)⟩,⟨Z1885,(R Z5647 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2926 49),Z6492,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3735,(R (R Z7030 u44 44) u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4034 u112 112),(R (R Z7173 u82 82) u85 85),(R u65 Z128 65)⟩,⟨Z990,(R (R Z4930 u84 84) u106 106),Z990,Z990⟩,⟨(R Z2212 u44 44),(R Z5871 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),(R Z6704 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4248 u84 84),(R Z7294 u85 85),(R u88 Z396 88)⟩,⟨Z1370,Z5142,Z1370,Z1370⟩,⟨(R u113 Z2527 113),(R Z6103 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨Z594,(R Z4538 u112 112),(R Z7576 u118 118),Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5303 u84 84) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6276 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z6909 u70 70) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),Z4740,(R Z7738 u99 99),(R u79 Z742 79)⟩,⟨Z1918,Z5722,Z1918,Z1918⟩,⟨Z2971,(R Z6563 u118 118),Z2971,Z2971⟩,⟨Z3774,(R Z7050 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4100,(R Z7215 u82 82),(R (R Z192 u84 84) u100 100)⟩,⟨Z1174,Z5006,Z1174,Z1174⟩,⟨Z2312,(R Z5994 u99 99),Z2312,Z2312⟩,⟨(R u94 Z3210 94),(R (R Z6727 u46 46) u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4358,Z7340,(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z5188 u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩,⟨⟨Z613,Z4601,Z7609,Z613⟩,⟨Z1659,(R Z5477 u112 112),Z1659,Z1659⟩,⟨(R u63 Z2811 63),(R Z6338 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3639,(R (R Z6967 u46 46) u70 70),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z759 15),(R Z4773 u84 84),(R Z7765 u46 46),(R u15 Z759 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5739 u112 112),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z3018,(R (R Z6594 u99 99) u118 118),Z3018,Z3018⟩,⟨Z3859,(R Z7081 u85 85),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R Z7102 u44 44),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z4782 u84 84),(R Z7775 u99 99),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),Z5745,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3045 127),(R Z6600 u99 99),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4122 u84 84),(R Z7224 u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1217 88),(R Z5025 u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2327,Z6006,Z2327,Z2327⟩,⟨(R u94 Z3222 94),Z6732,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z463,Z4422,(R Z7357 u44 44),Z463⟩,⟨Z1403,(R Z5214 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2549 49),(R Z6154 u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6846 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z618,Z4616,(R Z7624 u44 44),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R Z6974 u70 70),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3906 u84 84),(R Z7133 u46 46),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4869 u106 106),(R (R Z7808 u44 44) u46 46),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5804,Z2084,Z2084⟩,⟨(R Z3096 u44 44),Z6662,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4173 u112 112),(R (R Z7253 u46 46) u82 82),(R u15 Z302 15)⟩,⟨(R Z1283 u90 90),(R Z5058 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2384,Z6028,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6754 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4468,Z7396,(R (R Z508 u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5256 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2624 113),(R Z6195 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z6875 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z671,(R Z4668 u106 106),(R Z7654 u99 99),Z671⟩,⟨Z1783,(R Z5604 u112 112),Z1783,Z1783⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6459 u99 99),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3699,(R (R (R Z7007 u70 70) u99 99) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,Z7160,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4906,(R (R (R Z7844 u44 44) u46 46) u118 118),(R Z967 u84 84)⟩,⟨(R Z2134 u106 106),(R (R Z5843 u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3116,(R Z6690 u46 46),Z3116,Z3116⟩⟩,⟨⟨Z349,(R Z4224 u84 84),(R Z7282 u82 82),Z349⟩,⟨Z1341,(R Z5098 u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z6068 u70 70) u99 99),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3270 63),Z6778,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4524,(R (R Z7460 u85 85) u99 99),(R u79 Z556 79)⟩,⟨(R u94 Z1530 94),(R Z5283 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2669,(R Z6224 u82 82),Z2669,Z2669⟩,⟨Z3525,(R Z6895 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z726 15),(R Z4714 u112 112),(R Z7681 u44 44),(R u15 Z726 15)⟩,⟨Z1896,(R Z5659 u112 112),Z1896,Z1896⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R (R Z7036 u70 70) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4048,(R Z7182 u82 82),(R u36 Z154 36)⟩,⟨Z1038,Z4955,Z1038,Z1038⟩,⟨(R Z2237 u99 99),Z5960,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u127 Z3154 127),(R Z6712 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4324,Z7320,(R u1 Z414 1)⟩,⟨Z1382,(R Z5158 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2532 113),Z6119,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z6816 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z602,Z4545,(R Z7592 u44 44),Z602⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6291,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3613,(R (R Z6916 u70 70) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z747 79),(R Z4751 u84 84),Z7745,(R u79 Z747 79)⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨(R u26 Z2981 26),(R Z6571 u99 99),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3813,Z7056,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7108,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4811,(R (R (R Z7787 u44 44) u46 46) u99 99),(R u15 Z768 15)⟩,⟨(R Z2029 u99 99),(R Z5749 u112 112),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3056 127),(R Z6615 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4138,(R (R Z7229 u82 82) u99 99),(R (R Z244 u70 70) u85 85)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5030,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2331,(R Z6012 u44 44),Z2331,Z2331⟩,⟨(R u63 Z3234 63),Z6738,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4428,(R Z7367 u99 99),(R u26 Z471 26)⟩,⟨(R u26 Z1407 26),(R Z5236 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2570 113),Z6159,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R Z6852 u46 46) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z630 15),Z4632,(R Z7629 u46 46),(R u15 Z630 15)⟩,⟨(R u36 Z1723 36),Z5501,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 Z2841 127),(R Z6432 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R (R Z6980 u70 70) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3943,(R Z7137 u99 99),(R u1 Z36 1)⟩,⟨Z917,(R Z4879 u112 112),(R Z7812 u46 46),Z917⟩,⟨Z2090,(R Z5813 u112 112),Z2090,Z2090⟩,⟨Z3101,Z6672,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z315 15),Z4184,(R (R Z7257 u82 82) u99 99),(R u15 Z315 15)⟩,⟨(R u26 Z1290 26),(R Z5065 u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6034 u70 70) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R (R Z6760 u46 46) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4484,(R Z7415 u85 85),Z512⟩,⟨(R Z1445 u84 84),(R (R Z5261 u84 84) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2647,(R Z6203 u82 82),Z2647,Z2647⟩,⟨Z3496,(R (R Z6879 u46 46) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4680 u112 112),(R (R Z7658 u99 99) u118 118),(R (R Z694 u30 30) u46 46)⟩,⟨(R u36 Z1828 36),Z5623,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u104 Z2902 104),(R Z6476 u44 44),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3707,(R Z7013 u70 70),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R Z7166 u44 44),(R u1 Z92 1)⟩,⟨Z974,(R Z4917 u112 112),(R (R Z7848 u44 44) u118 118),Z974⟩,⟨Z2146,(R Z5853 u112 112),Z2146,Z2146⟩,⟨Z3120,(R (R Z6695 u46 46) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R Z374 u24 24),(R Z4234 u84 84),(R (R Z7286 u44 44) u82 82),(R Z374 u24 24)⟩,⟨Z1351,(R Z5123 u112 112),Z1351,Z1351⟩,⟨(R u49 Z2509 49),(R (R Z6087 u46 46) u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6785 u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z586,Z4530,(R (R Z7488 u85 85) u118 118),Z586⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5292 u84 84) u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2695 u84 84),(R Z6232 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3542,(R (R Z6899 u70 70) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),Z4724,(R Z7685 u118 118),(R u15 Z731 15)⟩,⟨Z1901,(R (R Z5689 u106 106) u112 112),Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R Z6552 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7041 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4072,(R (R Z7186 u82 82) u118 118),(R u36 Z161 36)⟩,⟨Z1129,Z4965,Z1129,Z1129⟩,⟨Z2278,Z5968,Z2278,Z2278⟩,⟨Z3175,(R (R Z6716 u70 70) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4340,Z7329,(R u1 Z426 1)⟩,⟨Z1390,(R Z5173 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩,⟨⟨Z606,Z4550,Z7596,Z606⟩,⟨(R Z1629 u30 30),Z5455,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2775 u22 22),(R Z6312 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R Z6929 u70 70),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z751 79),(R Z4761 u106 106),Z7756,(R u79 Z751 79)⟩,⟨Z1943,(R Z5732 u106 106),Z1943,Z1943⟩,⟨Z3002,(R Z6580 u99 99),Z3002,Z3002⟩,⟨Z3828,(R Z7064 u46 46),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7113 u44 44),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4850,(R (R Z7791 u46 46) u99 99),(R u79 Z789 79)⟩,⟨(R u104 Z2072 104),(R Z5789 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3063 127),Z6620,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z262,Z4146,(R (R Z7234 u46 46) u82 82),Z262⟩,⟨(R u26 Z1236 26),(R Z5039 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2341,Z6018,Z2341,Z2341⟩,⟨(R u63 Z3239 63),(R Z6744 u46 46),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4444 u106 106),Z7385,(R u26 Z476 26)⟩,⟨Z1411,(R Z5244 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2596 49),Z6168,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z6858 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),Z4644,Z7644,(R u79 Z646 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5506,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2850 127),Z6438,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3675,(R (R Z6996 u44 44) u70 70),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R (R Z7143 u99 99) u118 118),(R u1 Z40 1)⟩,⟨Z938,(R Z4890 u112 112),(R Z7817 u118 118),Z938⟩,⟨Z2108,(R Z5824 u112 112),Z2108,Z2108⟩,⟨Z3108,(R Z6678 u44 44),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z331 79),(R Z4204 u84 84),(R (R (R Z7263 u82 82) u99 99) u118 118),(R u79 Z331 79)⟩,⟨(R u26 Z1297 26),(R (R Z5069 u84 84) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6050 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6764 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4500 u112 112),(R (R Z7429 u44 44) u85 85),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R Z5265 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u36 Z2657 36),(R (R Z6214 u44 44) u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3506,(R Z6883 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z703 94),(R Z4696 u112 112),Z7666,(R u94 Z703 94)⟩,⟨Z1871,(R Z5636 u106 106),Z1871,Z1871⟩,⟨Z2912,Z6484,Z2912,Z2912⟩,⟨Z3719,(R (R (R Z7027 u44 44) u46 46) u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R Z7170 u118 118),(R u65 Z116 65)⟩,⟨Z984,(R Z4925 u84 84),(R Z7852 u118 118),Z984⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5864 u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3124,(R Z6700 u46 46),Z3124,Z3124⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4242 u84 84),(R (R Z7290 u82 82) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,Z5139,Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R Z6092 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6806,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4535,(R Z7573 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5297 u84 84) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6255,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3574,(R (R Z6904 u70 70) u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z737 15),Z4733,(R Z7735 u99 99),(R u15 Z737 15)⟩,⟨Z1911,Z5719,Z1911,Z1911⟩,⟨Z2961,Z6558,Z2961,Z2961⟩,⟨Z3767,(R Z7047 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4092,(R (R (R Z7193 u82 82) u85 85) u99 99),(R Z189 u100 100)⟩,⟨(R u88 Z1161 88),Z5003,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2293 u100 100) u112 112),Z5990,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R (R Z3202 u30 30) u46 46),(R (R Z6722 u70 70) u99 99),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R Z7334 u99 99),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),(R Z5179 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2541,(R Z6135 u99 99),Z2541,Z2541⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩,⟨⟨Z610,(R Z4596 u106 106),(R (R Z7601 u46 46) u99 99),Z610⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5460 u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2779 u22 22),(R (R Z6330 u44 44) u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3632,(R Z6959 u70 70),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z755 79),(R Z4769 u84 84),(R Z7762 u44 44),(R u79 Z755 79)⟩,⟨(R u104 Z1952 104),(R Z5736 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6587 u46 46) u99 99),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3832,(R Z7069 u85 85),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7117,(R u65 Z27 65)⟩,⟨Z811,(R Z4855 u112 112),(R (R Z7796 u99 99) u118 118),Z811⟩,⟨(R (R u104 Z2080 104) u112 112),(R (R Z5798 u106 106) u112 112),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R Z3092 u44 44),Z6628,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z271 u22 22),Z4160,(R (R Z7248 u82 82) u99 99),(R Z271 u22 22)⟩,⟨Z1254,(R Z5047 u112 112),Z1254,Z1254⟩,⟨Z2345,(R Z6023 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z6748 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z486,(R Z4456 u112 112),(R Z7391 u44 44),Z486⟩,⟨Z1426,(R (R Z5251 u84 84) u106 106),Z1426,Z1426⟩,⟨(R u49 Z2609 49),(R Z6184 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3458,(R Z6870 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R Z4652 u106 106),Z7649,(R u79 Z657 79)⟩,⟨(R Z1763 u106 106),(R Z5594 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2880 u40 40),Z6453,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3684,(R Z7000 u70 70),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R Z7150 u118 118),(R u1 Z44 1)⟩,⟨Z960,(R Z4900 u112 112),(R (R Z7838 u46 46) u118 118),Z960⟩,⟨Z2128,(R Z5834 u112 112),Z2128,Z2128⟩,⟨Z3112,(R (R Z6683 u44 44) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R Z4210 u84 84),(R Z7269 u82 82),(R u79 Z341 79)⟩,⟨(R u26 Z1304 26),Z5090,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6063 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6774 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4512,(R (R Z7444 u85 85) u99 99),(R u79 Z545 79)⟩,⟨Z1492,(R Z5279 u84 84),Z1492,Z1492⟩,⟨(R u36 Z2664 36),(R (R Z6219 u46 46) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3517,(R Z6889 u70 70),Z3517,Z3517⟩⟩,⟨⟨Z710,Z4708,Z7677,Z710⟩,⟨Z1886,(R Z5648 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R Z6534 u99 99),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3738,(R (R Z7031 u46 46) u70 70),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4036 u112 112),(R Z7175 u82 82),(R Z139 u99 99)⟩,⟨(R Z991 u24 24),(R (R Z4933 u84 84) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2214 u44 44),Z5872,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),Z6706,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4250 u84 84),(R Z7295 u85 85),(R u104 Z397 104)⟩,⟨Z1371,(R Z5144 u112 112),Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z6104 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨Z595,(R Z4539 u112 112),Z7577,Z595⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5307 u84 84) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6280 u46 46),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),Z4742,(R (R Z7739 u99 99) u118 118),(R u79 Z743 79)⟩,⟨Z1919,Z5723,Z1919,Z1919⟩,⟨(R u26 Z2972 26),(R Z6564 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3794,(R (R Z7051 u82 82) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4106 u112 112),(R Z7217 u82 82),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1181 u85 85),(R Z5008 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2316 u46 46),(R Z5996 u99 99),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u94 Z3213 94),(R Z6728 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R Z7341 u118 118),(R u65 Z450 65)⟩,⟨Z1399,(R Z5189 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2545 49),Z6148,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z6842,Z3392,Z3392⟩⟩,⟨⟨Z614,Z4604,Z7611,Z614⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6340 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z6968 u70 70),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),(R Z4775 u84 84),(R Z7766 u118 118),(R u15 Z760 15)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R (R Z6595 u99 99) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3860,Z7095,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7104,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4783 u84 84),(R (R Z7782 u44 44) u99 99),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),Z5746,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u84 84),(R (R Z7225 u82 82) u118 118),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),Z5026,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2328,Z6007,Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z6733 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u26 Z465 26),Z4424,Z7359,(R u26 Z465 26)⟩,⟨Z1404,(R (R Z5215 u84 84) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R Z6155 u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z6847,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z619 15),Z4620,(R Z7626 u44 44),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2834 127),Z6412,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,(R (R Z6977 u44 44) u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3907 u84 84),Z7134,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4870,(R Z7809 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2086,(R Z5807 u112 112),Z2086,Z2086⟩,⟨(R Z3097 u44 44),Z6663,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4176 u112 112),(R Z7254 u82 82),(R u15 Z305 15)⟩,⟨(R Z1285 u90 90),(R Z5060 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2394,(R Z6030 u70 70),Z2394,Z2394⟩,⟨(R u127 Z3252 127),(R (R Z6755 u82 82) u99 99),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4470,(R Z7397 u118 118),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5257 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2633 113),(R Z6196 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R (R Z6876 u44 44) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z676,(R Z4670 u106 106),(R (R Z7655 u44 44) u99 99),Z676⟩,⟨Z1791,Z5605,Z1791,Z1791⟩,⟨(R u104 Z2891 104),(R Z6460 u99 99),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3703,(R (R Z7008 u70 70) u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4005,(R (R Z7163 u44 44) u46 46),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,Z4910,(R (R Z7845 u44 44) u46 46),Z969⟩,⟨Z2135,(R (R Z5847 u106 106) u112 112),Z2135,Z2135⟩,⟨Z3117,(R Z6691 u46 46),Z3117,Z3117⟩⟩,⟨⟨Z353,(R (R Z4226 u84 84) u106 106),(R (R (R Z7283 u44 44) u46 46) u82 82),Z353⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6082 u44 44) u70 70),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3271 63),(R Z6781 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4525 u106 106),(R (R Z7463 u44 44) u85 85),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5284 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2678,(R (R Z6226 u82 82) u118 118),Z2678,Z2678⟩,⟨Z3536,(R (R Z6896 u44 44) u70 70),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R Z4715 u112 112),(R Z7682 u46 46),(R u15 Z727 15)⟩,⟨Z1897,Z5660,Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,(R Z7037 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,(R Z4054 u84 84),(R (R Z7183 u44 44) u82 82),Z158⟩,⟨(R Z1045 u22 22),Z4957,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2238,(R Z5962 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z6713 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,Z7322,(R u1 Z415 1)⟩,⟨Z1383,(R Z5161 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2533 113),Z6120,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6817,Z3326,Z3326⟩⟩,⟨⟨Z603,Z4546,(R Z7593 u46 46),Z603⟩,⟨Z1606,(R Z5312 u84 84),Z1606,Z1606⟩,⟨Z2755,Z6292,Z2755,Z2755⟩,⟨Z3614,(R Z6919 u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z748 79),Z4753,Z7747,(R u79 Z748 79)⟩,⟨Z1930,(R Z5728 u112 112),Z1930,Z1930⟩,⟨(R u26 Z2983 26),(R Z6572 u99 99),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3816,Z7058,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7109 u99 99),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z4812,(R (R Z7788 u44 44) u99 99),(R u79 Z785 79)⟩,⟨(R u104 Z2059 104),Z5750,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3057 127),(R Z6616 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z249,Z4140,(R Z7230 u82 82),Z249⟩,⟨(R u88 Z1228 88),(R Z5032 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2338,(R Z6014 u46 46),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z6739 u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z472,Z4436,(R (R Z7368 u99 99) u118 118),Z472⟩,⟨(R u26 Z1408 26),(R Z5238 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2575 113),Z6160,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,(R Z6853 u99 99),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z632 15),(R Z4634 u112 112),Z7631,(R u15 Z632 15)⟩,⟨(R u36 Z1726 36),(R Z5503 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 Z2846 127),(R Z6434 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R Z6981 u70 70),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3950,(R (R Z7140 u44 44) u99 99),(R u1 Z37 1)⟩,⟨Z922,(R (R Z4885 u106 106) u112 112),(R (R Z7813 u46 46) u118 118),Z922⟩,⟨Z2096,Z5814,Z2096,Z2096⟩,⟨Z3105,(R (R Z6674 u44 44) u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z318 15),Z4188,(R (R (R Z7260 u44 44) u82 82) u99 99),(R u15 Z318 15)⟩,⟨(R u26 Z1291 26),(R (R Z5066 u84 84) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2398 u112 112),(R (R Z6035 u70 70) u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3257 127),(R Z6761 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4486 u106 106),(R Z7420 u85 85),(R u15 Z518 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5262 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2652,(R Z6204 u82 82),Z2652,Z2652⟩,⟨Z3498,(R Z6880 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4684,(R Z7659 u99 99),(R (R Z695 u30 30) u46 46)⟩,⟨(R u36 Z1834 36),(R Z5628 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u88 Z2903 88),(R Z6478 u46 46),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3710,(R Z7015 u70 70),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R Z7167 u46 46),(R u1 Z103 1)⟩,⟨Z978,Z4918,(R (R Z7849 u46 46) u118 118),Z978⟩,⟨Z2156,(R Z5857 u112 112),Z2156,Z2156⟩,⟨Z3121,(R (R Z6696 u46 46) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4236 u84 84),(R (R Z7287 u46 46) u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨(R u49 Z2510 49),(R (R Z6088 u46 46) u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R Z6788 u44 44) u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4532,Z7568,(R Z587 u44 44)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6242,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3559,(R Z6900 u70 70),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z732 15),Z4726,Z7686,(R u15 Z732 15)⟩,⟨Z1905,(R Z5690 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2955 113),(R Z6554 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7043 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z162,Z4078,(R Z7187 u82 82),Z162⟩,⟨(R Z1150 u24 24),Z4980,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5970 u85 85),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3177,(R Z6718 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R Z7330 u118 118),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5174 u106 106) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2537 113),Z6132,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨Z607,Z4552,(R Z7597 u99 99),Z607⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5457 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2776 u22 22),(R (R Z6314 u85 85) u99 99),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3618,(R Z6931 u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z752 79),(R Z4764 u112 112),(R (R Z7759 u44 44) u46 46),(R u79 Z752 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5733 u106 106),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z3012 u106 106),(R (R Z6583 u44 44) u99 99),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3829,Z7065,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7114 u46 46),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4852 u106 106),(R (R Z7793 u46 46) u99 99),(R u79 Z790 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5792 u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3071,(R Z6623 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),Z4148,(R Z7235 u82 82),(R Z268 u22 22)⟩,⟨(R u26 Z1238 26),(R Z5041 u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2342,Z6019,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6745,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4450,Z7387,(R u26 Z478 26)⟩,⟨Z1412,(R Z5245 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2597 49),(R Z6170 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z6860,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z647 79),Z4646,Z7646,(R u79 Z647 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5507,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z2852 127),Z6440,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R (R Z6997 u46 46) u70 70),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u84 84),(R Z7144 u99 99),(R u1 Z41 1)⟩,⟨Z939,(R Z4894 u112 112),(R (R Z7833 u44 44) u46 46),Z939⟩,⟨Z2109,(R Z5828 u112 112),Z2109,Z2109⟩,⟨Z3109,(R Z6679 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z334 79),(R Z4206 u84 84),(R (R Z7264 u82 82) u99 99),(R u79 Z334 79)⟩,⟨(R u26 Z1298 26),(R Z5070 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6054 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6767,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4502,(R (R Z7430 u46 46) u85 85),(R u79 Z539 79)⟩,⟨(R u94 Z1479 94),(R Z5266 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2658,(R (R Z6215 u44 44) u82 82),Z2658,Z2658⟩,⟨Z3510,(R (R Z6884 u70 70) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z704,Z4700,(R Z7673 u44 44),Z704⟩,⟨Z1873,(R Z5639 u112 112),Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R Z6486 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3721,(R (R Z7028 u44 44) u70 70),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,Z7171,(R u65 Z117 65)⟩,⟨Z985,(R Z4926 u84 84),Z985,Z985⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5869 u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3127 63),(R Z6702 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4244 u84 84),(R Z7291 u82 82),(R u104 Z386 104)⟩,⟨Z1366,Z5140,Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R Z6098 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),Z6808,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z591 u44 44),Z4536,(R Z7574 u46 46),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5299 u84 84) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2701 49),Z6256,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,(R (R Z6905 u70 70) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z739 15),(R Z4734 u84 84),(R (R Z7736 u44 44) u99 99),(R u15 Z739 15)⟩,⟨Z1912,Z5720,Z1912,Z1912⟩,⟨Z2965,Z6559,Z2965,Z2965⟩,⟨Z3769,(R (R Z7048 u44 44) u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4096 u106 106),(R (R Z7199 u82 82) u85 85),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),Z5004,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z5991,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6723 u70 70),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4354 u112 112),(R Z7338 u44 44),(R u65 Z446 65)⟩,⟨(R u26 Z1396 26),(R Z5183 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2542 49),(R Z6136 u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z6827 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z611,Z4597,(R Z7602 u99 99),Z611⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5461,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2806,(R (R Z6335 u46 46) u85 85),Z2806,Z2806⟩,⟨Z3635,(R Z6961 u70 70),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z757 79),(R Z4771 u84 84),(R Z7763 u46 46),(R u79 Z757 79)⟩,⟨Z1955,(R Z5737 u106 106),Z1955,Z1955⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6588 u46 46) u99 99),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3854,(R Z7079 u85 85),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R Z7128 u99 99),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4856,(R Z7804 u46 46),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5799 u106 106),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3093,(R Z6655 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R Z272 u22 22),(R Z4162 u106 106),(R Z7249 u82 82),(R Z272 u22 22)⟩,⟨Z1261,(R Z5051 u112 112),Z1261,Z1261⟩,⟨Z2347,(R Z6024 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z496,Z4458,(R Z7392 u46 46),Z496⟩,⟨Z1427,(R Z5253 u84 84),Z1427,Z1427⟩,⟨(R u49 Z2610 49),(R Z6186 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z6871,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),(R Z4656 u106 106),(R Z7650 u118 118),(R u79 Z659 79)⟩,⟨(R u36 Z1770 36),Z5599,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6455,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3686,(R (R (R Z7004 u44 44) u70 70) u99 99),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,Z7151,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z4901,(R Z7839 u46 46),(R Z964 u84 84)⟩,⟨(R Z2130 u106 106),(R Z5838 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3113,(R (R Z6684 u44 44) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z343 79),(R Z4211 u84 84),(R (R Z7270 u82 82) u118 118),(R u79 Z343 79)⟩,⟨(R u26 Z1308 26),Z5091,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6064 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6775 u46 46),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4518,(R (R Z7448 u44 44) u85 85),(R u79 Z550 79)⟩,⟨(R Z1499 u85 85),(R Z5280 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2665,(R (R Z6220 u46 46) u82 82),Z2665,Z2665⟩,⟨Z3519,(R Z6891 u70 70),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z713 94),(R Z4710 u112 112),(R (R Z7678 u44 44) u46 46),(R u94 Z713 94)⟩,⟨Z1892,Z5654,Z1892,Z1892⟩,⟨(R u49 Z2929 49),(R Z6535 u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3739,(R (R (R Z7032 u46 46) u70 70) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4040,(R Z7176 u82 82),Z141⟩,⟨(R Z992 u24 24),(R Z4935 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2218,(R Z5938 u46 46),Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z6707,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4252 u84 84),(R Z7299 u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1375,Z5145,Z1375,Z1375⟩,⟨(R u113 Z2529 113),Z6106,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z6813 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z599,(R Z4540 u112 112),(R Z7588 u99 99),Z599⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5308 u84 84) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z6284,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z744 79),(R Z4744 u106 106),(R Z7740 u99 99),(R u79 Z744 79)⟩,⟨Z1920,Z5724,Z1920,Z1920⟩,⟨Z2977,Z6566,Z2977,Z2977⟩,⟨Z3795,(R Z7052 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4108 u112 112),(R (R Z7218 u82 82) u99 99),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5009,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2318 u46 46),Z5998,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3215,(R (R Z6729 u70 70) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z452 65),Z4364,Z7342,(R u65 Z452 65)⟩,⟨Z1400,(R Z5209 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R Z6150 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z6843 u44 44),Z3393,Z3393⟩⟩,⟨⟨Z615,(R Z4606 u112 112),Z7620,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5482,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6348 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z6970 u70 70),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4777 u84 84) u106 106),Z7767,(R u15 Z761 15)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨(R u63 Z3024 63),(R (R Z6596 u99 99) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,Z7097,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33497 ok33497)
