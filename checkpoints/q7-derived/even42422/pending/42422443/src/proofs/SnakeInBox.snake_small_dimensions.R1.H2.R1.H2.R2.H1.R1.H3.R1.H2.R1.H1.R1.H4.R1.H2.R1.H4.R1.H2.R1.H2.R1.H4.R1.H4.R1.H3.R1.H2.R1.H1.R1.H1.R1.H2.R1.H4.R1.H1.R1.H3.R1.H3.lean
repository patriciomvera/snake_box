import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s33782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 1098969576329019430) (lf 57349)) (node (lf 1876101) (lf 981890277923356696) (lf 1876101) (lf 1876101)) (node (lf 16174948497) (lf 9150512907644345892928) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 1098976173398679602) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731907719) (lf 3375485) (lf 114356457701424) (lf 9731907719)) (node (lf 1466419) (lf 10469769244) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 1080981565830070358) (lf 5839151127) (lf 5839151127)) (node (lf 8389615723) (lf 122609505992784) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 7084306408210998558736) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719529) (lf 11677368366) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510666338460) (lf 122607894986764) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034753) (lf 882780300735184904) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1116971880478933008) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 14630469684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 990896932522786854) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326247) (lf 945837291111579668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3178845) (lf 107759119401002) (lf 1597575)) (node (lf 1035927981128999046) (lf 1117005965339246616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361377491) (lf 119860592590926) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 891820484734795844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944059559941) (lf 3489947672) (lf 8117504239017405317170) (lf 15944059559941)) (node (lf 1089973376620322962) (lf 9298239962830412316700) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510256153) (lf 105012487356424) (lf 6510256153) (lf 6510256153)) (node (lf 68727732084845) (lf 1099000919389798492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190542357) (lf 8855220860888101011472) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856947) (lf 9297996778346138517550) (lf 16845856947) (lf 16845856947)) (node (lf 942181) (lf 7248535564) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 91266444738572) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 92362466721816) (lf 121506840682645) (lf 121506840682645)) (node (lf 13960249480) (lf 102266795671606) (lf 13960249480) (lf 13960249480)) (node (lf 68727060930661) (lf 107756703440938) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375413) (lf 936830093333495828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1098976173398310960) (lf 13221666949)) (node (lf 12416524425) (lf 138546787385368) (lf 12416524425) (lf 12416524425)) (node (lf 51132995624981) (lf 14630518874) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098986069003329604) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 16644595832) (lf 101162318364728) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1080956277062271016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 882780300131205128) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 7231790284410349322248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1677910023) (lf 8855256889685120040976) (lf 1677910023) (lf 1677910023)) (node (lf 1564855) (lf 927837187193028654) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 891817739512496148) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1098976173398310924) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 95663954444312) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 981884780768084022) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 105015708942384) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 828753594659766310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 1098986069003108400) (lf 11208351879)) (node (lf 130854635823270) (lf 10469408796) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330785941) (lf 1135020364117311566) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122665) (lf 936859779543466058) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82209907429036952849072140) (lf 981863889643962384) (lf 114356457898064) (lf 82209907429036952849072140)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 122604674187272) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 801715503818473480) (lf 2056439) (lf 2056439))) (node (node (lf 1677893641) (lf 119856431841296) (lf 1677893641) (lf 1677893641)) (node (lf 1663171) (lf 9298276001523035996206) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1099000914557960212) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7231871355800711905300) (lf 3375389) (lf 3375389))) (node (node (lf 2214797329) (lf 12214255640) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297862) (lf 954865382027067450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184944) (lf 7248535600) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3211591) (lf 828753598149492774) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3195219) (lf 108856349163562) (lf 548869)) (node (lf 56628003282983) (lf 1135012667535654936) (lf 56628003282983) (lf 56628003282983)) (node (lf 63228026216531) (lf 9150539929242110165056) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 891817741928415288) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342520453) (lf 3473789) (lf 115455969345584) (lf 11342520453)) (node (lf 63225878470707) (lf 927827291588378652) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 1080983764853325914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332411) (lf 115461539561554) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 756683908678221840) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897448) (lf 1080959575597154350) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826911) (lf 108858027065356) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 990866692060708872) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 756690501989793816) (lf 1286173) (lf 1286173)) (node (lf 15503909063) (lf 16912449588) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 122606687420454) (lf 7449976939) (lf 7449976939)) (node (lf 3260715) (lf 1098959680723877908) (lf 3260715) (lf 3260715)))) (node (node (node (lf 873778601320824964) (lf 3375457) (lf 115455700910122) (lf 873778601320824964)) (node (lf 26940786663433) (lf 1080980466318344216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 138552290541646) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 936856487451033668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094170578948) (lf 92362466721827) (lf 1098976173398786098) (lf 1206980094170578948)) (node (lf 64325255864341) (lf 7600842277067709333544) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054145634328) (lf 1004384089891045384) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329366109) (lf 134148204068959) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840614172431630340) (lf 837748699420852240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2072763) (lf 864786792409727022) (lf 2072763) (lf 2072763)) (node (lf 843811) (lf 134155384815628) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 6979665932) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 963862685005709336) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 8855301946572114755638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 122608834625578) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359031) (lf 990873288862040084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 936849882931986480) (lf 1543577607)) (node (lf 10994736881380318601250) (lf 6420223628153316507676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820741) (lf 16107044960) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 936857580520210502) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 1117024657037197347) (lf 936856481880997956) (lf 13892706439)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1004413776705437704) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 666607518889443336) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 837748701971038224) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 8855392014166615818286) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 936830092729516052) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1098979471933243404) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 100059182432280) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929432590) (lf 9150666024534118629430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 122608700391472) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 936839987327270950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 990900775847247920) (lf 13356032135)) (node (lf 26941189333009) (lf 819740900531290140) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206597) (lf 8855401042256591503444) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658034793) (lf 111057654505546) (lf 8658034793) (lf 8658034793))) (node (node (lf 87970662170760) (lf 1134986279256260624) (lf 9003002015344788996178) (lf 87970662170760)) (node (lf 66524279136297) (lf 8855392010868080934952) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 81370235961356) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 909801896485978120) (lf 2023647) (lf 2023647))) (node (node (lf 84626873552489231146975240) (lf 138548129792016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1459212463387459588) (lf 1080963973643681844) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 122606686961702) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 9002758786880050085908) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 864793387331960856) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 9150566947541339553850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843694) (lf 134155384815664) (lf 17181843694) (lf 17181843694)) (node (lf 3342663) (lf 882796793409601574) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 120952453464106) (lf 155659)) (node (lf 100617059377319) (lf 14630469656) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 1080969471202164800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1004418177973239864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812045835) (lf 3383707) (lf 1098999263142838320) (lf 1812045835)) (node (lf 102816619585683) (lf 8855392004271011168284) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1135043453861691488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 122609640243282) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 6715398548333900709904) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261800) (lf 819750796135940142) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 115455096930316) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 828743699054886924) (lf 17249018049) (lf 17249018049))) (node (node (lf 10477894764999764770828) (lf 10469212184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14027382981) (lf 981902372551442484) (lf 14027382981) (lf 14027382981)) (node (lf 7449960523) (lf 122606687453222) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 828743702276407316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 134148204101674) (lf 4630585349)) (node (lf 57727112241161) (lf 1080981565829988376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 131955623329876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 990899676537126980) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 1080959575597105187) (lf 9002902921859335503928) (lf 5301739535)) (node (lf 1387172460663054356) (lf 783718700582027304) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1794139) (lf 122604673646600) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553884) (lf 747672307484426248) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85771907383428) (lf 79171280076816) (lf 85771907383428) (lf 85771907383428)) (node (lf 2072733) (lf 113261375242286) (lf 2072733) (lf 2072733)) (node (lf 106994141370981130044981282) (lf 81370236190740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 107756703318028) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 95661001654296) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 119858981978166) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 122610311200810) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 1098959680724336660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 101162317971504) (lf 4764852231)) (node (lf 1433647) (lf 7822176177757792567324) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 138554572243056) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 783705503086870544) (lf 990899677141106756) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 990866691188293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 6789149491433807593480) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 7822284257551779889168) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 9150548926545760272430) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 1004418175557320724) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 111057922768908) (lf 3195157) (lf 3195157))) (node (node (lf 1564815) (lf 116553870114840) (lf 1564815) (lf 1564815)) (node (lf 114912858300559) (lf 8855301948771138011194) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 122609505796144) (lf 62129856913457) (lf 62129856913457)) (node (lf 3547567) (lf 91266713255974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 936859778536783920) (lf 13745036271621)) (node (lf 62125695688721) (lf 105563585773596) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364932) (lf 1080980466318442580) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283577) (lf 1098989367538212938) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 936836693155233928) (lf 85771570872336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638497305) (lf 9150548923247225389096) (lf 31339638497305) (lf 31339638497305)) (node (lf 105181121531399715726983196) (lf 12818137100) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1827007) (lf 74773770403848) (lf 1827007) (lf 1827007))) (node (node (lf 3959660571) (lf 8855391997673941401616) (lf 3959660571) (lf 3959660571)) (node (lf 15369674949) (lf 102261024309300) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 1004403883113906214) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 81371108556820) (lf 3440927) (lf 3440927))) (node (node (lf 12953329809) (lf 981886979388424216) (lf 12953329809) (lf 12953329809)) (node (lf 62127843434513) (lf 113262583201856) (lf 62127843434513) (lf 62127843434513)) (node (lf 17181843664) (lf 1004410480989077554) (lf 17181843664) (lf 17181843664)) (node (lf 3293515) (lf 936839988938145830) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 828760191729549354) (lf 1204357)) (node (lf 127005875364007) (lf 16912449560) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 9298239982621621616704) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 122607895412792) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624270987) (lf 3506559) (lf 828760194950823986) (lf 13624270987)) (node (lf 102266796662930) (lf 981870487116922908) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120967255) (lf 122606687084582) (lf 8120967255) (lf 8120967255)) (node (lf 16846250171) (lf 122610311299164) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 7822203192758487072784) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104751532957909034) (lf 102266258800686) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321745) (lf 12818645004) (lf 6510321745) (lf 6510321745)) (node (lf 3187075) (lf 1098959680723648524) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 1080949679992307736) (lf 10537361557) (lf 10537361557)) (node (lf 13960265924) (lf 119853210615860) (lf 13960265924) (lf 13960265924)) (node (lf 16040943819) (lf 14965669930) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 8117450179329202356244) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 936846584397054000) (lf 10000343173)) (node (lf 57728185999369) (lf 1117012562409111576) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433491) (lf 14362083414) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982748884) (lf 122608700686404) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301985295) (lf 14227767331) (lf 945857084065988664) (lf 5301985295)) (node (lf 65424633258023) (lf 819747494782468136) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1004400582565707784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 74774038544392) (lf 16980599005) (lf 16980599005))) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516151) (lf 11677728814) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 120952453464076) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 11677319192) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 138550679928886) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 14966161450) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 91266444771366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 945863679390810160) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 95667980976156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045589) (lf 963883576398102606) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 108858899685446) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175837705) (lf 864770297587499024) (lf 1098986069003403332) (lf 26939175837705)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 122604674154504) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 9002758780282980319240) (lf 2105591) (lf 2105591))) (node (node (lf 1677910037) (lf 9150449830861283524624) (lf 1677910037) (lf 1677910037)) (node (lf 614467) (lf 1116988373153349678) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 122605479460884) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 120953527566348) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 136347495333912) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 131953878499386) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 6979838000) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260741) (lf 9002812839971183280166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 1098989367538040880) (lf 9740061028098481635332)) (node (lf 62126769446929) (lf 113260167282716) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 9298239993616737894484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 990906273606893648) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3422724115) (lf 8855139796094808195088) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 97862910623756) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 7674674271766769500168) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 8855401004873196158992) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 1116998268757737524) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 1004411579695415334) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 882786895388868628) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 12885426200) (lf 417827) (lf 417827)) (node (lf 1513271052884099088) (lf 12885688384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896979) (lf 105015306682418) (lf 7986896979) (lf 7986896979)) (node (lf 3539279) (lf 9002956955159259398182) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 97859890708522) (lf 90117)) (node (lf 15302197380) (lf 105559559241752) (lf 15302197380) (lf 15302197380)) (node (lf 131955422773392) (lf 7896161332227578953792) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 1099000916571226162) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520455) (lf 3391869) (lf 1098992666072973360) (lf 11342520455)) (node (lf 32439284441139) (lf 131951865233436) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 1117010363385905238) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615707) (lf 114356457824336) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 954858784151732270) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135028616763703452) (lf 107764957872140) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969249) (lf 891787500258377736) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 1134986279256850448) (lf 12550627467) (lf 12550627467)) (node (lf 14430101703) (lf 786484) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044840) (lf 1004423674323501094) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162411) (lf 990873288056373268) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3244381) (lf 107759387836458) (lf 1204363)) (node (lf 1035927981531652230) (lf 963886874261880856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 13825212494) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 1004411581708681284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887580933094851559428) (lf 4496719896) (lf 936846586007912498) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 783718697629237288) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868889) (lf 74773166129160) (lf 8120868889) (lf 8120868889)) (node (lf 68727732019293) (lf 12818677864) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 46732801155093) (lf 9150368766067990708240) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 105564793733166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 14966161420) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 91266713174028) (lf 3285391) (lf 3285391))) (node (node (lf 14832378013) (lf 864783491727163416) (lf 14832378013) (lf 14832378013)) (node (lf 1663051) (lf 837769592691966006) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 107764957872170) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391797) (lf 936830093601931284) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3178857) (lf 882806686598234160) (lf 1613957)) (node (lf 101166412513416) (lf 1117024657037197336) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 131956025983066) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 1099000917779185732) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222795) (lf 1080980466318344227) (lf 1098979471933636664) (lf 11745222795)) (node (lf 101717107957927) (lf 1134999473396023336) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1004410478170505224) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 7748299118475156291592) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 9150404794865009737744) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 9150512897748741242926) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 936849882931986444) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 1080959575597105176) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 1080963973644025910) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 101161445556272) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 882796790993518630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 909835981346619440) (lf 13355835527)) (node (lf 130854635823246) (lf 85768349843484) (lf 130854635823246) (lf 130854635823246)) (node (lf 134704470319301) (lf 9150666037728258162766) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131113) (lf 1004417079669555274) (lf 8121131113) (lf 8121131113))) (node (node (lf 82209907429036952849072136) (lf 79171279847440) (lf 1098992666073170000) (lf 82209907429036952849072136)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 1098953083654496264) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 828737101985349640) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 9664462864) (lf 3825410069) (lf 3825410069)) (node (lf 1728707) (lf 864791188308672564) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 105014500868134) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 7674593213570546450452) (lf 3391773) (lf 3391773))) (node (node (lf 4362346521) (lf 100062001020952) (lf 4362346521) (lf 4362346521)) (node (lf 8191291231262545068174) (lf 9150539925943575281722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 14966161456) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3227975) (lf 9002839861568947552294) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3227987) (lf 111055640854570) (lf 90119)) (node (lf 88859811120685952419553314) (lf 13825064984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618214931) (lf 963875879816708160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1004411580903374904) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342585993) (lf 3506557) (lf 1098993765584617520) (lf 11342585993)) (node (lf 63225878437907) (lf 8855364982673246896156) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 1117012562409160794) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 115455701016658) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 8855193839290336739344) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 1135002771930906670) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794719) (lf 122608834625548) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 74774039298056) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 783712100156669976) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036103) (lf 113256140750900) (lf 14430036103) (lf 14430036103)) (node (lf 8255283307) (lf 91266713378854) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 7231952420594004721684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3408225) (lf 115455969345578) (lf 1089541)) (node (lf 57727649128487) (lf 1117009263874179096) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043744303020015894674) (lf 117661971955796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 936856481008582724) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 92363473453096) (lf 7748515317645549535288) (lf 1171471)) (node (lf 1387139475112869908) (lf 7822203205952626606120) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1549304248285167640) (lf 860278797419986952) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852675792889672658419804) (lf 134148204101727) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371454885892) (lf 864770297587728400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980074653) (lf 8855301942174068244526) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 860278798225293332) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7248101388) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 92365419511832) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 9150449851752004452406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 122609103093802) (lf 1957999) (lf 1957999)) (node (lf 3408183) (lf 990873289130475540) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 945857082320945200) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 756690502795198492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499029) (lf 16643981408) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 945864779774967878) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 1135043453861691459) (lf 8117513256112264724548) (lf 13892968591)) (node (lf 135802102669479) (lf 105564391079976) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 936823495659749384) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 9002677715489687502856) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 8855274904083629555728) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705503264) (lf 9150539919346505515054) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852597349) (lf 1004417076045676564) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 936856480001851404) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 102258474123288) (lf 1237135) (lf 1237135)) (node (lf 100949364644899552838074382) (lf 9298239977124063477814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 122608834625584) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 945847186716229670) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3178869) (lf 108858631045168) (lf 1122313)) (node (lf 62125695688745) (lf 8855256896282189807644) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 122609103339594) (lf 8121032761) (lf 8121032761))) (node (node (lf 936836693155233928) (lf 6420169578360718196752) (lf 1098993765584797778) (lf 936836693155233928)) (node (lf 66524279136281) (lf 9150539916047970631720) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 122605478772748) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 936823494652854280) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 8855364976076177129488) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 1116992771199516724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 860285396503117862) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 81367082024980) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 12482723864) (lf 6510092321) (lf 6510092321)) (node (lf 1712209) (lf 1080966172667281466) (lf 1712209) (lf 1712209)) (node (lf 16175186128) (lf 828760194346844210) (lf 16175186128) (lf 16175186128)) (node (lf 3162443) (lf 882796793678037030) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 6979715114) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 786456) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 1116998268757999680) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 101162049855544) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 3408255) (lf 7248609328) (lf 2885787659)) (node (lf 133603213631667) (lf 9150539909450900865052) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510272597) (lf 9298276037806919712880) (lf 6510272597) (lf 6510272597)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 6862972500923845558288) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 8855256906177794457646) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 122609640030220) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 936830091722391564) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164982626875818004) (lf 963856087935844376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277897) (lf 117654187327540) (lf 13356277897) (lf 13356277897)) (node (lf 8255266891) (lf 1098983323579875366) (lf 8255266891) (lf 8255266891)) (node (lf 3506479) (lf 828743702544842772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 828760191729549360) (lf 1409392645)) (node (lf 31339370061833) (lf 1117010363385823256) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 136353669906516) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 1004423676336767044) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3154239499) (lf 1080959575597277230) (lf 936849884542795832) (lf 3154239499)) (node (lf 1499191) (lf 8855220874082240544808) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 105012487651336) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824900700) (lf 74770012012552) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 954848892909928580) (lf 1080943082922737680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551351525532) (lf 116559910174766) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892581) (lf 122605479002132) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 108856349163532) (lf 3260681) (lf 3260681))) (node (node (lf 778263) (lf 819750793317302296) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 12214599734) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960495) (lf 12818645034) (lf 7449960495) (lf 7449960495)) (node (lf 3178809) (lf 1098959680724369428) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 1098979471933243440) (lf 2617434119)) (node (lf 26941189349415) (lf 8855193845887406506012) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433429) (lf 138555109113976) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 108864469794886) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 79168327057424) (lf 990899677409542212) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 9150449844055423057960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1004423672310235144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 7231871349203642138632) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 7896071233846752313360) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 9298122879135705120814) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 990873288258060308) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 114356189265932) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 117653515960344) (lf 1826959) (lf 1826959)) (node (lf 131405666967751) (lf 116560715481146) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186217) (lf 122609640030256) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 1098969576328527910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 990902974870536240) (lf 22541666230281)) (node (lf 35737416572945) (lf 864776896805077020) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 1117009263874277460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477940) (lf 1099000918181838922) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 114359947894920) (lf 7600761199080276983824) (lf 114359947894920) (lf 114359947894920)) (node (lf 66524279119913) (lf 1080956277062631464) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492374438441861148) (lf 14965620748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445859000902036996286) (lf 74774038839304) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 9150539902853831098384) (lf 6107144219) (lf 6107144219)) (node (lf 14295801989) (lf 12885426228) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 882810541465698342) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473695) (lf 1098959680723828756) (lf 3473695) (lf 3473695))) (node (node (lf 105563922071696) (lf 102261024309272) (lf 105563922071696) (lf 105563922071696)) (node (lf 62128917192721) (lf 116561118134336) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 936839989206581286) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1098976173398310954) (lf 1597573)) (node (lf 819750800968704134) (lf 954876376337989656) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361361107) (lf 9298276011418640646208) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 1098979471933562936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624369291) (lf 3539327) (lf 828760195219259442) (lf 13624369291)) (node (lf 133053390700723) (lf 1080949679992864796) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510272537) (lf 122608834625599) (lf 6510272537) (lf 6510272537)) (node (lf 16846119099) (lf 120953527591004) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004465171) (lf 7895990169053459496976) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 837765194645454894) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838161) (lf 6980100108) (lf 8657838161) (lf 8657838161)) (node (lf 3195139) (lf 91262686642188) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 1116978477548142616) (lf 121506572230805) (lf 121506572230805)) (node (lf 114362498449544) (lf 1080983764853276724) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846250187) (lf 105015306240042) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 882786897804951572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122437) (lf 3228003) (lf 990889780730806320) (lf 1122437)) (node (lf 12416524455) (lf 1135026961187029016) (lf 12416524455) (lf 12416524455)) (node (lf 5704933397) (lf 131955757547606) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 107764958199876) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 14227767363) (lf 9002956965054864048184) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 864783491727261736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 860288693024784392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249050869) (lf 6124985639985762959368) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558702747780) (lf 7822239221555506102288) (lf 116558702747780) (lf 116558702747780)) (node (lf 516143) (lf 131953073193006) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 828743701672427540) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 6979715084) (lf 3195149) (lf 3195149))) (node (node (lf 1319063) (lf 927837185984806936) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 927841585239539766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 134155384815658) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 91266713206822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 990899676335603760) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 783712103512260636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 9150548944137946316878) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 122608834936902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361882121) (lf 9663873040) (lf 1098986069003436100) (lf 44531361882121)) (node (lf 35737953558581) (lf 119858042454056) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 74774038962184) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 74770012258312) (lf 2105583) (lf 2105583))) (node (node (lf 1677910025) (lf 113259361976336) (lf 1677910025) (lf 1677910025)) (node (lf 680003) (lf 1135002771931267118) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 7248609292) (lf 3408153) (lf 3408153))) (node (node (lf 2214830097) (lf 138546787024920) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 136351925076026) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084153393) (lf 12818645040) (lf 70926084153393) (lf 70926084153393)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421958) (lf 3539321) (lf 945870276460675120) (lf 9740061028098951421958)) (node (lf 11216124835161333678120) (lf 116558702215196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098999269653250196) (lf 9298276022413756923988) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200477880) (lf 1004423677142073424) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570207763) (lf 9150287701274697891856) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 819750793317351470) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 122607492284428) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 828737105206640648) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 9150548910053085855760) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 13825065012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 1004413778718703654) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 891794094777827348) (lf 3211559) (lf 3211559))) (node (node (lf 1384581) (lf 927847081589604376) (lf 1384581) (lf 1384581)) (node (lf 1513271053890756624) (lf 131954281152576) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896947) (lf 122607492726834) (lf 7986896947) (lf 7986896947)) (node (lf 3178833) (lf 990883184735125542) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 101158828245034) (lf 155653)) (node (lf 1368103) (lf 1080969471201902616) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 954868680561950784) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 882806688410271800) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454789) (lf 3416479) (lf 990907372917112880) (lf 92918464454789)) (node (lf 30240126951443) (lf 136349911810076) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 1135024762163822678) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 990907373118521426) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 7822176171160722800656) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 963865983540690990) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944732) (lf 107758515421196) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 936823496532164616) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 9150666003643397701648) (lf 14698111115) (lf 14698111115)) (node (lf 15503843527) (lf 16107044916) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028456) (lf 105014501376038) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195179) (lf 81370840170516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3277149) (lf 111057654333482) (lf 1597579)) (node (lf 1384489) (lf 981901273039798296) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 131955220676686) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 909834883244310596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887580933094851559428) (lf 1597464) (lf 97863783481394) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 7084333443002902364200) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967193) (lf 122604673400840) (lf 8120967193) (lf 8120967193)) (node (lf 70926889558125) (lf 7248609375) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46732801187861) (lf 9297942718657935556624) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581243) (lf 7822284274044454305838) (lf 1581243) (lf 1581243)) (node (lf 942183) (lf 134153237331980) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 3221569548) (lf 3293443) (lf 3293443))) (node (node (lf 14832345237) (lf 11274616856) (lf 14832345237) (lf 14832345237)) (node (lf 58829979639883) (lf 8855274924974350483510) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 107758515421226) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 8117513229723985657876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3211625) (lf 891813885987192880) (lf 1105927)) (node (lf 58827831894059) (lf 1135039055815114776) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 136354072559706) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 909835982755938374) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 1117009263874179107) (lf 1098979471933669432) (lf 13892706443)) (node (lf 101717107957911) (lf 100066832859176) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 891787499385962504) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 8117233999950018412552) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 102264245534736) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 7896161322331974303790) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016514) (lf 1004411578487455764) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375377) (lf 101162049536012) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 1116988373152940056) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 1116992771199860790) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 107764957872176) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 891803990382477350) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 936857579513495600) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1080949679992504348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 8043744303011894837332) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 1004418179181199434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059465) (lf 1080943082922508304) (lf 1098992666073202768) (lf 114908697059465)) (node (lf 66524816023607) (lf 7896161319033439420456) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 1099000913752653832) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 882780298319101960) (lf 2056415) (lf 2056415))) (node (node (lf 2214797321) (lf 131951059927056) (lf 2214797321) (lf 2214797321)) (node (lf 1613893) (lf 12214255668) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 122606686912550) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 747678908983590932) (lf 3440925) (lf 3440925))) (node (node (lf 6509830169) (lf 1080963973643681816) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297806) (lf 963872581281824826) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 134148203733040) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260743) (lf 7674728331454972461094) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 114354578391082) (lf 155655)) (node (lf 88859811084653856798556166) (lf 14227767320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 8855401031261475225664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 936849883938816056) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 3539325) (lf 120953259130928) (lf 756683911430455428)) (node (lf 92487031301390908245950482) (lf 8043735265026314502172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 1117024657037197408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 122609640210514) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 9150341744470226436112) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 7084369475098456277038) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 111057050353676) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 1098953083654569992) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143888187405) (lf 85765396856856) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 116554675683380) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 105014501408806) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 7748461254658811691028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3440993) (lf 120953527566378) (lf 872488965)) (node (lf 31338833174537) (lf 1135023662652096536) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 119860995244116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 945863680263340100) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 95661001654307) (lf 882806689014251576) (lf 1140973575)) (node (lf 1387172460663054386) (lf 7895990182247599030312) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1549304248956272664) (lf 1004393985495842824) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 14020102025499227619436) (lf 134155384815724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 117108525670547) (lf 9664102416) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581213) (lf 9150449847353957941294) (lf 1581213) (lf 1581213)) (node (lf 876611) (lf 1004393986301149204) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 97859890708492) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 116560447045686) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 114355585286186) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 9003001981259928535060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 990893079265738800) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 7084306414808068325404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820693) (lf 16912449632) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 1004418178912763974) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 945863680867319876) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 945830694914506760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 747672307753074696) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 9150422809263519252496) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268019740704) (lf 963865984212058158) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 945860935041040404) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 107759119400972) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 105557411659800) (lf 1564823) (lf 1564823)) (node (lf 114912858300615) (lf 9298276005921082507318) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 122609103093808) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 990883183661023270) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 108858899480624) (lf 13745036271623)) (node (lf 35737416622097) (lf 102265050841116) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206549) (lf 981901273442500692) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 111057922941002) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114358941237384) (lf 702640710196887568) (lf 120953527664732) (lf 114358941237384)) (node (lf 35737953542169) (lf 9298113868637915480104) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492374438441861204) (lf 105014500835340) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 945830694041813000) (lf 1958111) (lf 1958111))) (node (node (lf 1946378259) (lf 9150512881256066826256) (lf 1946378259) (lf 1946378259)) (node (lf 11953940565910645915652) (lf 1135007169977434164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1004400584578973734) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 828743699055067156) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 927843783054671896) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192783) (lf 1135009369001033786) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 1004403883919212594) (lf 140753663541456) (lf 140753663541456)) (node (lf 3244363) (lf 9002893904764476096550) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 7248150570) (lf 1106053)) (node (lf 127005338443943) (lf 16107044888) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 1135012667535917120) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 122607895380024) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033271307) (lf 3441023) (lf 134148204068912) (lf 5033271307)) (node (lf 133602945163411) (lf 9298113862040845713436) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885333) (lf 122604673818632) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 7084333429808762830864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 9150404811357684154414) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 120952655151116) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281792) (lf 990873288056143884) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10478164982626875817996) (lf 981870486713761816) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14027382921) (lf 1080981565829988404) (lf 14027382921) (lf 14027382921)) (node (lf 8255266859) (lf 1098969576328912934) (lf 8255266859) (lf 8255266859)) (node (lf 3522863) (lf 9002839851673342902292) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 882803388063301680) (lf 4630618117)) (node (lf 57728186064937) (lf 1135024762163740696) (lf 57728186064937) (lf 57728186064937)) (node (lf 6241820755) (lf 138552693194836) (lf 6241820755) (lf 6241820755)) (node (lf 1117027414004498644) (lf 107764958167108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301723147) (lf 12885426211) (lf 936849884811231288) (lf 5301723147)) (node (lf 31339772796967) (lf 9150368779262130241576) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 122604673695752) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 828737101985054728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 116558702747794) (lf 1134986279256490000) (lf 116558702747794) (lf 116558702747794)) (node (lf 532543) (lf 117659421818926) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 860285395295158292) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 114354578391052) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 837765192095219736) (lf 778255) (lf 778255)) (node (lf 129207314768011) (lf 131953610063926) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927727) (lf 14966128682) (lf 7449927727) (lf 7449927727)) (node (lf 3277113) (lf 91262686674982) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 891820483057057840) (lf 4764917767)) (node (lf 25841409253391) (lf 783712100559470620) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 954876377143345230) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 108858631249990) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 819734300642705424) (lf 9003002007648207601732) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 113260972589096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 105012488110088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 747672311913824264) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 864770299735310352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 981880382721572910) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1004423673115541524) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 114356457701388) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 6442876952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858267791) (lf 117660227125306) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 120952655151152) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195205) (lf 6789203551122010554406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 111057654333488) (lf 9739988966106397196292)) (node (lf 62126769446953) (lf 8855301932278463594524) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 1135023662652194900) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 945870277333106768) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 7822122127965194256400) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 1116985074618466344) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441811996) (lf 12818186252) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067577) (lf 1098953083654111240) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 9298113855443775946768) (lf 3959644179) (lf 3959644179)) (node (lf 1026937276495052932) (lf 105559559241780) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 882796792805621798) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 801722100888240148) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1080966172666970136) (lf 319523) (lf 319523)) (node (lf 1513271053890756686) (lf 117660629778496) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 1004413779524010034) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 9002947947960004640806) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 101162049536042) (lf 1138823)) (node (lf 1035927981531660455) (lf 113256140750872) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410819158163) (lf 116562057658446) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 1099000916973879352) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 111061010333835) (lf 702640711203520528) (lf 9002839868166017318962) (lf 111061010333835)) (node (lf 133053122240658) (lf 1134992876326617116) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120885273) (lf 14966128703) (lf 8120885273) (lf 8120885273)) (node (lf 9298289549712696230074) (lf 122610311331932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 8043564121643404345360) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957843482) (lf 8855274920576303972398) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095471648) (lf 14966128652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 828753594659684364) (lf 3219847) (lf 3219847))) (node (node (lf 14832345243) (lf 1134992876326060056) (lf 14832345243) (lf 14832345243)) (node (lf 13289160840) (lf 131948912312372) (lf 13289160840) (lf 13289160840)) (node (lf 137454927306954) (lf 105015708942378) (lf 137454927306954) (lf 137454927306954)) (node (lf 3277107) (lf 9002893894868871446548) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 97863514603568) (lf 13221568645)) (node (lf 11342766217) (lf 131948912312344) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 136353804124246) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147507) (lf 107759388057668) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 14362894422) (lf 990893080071340088) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 11274715176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1004403881100640264) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 666607514862911496) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237015) (lf 7896026197850478526480) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 136351119769646) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 882786897200971796) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 7248150540) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 954858784151683096) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 954863183003811894) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 122607492284464) (lf 16175194319) (lf 16175194319)) (node (lf 3440955) (lf 1098969576328478758) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 107759119401008) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 8855220867485170778140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 981897974907617358) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398541) (lf 954842291477086224) (lf 1098987168515063878) (lf 44533509398541)) (node (lf 31339772813337) (lf 11275075624) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 105012488142856) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 74773770354696) (lf 2105567) (lf 2105567))) (node (node (lf 2214797333) (lf 116557896908816) (lf 2214797333) (lf 2214797333)) (node (lf 1614019) (lf 9150666020136072118318) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 122605479493652) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 134148204101644) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 837769590141796376) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717199) (lf 138550948364346) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 6980100144) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342661) (lf 7674674288259443916838) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098951421956) (lf 3187075) (lf 990906273405468720) (lf 9740061028098951421956)) (node (lf 11216124826914795094032) (lf 117658213859356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 981902372954128470) (lf 1761367) (lf 1761367)) (node (lf 140754200461496) (lf 114362027933776) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3422773267) (lf 6420223621556246741008) (lf 3422773267) (lf 3422773267)) (node (lf 66524279021593) (lf 837765192095268910) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 105015708942348) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 9002839845076273135624) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 981863890047156240) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 14227767348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108807751488355205487820840) (lf 1004417077253636134) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 909808493555744788) (lf 3227943) (lf 3227943))) (node (node (lf 1876137) (lf 954868679756480536) (lf 1876137) (lf 1876137)) (node (lf 16174948559) (lf 136352327729216) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 105015306715186) (lf 7718199347) (lf 7718199347)) (node (lf 3211601) (lf 91266713714726) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 107756703318058) (lf 286725)) (node (lf 30239724216359) (lf 1116998268757737496) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026200147) (lf 8855392024062220468288) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880275) (lf 1004410481391730744) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907717) (lf 3441021) (lf 115455700910128) (lf 9731907717)) (node (lf 63225878454323) (lf 138548935098396) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 1004423677276291154) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 7895963147455695224848) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184553) (lf 95663954493486) (lf 136902151184553) (lf 136902151184553)) (node (lf 138553297895580) (lf 122608700391436) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657838145) (lf 9002947931467330224136) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 9298275985030361579536) (lf 14698373275) (lf 14698373275)) (node (lf 13893165191) (lf 16643981364) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 91266445205542) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 81371108605972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3318163) (lf 114356189265962) (lf 1597587)) (node (lf 31339370061863) (lf 116554675683352) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 136353267253326) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 1004413780731969604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1206973497100812292) (lf 116553869975576) (lf 1098976173398753330) (lf 1206973497100812292)) (node (lf 64324987412501) (lf 95668786282536) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956272724) (lf 666607518017028104) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889492573) (lf 14966161512) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 83418980732527781374738436) (lf 819734300642934800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532061) (lf 7896071250339426730030) (lf 1532061) (lf 1532061)) (node (lf 843843) (lf 134148203995148) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 107756703268876) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 954855485616750616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328519692063694914) (lf 105565330604086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639371844329750628) (lf 122608700391466) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506485) (lf 9002956945263654748180) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 909828284765110320) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 1135043453861691416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158293) (lf 138553095848026) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 1117010363385823267) (lf 936856481612562500) (lf 11745222791)) (node (lf 135802102669491) (lf 9150404808059149271080) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1004411577682149384) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 666607518621007880) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 7822257235954015617040) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238511067168) (lf 954858784957300782) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1876069) (lf 1004413777510744084) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 101162317971468) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 1135002771930857496) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929465358) (lf 1135007169977778230) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 107758515421232) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 909818389160394790) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 945864778902454320) (lf 13355901063)) (node (lf 35737416622121) (lf 100066027552796) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319253) (lf 963886874932985940) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131065) (lf 1004423676739420234) (lf 8121131065) (lf 8121131065))) (node (node (lf 114909770817673) (lf 1116971880478343184) (lf 990907373990936658) (lf 114909770817673)) (node (lf 31339772715033) (lf 954855486422417448) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 105013292728332) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 891787497708060680) (lf 2023663) (lf 2023663))) (node (node (lf 3825410057) (lf 136349106503696) (lf 3825410057) (lf 3825410057)) (node (lf 1459221260487139394) (lf 100062001020980) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 105014500917286) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 747678909252026388) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 1116992771199516696) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125265038) (lf 9150548933142830039098) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 134148203995184) (lf 140753663541456) (lf 140753663541456)) (node (lf 3293511) (lf 7748515307749944885286) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 115454224236586) (lf 286727)) (node (lf 88859811120682653817520134) (lf 14362001432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 9150548936441364922432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 945860937456959544) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 3359103) (lf 120953527566384) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 954848889352650780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 1135039055815114848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 115455969452114) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 783705503489703952) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 100067235512366) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 114355585286156) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 81367081844748) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 864776894657298456) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1080980466318344244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 91266713640998) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8117396136133673811988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 7248609322) (lf 1409359877)) (node (lf 57728185999399) (lf 117654187327512) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206032956583854226) (lf 14227865684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 1004418178778546244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154255887) (lf 95662008336430) (lf 9002893914660080746552) (lf 3154255887)) (node (lf 11363716797751741530132) (lf 8043564134837543878696) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1549304248956256280) (lf 105012487602184) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 14020102025499227619420) (lf 666607512983797768) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 117108525670533) (lf 954842291477315600) (lf 117108525670533) (lf 117108525670533)) (node (lf 2072769) (lf 9298023799943902789678) (lf 2072769) (lf 2072769)) (node (lf 942147) (lf 122605478952980) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 101158828245004) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 1116985074618007576) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 117659958689846) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 122609640030250) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 81371109064724) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 101162049536048) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 92369446043676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7852433477) (lf 136355548954736) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 990900776048754758) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 756683904919994384) (lf 9002956971651933814852) (lf 1187857)) (node (lf 7010591510958326464662) (lf 864783493874843688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 747672308155727880) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 12953526433) (lf 8855401021365870575662) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 945837291984273428) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 107759387836428) (lf 3178773) (lf 3178773))) (node (node (lf 1826967) (lf 426008) (lf 1826967) (lf 1826967)) (node (lf 131405666967755) (lf 105565599039546) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 114355585286192) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 91266444820518) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541129293831) (lf 3228021) (lf 1098987168514752560) (lf 22541129293831)) (node (lf 62126769446959) (lf 8855274910680699322396) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 9150566961834990714964) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 122609103372362) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 114359947894926) (lf 7084252365015470014480) (lf 134148204101736) (lf 114359947894926)) (node (lf 66524816023605) (lf 963862685677174824) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839366271999406669852) (lf 122606686879756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958079) (lf 990866690986606600) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 954842292282884112) (lf 1946378251) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 12482723892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 860288695038050342) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 81370840121364) (lf 3408159) (lf 3408159))) (node (node (lf 12953329821) (lf 963872580610506776) (lf 12953329821) (lf 12953329821)) (node (lf 53331750412305) (lf 9150666026733141884986) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 882810542271004722) (lf 140753663541456) (lf 140753663541456)) (node (lf 3260747) (lf 891803992932794406) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 134148203610154) (lf 1138821)) (node (lf 127005875314855) (lf 16643981336) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605092925651) (lf 9150666030031676768320) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 105015709368376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 3473791) (lf 134148204101680) (lf 5033517067)) (node (lf 133603213598867) (lf 963856088607408156) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 122605479125012) (lf 5839167513) (lf 5839167513)) (node (lf 16846250203) (lf 120953259155548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 95667175669776) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 7084387489496965791790) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 122610311200780) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 81371108376588) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875768844) (lf 85768349646872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14027366537) (lf 1135024762163740724) (lf 14027366537) (lf 14027366537)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3211569) (lf 7748515297854340235284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 909824986230177840) (lf 4630683653)) (node (lf 57727649128457) (lf 119853210615832) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704933445) (lf 119861129461846) (lf 5704933445) (lf 5704933445)) (node (lf 1135041812513980628) (lf 107759119622212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723143) (lf 12885450816) (lf 945857083797553208) (lf 5301723143)) (node (lf 65424767508519) (lf 9297942731852075089960) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 860285394489851912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 74773770108936) (lf 16980599029) (lf 16980599029))) (node (node (lf 116558232961156) (lf 7084369458605781860368) (lf 116558232961156) (lf 116558232961156)) (node (lf 516155) (lf 119858445107246) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 801722103908155412) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 115454224236556) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 864786790262095896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 136351656640566) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 12818677802) (lf 7449731119) (lf 7449731119)) (node (lf 3309881) (lf 882796790993469478) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 936856480001851440) (lf 4765048839)) (node (lf 61026049810471) (lf 7084333436405832597532) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 9150539936938691559502) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 122608834904134) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143082815497) (lf 837748699420622864) (lf 107759388131396) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 116559507521576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 74773770788872) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 747672312182259720) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 8855301925681393827856) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 1080959575597514798) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 81370840555540) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 1098992666072973324) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 131948911951896) (lf 1318945) (lf 1318945)) (node (lf 131405666967695) (lf 12483035194) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 122610311200816) (lf 62129722695729) (lf 62129722695729)) (node (lf 3227973) (lf 7231925408891845099558) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 111057922768944) (lf 9740061023700435124228)) (node (lf 62125695639569) (lf 9150449837458353291292) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 9150666041026793046100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 1004418179583852624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 702640713149677584) (lf 1543675923) (lf 1543675923)) (node (lf 35737953443865) (lf 9150666016837537234984) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 14965669900) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 9002812823478508863496) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 963849491537641488) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1080969471201902644) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1004410480183771174) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 828743699055116308) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1116994970222805016) (lf 352291) (lf 352291)) (node (lf 1513262256791076880) (lf 119859653066816) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679219) (lf 1004418177570586674) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 945847188461338662) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 936856480001851434) (lf 1204359)) (node (lf 1035923583082487942) (lf 1080977167783411736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133604958691475) (lf 117661569302606) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434528969722038816768052) (lf 891820491177246788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15944059559947) (lf 783705504496336912) (lf 9002893911361545863218) (lf 15944059559947)) (node (lf 133053390676114) (lf 9150666010240467468316) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120967253) (lf 134155384815679) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 1098999263142862940) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 783705506442493968) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824091) (lf 9150422825756193669166) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 12818677772) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 936839987327189004) (lf 3227907) (lf 3227907))) (node (node (lf 10805813397) (lf 783718697226534936) (lf 10805813397) (lf 10805813397)) (node (lf 13960265864) (lf 138546787385396) (lf 13960265864) (lf 13960265864)) (node (lf 68727060930667) (lf 122607894986794) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 9002902902068126203924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1220741) (lf 3309923) (lf 97863783039024) (lf 1220741)) (node (lf 101716168335497) (lf 136347495694360) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045651) (lf 138552827412566) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 122608700719172) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 1597536) (lf 990893080339775544) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 954855485616848936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 882810539452432392) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 6789068426640514777096) (lf 16980549853) (lf 16980549853))) (node (node (lf 1677910035) (lf 819734303461523472) (lf 1677910035) (lf 1677910035)) (node (lf 1564859) (lf 138550143057966) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 134148203610124) (lf 3260685) (lf 3260685))) (node (node (lf 1564833) (lf 963865983540641816) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 963870382258569270) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 101159298072624) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 801731996492890150) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 107759387836464) (lf 13355786375)) (node (lf 104465350049934) (lf 9150368772665060474908) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206611) (lf 1117005965339394126) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147497) (lf 1099000917913403462) (lf 8121147497) (lf 8121147497))) (node (node (lf 44533509398537) (lf 963849490866044944) (lf 945870278205522000) (lf 44533509398537)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 74774039224328) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 74774038790152) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 117657408552976) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 9298239972726016966702) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1098959680724262932) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 747678905225494548) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 864791188308672536) (lf 6509830173) (lf 6509830173)) (node (lf 131405532684431) (lf 927843784262795322) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 7248273456) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162439) (lf 828753597881057318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 114356189265968) (lf 92918464454791)) (node (lf 11216124835161333628944) (lf 119857237147676) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5839151175) (lf 9150566962934502342742) (lf 5839151175) (lf 5839151175)) (node (lf 8389615731) (lf 114356189388880) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570256915) (lf 756683905725431824) (lf 5570256915) (lf 5570256915)) (node (lf 94300641405253634983526424) (lf 864786790262145070) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138553297944788) (lf 101161445556236) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658034785) (lf 7748515291257270468616) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1080943082923098128) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 14362001460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 1004418176765280294) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 936830091722620948) (lf 3309863) (lf 3309863))) (node (node (lf 15369314437) (lf 963875879145439256) (lf 15369314437) (lf 15369314437)) (node (lf 14027448465) (lf 138551351017536) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 122607492759602) (lf 16577896691) (lf 16577896691)) (node (lf 3244369) (lf 1098969576328986662) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p33782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb461a082d085ab0d0416a42d786820b5a214c36308510c8e19f832288630d8c218442b86c610aa248c5150921123e28a848e891b145424642cf86820b3a169c34105a518e60618638871f0d7c1c743bb86c20eea1dec361077910be1b1842e89131454244448b8a2a122a26ac51309a9134628984d0899f144c26744d38a26134a90bc35f242d47ae1b191eaa463155c8ca513b8a2a44ea8a0c341228144560209114a45f00e48f781308ebb21e43ae522d821204e2063c25f018e02fc046522b806e0db2914c12b23520db2913c53b0c611eb643c87aca44b44c414652238b7e17a2910c61f06da21ce3ed8872a43f03e4900521d8eaa21ca90dc56f0ce9486602e80690739485e0348571071d485606380c300510db61aa836ca42710e4229844f1f2d4846229844f1ec1483e0ee920d82e2064a905c447219548260c280bb03a928be0ef883503261dae3e8876a892b128c24f8495145d481e2dd85b90a8921de416887910ed48167ce843b219d43a67d690d5088a43a2901c6d90dc21b02900c355006e04a48d4836ca3ff41847c48445211547f65758a2b00e625ca8fdca8509ce312a8fcc39d07420f341c7484180760174046478d8b1e024c298824b10821f0c3c651f780860dd28fac109085d47ce8f491eca3e300e409991ef803e02328f6c05d044147ae2898515085147a62b7856b0de50a360fc828c965b09c4596442d86c6042421651618e1645828f3c363085947962b0804d0b02478e03c912790961cd641387348f1f449c3c74565815e097215cc5650bf60ae4298820f0e5621028f0c6f50c2e1aba8efc1ed01dd09961a18264a3bb15342c051db83ee024c12351d984c2475e2e385c30a890da61aa8368a3ab07dc049824ca3a70e841ce83d3071d47460b381611e21473e16f8a16a39b15341b651cb84760b4c11151c9a2421ce28e3d1c71dc6036c79751c781ba037c75a4b6b9eee058477149d993ce27645bc8b6305f62daa5bcc2e305d62de24ecc9e713b2272417289cca38b00fc09851c38dc2470636b867aa37f310c62884db18913c8611b82291e4146f676b8ef304563c2a8ddc6f70d5d46e67e1823120b946de19f86010c0a0c8a8dac03506dd46ce0fb809704990dbe2a8836ea36315442c7835503ee024c01a824d0e460dba3edc8270fb546be2ac8043040546b62ab86308eab209c3aa51ab86aa063c89e915723531f743abc7c30ead469e29c853b0d392eae2b88baaa34b04940c951a38b5e0cec13880af04b5217e441888510bd468605f80eea33f1bec1a4519d8a161c0c1f9851ca3370d542a8836aa29f024c8a7474f8bee114c07c8129051a03cc3a7519986be145c28a838e8f37025c12540f390fa1e6a076c0f3037a03b28cbc1611ef1465601f8202a32709ac13a8914a323044c21842bf86720afa8c7c72f0fa94636249918b893628328b2c33522c94626018836aa30f0d7c03180cb071d46160149109052a0b4a8c1c3f307da256a8c0c7c522ff22443c7517d905645ee4428762a2f31a3c3468544a2ef07c405f80f0a2eb16642e54353867a1c441818352a2e70cf41a9517182e612e28b7c5af04d617921f2c51701960f928b6c693083613428b5c50b03d6459428e91698f9a20c64198830a2cf07c4078516583d60d328b1c68b02ee0c6a8b0c5b90de5457e1018043007e11ea8aec60f02260a728adc0bf22b307c407451498a6245242d45157854e116c07c812aa2ab0bdc1738ba6a2a7159c02b83808e5f21fc397467d880a11c233cc67d0db219e28a8c6a90b51453e01680db014d453638c87d2a29714c48a4c84f10fa20da8a3c58d0b4d45162c785a6a2870dac89fc5a910a71f5c3c1c87510a51c8e89f87828c431c8c4388620a28319640a982d28fd71fac89fc87d0fa544f62a9803708b60dba89dc65902a612323a3c0e3110622143a3475390b61d4a3b7c1b7103a22143b751398fd621f439c51378b7a17b289ac1bd0376099437382d482771a4426841358276006409a45f1a26604c22f5c5eb0db617c2393c58d0b511c762a5872f0e6a1c74393886d1096187c2928580a267041408181d4a2631e6c43e886aa24716043bcd1230ef10f962e483e484c70d0c131512f8a2e17241f4512d90861602895c51707c91e062ab90d88e571cac3c047e7904e1f9a894c6d50bca223c893c89110b91f7e43e87ea8e331c643ef51258fbe448e43e8842a22b0d7488a512190fa1e0a406c7231019447e2b0837ea23b1604422c71d1089446e2c085250c391e76391879c8fc31c743f051198cc63cfa88bc7f10f151dee43f877aa22b1554237837484bf0d0c12f47f18e4e1fc2889c77b10fe1e12888c87d0ef11e1e43a8786a21f158c2c0510d905e1d264328748a21707b40d34151829a05440145109829e052c0145107815e09b40714bab80d208821a5c7b911222202042c335069501fe03f8085005118e636f86db04c518ce31c85370c65279e4f38bab13bf0bd416f89de9757279c5d582dd140d279e17782db05da279a882c4a1093e124c51951038bba17648605101820e181414e50ff942e43f6625849b187943ee3358167142d43e608380290a860a7a489c2791225429687c903f0bba429287cc5d90baa40f287bc06100ca0752491c26f04f2248a87ac43708923e92879c35508a20da2878c1eb0691) (ReplayFast.packedGroup 6 0x41c14c52f982a6123a97bd2350d5d4bd628783370c8e0a0c979c2bf25e31ec44494b43816202bc5a152378df248da977d21504c94bb60658264a5d7191c15f52e9803e04c2973c61b024a3eb2972c7710ff14b8e0c081d4a5c301ac07152df838a44aa96ec6850d062fa291ec0e3247a064a967c30122e61b6436d92cea5b722340ca52d98ed21efa937c1710d0a49bc0ca476389d21d8a96bc3370f721ca418d813d05020b4a96ac20504c14b4e0e284d2a5a3211441b52cd8422098412f86e725994a5694a83aca59f084413292cd83960b52965c41522754b260ba831aa48b032c92252c7814e4b163a187dca587093402592c18e4a1e2a95fc581257b21143ea52bb807247e401452b9a3f20232928c1eb24a14ade0838136a56b14d429f8634a5670e1c1f352b1a2120c3a957c38307314ab640e882aa5571da43e6417b82f205ec03f479d83da022c0744721828204fc146879d0e414a260b89288a55305e40bd8028a54f081412152a58e921dca951c85d0bc54a863a18858a53f1c2c2f4529d8ca21bca94dc5b7078d4a6630486f2a52f16dc12d52958fe21dd2949c5ff0c694a4637d8084a51f1c2c911528d89d21be428e528b905e218c3a4882922fe09dc05785af22df45bc2b2823101c54a26342831ca50f21c43e352858fee20fa941c0c123bd4a060548581108a1cea93fc0ab04c549f642288508e8b45fc3a2527ba2120b5293cc0b9079149de34d84d4a4eb4424167527389aa134c20a85068c8b1a140b8833709d21be40ef850b105220ac3dc917b10e20c7418d8193032a1ac435791510126163c2fb80f90b4e213c89080f30eee092c14686450b6a20ea938c3f304f24942927c5ad249d0a5e34a817f052e0c8a937c6b1111b1dac446526d818203c2935c05d043d48de91b851ca4d305f426952678b5a0f1a932c6830971498e0c3869b09a549861c183e2a4bf04840c9525d83ba496e3828084a4b31d2c3e65257817e098a92ac7070109494e01d8202a4a31c1c0429169a2d21472927c0b1078d493643185e490d31f3c434524b8ebe1f32924c83110cd491e2df8262a48b172413152438b6e0972920c7f3079147fe90991fea47f3b942278ef4a47b1d243b3523b901a1f6291cc683096d48de358923590e220aa910d19d221a038a904c7db0ee948168289005208646c479751f980b2016c0ea51d98e4a1dd28e6c1b7107d472e00e808ca357154c910519f8706123a8c9c0b101c54626061825ea30b10042f551718b7e09828b5c7c110694586089860f053d455e1f580eca2a31abc2a786b0a2870d848fc478d83ee1e3289ad1cb043d447e1a09184a2370d548a151078a96446a15cc1f5057143ce1a191d88e9f07e43a750f1a42648125bcc54f22a1226e19a916a9133144c90448978062473244ac68f22c1159619d856491230b745bc488584ee464a441c335233d0dbe1aa836e90ff0d548c4487d806e46aa3cdc5970f3521e6286917090eb06fc89a486586ae447a419c03722ad0d3619a834c84b70cec12d424983ee0922126c1f70499093e0fb824e849707dc125482783ce441a28ec50b0a390dee1ab837a87030d5c1c042c186720b02107c1f5041d082e0fa820a841b07d4106425d8676097212cc33b04b10eae1ac83aa857b0ce415e42bb86720aea18cc3370631091e0fb8246851f07e4147481f866a43c21a4c33506910d1e19a834686d70d541b547d1806e43ca1b3c35506cd10461ad841086fb0d5c1be437f86ae0dfa206c35b0819103e1ad840e8973143425c43c78a220f1a3b8c7d10ee11f3e3e887ce8f831f443e047b18fa21ec23cac7d10f291d363e8874c836f20cc0db476990661da23fbc8330fed1f0e419881e8e9720cc3a5475f90661d7a009c7c300251e663e187988e871f0c3a147378f861cda392c8270e49205e41388169007209c4014741904e1d02431c86510c51fd643287f48f2321943c847a590f21e92438c88511052076442881c8f7722143dd47a3910a1e8a41dc89110751ca644887289037224440d47f391221fca3dcc8910f711ea644887a890b7216c438482590b6209240ac85b10291ed642d87b4904721d441147ff90ea1ffa3f6c8750fd91cf643a873c902321fc40847fd90fe1ff23cbc87f0f2d1dde43e87768e2f21f438b480790fa201a36ac8970da9224e44d86d4911f224c36a483f91321b5241ec8950da920ee44786d48a6320f42984839907614c241bc8390a611dde41b85308eeb20fc29841b78eea06da3b9c773036d1dc63bb81b68edb1dc40db47298eda06da009c72900251c9639280128e431c84009471f8e3e004a38dc71b00251c5e38b80128ec7077c285851d105622143b181710326220c34286af105222443dc82a7063548ce020846b06e90c5e19b831686370cdc18d431d866e0c7225dc50d097512de28684b6879714441e543c98a220f221d4c35907510eb61ac83ac874f0d641d3441386b6104a87ac45121e904ee289813a908308f442051f786ba47da8fac36323e946760f4919ca2cb1c1c8b251b38b2e46ca8d0c1f1234146463079190a27b0d5489e5163866e458a8a9c35722a545b6289916c8f0315643c04261868609821f4c51707d1133628984cc86eb0d741ba43bf86c20efa1dcc36107710ede1b083b687c7145c1f143e18a2e0f821f3c51707cd)) (q (ReplayFast.packedGroup 6 0x2c8a729c23b2329382650b8891176d350636f86eb1a8244546a64d418dbe1bac8fb8d4108c635363398bd49a8335bc36f83410dd60cf46a0816113f227846a689a504763824744867b21f6394a744cd6f1a82058419e89f9068227846a689a508fe3a249d290fa9a9b0894170937d1c1135066a6847f1a8134d64a7891704de25925eac47d21fe126424e8a1285430b9c19f834106862f5469a8375002a0064111853b054134d637582e71ade07342478a0f067e1b7c1a093ab187a19cc312829a97ab1bac1738d6f039a123c50781610dd60b9c6b781cd091e283c1a08baf067e2f5436f93ab187a19cc88a8b7f050634d29d5c6eb05ce35bc0e6848f2753129461c53a7867e0d046c04d858a960a9c6c253a58dbe1bac11d867aa7470e049d0c411273f20343f24a399472383e24d8c8a9c13382423f8e0ea73b1274252897692f725ec473849b13014e669c48580a72319ec4ec521d8a2202e40db4d8d82c201e26c2c5f71a5535ce38b81610e5a01e26b7c341068635ae2b880690445359e2b0837a812f025c2cb83ac9ac702540544d2b8cc6114c30f4ced8226183c1504cab85ca0b8c094921d0c3d0b9e36f83410dd60cf41738d2b1ace358c676802d195609046b7867b13cd358e6c286ef0dbe0cf46b18d8d0bd2175c5bb4d639b0a1bbc36f8d8d0bd2175c6b5834116d24e446b74d2b9ae6358c9cc83311a554e6e5bb826d16114e666b58d6f1ace363437786df06820cf46c285e90bae2da45bb939185c6275a6b5cced1ace363417386ef03a21b7c0df8241195603a46c285e901b2175c4994d2b99da359c6c68d2b05ce1bbc0e886df037e35ac6b78241195603a46c285e901b2175c47c811f11c9358e6c6833f067a0ccc0c48d631ace33b42c793710e8621646c2938f8a92364e2eb85a69ad70cfc1a082a30552364c6b58d818c0a0a6a6b9cd8d1ae6364c2a78d8106820cfc97d8d6b05ce0cf4199869f1ac6359c676858f012616a4427885722421d0412580a704da0364655938f04820a946b7538f867a2dca6c0cd8d1ae6358c0c48d930b1e06946768d8101262de495080a89ae74e446b9938f02694dc604980a89ae736349c8843308de35cc2a8836f0fae1e0c6768d630126163c9b85397804604da9cac69f0c6d4e4e2c791d4a723358c6c6858f0e8621649c885a70a9236129c8cd670bae36129c7c18919da02a40498d62a71b0cf4186538b8ce6198c5c353898cba0c329c3c561270b01341c053838dbe1bac33d53818ac247729bfc5fd020210429bdc46726eb042409b53738dbe1bac33b5371867e0cf42d480a916c71a7c3cfc18906650b9e173834106860cf49b8936b1ad646bc6b9938105ce0d0419e8d9326ea34ac9bf803708b64dec5b185f7051a1e7c079875510d604a430f82fb26e54dee9b582a71ad54dd66c9833f06820cf497d937b1ad60a946b7830ba6f20c2a9b8d37516c62ae49b88afaa70336142a691af1ae50b9e1a0833d06120b9a9bfc33f068203d407c82991ad54dde30191f485cf4ddc19e8d6f26fe0b8417389cca6ff26841718abaa6fb0d0419e8308a6f7364c1a0833d1b0a4de45c3830b0cca35ba9bcc6df0dd619ca9bbc6df06821bac19e936b1ad64dd46c982a51ade19cc1855375a6d635ac1a0833d246234ac1519373861235ba9b8c2671acd4dbe01d936d8aae080a9b5c33f06820a6c14c85370032080a9b4c3410686017410d530f8b5e4c3a323c3370d0a20ea0a4c1490c8e0a0c16d82bf11064d9e3d487c4a6cb109424852998e1e17a2306c60d25314d8e320828305be0af29b0c6850d614d7e90a8262a5c3175c970839ca6bb02e494d4531901a14c29adc40307414d6636c86e70bd14d5e1fe85eaa6ab00ec01452f789b61a0c37c81df25ee4a329a9c04b006201e48c78368a6a3061c34d84d0a69f1c243158676a69b02ec05e8028a4b349641a6534b82e21a1418d53498cae0b5a9a3c6f909b614729a2c64702920b029a1c1f1267f0c1c99f534189d2065291ac7bb111d1ace91a86b2a67f1c448b9533d89b6311299dc151091d4ce617581430c820b0299bd3372182199c87753378cc619ac8625335893a128c633533382a612424cec4db1339044625290fe821b044408681d4a6631054244532f943213a44c8532d828605145d7532b83c61bec1768348a56703242de92b2a65325641f78c0098c70fb4613496d92da32344c283ef18c525b64b683f307e2317a4b6c98107da25b2993c5c901960f9a439c8730c394bae0a492eaa64b067c89952bfa57e0daa92ac1eb24a94c8e4b38c4b07e6313a990c1e723461c148bf87c506994a8e0b984e1234945be41d92a28ecf16bc05787610ece45fc3a4886322dd443688680e0a63f052432381b70f5e0afa98ec415091903560b8833703b603540c880d301b21d963b6875d02d103563b287610eba1ca406a8168a60f4c1c0c08298a6134c241968bfca637012c10752ed8b924bb2983d15d260e0a6a98cc55924654c265fe930912cd4c5e0c99315835605a2989c11f03b2064a984c32526114c4634186b0a61f09c42f1530d84e2297a984cc4f26122e1a3adc7bb0eb54b6696c8192a617312c2748a84a613312c1f98bdb0dee1d8c54253078c1a1342982c14b059d4c0e3fa882ea6030a0c81952ff8506458a97ec28306354bd60a492f4a5f7) (ReplayFast.packedGroup 6 0x1634393c3ad012a1c9a43cc5150a2639bc74e8e91096630dc620849b14210566a328a3b0aae21e40ac8d5902c6058470a876f19b105660ac8e571c72347401a946b0866519451d846708da3a3474c83690fa61f743ec88070e86209405484ef0022126c207487982b2395c71c8d1d006a51ac2199465031221e46ac8467238a3a340838dfb06d248ec9f1487982b228ec28a8513023e2e4424d8b9882b3395c71c8d1d006a51ac219946514760da43ee875728e63a64236845f1ab23a340b1816101f6385466c8159023e50d45c3862d0edf09049294159a8d6395c71c8d1d006a10cc0ac83690fba1d0c6b1415d831e02a20acce6b28b234746da809303ee395c71c803506aa51ac21994651476327428494731d3211b46ac815d02b203ec753836f0fa61f7438b8743012600d48d880a9014e05dc3458879015a1dbaa39cd1d1b6a024c72b8e39006a51ac21983690fba1d0c75385510b1e02a4271911aa8e3063c9b84e81a6e24b141b74e57a8d651942318e8d147611bc6ac816119b20e4c72b847f08d23a6428a83971d02146461c5443a88601daa37d46f0a2a31ac24d8c72a8df145499ac4a5266951aea378e9928ca51ac71c9471222a3562a38d46528d638e4a178e8d14761454220816119b20e4c72b839708fe3a0428c8c66a8df5194289946d8d7e13faa35d465285e3a3421b946a86ff015c2b3837ea8d730bc51d849b0a2a30aaa33c51528cd51a628a851308ba10ae21591eb003e14ec8cc5465a8ca518aa33c1111871519651d85152751518e36e85150dd219cc87f53a9893a4ea2a30c05f2331517e231942e8c4318843ec545d8a320f0c6114b819706298426e8b80a8b71194a1654599d1a515e28a85130a2e0ee41db802328ab14fc21853efa7de1f72a29c69f0c6150f635f85029a9b181414f4a3ba8a61a7c51d943d0a2613fc282843303123534234846d08be38e46ac8e8d006e1f4407d944a9443145c510545394762864a1e86bf1a99513e289851707720edc00b853506e902de1f68a14816b02d405b8716a50f216c30e4a21943a12645104d4d8dba1ba46a64a3ba89e28ea356d2870d59514628a85132855513e1988e990a26264450984dd1421513616b830c94773a6451d8a1309b6286251dc513142126564ca944d146e13a451d544d89ba138c5205411820e50424f3d17313cd4a5e05c9296987f14542898c3709b630faa25d1a9024d512640887d4a88f14544af85150a2e51141f78c1ea88b145461c54438e7a1cc2926d24d0699492638183f3233a49242f25441a58a5012a1fc73d0e3d48d6345923525fd493692687caa87b1454507543b83d61c1c34184db11064a1c35754398a2a144c2f985f51a2650de0848430a86b145409484a5286712745c9542d8a2a144ca165431820e4712a17c60323d550b6084842aa8570d8c8c85429834a140aa13c2b3051934962bf8d2500ed5096685921719dd4f862c6899d8aa24f824cac995133a265aa11c70f0cf5508695e857ea83f1534a0ec66b045e1602a0dc23725a14e769ce897aa5e7015c10645b3841a083c2d9864125e54f4e04a93d2a8331eec18d541786260a7a39fc7530e7d5056208800d0701504e9cf840ca8230c9c14f540b880a135ca05540f8cc6129aa06c6910999502e2669409896630b2a03ca0d094a30baa02c095014d02460488716a80713fc283940182fa13529ffc58d27fb17542d343ab812a16341d553fb8ac201341bf53f9858608829fbc56326354fd62b08580a7e71dec38d53f185860a729f7c75702514cce32c9332a7db0e3c02f83a0a7d748ec1b653e9897a47d29f3c7290f894f9615a8e16a7c704042fe8412a7b7487441f4d2584e2083243dc7cf10f5347e8ee884b0fb60d9a681c85b10a933c6380834c99cf1b7c1a086eb067a19cc186472b8e561f72655d3a71a4a0cfc1a08299053617cc07a93db27c60a8468f8ce71a0633c467a825308b600dc154834106860cf457d8cab15fd347e9ed8ce7067e0d0414d85f326d6347c9f18d0308b60d5415081f519fa33c4120858f1942346444b856324114f8e9f185531a054f8e19f83411b0234929f0c36d27bf214c2d353dd8be60a6a9edc33f06824bea13dc25304f54f66332861ea7af14fc14d53d58b1e2de29e9c4b307591c9e05484e30e4d4f4603b91270afd4f3e3358580a79b058c09453cb8b1e36ca9e4d3c9006200b468153c9997e00d465053c78ac215fa9e2d2a10e4d25ae2f780ef0bba03744b553c38f161d049b84d6f84e209e44db42e78c061512150c2a11ade0b9a9e0c23900621f743ea8737108a01e417591dca77f1cdc03c494b867e0d04499894b050625026b7cd6f047a4da23b6c7ad0ed904ce0d281328f1f09c4987878f0ac94ef613c8271164910a625e8428a43f116c90f53bb809a01e29dcc665170d4ede06c80769adf35bc1ce53b58a7e18c29d9c6030212119c8f353b1802a007c09b53af803e088a9d6c093014d4eae3e9836aa5a3175c2bf42a18ab20a8266ad2d10b0132ee2c7877685430b9c1a083431976086c3758d6f039a123c1508cd5274b1974704cbd5187204445074cd58dd635bc0e6848f0dbe335411f867b21fd32ee15082e700ba32ec9be8cd5847632ee66a86df06821bac19e867b197619ac7044d4181ba2592150c2e71a820a82744c27904e2))) (q (q (ReplayFast.packedGroup 6 0x175c69941479a8a025426b81590a26145c33e81890b2e34fc2a68035028e10cc27e836d1882308462387d30fba1f7c3a183ad014a16342c983ef03d248da0a3cd450b2e34fc0ac81471952017c33091991ac214cc29d86bf0c6d051e01a854d0a2e14546a292171a5a07d404a83591ab2325c284823100960de41b58d610fa61f54a1791110fbe1c5c4228d51041e0eb40a381010b0215fc9e085930dfa16ca2cbc5170a2a485c69681f5012a0d640ac8d590a2651a46a8859709fe1afc6ae8d610a9216342fa92948b2f056436e85150dd2144c2cb467d82b21b7428a86e90a2619f469f85010b2f11a46b086730cc6165a33ec159012a153401a836b0fa61f7c1d6858d1ab9198604a803502b215341b587d30fbe0ea43ea88450a2e14546a292171a5a356464b86dd0a121ba4289861306f2198c3398ca90af6322c1ca83ed1a950de62a5804b046200b404a836b0fa61f743ea91110fbe1cdc422820f041a0eb41d480770b0215fc32080b90b5e164c06d8661250a0f22142c1c103920de41428d55034e19f26acc5150a2e158c2b08d2d242e351233ecd6102b21b7437486730cc619f461eca8509ba312a142c379050a518a205c51521fd0a162058379050a30f4a2d81590cc6144c74a84b3188214542898499186d3476331866b1c3930f60ac8e731a3a198c61e4d1d8dba1ba43394c3da8b6399468e85150722391c23f8c3c9a3b398c28c8c4a993f145428b85630ac235ec90b8e4698ff4b941e34c658a56148ca0a4a218a2a145c2b18561065735dc90b8e22850b102c1bc81590dba1ba4339832b1c4e390c331828518fe35dc33e856303ea198c2a58359096638bc51d8a210be614dc6324c7f9c86198c2a583590a2a144c28b92171c46158433e84b31c5e0d8c8c88a3b1be228842f9853703f2319641b88450b0228e611292528cfb14542898597947231fa142c1591c86112c04a83590dd21b7433985150a2e330c01682851aee164690b839c850b390c331854b0a2a144c0fa85630462012c2c088431096212488887170e6a216c9fb807928de11c41b19191147637c42f982850c3d0cae37483790dba19cc20581590b22198c01a854d08920db43ea884518be0caa2c8c1590b22158c2b08a8c8b23056401a854d08920db43e987df1ce619f43ea88450fba1cdc38c83550dd21b7433986ed0a2a144c19586690cbe19ac70e8c65021228ec29d859106c646441bb8e0303f21ddc2cb8d97073a00e411f935f24d5165e289915306fe126424e83a5146d164664f911102b214542848517151a397c0fa87770b2e16442c988930f2a4fb48cc8395008a3394118857f00ee468c1064c658a2a144c2388e95096631b424c8c6498bf00d42a685130a4a158c2b08a8d18be1154238836d18de31cc3ec84db250d317e01a85150a2e50b4219836d0fb2216c30e86a918b7364490b8e5a951b145428b8d97242e397a195c0350a9a0d5428a8513065639cc224836d0fa61f7c33e8a8d06c6464470181f90eee3114510c5150a2e0e9462f8c5b09362882546c51308e23a542598c6e9477145428994368cfb1454289852b0be64f4ca1b8e94865700d42a6851308aa0db43ec885b0cfa11c46378c7309b6137430e8c7b152617cc2fb85f506562e646fb467d8a2a144c08484310a6e00fc101822523b9102e1bc81590a2a144c7338ea1012a152c3938a3b08662a342058e3306da1f54422867d1d0e0424218866323ba14dc112915e8cfb399c1bc8095147605647508a8d081619f266cc0cf0b9a100a205c1591d42152c36e86e928b63a1c33986630e4e0d6428a85130a2e2e4423f8e51242e0e4c6c18cd303ea012c11885811086212c38b87350816383c03c4b918a2a30f2546c4330e4e00040028035005a38cc669945b07263a1c72885f508fe4e8a51dd42d1d0e3a840ac86dd0dd219cc21c866318651c9e28a85170ac615846c192171ca10de60ac8727151a44545c88a3b1c6600d40ac854d285e3a1c04a83590a2a144c28b8d1d185630b460e88b906da102420583a50fa61c5c3bb804506f2336268ed42f086e3a1a664c0e9080528ee5c886e51992153468e844914751fc628984e10fe128eea178a3b1d21347621e940a999350bc37285131c5e12cca058c4109ca139c623833114fd2e46a178e651cce389c21e8513185a30bc26d84dd186a0cc453d4a8da85e07040e485131aaa351c0d38d5109662e4421a8a8c9723351c6aa942f1aa212cc372940b0a261fc62738c408e4f1fc46aa8d470e4e357243cc8450af51c9e04a843302b215242c688791aa2118c69f803506da1f4c3ee87d70fbe1d0c3c1872690f316340ac93d30fbe213c2c685491b2634ca3f8c43302b2074c0e4846f08ce02745c888790b1e332464e831323aa46c43c58e2f1c4e38cc3f893d29993163c2a4809303ee119c23784331a3a35647328e271bea17f401a836d0fa61f744038cc89ab328ec71784b327a61fbc40693e31be128ee01a836d0fa61f743eb87df0e861e0c51d4d1d9cce38cc01a93e10bae375a66cc55b23323942664c4671cca0d6c21985150a2e04049f18411002611fc0228e4706be485c6bd804b199200e41ca80291cc604b45ea85190c562a042718c4c993b18145ccc107053d2e466d38dab1b62153401a836d0fa61f743eb87df0e861e0c6dc8a3b812a) (ReplayFast.packedGroup 6 0x14be95e91dc828f101c0ac8857028e369c01a8db10a92145428b844906d61f643ea885b108a14bc3538dbb2462089495f93810ac636a490b8d648d4f1aa430e452f9b4e00d42a485250be64afc51d82251b5e48c42fa8c9e828f215c20381590a9207dc353852f0a4a17cc51d8d2d193e48c41128727028e38ba393c5250a9200d495f46f1862646c2353c857080e05642a486e50dba1ba435386c10ce61bc44658c5f0e4d232e1aa858f03ee20e43bb8ea10fa6113c8da46f18b1e07dc2a48a211c66390c35488cb22911a9e2c781f70a9248c411286f114761a9c6a34147828e44b2353c58f0126152428480351aba15742af85630e4e11241b5911b23621f4c3ee87d70d4e1a8c19b91210e861e0c449824b275a364c3ca85648de308942c781f70a921bc437681d3039e1ba428985170a7614fc3018605077e00748cc8d471aba158c2b08d329abb0d542c781f70a9220dc42291dc9a8f38bc510835b19a934ce6bc8263226920e601a83550b1e07dc41c877722921cf43e9937109d646d2696c58f03ee1524696835519921c9c74384430bea48248da4d2d8b1e07dc2a48e2f144234b47194857880e215a696c35b0d5217d48a4463d8b1e024c01a85490a12144c28b911b0aea0dac35386a30c7a1f4c3ee87d722421d0c3c1939304964dc49d693fd0b4e0cdc27184e9015e173c62e92852535215e0ac866310ad33261aa845527aa214c8da48578cba05642a488571b6238cc750858f006a155c88d8cc928a5215e0ac866b0a92327c2ab923110ae369c6cf844906ce394c12087d51b323594658884519b3158ca0d48578aae056432e854903ee163c6648a3b0c6a18c4219869f0b52213c42b87db06ce38bc510835b028d33260e986ed04c61bc40e786e90a26145c29d85f30a7e18141df801d226a466466480350ae933262a48e23144237246bb835704a61e322bac58f03ee15241aa836b0fa61f5c3bb87830aea169a64fc5491c8636ec01a836b0b1e1f5c3c18d931bd1101e0ac86ed03a61b740e086e90ab2101c3398c9f1b76102c68e8e53232a098c2f48de91b2e09042eb825319ca03a406c8920993f513c0ac86630dd2101c36e86730dca11ac36081590dda17a40e981c10a2e327c1cb8cc8993f074c0e0851701de25b473d8dd10d52175c649440788de513a1acc00302b23574a2b8e9106b2153464f8e3e86b305640018d5d28ae3a446dc84070a26145c1db8587193e38fc01a93ab03ee0d6264fc5130a2e0ee400e83b70a72466472d85350dca1b7428a911524661b0474e847f187e30e24b5c0230271101e28a85170ac6158462d43ad804604c21acc35b22421ddc8ea85fd0bea0c4c6ff8c9d1d590a163ee87432759051e2c791210eee4e4c2fe85f5062637c464e8e4280130abc3d287bc800f041c0984003850a051c1ac81590dda1b742f4803500560f0c66c800312d638ba001d3190a9200d40048003000e14547138dc9144216342eb8d93109e1f7c3bb83ad0bea10242038e4308da31a2296c55923ed0d6614281470786056437686dd0dd20d6429686130bd239bc74885f5007e19cc21c8c9f19b338fc4b5c46b12d5327e33180951bc6152c1b687dd0fb21f543a1885b108a029c30e8c9f019e09cc9844c9f8a2a145c33191dd2702158c62d4c978a2613fc282843303120db443cd2c5015114b61ac8147050a164c7564359828e0a140ac83590a5a10cc235846d1ce637a472185d727c114b643c852d0b2637a2296c58d012a15242898d9310ae1d0429648798b2639ca1acc6ed0dba17a40ac8549050a051c1e1835910f2399464f8dcd06b617d401f85d712d6389c221836d11861f4c3bb858f1b5525ae2ac837490f305642a485130b1a21e43a188590b52232634f942890f30254289852d8152062428045038a261f743eb87430a050d660ac8285028e10cc23583590a92148c296858d1b9a389c2eb91b50cc61d8643c87d486b30a140a3846b086605642a483c306b239946e68e2706b6175c9ef91b486b31ba430986dd050a051c339846b08661bb42f481590a920f0c26b8359012a23241b593e112d61f4c3ee85d50bae173c03587df0e86374c1d583ad280a02a425a80b101ae0e740c9837724821d82464c5491c5e28846e485f50cc6364c2eb884f11921dda4b5c0950a920dac9f087d30fba17542eb87df0e86374c1d583ad280a02a425a80b103b648f2281c783015216a40c4869f0a051dd601c91ef026d19f62b1804b046208322c9c1a50a2611b4a1e43c388c250b20a3c2851a8e051c2c98d4b0786352c0ac86ed03a61b740e0851712d634ca330d2a501c5168e0fc87770bfa17dc6a8845f1ac1164e2c98d3f006a05642a6836b0fae1e0c3ee8743012a144c28b86610a0213fc0c4869f1aba02942c68cd90b4519862c98159012a1454330865d0cc6358422f8d5108fe519c50746619a7e00d40ac854d06d61f5442287dd0e86356428b857b0b9a16ce20180cf014d164e2c985978a2611a4a36459382b21b7428a86e91ac219cc33190fe828f074c0e08d45028e34fc1c98ca90722352c07580db11b6511c24d896286f335642348d610bea198c66a4147850a351c0a385170a2a351490b8d2d03ea0d640ac8d590a9a00d42c9836b0fb635742c687750be647ac6a8840706f1164e2198d5d06f3351c0ac803527c2)) (q (ReplayFast.packedGroup 6 0xcaa510c0fb01f2288451d860f18bd149e2198453087631aa1bcc3790a4d288628a851301ea03ec2188a3a86f3145428b9217072a35f41bc85dd1ad10de628b8515242e0e4c6bb814708a2153401b836d0faa21141bc8533025628e42bf49d38a2a144c2fa85f71476464462f45279af20de4299823d24a50de636e86e928c235e42938c5f06f2231c0a38529151a19d441bc2a9277115de07d843b2799149ea308d7900ba073c37482810a4e0b4c11e82208a4f51846bc8837028e14a454682a71af214a4546854b1af217dc5ea80f310d634aa095c55b0ac6158429388cb28c204ac0a34379a8c20de2095c5630ac2149c465812b0ab635e411e92530a5214dc54682a9054e231c6638c5e8a5308f49b745278ac2147c2ad8c650a4e089411b8577028e46bc017816114420db43ee87370a5246646e54529828e045c01791af0dba14543748513002a011400f820300ea14dc2ab80cf086219cc23b91fc8a4f15842b185270a52156c64f8c5f19d635e48cc8045028e00bc0b080f919b2274a675c5630ac2327c62f8ceb118e145c28a921700d608ec679d1af073933ae09582a3028d327e2b085630dba1ba464f88c70cf643ea64fd45118ca01ac2b085630dda074c36e81c10dd2051c08b816119d62a343398663145626bc23b823b193e0e442f78d7d01e24c8a675c6050ac61584a288a3b028e03ec0b0802f0a4e14a42ad85150a2e331c90b919913a6011466cc72d10721c5c0498d64998f1bb40e98d7905860a7400f82630445317e28a851718bd327e6bc8c9b847646ba635ca8d285e28ea5eac2b3058637cc07c828c9193145428b8c9b242e32621bccd79047e01749fc412b8ac6158409588c9151904ae6328bd50ac2158c28f85250ab61454289812b14760d8c8c88379285e118c3018d59144210c401b80f5003e0db490091990fa605846bc8cc71be603cc635412b97aa158c0958555193e051c0218203047605841208cac993f04ac2aa8c6517aa15842b1855b193e232c0a38043040608ec07d802f044a35e409489d319771cbc3a84c9f97aa15842b183931af208fc8d74c6ba84e20da095cc650a3e14945108c6b193e11b46ac80fb006e48041b687d30fba201c3ab8411025612740c48513170e18ac2824c9f98d610142398c97822e051a635ca2118ca051c28f852501f600dc900836d0fa6201c208849b171931962b0856318d631945464c6b88a6051a632c4330ac2158ca178a3b0876000c41c4bd597aa051a62fcdf3242e35b25eac5610ac6231c0b186e90dba19ec335851514672f545194a3b8a2a145c6bf92171c99274e8cc804500f1232e28a8517198e485c65648c98c261b74374938a918f145428b8e0b242e35c241cc5150a2e509241bc23f23d91dae888872c8e4f1cdc3f44575887a5022281c515080f0f0ca1989d48787126425289d286f3119ca164147828e000c0ac86dd0dd233ac6918549080e342c2c98d2928720f0c339866306f2175c67b43c38b2634a40ac84071a160f0c68986dd0a2a1ba4339866308fe10e463544079a46056420385931a51101e28b8515242e33bc28185490786344c1ad94390872101c43585750b4b198c30e45758a262322281c5490786344c1ad843308d611b46838d292872101c3e98366880f158c1ac8cf286f315841e18d1306b61454219847f0af6231c4218719100e31943bb435983ee152465d41478006056437286dd0a2a145c0a383590d3e1b042ab9231044a0ca46798d2319ee32742c785490bae33ec2d2884f10a2444442283791a02101c6779217047a342c65285612835101e2b18253056a082a1bcc5491ca609046778cd919490d6600181590dda1b742f48d1719ee0d642eb8d2286b3144c8df414799d6000e0a383590006056437286dd0dd2101c6b086730cc60de46aa86c10d52314a1bccd611a5e163c0fb8d590a920d84281857508ba35441ad83790b4708948d74575886614542898d3f08ee0d548da91910fa6168c69c45039a5e1524a278d3f006a140c227836c880f000c0a38d2f02b20d642a485750c7a3544203944f1a7e00d421b850306d9101e697858f0126152423484071a7d18f622f942e8aeb051c2ab8359000634bc0ac8d590a920e8c28a85131aaa15d46a88603285e10c423180191a7e00d431e92bf044a080a2bac359028e35540e081c9034e056437686dd080a15d423987270bce352c2ea851918911c9e28a85130722351423f8c371872137453e457586b2051c2ab80031a5e163c0ac8d590a92513c69f80351072446c2f99394880f00d442b414782b20d642a480030a26145c203814707861c9c2ba8da7144238bc0fb858f06b620dc3c687e104a20ee41db801d0a724664711847f0702454c0268d77198608f410f457582b2000c1ac8407028e1c9c1e185750ed610dc6d7476b8b2636ec2a4803506d61f6442d85130cc6187434f81a50a0915d60ac83590a9200d40018407028e0dac3eb87830fba1d0c3e9912106aa1c9c26b86dd0a121ba428981f70126163c2c985752726029c88d93710b4e1ddc339833706264b740b881db0b9e174c2af81930ed6224a393c3c30a9214ac2f98727006a0dac3e99121119617d42fe85931c0636ec08394172725232e2a480351b5e024c42bd11b0d3e325a393c3c31c5e17d42c98e428a07163c04980350a05) (q (ReplayFast.packedGroup 6 0x3232604ca07182612846044e6b830e0c8a733c069043d39960258db49cc71e8c3d547798ac619f43bc857e9c4f1c040f18e269cb7396c51e849f1451396e25284a318e1395e72b85dd0bb23eba72bcfa30bae3e82726c6db0dce19ea723c05d00b60b5a71cd21904411f9e3bf87e722a5389e99c93670691388e8e493ac9c2b1f4c38c83809c1f158c2bf4e03839603a26fdd12700ed37de0f891729beb01346da4df387fe03c26f8c6db0dce19ca6e8c2372379373633983109b6b00c46da4dcb806a51046634db580ee36ae8c7887e9b533ffc1148f0c9b4f03649d64d93817e097a6c8c1b9038a03a23b5c031009619f43b580769b1317dc8d54d838a464e3a6bfc5f701f20a3a6bed42106d535ee0f680e8880303e42004d2580961f4c3ee87d522221cdc4228d249af3153495f4d77a3ae098a6b8c50f263d1d9e13487669adb16641de45438a86447a6b4c551223530de3288c369acb152c9ec4a2183ce2882353c54f0d4d358601a836a9abb15249fe4d598a92506a3c7c5af0f1d35560ef93409aa313ac9734d4ba6d247ca3a7c2a70e9d351e2278c5a914f1254453468783d21a1a6a2c54d245510ae153842a9a73158ca0f4d33806a0db2697c54927fd34b619d921c9a5709e49904d2383d249c2689c71322e5342e11893f699df19449b24ceb83ba4a4266cc1df2519331e1aa91b4912f0d5444b479b83ee1e6a40fc707103d32b62339376993f0ff4959415d82ba362264cd02704a63fc263fc1b9038a03ba637c54d10fd31ae56a83ef15b93196049858f0495317e228836c98b7154c1b64c57897a0ef2099c03f026530de2a1815100520e2c2474c1f8cb24be2549c4f915252f5632082be9723147498183c895271054546c17d09a128ee37386e30c22481a51cc1c30376069a519c06303a9289605c85b70795288613683472302159250dc1ed017a07524e9c5630419232e306829e9193145c06081d4918f07740f381e31199202e411880a918b266c0918a92914f441451f9105092e320a44dc283055d215e2e0854490731b8c895468784e202bc1f9910d233917e6383889a8bcf02c41f885ad079116ce36d86e30d8116c63848672896b144c97144018bee0a32001c40128be000c25a85971d0d12d600180b5080211fc2cb9445028e145425a85150a2e307c37686dd1cf60fb42f38c3a800702d420085150382072426b800308fe44540d38527187214c628a851309ba30da293c51514f9000e26b840128be07040e48d130006045c0d3818f0a4e229c6674527872e20e473b44b5872e334c0b08a0e881314bc1b64401816a0ddc1ce852902b90f163028630874b155c11d820282bb02d41bb812b0a2a144c2988d7b081235dc1ce854d074a10cc1e28363232235b4200836d0fba1f643ab874310b6051c6c28d970c7a180c6c184310032057407c801f19de02540c780a5024e033c2a6849d011a089495f415d9b0610cc1b687dd0e861f4c38c8381001605746774401806e051a1e2c3a5086610246bb854d016a04ac6bf847f078a202440687e10fb20e04000836c878b02d46bf847f074a10cc2988d7b19de000c07d8411081e17e434384b5016a14c46bd812b081235dc2a6800300660dac3e9871906f60f141c0805100aa1f5442287dd0e8602541bb83991932145c2d98515187204ac28485cd080215ec4af866903d247321d2ccef081235dc2a680b50a2a144c001803306d60e943ec885b0a4e35fc1b19191285e35b46c28d968a4f11fc615440999de14c46bd80b50382072400181170812360c0d38527031e2312204c003074a165c05a86dd0dd219cc2048c3308ba16c45c84531816a0d5c0958d6503ee33bc00183a5118e36442a4858f10ae513c234845d1b2e35fc07d847f0bea14c420848579aca36442c78cef0126000c01988571aed231e67780031b0635941d288c71aee153401b836d0fba33bc3a19470918f045c6c181c1039233bc0d3818f107235f41cb88c5995a229e0b089909073146454045b188fe35fa293c517072e51746be442b81f217dc9128d848813198c6cb43a586560de61bc845108a6390a1bcc43b065610cca1784511c5d0cae2ac843323ed02d605a854917a902d605a8a8d028e0de446586dd0a2a1ba40b086630ce628ca05ac32b016a10cc1bc88cb028e00bc09585150a2e11a40b083a5242e39442048751108a46bc112823b0b0219ac46343a586f2232c0a380b5065605842348433005e360c20487510e5e46bc6bc83791196051c0b0832b005e089403e83911afa037c51c432b97aa145c28a83a5242e0cac1aa80b508660de446588970faa2114095941b1ad110265108127031e20e205ac52d016a0e961bc839c816b051c1bc88cb025610ac51d835b0a4e0e9402180b4874b051c4628a8d0aae149c2158a3b06b60de4465812b06ea02d619588970fa61f743ab835b1442232c01788c90a2a1424289851702c2288c5138a1b144a229c0938409090202d43bb83a102e6077c1d285b107d631fa462c42b1476051c223842b1476145c28a921706f2232c46282371ad110ae28a8513085523161ad866306be274c30985170a2a485c36e86e90ce604ac2c0851718ae144c63788c506f2232c095884310961ddc3ed83a5112e35eca27832a97ab145428b8c5a9473145428b8dcb242e35a2195c5150a2e) (ReplayFast.packedGroup 6 0x24aaa1fc283269535465ac82711919303659d826d17f52d3e30b8d50965b4e744bd945b0932237a593c92312f2254e2528d6e923725fc4a9891a92f32c9c4bc497f92fe09c41368c0c964f2cb413c945e92ff2c9c13c8b4e92f350fc4bf495392a609bc4bc543d940609b44e04c1396b209b46094b5d940e09b44e24b2d982209b45ab4923a87a248c60b826d16b9248e4918b2ca87b50f44c2545d93ca09c44d94a439486271413888e69adf51746b788d904de2342a2fc2711651517650288e504da270aa2dc9c1147a09c4471543f923e09bc4aa543d92462562988c6e72622215aa14c4150a09509e5a68b5909362d425a6c4a5093a2d32a0fc10908e150568b981bb05a94d9e37186db26cd4fde6468c9309d22a7a9edc981130e13a447d53178c0646b2942c97d191209c45aa51c98dc61b9c9424bc185064b62534ca6916ce2f1c8968bc0a36b1bd460a4d51823e1a148da475b82860a0c3ad934a8523022c1484a6394c62c1c5cf8b8b16ce35445b8512d83b250523adc75b02d101fe0c1807e9d2b1c141a44e5b848208f416a4d5183b20cec0b886850c8214449ed4be18bb243b2515d13b061927be38083488a7b4c2c62942bb82860aea148c0ed0db6461437383ff052237dc6438e03091e07eca0f8242852346141ff853d27a61b6c37186e703f608ec148832d03e24c5c1978325235a364470180e901764d34a168a2d145628d424681090832396c4f74a359d2a264c9fb8a3c945716ac3738e09091a042420c89ef0dfa472425284a317c22e0a4f7c505170e312c51584a118650a468c2853d0dce321c1868c1f2276054c2b4838b1aa245d48b08113052200a46c8809c9327129424e8c80878712641e18a3513de1d8c4c94c87a87a321ca1393f7287d321ea1e9429190e44b2a1ed43d284e50fc24c89ff04de26faa13c4a5093a509aa1ed429225a126ca1e54598ad20e3aa2bc26f167947268e48a12945b515c26a48c5945a2312a2bc4d3083a141aa0fc069283e15a41af9175242e44ec8a0811322c24d34014944f83060272a26c0fb0e355046a089430a88f07ac0ef81e5131d0a466a881fb05224d32701c1bb1c0544b68968a42a86f14cca1b4d51a89a090a515ca2b148e35444cd512d940e09bc4e24a2da25a049451549d18c322744516544584de26e2a1fca3d287e280aa20c7a30f8d50fe13789c0a6774be499d40f1837603c2539ca0303b229caa0bc605282d50f65a8826f181d509ea138b4ca3a7474c2b4839c832f4f649558196a8732fec5fc83ed17e150de29a85ca97d305cc0b88be8a86b18bc2d954338aa236d22a0c1dd27b24aac0c8453d8a7a1502a0fc6ef0dc61bb436d941ea85f0c8c199542d8b320eeaa14cc8d182609bc5ac5427990209bc60554258c0a46b2635cc6b12050c7e087831f0531508614192eaa83f47a4111541b89d24c7a511c4991445505e967847685270a4c1865149894a4522a0ac11f27994e8e0dd93a2a8170d2c9b04df38182022c6f953cd8d06138c0b993cca813128c61753ff85d62bea8a4c4a31809016e02d815497c32ef462a8be118da19042889148a7fb048455f53f7893228c2984c4f926114f869f68398a7bf1fdc3e653d983ba0d228dac14311360a0c8da87a0a7a714ec29f85caa79b064c446c88d23c14ee6288814301a94eae16982d1029e087a078c1cb01e14e8e0e580eea72b105c246524189d649029c5c1c302754dde2448463073915062a085caa34b05c48d253678c4e1b029b2c3830911455e0359156a683022c1215321a2c244ea98fc6470d0a220435752d9a69605c496c5317860237da988c3832565215e2e28856a613106c54652f986c60d7c24452f382a60b5c89d92cf86c6183c2a2487586024b3c1088874a5cf180c24652e5871e019c16b52e3871e0e7296ec2810c214b6e3018634a57f1afc31952b3882e1222952c5452537105c89d52958c32185c57651c98a16285c4f089cf13d6284437f91c8a5230bbc4d8528d85da2e1a88dc48f22361222943cc530c322e22942c4d503861242938c12314a1274630a861713a14906357923d911a064a91ac61b170d48963428318a43b129457051fd8f5a0afa8fbc4fb24d147cea1f80a8a3d7258c8e6c4a511b547263209148a37f2c441418b1aa36b1ea48da51bd8046007c06651b58f720aec1298318a323054c16b517d894a233a359c6ff0c2e13a43598cd894cb46448be8a64a323047c0908b8ea2fb048c5485169893a241a8a4c339246928be517851c95e3126c57851358fce3c32896c11f1189447e0f688c8a2370534217510d82862f5238dc72f0e3544163839169103d31a624d8c689bf737ec9e35103a266055287fc251044543ee1c185ca993332642ec8ffd04a640ba85ac2b306193ffe0a982d49e1b159c9794efb83ba220a768c17325b64c42753c11f02d121de30b8cd910ee19b2416c1db09d23364753882d105603643ae917b262d3a9e2748cd922fa065a750c6f90ec53a6690b918704bd3a566468a43190f126c643407f82fe01fa748ce911d2a234c16f88d49d2b0bac17a89269d23250c5c382dd11cd3a367468b8716d20bac4eb4e8d9d1a0bd416f89e49d1b2f2416e8a429d0f440c85a85d7216539de03282209ce739cc77d822b1da139ce11b82291fbd39be8b082d698ef396c5218c770942))))) (q (q (q (ReplayFast.packedGroup 6 0x523c0ed851106760c944ea8a41132e1b8c36d85ab0dce27cc0b886850a82278c180917325ae06e40dd888105a647848b084d709a226522a0c6850dea1904141888f0f764d2a0d9c00903660f261f585ea8367003c5408009032e003c2a085bd291e19fc62581e10db616ac37381b305b20bd4175917317162c1c5b383250376144419d86b2836700240cb800f0a8219fc2de948f1896078436d85ab0dce06cc340811f0c2e1274416830122e60c940dd82d30502458415787a70f421fdc3dc83c926960ddc9998be4905b00240cb800f0a8219fc2de948f189607840d98681023e127428886e7064a1d8c5348bbf1746035409e848d082a128c5de4763929a2f5a340c5110dea1b6c2d586e7160e0cec340830122e60c940dd86b396e20b4c0b886850502458418d87bf0fee06dc1e4814506ee4ccc5c946818b562d9c0a1832514c506ce0f086db0dc62e2c08f849d279a316462e868117760c048b99141064a06e4140916103662f7a340c94d064a2f7a33fc5bd19222a745cf8c6105ea144433f8b9f023e0bd45e3814301aa0c945f6467f98c2144454e86db173e047c373830122e60c940dd8bed05a603548b08145227632122a0c00f032e0a444c08983126223dc17a811f03b24f3424e897d12ee150449f8325123d15060ec811f0db61b8c180917322820c940dc828122c220f40d9d2d909ae1342007c197001216f40d985411432285c00783ef1415003e2de85cd13221be40f486db044a1b8c2d586e709d2336441487f3105a185c3b192f7114202c45c883c70746003c16c82df22e60c940dc81bb13e22774169916109a9003e1ab84e919b220ac43891e10d0219fc36486b30df2126443b85610a924f1c42187190eee003c1c048a1864a27b2416ccd91142228c32283251395150614888da836712940d98197001216f45c38c5328fe2a1408f84e90df2079436d86e70ec63364416882b05b245ec8b9849b0942064c19281bb17ce2f8c98e8be883671294a3d4197852223ec0cb943d052200242de88fb032e06cc5ba8c13236a2fe417a81e1291e09b4a49932b14b62d043e487cd0946047c3ae87f7168e4f345aa84151286037406f93150a81250e2d583c9078e0ddc1d191c8832f1b8c14880090b7a23ec2d581970dfe250c504895313f6263c4e680b107de185c3b18cd925ee27a44148a010fe6061c1e383a3130d262e02b820e930f126493989fe92a74a441369465131626ec3e683ef106233624a1c5ab052200242de88fb094a065ea238b8716ba29dc60d8b43023e1be4274819718024ca45c8882d06ee276424d8c1f181d065e27486f9023e0bb40cb80dd105923eea36888d12aa26044718983126223dc46389ef0c2e5252446c8db094a259a0d9cc1504da2d6a004c29100120cb44918979065a254a004c2910dc61b6c37381b3292e0c048b98325065e075c0dc81bb05a60a048b08b2d0012290ca3b945b0dfe22344da80dd133227d43b18a448013002447d8b2104e2129454d48fba61a2a7a004c8fb0012250c08f84a517d6323c96c93cd09ae13449424943894a2e72004c27112860bd408f84a516b62c6c30b80092695250e2528d5491f72e1c6a8811f11f62fbc4a18c9291f709c438183f3163e1d8c5b0483d894a2522368c4eb24bd06ce14885ab292e0c9419788fb0da220f4a3b945d0672190416f8987133227d452282830d0a1bd40d949878dfa26d4a2d483d907a2ed413884a5162120f62d5833905d619044c38b85169e2a8453786f505061a1488687ab0f5a1eec41e81af06352d3e4a684a517d5253608f814305d625324c3c271130e2c862528a5a930f09c44c38a5f094a047c30b82eb163646fc44d8e632219297e1388b00930f050c1758b0b1642047c4a6c28302e2035488686cd28321eaa368ca430da251d45e446d183c22e1c3688271153e2fbc649811f0506250e9fb92d88da3050c16e8b1f14be2d84141811f269603543de86d123f923ee2d58e9111f6250c47288d5119a234c46b88e90dfa0ce432082830d0a06ce9a587bd0f761eb444781b317a9250e47d8943094a24fa4a1c8fb1d22129448fc983129223dc48f8b4f126123ee5218b87128623ec4a6898703b2047c14193db25b1525e1488b26a92b1f2408f87a50561502ea059288a8c7129450a4911a8c62442504c9c704da2822a49c26d169952463ab884c96eb2dd41368b06a36b1c048da548f816202bc5a04197823e065aa46c26d167152262ee85d921dd4ef69de9489180d522e0f181d911dd2d7e597826d16bd52261368b48a90f076408f8bc0a90b25444b8826f1231520e2528a0aa90327e413689b8a8d309c44dc5463a8d209e4a31547f87de309aa3ec45f0c6951e6a3c8bfc94ef29dc1368a5ea8f70a444b3547984da2cf260dcb6104da306a6aacb0704e22e72446c6ff136a26644fa8a4502e213a4342888d1aa926d613883f3131626d43b189c6a8ef26c413889d6a8eb09c458a4b2da2762cb2a39c26f11d551c61c18c1ea5230bec1369290a8df044c217546da8da51bc4ac82f511b151be17682ef11cd51b65c3892b05f6234aa34d469175130661388a56965f30641388b2ea8d70fcc5fd4911926e24444a0546984e22c32a33c6f9172151960f389eea8c709b4589491184de2442a2fd45f121d4e6e9cd827904e22bfaa2fc93304de) (ReplayFast.packedGroup 6 0xfd42ec8ddc9cbb017c1cc4e4188c24fa26afc50d0a16357a70dc44306da48ec6cac50d0a1e17d4206480b81ba371a276c50d0a1e17d421f84ed10161032276c50d0a161aa421f84ec9a4f143428784430bea349c1b74d5f8d5213b2693d23b0819338e38c837c993f143c2858161087612a47008ad9900e203a56ad39f1c0108ce75482331a4e338a402c8150fc908ce288850b1d562b5470d8c9f1abe057c40287371bce037c119807a95ab39046718ea91d261fec6ca87191ace397499a85110a1e2b541c18ad8874f1444286858d074d4f1e0b084a89b2b08949e3823b1b294f1e4028737193e357c7208ce3265300bc0258d8c9d574ca41fb4e419d52349e74987fb0e32349c7208d67072639726b3c5110a1e359a749ce931d513a7e40a84a8875302541d44e71806e11141b4923b1c03143428780fb081d327e7548c9f1ce238043fd8e938a22142c1fa85dd1bcd3806288850d0fbe0e9c2c68eaa993f349c72093191a4e3904020835d0a1a3a7c7558e0106ea14dc75485d5193e30b48fa84351d25327e74f85110a1630bc6118c49086a327c1d88e93278304240144e019a4e39042328e0126a24ef6286850b188138066938e4108ca3aac9de88091c014ef6288850b0ffa0fd42ea8ea8a72b01341be4e0188663a4c286850f081e10349f180f50be60a7c7005335846e379a693cd271bce037401a85110a160fdc3fe87d523363aaa994c0df1bcd4c360168076a613158c02587d32782444498d530389d2348a970c7030a394b5e92992b38a6649aa882c1eb22094a560f88df2a523188c3148856a5130d0432786f2a50b18ec37382c1040a099287bd0f7044549e632a848ea4bf183414d52358c2a48d2305c60b0c0e1bca92ccc3516fa185c619524b8186098a921c1d903b6236a91ec6010bfe1bca909c5570c6d47ee05c9242a3ef192c3248544a3a716fc94c516b83ce45aa8dfc6591b1146d63268672a2f319348bac383233e072c1f3516ba4b2038a8a4c279139544363888df68d1b1a4434686e10b6218ac314911b071245e287dc62b0b6143c61d883e8a0771c243604fff87064c9a568c6230b61109e326848e80fb109c26a407b80fa000403d48fd91fa2acc485826d15a13fbe9de94849f4b15b43794af9a52a2be27c6c241235d3d0e82690510d52414a480d39b28bd23f6480827904de23f2480caa504e22402737c029242a01741324af9970e2bac30d8af895ef2b4c486827915ed2d265a4905b2122116c7c14e67a10e41742228f849cc7166c1db46818f921f143d687b90d020afa6fdd321228136260a98c1f22762fb47374d558dae1b843394d518dc61b5c2f44d47a52e4d74677c7f70f253246001815899131c3c2f74c7b809a175c2a482371bf529365248a5304de2932634c23504563f6a5efc35f17bd28b66448c8f09c62a6a511ca2d1445317e0178c5e98c715446b04c618dfe46d262cc1e1291530f6328939498370bac8864c158ca24aca609c5b724f130460188d46981f1a4c9844c098d2247da600c6591ffd2fb62b88e6697d305346774be78baa4b82390c1430e4125de4bb91d297c709d41378aa697bf15a42a24bc7978e313a534ca6917772f7c5dd8bfc97bf0be417e89f89793214c1b34285850a0daa5e3d46318912efe61e8c44977b199c335909497770bdc50b4a439486113c2288f8895df2bd4577849d13552e8e878921308a210dc7d34b1f963e31c25c5d08d212240ec2158f8296eb099c59d4b71a4960d1a5b0c6e30dce12445afc1c309a12d762768b5590461f5a5a7c0351b1126d64da8ade96932d247c484551ef12d2622c845720c12d06133827516912cbe05f80e8965b27e4594c49b17e92c7e58f8a291643124c5184b1f894231a2516ca2d04ce09d45ab4acf88ba14b2511ca23159d2bce4d689a304de267a578caf1135e12644d44af1894a2bc2558c49715dd2aae771904f04623f02550c9a515960b8c5624a9d959617e456e49b595ba0fb456a45cb8ad20f4c2e54869a4b621a44da4a77986230bc1f68c1c94e72aac566826f15d129be56c849b134929a64d28ae105f62b2a531cf8b1f2a110c7c6456b8ad6087a3b5c2310ed5296e52d845b088a42ea52dd0af088e42aa521d06108a63de22bacf7d1f063de42ba8f80936f09ac4db4a2d982209ac5944a2395e609bc5584a1d87b245d2504c04d00963fba500c03708b646aa4fec04d00963f124f6c60f28dd1c6e049871a92a7254c4f649fba6064d724f8c4dd185927a64f48c4a930f30248a4898693db511c53949e9a812284a4eecfa508863e624e5c7050699261e4c38a02936b1c142f14987893e27f24bec86924b5125699a84951446289a4bbc35f06ba0e724a9d44703c607744cb4943822611da48fc68302e6138c25b48fba47a1ac23cec0bf0f39228e0848610914333648b5928891274c74282488fa61647ec63d4881830228b243bcc63189d20f62b490fa905b51e44b347c18f4a226a3d8c599079e0eda3d3c3370c820b7c14188930f621f04359cbd50d0306ac18d454196be09e4597429189ee1b020d9c009065a06ca004c009065e06ce14881b32902236a0d9c1b328f2150433fc4a517f1150613684a5167106ce1488967094a258a0cbc2f516e5003e7a180d91df1002600485bd0522065c00781b3147e238c4cb8a1d1382)) (q (ReplayFast.packedGroup 6 0x2b7a714d2f9091a0754084934c9c3f15442a6855321dd37be2518a149baf229c5068c2b093a30ca6e2d13b175536c632782d29b47481c2f44cbfa7e60832589ccbf195637bc6e28db11c760cfc37786df06820d0c71a85e90bae2c745898283161132fe6e282a11c52368c71d8dc51b6231943c587350542375c65f93c900964eda6ebcda31c7637146d88c650f0a1dec1508f0d1c3e1e5c71a85d71bae09f2714c22b1c69384e15a89b29baf03741ca8e289b630a841298da29b0f00e409b4d4183c6079c47145a98b1e16a268bca7b186a13a46174cd38ac60ad4117858110864444079820f001a0a325c6cb8d02b2375c2ee86ed0dba0fac2f781d30382345c0778d40990b4a849b84c83a58a0da25c6ce7b171a38cc0ac854d028e00dc1b587d30fba1d0c3eb878322422e347198147006e05642a68db11a2e3a7463293ad228a09c46eb4c7b83ee024c38b4c6785ba24425f2ccbb00f12e4e39f8128971b3a7468b839719a6051c0178159072239446eb8b6181b231ea5aad2c710fd294e23f938690f7235446b828311a520e607d84470bea104a3d0c9ad14a6047c56046b385be0a0c34286170d661e8415647e18e2617a2359c7a90f721aca3e0c283269604943e087bc8cdb06ec8b944918c9a12221fac62d0c4a15121eec3430b8e1bca0c2c18528790f6e32683638e2219ea1aec53f0c6d0b9e5aa84ee8467506411983f50ab508ce11983eb0ab60d7430182e707064f6a1b0c11f17190d762ad823307d60d742aa92ae85cf0fac17383dd0cda156a1aec3eb0ab60b9c1b0850906b90d861b1836106be4cd21aec85706ba49e47548545075e44ac0e883db0de50b9e1ee855b05ce08cc286850b07d61f8463643dda77a156c1f583dd07064b4a1eec55b05ce142c43d81c507ba1244370883909a121ee1f5855b05ce142c1c183e716c220e620a8c2e900b3aa42a283af09a51f8622f87e08cdb12f43f0455b8a16143c61c43df8a0e4d421ecce8f088a38f2173c50f0a1630e41ec81cb05ce0f7c286850b1916131e326919e87bf0f640e5843304660fac32e83830ab64a4c8cf42e787b20f7c24884c707d60f6c1f083af0caa08cc173855b8aaa0e62264c87b0cd9131e1ef83eb07b21244a0483db8dc212141ed449183a2072c28483eb0de60e0c24884c707c10f7e1ec81cb0dce0f7c24743d984660fac1ec84c90ab6180c3f0c3832811156e37384330706446a264c3eb09910f661f583d909930e0c1f342e786c20b9a1ecc4c904660fac1ec86030dce4be442b44c98aae08ca1ecc6e7281212341ec883887eb0fac1d8c6db0db245d21aec53b071a49e2119c3f504660d749f483b087ef302409a43b186ba50649de83f70466143c28583eb0992156c1af8383070e0e146338ea908e211dc1ed84d709ee13e408b8c85152e1f841d783b10a8a201430891f71726320a402c107005200e48a147e18a1e142c0d4927722562f94373885725ba4b622adc3eb06ba0e62264c35d28324ef41fb85090a1e142c1f583630ab60e6c3f08c67083a106c42b83e107ce0ec426484bd037a074495d847a8ab75064287850b070630e21aed419277a0fdc287850b07d60d74a23855b100a0e0c1c38c67083a106c1b9802910ae0ec4062912a900b0d74287850b0fc2319c20e841b06e6117442b92d307ce0ec440247e1884249e22adc3eb28320fdc1fa93bd288e08cc2ad87e09727185c5c947e186ba143c285839f19ae3a2c64f8383070e0e146ab8c671d5211ac02092df09a20ec4a1e455b8a22143c2858393264e39547458d9510121f84408837b22a6129c2ad8d870cce49ac11f8e12a88f08cc1fb83f5288d515e2298d56a88f112c2298e972466355aa1ec18100510eb600b83aca83314442858c22a81f105460a933109161b8432a81c302a215141da84d4a4f3215c1f083e7075e072c93c85449073070c0e5883909a90f6e0e283db09a95026245848903961b9c1f352aba5560d229fbc3850b8a0f9a9f4c44f1c6d4f6e1f083e30dce4f360e58490a5a70f841f186e325a54b7e26684cf0dc64b7a93bc18724ed4cd68e483e09d531a4c34b85449d37515c6274e1b81820f9a4b5d39f06f921462a98e1a8ff7005c4b543f584661fec2ea854b0a22142c33183f50ffa200c428884b1bc315ec29185a6900b032401447ff9ace20143ff4ad995b236523fdc7fb1d363aa4119850f0a16198c22584a7101e1c646b38e591bc20e4c66f4de18466143c28587fb1d36112c33184a71d52203c4038d951d1e206429684651ab61cdc0b085a31bc201ea3fdcea907ee08cc287850b2466356c3318453094e203c40387fb0a593aa67548e3ca477110c6ca880910221ffa3f5c03507521fac1b54ea98466152c7544c5d8a221434287850b18fa0e0c62e4e9384a235aa6b2c011014532261548d64901716f464448018e1e46d23ffc50f0a16503a3fdc43308ba365474743f78ab23a4c6828e931c7a08cc285851110160fdc3fd87df074e389440088150ffe14dc71b850f0a16198c253843308a610e469e93e91c59202e749880a8fff3a4c71b8e93046638c4288850f0a16198c22584a710261ffc1fa85dd1b8d3aae3ec83669d2708cc74985471d53143c285844f0cc60d9ca2484a68753144428683a89bc3037c6f04e938466151c752844f0a22142c1b387d50ffa) (q (ReplayFast.packedGroup 6 0xe0c3268aa921f64c741f68ab7155e13a40b9868309711c8e01d808d011e17ac1208e870ff623446b7832f28b6271c1f990e1218e409c2cf85a104961c8c1b347fb8bd6058c72b91c5065a24041768b2287830d8c1af803b044e0f0425d87fa903b04dc72b47fb966609c44ae44bba42a097a1e0c39506be017c01d8029019e022c9a689a723be29443fd8e57023e4b4a1b1c3950bd6089c56f8393072a0d7c02f803b00520f0425d824106c51ff65c28a83142a2cec08f8f6504a63dba1b1c35f0052023c1b190ad21663d1406e8781998e00d496343638bd60d8c3fe89d70f022e1c746849d18022e523c0c35f00521e04726935f27351ff62f5836303fa0d7c01487fd0f0220746008e4d26be21ae6338d6e903b470c40e867b0c7225e44bf849b1add20761af86e70ada47dc1c783b30b391ff67468c0114691e060fe835f267e1c440dc81bd0cf615b432691f7013a0ecc1c7436391ca24cc16e82f505da25044c289570c9e0d8a25dc08f21ae43847ad80dd19050f0604583950bd6089c56f428fa7e60c3a113c3931fce0e542f5822524a6151c2ab828f044e08d411582a107823fcc7fa8fdd0bae43ac3318f63006e0db43ea87d7108a1e0c6f043c1844e08ac1508235051e0894929854707263f9c1ca85eb0bba0f047f090eb1ece00dc1b687dd0e863c8ca498fba8783089c2ee822b051e089492985570a8e0e4c7f383670faa1f5c4228783271e4514291857b0cc63ef2113c28f044a494c2a383931fce0e541138ffd1fe217641b387d70f0645147dc4227872a0f0473e82272166089492990e1051e151c29983931fce00ec02f808d08563e8401b836d0fa644847a992af204d10ae1af87808783089c147822524a6151c1c98fe700760e5402f835f085620742ec83670fa61f543eb88070ffa1e0c2d3852b279602341e081091ff10f06929853300760e5402f835f011a033c7fc83f901ea04140818107078212ec1c7947f216d207611292530a6600ec1ca805f06be51dc751808d0f033fe408481050206041c25dd0cd061e0c448c881f111920e3a215c22524a6151c14783931fce017c01d85330a6a10ac7d7803706da1f743a18f5b292640ba215c35f0bb20d9c3e987dd0faa1f5c40387430ffa1e0c8a285a70a561634794902501ba00d405383f90022023c1e08029071e0efc23e8423082240a2147c22507260e542f58b13051e089c11590ad218e435c2ec90eb1f36435c8638f4d204203740198e23255d0a3e1c9822524a61e0458985570a6e151c7f3803b072a17ac02f835f1fca3fa47f585d90cc631a48758f61051e00a4215829f1fae3614436886f108a1e0c2bd85231ab910ae04783131f6e163c1269121109e3572147cf61046a1764147847718610a3e07a840502263f5c6c2842b0bee0a9c435886f171e03cc3c18419083a0a3c6978b9517364d140bb868b097620743d550eba4a614cc01d839500be0d7c0468ff9021204140818107219a0c3c8c88a34a19b4fcc1c788c903e20c2432782d69ff347149a691de9fcf00ec112843324a6155c7fc8781219a484421c93751fcd4336219822b0872114c86693751f351e062ab878104563fb27fcc433089e43ac21b84511ff24dd47b450eb886608aca4e8437026e0424875549d88a23ec2a2cc4bd0a092d061af8261248a097c95286e728b2520490a4b2596822c941358c06a937141c2829499897a11da5a8cb5116b2126c4e2488191021412a49c0dd27594a9629f90f296570d7c1c492a4910b2214a498b2aa92f09dc5fd549584e6099c48b549384d2099c4ab4b2b924209cc595548b806e0daaa42c0c101760eeaa40c35f0712053424684250a8951fe23e8410a8f715342b18d7ca2fb45f448454798e1617baa3bd0c104563f82a3ac5bf0365360e3ea87d7108a1e0c6c1857ea8df09445f64c83806a320c053546d806e115c9145465a0fe198c841545f8b7a5162a2ec64d0cf5511e37085b0a87b420c2279056a83b02fc1325413826a3e0a9f9c64d09194fa60ef84dd0a394f6e40d81ad096d4f261fa91b48bc31aac42f85e099a717dc1528cd2a32319648c8452f8a5e31ba9e1d3c327254f061c18e1b87fe386a9c3c69906454cd62b1941c9b8b371490b4797a8264e1a2bec45f26690b963c2879704f909ee8938580841708ac2eb85630a924abc12987850ef621143cb820b0afa0b9413d4b61805a2d829dbc25118c94eae92283b89d3f3a7c3f243d181320f441dc4e638e4e4eea261c4c31cc525ae026847f12d6103a99ac603264f12f421752df89ce17e23b6c1430eda306a96ec17103293b462718ed086bb14d41ae52d3957e022c49752bf88d24afa962c46f02694abe1298c64a55b11a42964d3388aa34ca94ec2530cf94a3625e8caca50f145494e49f7864a27da93cc47b18ae11da935c181083a133a92cc469246b15541ba519f80724f028bac33902861dc2881ca13016f02dc50544b98a3a4ab425c4e9d8d920c6a747c48507391d16299853b0c6d081e13b8207015e16bc2b2874501c5298e181864f0cf5296e52d8a629cf714e429f829f275539467288b8705fa2af2728c2f105ea2b8271dd259246a4a1a452c8a500510bee17d928d142d0bee17782fb139d38d64fc8ba705ba2dca719d10303a92f8e96280a496eb2dd45658b2304d62fea5bacbe316ea) (ReplayFast.packedGroup 6 0x1c2431b435f81321672165c6230c521512113c3f31d41075e3888a628013075c00482cb01160e5492985570cf217ac5e341d78012022c16583951d0e075c33c88d1170e089c2c482f105da2b4a113cb87011600ec1ca835f03e237dc36c80ef234202ec5f6927b044e2b1c16e89ae8b13281c13a89ae83af0024045936e80130b2c01d83950bd6017c2c5823d03ae00244918e870b12276433c8557125224f45a08910925300ec165839512463a1c004858b00be08f40eb858913b219e42ab85eb168235ba2c4ce87004617ac1af8c010b1249ec083856d1cae0e3c0b192ed1add248e2c583950bd624a4004823d03ae28d449186e704c224a400483950bd62c9a491c14d091a1064491835f03fa4a94a404923924635bc2518fee925300242c5823d03ae0b2c01d839500be19e4494814d27e6193430184190cf61c24909495993ae0b6c502493d85ba0b8c5b949298bd619e42ab8b410ffb25e431dcd6f0936246a004c58b047a075c165803b072a17ac02f80090c761ff4388867b0c9a312424d8c3a8ffb017c1ca803b0596162c11e81d7001217ac51a858b047a0b2c600838300be0e5401d81d7001218ec2f5832f065a0c943fe887b973a32345e18c8f0d662faa3fec4a5170e2a7c5f7896d1d42324a31dc5eb142900261af8e87001219e48e1933f0e22184c2ab81ef14c619ec192832f0c761b9c2b6864d23ee19245a0838f0b3a0a6c1d78c5d0a0a1ff44ca946910f6429485047fd8ffa0b744948271161d24a649f849b12791ff63fe82710b5e3264494893511da24c42ed941a8ffb2c1c24d8b0480130cbc0fe8e87067a0cb45a080090ffa1b64374895911a248f4318495992b230045a8827112f525665c38e9104e225623fece8700460d7c93d8e9104e21ff45c38959938a250616e8b148ffb09c474388d10cd618c41e287fd0a7e0374a408ff121462d34709458b8076162a468ce870cd64cdc33385d921c521be1398ac0903b2bdc40e827704ea256240ec98504e6305a165c05f00760904165808c900725c45748273180d0f0613b827915990b2e1e0836304820e544018bab0596468492b86db1b99200e6c983c184820f049294799883211da215caf115dd0f06120803b00be0234299824117da075c011822706c600ec1ca85eb0726017c1af83c115e60c241888799068244243278a4d0856288c16b8113094211dc5748abf023e395a3facadd243a26921e0c05f04822fb40eb822706c60e541a8832f03e214cc2f583250fea0f041c787fb8c9a196418747f58ff603bc0f681f106650f0619e8023003217ac1af867325621fd43fd80ef07811fee06083c08feb14cc8cc85370a6a0e3ca1b848d0de6108c34e4799864e0904929853306c60e542f5822700be1e6436c86db04c223f494183091b120e3a3ccc05f072a1e64941831106120e3c32c86728f33075c00c858b80be02322c4c023003249d228dd0ab087242ba25ccb6913ca0bb45d443fb9f3a112c7cc42b78d7e484a13ecc0d12c9075e15b827d07f6075c2eb83950bd6089c25c8adf0a9a175c113858510961f6c1b3808b1892128424988e514620fbc1c18a1e897715b4326838e89730adc13e81d70bae15341ca85eb044e19ac25c82410976360c6b08f1c897715342b1857f10961f6c6f783668973075c15b827d0bae15341ca85eb044e12e42b1857f10961f6c1b384a3135912e6113936f0cc619ac2eb854d05423f8c8758f691b061f421fdc1d7072a12e41fd866b0cc63f741b18ff487f712e40eb82b70bae09f42a683950bd6089c2b1857f1bde0fea25cc1d7056e175c113827d0a9a16141fd8433072a11442eb854d0b0a212c3ed84b91ac23c7a25cc563007635e401a81371e250fee42587db03ae09f41fcc54d06cd0ade0eb827d0a9a089c1ca82b71fe6158c1fd84b907f2160225cc66b0cc63a1c1b190e487f7075c1ca82b71fe6158c13e854d044e15fc1fcc84b0fb615346b08f54856f075c13e854d044e177415b83f90b0a212c3ed8d611e450fe633586631fc20d8c80042b783ae177413e854d044e158c2bf884b0fb635842a685630afe212c3ed803b06ce1f4421981371e2d09f61c9827d20460e4c13e8feb04a6075c1ca90c90bba17ac113835f00763d3c06e84bb1566022c490427f84a6163c4e9800b049509f60eb82270bae12e41ca839300be0ddc1af803b0052175c2a485630afe210c890827d1e964abc80f427d811e175c2a485630afe211c3c18d2f109a1e6442588030e82210c8888d5d0466162c2c4858f1e4e368406e83f9014e0fec13e827f144a000428d87f90fea083c3e786d5056e207a25cc549072a0e4c7f284b90b0a211c3c18fb70e47163c6ae44b98cd6198c7ed8fed06c709049b741d7872a0e4c0eb84b90e460d8c02f835f26a90d8e00b87fb0ffa17ac1b1881d01ba326448b481d8866431c228881c8ffb3d6c2ec8f528ff717ac50a84a118911c8e25c81d708660e54113835f00764d342f583c10482361c3918b3b12ca1ff4136832d17f51c8e64c8e571d0e058c4dc43c187822b7a25cc35f04be00ec90a41d786be00ec25d81d687832a9c138890286c7022c07781f116e9075e1e0839506c60d7c02f803b005217ac113839319321c8c045934d133e477c9d18c7f01de027452481d703e20e8c5528a230e0a129424d8ab5155a)))) (q (q (ReplayFast.packedGroup 6 0x3134374833121f614c2696c3350a2631040bb85171846145461c86ed0a12284c0a281e326561f340db8d2d24fe2ce2852c329064e409a17dc1cf0dd20b641698bb305b62e0a0cbc2fb17fa065c4fc50a392d2136c4b050a1a67a314a26fcae309b62b6a26cc4d91882313426f8c2e988f463450784a11855136685084e509b2311a850cc3509b630b2814c23f2839409e28990259ff2313462084e315013fe67fc8a8709b629fa811c62b1c1137fe6ff82a71d59408661f849b203f286426d8a109ff313742748c468a63144c29889f19ff2139c4f84ff994fe136453d4ff58efe1cd46c647f18096013405a453195021fc461745278a62149a5a5cf271f6d271e00b91ca937b079408f84e9262a4c4a4d7c9af137a12945a549af893e12844e249a3938e268c57584a1135d3fc65f68c1e9fdf03ec22284109fbb3f740a6848a9fdb198c1b387d90faa216c42291069fd7457493b45a18f96218c37b85af07e64c0c98785a10bc928ce38985ee8d4744444228d0b05664e622f7c5bd07fa17ba32fc1e901c116862d082710b5e07a405787030a160cec3e687c510621d2c8bf851d01c603848d1825d0d4600b411880930ac620ec32f928080cf019c51940c9819200a27f3c415263a13dc9c54fe587e607a49104fdd8912307c328829c9fb70004006812885cb0b94632441381f6104a7ebc4eb18993ef637386db0ce910b6230842c9f4b01040848465026d1f9e3f3898a8b0b180c23191e68b07177406f807b0e6e213428fc5850a3e160a6c6c02f1b19176e2ed86690b090b2e2b48fa48037006c1654ab780362ada7dbc01b25dd3e8600d92a49f37006c9e44f998036467a1fac01b07e9201600d88049d53006c7544f6f8036503a6d1c01b1b45061600d81849cdf006c7374f6380364aa2346c01b0d193d8600d91f69ea7006c93d4f4f80364a4203fc01b00fd05ee00d817a9e9b006c98848578036215a51dc01b14753d2e00d935e9e53006c9a64d77803635da793c01b23ad3c7e00d92ba9e3b006c9034f13803643ca768c01b2211054600d81508053006c014454580361512647c7c90f8a1eb43dc8c8e9d3b101c5c34e9998fe0272741c32d026139fe2fa8d03a7aa340c3534e7d864e04c273cc61b09ca1aba73ac03506d1398632694228393071c0e44dab8a6e36aa5c7c1df171d303617c8c0c804b16bc012422d845a4c22148c691052134ce2a98d329a8307ac6a04e4983ce45220c0c23d25ad01f60c0807c95a319245684d49846635226e7c2331b9d38ae1198e2a999708cc6654e27846639fa711c2331cf138361198e0c9b5b08cc6d64d0f8466343a709c2331d0537be1198e609bc308cc73a4dcd8466392237fc01b24290f0e37f83c2945f077c5174dab8a76505a390c1f90e411b460ec86d09ae30ce46b845438ca6150a6d0c2e31c4d361e9228e989b0b03048954d83a2fe1592323d2f126710c7692a918104b9091618d82450639120e2cf8776879714443f986470e52120c1e542b98f9a1fdc9ae4245848a0ae26aec25f0db606f48b94d2f816245aa491c2f90af2248a64cc4e3032519b616882cf0db219b2649c283191f3a7415f4c8d8e0245aa606c2750af23032641cb9b0cf23206327830898d304840918a6098cf1724a164c5d90ee312a60bc62b288d30360f583ed0b5a248a5f5c03717d5301e325857297df00dc07d8beba8960db24a8c58f11fb00c46b44885910a23f2401c3b1226d0f0640183c112a224125f3c8c7068d248e382924c91cb248c4724ba9803618943168d7697371c3c3394b8f89ce46925a8c70f0ce92afe32782d4918300c45774889a24a4fd2386c70d1bed1ac60f68b2e81a705cc341850d1da21ac44458889036e218c06985e28f7b47f43de48bfa1ea3e6421d90ca917b10d47cb451b8a36113c21b90ba914b12c428240278df645aa012c70504de179200dcb51003500865f385e4803722f40138021004a006c4528abf117e12944604b69a4ee14125a8c0270042009400d88bf093622925a0c073040d064e0ee8173032507260e486f2964f193c1684b15a222262a582c679170d2bde120919495eb11dc35f847295e315442d3885310fd2bbe6d5807895d31b8436b86769317159c4c54ad3834a11da563c6e704c12b0638992228c8b33647508644957f193497c40cb819644ba09dcd4d22c2043c09d4abb8606193c16981bb06a52ade299853b1b452ad64b1827317f12ace2758a809127224c2834aaf83e20d4a556d495164609a44a74aa98c1610ba518ca3112052a960ef84dd145d2a8e33983630cf52a7e27481df246d298e55d8ac104de2a8a524c4a1121128c6565826d154d28962728ae294470e244bfc65925e523fe47f897f12ca09cc56f48ff92fe09d413c890290df23fc4374923924609dc13a88d89267180c31b486f96ee21bc49948ff91fe24ac13b8aba91ff09d413c88fe943f45a4467495184ea25424d1c49f1345281e4b3895d093e258a4d6ca65133204944eb48e591ca26b24f2c64f269d274e384867a938f26ac57a84a315cd268e4d384a515d5267e976942d04c125fe4a79497159525ee29a93b492e3170c92b496d91f209b452e4959a32224f6089913a897312e44ac82e305ba2dda494c4a11901239647282731409248e46789a304f226b2468c4190b1705349f945898cf6) (ReplayFast.packedGroup 6 0x5cc552412b8aa634b2001c0030a2a02d420340038dd204ac36e80030cee102a0a3c5f7056a10048988c888007056417d8b8d0c7a04ac05a8003028e325c0ae81d308d2381c6548cc31c5e058c2bb822f0fe22f920e9c12b028e057417d8b8d03a6165c70341d38256051c0ae81d305f62e3431e827b0a5a38ba13dc0030462051c0af87f1005e01e43998753016a15da0e9c12b028e057417d84131719057600182fb171a18f40e9815d0a9a08c413d41d380060bec5c6863d086605743f8889704623ab20e0c7371b19057601b80b5197a333c69c94910aed04ae05a851506f208940ac81470256070401b854d02ba10cc203840882bb0bec5c685130c7a0de41128147047605740e0851702b2074c3768265016a149c66784451606094c65845278a9a00dc692451786ca409a0e0c2fb171a07042cb85138a260de40a382251bd2056465a87f1016a1b7428a86e90ce6229c331871d1b19144e289837903a61bb411d826502ba056405a86dd04a6145c2f48ce10bae2c2228bc379047605741298159028e08943f88ff50cf9144e0a38159016a1bb436e8cb10bd236e42eb816113ad07066e48cc303a602d40e080e91a0e036449644478bea0d621bcc159028e325c8d785130a9a32a41bc844706d9144e0ac80b50dba14543748cc3080e05845c389a10ce608c46484447a57a46bc28a8517088e16440ae4447816a140c0ac812b0a4e47720e7c0b50a2a3a72069c53b0c6902d605a80d3039e1bb40e982410ede057413192b2816b073c06984470dba1ba40ac867302ba02d411d830f0586164a069c1cf192e051c22380d30dda1b7428a85130dca37a46de84532856374c1ad85f50e4e32d412091af02b2366423b85e91bc6163c2e847278dca051c0fa802f0096111c6f485130a2a034c6de942b1ba617d40a380fb06b633dc6f18d9902b2024c2a4858f02564762372c20503a61bb413284470dba1ba42f4867305f62e3428a8513190e176e196832f0a0917462e8812b0bb60d6446185d71b31176e2a4812b0eee17463e9884f1a8a4e3c6e44593828e111c0698cb91bfe33ec5b08dbc892b1c9c2db448188ee375a223c1cf05f62e3435f844702b204ac648860519ca051c2c98363284a484c654865d086612046618cb50a9a08ac20444818382074c07481590462213481344478c26034c4f382ad0f4a221c0a382fb171a1afc0e781d30382144c67d8363197236f4074816101b223a447088e30d061be4357427b82b21fc40958515028e363424a827a8827165c66143cb8bd2321a0e7c9e70a2614540698ded285638440e78e1d02b2051c2238d011b3e38644f381cf1c3a152c09585130a2a034c6f6942b1c2217d41ad83590fa6210c6638e07235e089468e8580839f279c0698ded0dd20bec5c686dd0d7e19eca1240d3828e034c0ac89e705f62e341538e1d0c7a384400181cf1c1610ec61f41cf93ce340401985570006279c17d8b8d0c7a384435f86dd0a2a1ba428b867b087618c495f853b1c0e51841c7854d06da32f41e580450fba08c49df40d3828e056409582a701f207e437681d301a609041b191af24a6098c6dd8e430a6634a46f4818101260d5401b94611b2e397c129822b00ae32fa069c14702b20a0437681d3039e1b740e086e90dca324410280e905ae034c8d783090bd20cb42098cb50462409a209c117195208ac42687a10bae3382069c1c103a603a40a3811719220bec5c686bf0c7a0564095822519ca32a4813884d198632546678ca506f215342fe836d0fa61f5440388451fde104c2c085db0afe120424e84990bba175c2e88bef1482238c0c680d2909b21342a685491c7d2136025812b0a2a349468380d902c2363447188df0e6e126442685809a4b04ac6928c5ea04f056465a8dc900961534810cc5f1d5b463c6c64ce585f6165c5c646e582b20a9c1408ce50dca089411d8d971bd234a406c8dbb1bfe0b9612985d705c91b960ac812b054e0a048d78e431bfe31bc3ea88450dc936be47188df0932239a6acc01525d134fe46a82db11b1279e37681d302b2051c15489e71922057405a8d291bd2098c7568b61030233924f3c2d90dd2073c10282d50dba070433d89e69a5b0a9c90f4ca99a5a00dc0188ca89a5b34fc0178cc28fa3058c01b93ef0fa132ee0b19200987f11fc2db939f26fd2d4601c813090d3063ca3646e59ab237a231fc0791976049a2dbc47f22a514c606d8b548a4f08ac1188cb4879705840b18cbc845b08b463742fb87960cc417d851320410f2e1e584d70dca1b74298863f204d142613788688797144c1e58bbf05f6126429343cb85f6144c1988c3f0932428217dcb831a5a2fe48528bd71076142462590ab0a2631048528bd702ee34b45fc833505f62e0c28b8c230a2a30e437681d30662313437d81491766098c59c80b90b6e2d4425983cb21592d4637681d304c62ce43748dd31b5e09bc133825318922b741828c9116a142b650987c5265542ae8528bd71a5a2fe45c184d70dca1b742989027150207742848c4b0c7f18ac3604509866a145461c863f05de1c044f785090f890bee17d8bf91a5b0cb4197902685f751448528bd70a2a30e419a82fb1a5a312c31f87010a121f141a4883b83c6284a284c51318821a2c28b8c2303a6142441d85ad0b6e31249238b389a5b2e0c8528bd71a5a)) (q (ReplayFast.packedGroup 6 0x36ae29f8daa8d270fc4927407d8d2601f2217c4bd08ba14d41de80230a6e10ba867c089010600a2204c20508110f0e25283c28bc31bdc2f04cbf83ea32fa5aac03116a943362c78af08edb0ce43b6480387fa200a511ca23183d1de61188778911b22341f79483184d432e4a7897517f12ab6719830e94632ab45184e078892381a65ccc2f183a0fbc4ae43fb99720fea864cfd120da16dc8444e07889e381a863c47708f613e421842e1a2aa0b8285dcbff09d229c274cced105a539ce0148f291d3134a601f90f88883110469490ce9c33007410f4af589aa10b446149df8652458457a42ef85de277a520c28302e2323a212c425216d278e4f189d493e7386450b49e3947e27cc4f18a40821f043c0ea42e193f20b844f04b598c0a484a499c93304052aae7398aaa96370c1c1994b11989a2ecc3598bd6960f2d6c5888b59160e1acc58d50b782a2123267bcf1d19ed42b60f289f8956f1c2c55b85e90b723872855ca8518a63a845ed4d25a1d2349490586eca14b345c27284e7150d419e32689d297271c2c6449359156e2e4c205801aa04f3c7417d4c0b98160bea7fcc70f156d3fc67b090fa9fdf026c1dc406180c2087a7eec1dd06993eb61bb8c128d5b1ab404240678682019a5e4c5511792169a7cbd4351f2d3e9e102821d08130a842044f97a6ce3c7278fd19117da4cca75acff123213abe2a588f49d5b46d423193f29d4f070c04e8ed097c700d45f18e749d3b32043394e6b965a2fe24f8d01f142513864f88c41185e138454047618a9a1d841b34c37829a30da569c50515a613fa5c5d13b1c112206521888108f6345c5c54e5f934a129456e4e43a80e30ca71fc539071d23d611888f49c67307c704499582c22652717c38b005138a600b83ba9c3b006c6f849e38d66278a70cca1913d61acc4f04e118a9a152482f4df59bea4112705cb871a27273c669c4a5170532f60b181671d792f166698cbc96cf194c16b4a1b85ba2f1217ac2eb05ea2d9a4a0c1ef1a250b7e50d82df05ea250216fc2df138933de2ce8544986f10642454b4d986e52045f449c193822d345ac469586461a5467b4e0799723eb26ffc9af168e27042518b589bf7164c2cb8476927b24f48a04df78d2a0c8a6f4c6e11bd137b67b0867285bf0b7c4d94de98b3a194a6f1c69b1cd5374e2ab86789b9316e46524a499492233a0aac01d02a9369e90c82228a2b369c28a4dbd837e07440744dbb9bf6485a6dcc593235936be20081311ab236ba516cff9145936be01180cc8437018410d4da7859a0b1c12143218dc20c8416b4cc38d72330a6cfd19126924b8a5c6c01d171936666238c2e9b2f22040144d898e12149a6bec6590855352e0048398844310241104d2da2ba3f72694c4570dd93496376845b21d1347608a8028971b00545c64c0ba50e19542a24c0589d22982495c9d505d62d9a493c92b11a60b8c4934c0383a625ca4bac3ef17e125ce601918b1809074e0e984a1092e302a4a3c9f90cff19fc5fe493b92ce236c4a78da1127124be4ba892f12e624ec35989469a0f0e741d083fd242d340e0f288d89a03495c36d8df699f70a5c1918cf78d321512672cf0d1e05338606c807a99a747440b18eae999f04348f34cc38d7a0bea65ed1d11d6932e62288453089a4352329c6570ca6151265ad39d1b5d32c60cc860a9953171c2e18ca587ea37c264bc59b05f53256337867105f5055601181549607045437f4a658a26067c0cc8b02935b29944d68a0c992308dc5524c898dbe1bbc2f44c87809a50ca5f7ce4d25312fae332854b19a52f9612083a097273ef494c4b8d803e39ba0e0c45102c2317c5f587dd001a0702581c15503a92b962b08aa495630fa42014aa98b261512552c54d1af924ce00c851481df07c407748f58096158c9e848ed820e00a246ec55508c624ca466c8dd11da234c09288cc91db048409188ec91bb2374497811f11e9286e5c393ff136127fe0c284d093f7071c0df81a693cf007c21849dd837e074407749ab813a00a24d4cea909991d3e0b1874e934f41340c78f2e91c7054424548e1902a129a46fc35706b6419a39cd3ad18f61ce228ac5150539232e2fb8d028e9f0ad43a748c39d52134a453c0331726501244ac47f01f617d49d085b6910f00b46d3484d93f63362032c44909510186032806103a914c6018853080f3013411c80789067152c887407982be00bc03c47f1a692052c21847a188b620cc8d48c5a8e4f123c21392928e3b12340a681368de700e420046ed8dda1bcc7d384551f2d1bce21e843f1f391bb64ee8fac8dd307741768ea68dcb0eec1dc859b09a1060e0ea8f630801019e32c81531b1225640148f2903060752001c00300cd1b7600192b88597000c165463d8006497a306c0031551182e0018e328be3000c71443dd80060f722e8c0031195165e001860a8b27000c91e4577800643da293c0032511145e0018a1a8a2b000c306451380064c92086c0030219140e0018f1e8827000c8fc440b80062252204c00323d1101e0018d4a8803000c2f84379800644ca17dc0030de5075600181d484f70774955920e83a7280c24989fe839f073c0e98ae709362b920e9c4a11561073e4d389a9092626aa0aec011000a029a001c6dd00061ba433981ce816b159c3bb400380060d8c05a86dd0dd2140c33d8b8682b3) (q (ReplayFast.packedGroup 6 0x271c02e80e7072e008c5218cb1061e1c4433986490c9a016c44c843100a132c602e804500aa271c1ca8b4f955e38ca02ad36f00a92bae2cc83b680ab0c44184805d008a0e5460f89c7072e008c52192530a6e01546cc864f0b62355460f80bb0046007400b847708f610c40c2d49b0309015652190c71b31011602a803900ba011407380e501022d3c65882e1067a2baa658c05d008a0394073805501020e545a78c57007237045754c5780720c3c184833d0e220de43798cb1026e19349988491195a46d25a7c04500ba020402a803901ce03941a08aeb86f200a202ac05d072e4dbc02a466198ae14fc99340558cc2015402e8395148637c46aa867915d60c2419e871105f619346cc4aeb9486307c6cc49c980b22d3a4dacf85212a0a9c81e44b588ee11ec93c84bd28a905e61a08ed1096a07540bc85048cc3015402e804501ca039c043808126de11dc33c937d021a00a202ac05d072e015402e8aa3008a0e54330863310820c3c3868a6921aa43e48274841983e375a330c05d072a01545218dd7183e34b41034055a6de01741cb8055061e017402280e701ca021c0408477151645745c3805914d200a419e810c8a07130421840558682017402280e701ca11dc0868087010200a2022d0f7008a0cf402a8b5103de06642814413865e18ca02ad36f00a90e062cc83bc840f0c3c5458b8715d6272402ccf7720a60a9c819405580ba0e5c5218059141a01541f58aa300d62b5c4ae8c31175a07841038b33108226d202cc04500ba0e541cb8aa30076494c046853500b249e41c08df115610e0623b847b065e0cb40c3d4291c11015602e8395183e01140eb8e08808b015401c808d008a494c6e985370612193ca088e4680ab011402a8dd281533a048024055808a0c24327805d072a307c1a0839721ee2a8c01d925306c6023429a85371be2355402c8e4708060fa414f8055077a061c8f3841309a2068c0f94055a4f211dc29f83af0861014623b8d98808b01741ca839707d601ac1888a691b8636fc8218f2f208a41441c08c63006a002c022805100aa1f74046874300723ddc05480a703b6062c3304b21889211447c14aff88a210dc7c049b58076031a2bec8cd04ee26b2077c9b504ea09ac57f405da35e01746a580ef1ba62c821dfc57d097a117c011835d077d374e6e9925296432c840778a6920863cbc01a905123361f743a190431e5e00d406793ad2009435682184511eed24665d189189ce7526423d4ca58c6e325e9e985928b33166464b4919839e246458f4c7f8b3217146524b0996124552077cc7f00bb017459080ef21aa52126cbcd971691108e21193f2852b0a5416b4c7fa35e352c63f4e5d807a496263fd1af18fd365e25e91fe9b0b44bc01b80351e1d31fe1848311164231fc327805d24a60d8c29a8d550b6252148ef8d851b1350c4a174d859486526c23d8a0d14f6345c5be8c8d823e3e0a5bbcabd166b2c041358b84964b0cb42824b09a30625941f78c2493bb2dec5c283ed170526d65bb8267161122066c4830887cb0b6433c4399966a126c59c405da35e017202fc62b0cf101766a5839907ca0174590805f110200ec92985330aae19e46f886731b0a1c449f0830912b239ca440c6e71b0a12ea1f2c39900ba2c849d18bab17da15c404382b30c9e02fc1f293e1091a477c03385291aaa19e46f885b1058622047a5406782122d4202ed1af1a962c849d18c7f13ba2a8c01d9253235e01742ab89b5164a07c420988c9065e07c47058e0900ce0c3c545832d1896317419290aa964b0c4472e4943820e250a02ec39900ba2c845d58bed0ae2021c8d083e527da0c4449e8e72936b46841f2831114d2412482789b518ba15e45e34b21807646bc5924a6f94de2b724e4c2f114190ba617489c89543236c50a83f31425295e5c2892d07e62e0a526cf1b1e663cb461f8f3689a731dc4c38275134506160c284d3013a365a4c9d42d07760ee434b8c9492e72a8452b8275149921965908bf28af700244e388e5103a4cec4c941d383a625ca1c0c3eb20a23cbc821904f208a00d42a8836b0ac21f4c3ea8719108a21941c0847d196a02c42bd849d191a27e22bdc57b220e2ff272eca8b14d2313c82890490baa413a592ce5d01192c8613a8c3083a710cc0e981cf04ea24a64948b21147924a624b892892e72c7c4b98275039d29ce5928a72a2ab258c61183f11891441e2e98d2e9543441c53a49a9883626a2222cf5f1f8611147e542e185c22a82065c0cb08054526617895d07e630c25a7cf2f20a6410c5a790329cdf271c87b8e6f110944de624827517f12ef67e49065207230fc83d4a9b8ac635e2545cbbd209e198c829491984d609dc48c48f9951623e41f78a9aa26709dc51a513190ae0f9a897cf3100663de288bcadf12060fcc56e510f84d209dc59d5109950629e41f68a80a20f29341338a5c94af29341358a56a1f330cc56b857918610a1601a82849327264c9ce8277085543de00c91eea1e715e44b350eb97da15c46c350e98b1a2f22870cd99188e30e424b8a129547438438793591545025e3cd9117012d43869ac803b230a17ac4e383952676382286ac53524a5402e9b880a9012a402a0a3c2a9028d160e11b85828b4309e42d04e798df239e23e0c61b0f8137262dd8dc88f4300dc3d04fa18a6a3e82740c0351d01) (ReplayFast.packedGroup 6 0x275656e8a2515ad24a60258563125127268528ab318990bbe5fe82ef16e5174608385d0938f34fc49349c3867e4d4457549b7a30a28c2356c6fb0d59268e76b82531dbd267677190cd200925c601a899c927b163c4ce485390a60daa179c1cb1d4d021e7288087139e0bcc50b441d883a2a320aac24302a9210672189e90942127c50b45db97f212944fc415582aa0e746838bed1cc2488c3898a6902aa0e841ce83fd17da2eac2df8d07127a3d2c911870b0e26176c73091850fea0e745d5803f284a36ec19388e51082261a494d1e30afd05569ac815528461fd248cc6270c5e1512472c477090e1bb20aad42315562eec5558713282a0552470ce732855137656e8acb149e2b6c26e85f891972c9c17048bf957e0b8245eca1f1219226655e8ac9149e2b8c7508adc9083390c503827321a920766f185048fcf127c25189d48f8332f45b54061881201820aace5102aa473c4f0477589ce348a007d1c7001e4122379c5d50a3d176e2ed8d068ddb11dc23d84851125196e17d82cb0cb51b7632982d08d3b00c403a460b8a9a154486045db873a45045d5457d8fb2198c470457b83c6272a0d6c4db268e3f9441481ad103648e22b7c3ff1ffd151e89d8bab0912122c2b78e768a07020414f43e190ae0f82269d0f5117e113445e44138ce2164c20943fb9c0e0fea260c47f0fcd110601c81a103361b72215c12502462642209c69d1929101e3ae86e8833b068c0ce81d480bb017482742fd88f6140c23b42eb8cf2193424889d311b905fe0bf8cfa85d33aa4268429d8baa423a133c5d51f0d074e3738de882f314cc9134155970e0a745c38ab905d62682087cc5d00a9039e05c926681cb00dc91440c794b209ac541405b95e6016c4e1826714090206085810e80bb175482840518b7615ca022c379026d002602e8009067a014402280e501ce0cb437940458012014487b832d16a100260288039008a002455180c7010204dc081842703a50206063805d05d2039c072804500a200e40048081080e19e47268467092205e417e8c0707ea4e0c1bc86f3030600a40aa83270c9e39ea0bcc05100ba0ba407380e51546011401c936906f2060c014817902a9101e174808100ba031c07380e515460114028803926fa0c240c182c916ea0bf6654941c818f2a8c022805100720bf40638b7485fb494c2998045001238cc8f642e99546011402880390eea221473786e7195215ea028c05d072e014210ccd250dda116422041858c9e19ca02dc275136d01469b78219030a016c02e805101ce03940228aa30cf235546f88309067a1c4433984070c921934a0e8ccf1746073c216826b141a2d1c24d8b448433061402d8051008a00245518aaf183e074a0c2c185061e0144551804500b6134c38683251a02268c63b826b135e2c1a0c2c05b008a002442040879ca2269202dd36f00b6021c33c40cb82fa032a0bccb75043225c41fa410d823e28ba043c10d00ba014402d80e5010e02041b1832f065a11ec6aa81850a0903be0778a62821b01440438aa3008a017407280e70612016c32790fb021a2dd46548f4a821b0d04011810d02f211ca14ec2fd05d1032e27c910a80b7016c02880870196494c9b7853308ee11ec8f68e09008a2a8c20a80c7053a2dd2065c045001238ca02dc04500122ab2028c0cb1ba60144065804500122a8c215841300b610ac197832d09823a4474682771345130621589a318ee0c942be82771f2a3e2c227892e8857239440e84a3078101460658dd326de0114551842b00a211ec23b84150bb510ae0228aa300a2011455189c7001200ec73786e72675081e5628ae3149e1f0456440cb8856032c10390f7008a2a8c01d925306c6023429b8df1171a479c48c442d92522c7a215c207138e0114004864d00764cea065d36f01950b165ce89d709362e52065c05d08ee081c23d8df126fa43dc4e3804500122a8c0658711236a37ec21884b5080613041f481bd00761b72065c05d21ee271c0228009154622141848c1f096a032a103c04500120c3c60f8aa300a1016e60f8051996a44cc215404580ba011400b801d0046271c05d80e7072a014402d8b51026e3d8c10382c5221a19e417084671b82124430542c5808a008c00b805b026e10cc5a8818900a2271c067805d072e023c1968a691e5e2f8c821420780b601741ca8c1f2462014433c8e0880b7014402e8395072e016c216936f148619e41038d2d058910b602d805100ba0e5460f936f058b19e46eb429d8e1a2c9202dc051008a271c02e839701760fac02d82c508660144022805d072a0e5c0118c15053a4dbc54586791392394450b42c580ba01144e38397072a0fac05d8051183e016e9b78023151619e423b847b170e494c29b90c7086213dc25e944f00ab42ac625405180ba01141ca89c701ce033c00e83970176008c047801700a22d4409b8c5703123d8c219937d183e075416282c9085a016c9d98054885b01144e380bb00ba039c00e839500a22d3c62b405b808a271c05d805d01ce00741ca805118ae008c00b813726fa2d447b181d505920b1460f8433019e0e5c04783110cba494c2a3853703120154216805b20b6418481a905f1196401a02dc35517c60d9c79d8f3d1e663cfc7968f250fa615842fb835880ab29345f190551f8640d461f905880a34dbc02a833d008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4382073c9531be235541f591850e1216c4568903b1bda193426b859d074610a42808ba3075e300c2168e95220a1f345a38c550fee039a6a0c5992909341e37082c7240650ba681d25116e50c2e19e8363061516262c4867899633c9c64a4c05a3224d241c74b9b84ea29c235ec6bd1961132e01693ac8393416c86885d721a5026e1e7809b09960722501cf851d4e3af24aac09b0775132e26583bc81a714cc069473f8e7e049a4a1ce1f128643642a790d6928715242a590da8fe3424c78582291ff918865c48c05170513162628fee8bdf141449845a58aa6188227ac54b0b4907fe0c784f4830f350450181e112a903260e581150191054e0ff81870e16054c6a886c108c206945cd8d07061a07cc6ac85ef068244ec91185e91b5e02244bb41ff865e061e0a98187128647140cec1a508e20c9c8b041878bd6054c0c383fd033a11c45cd830d062207fc3f883951c651fc69ac87f1047646420ffc1871736054c0ce8d0308e106760d2881c830f17ac1a78713067a2e6c0a983fd033a1f8491181ff030e11c20ffc461034a28ec0ff8dae833b2e6c18780090e260e743f0819d059234d20cec19d24463ad2808ceef211e416c86690109a0f320c188415382a617aa0ced3591a0e0b5a0a9c15323522e6c23b870b0bd20c440c3c1fd1e3a105c704415388f6061c27c8c891aa22e6c8d483fd061a0c440a98e09183e0e2494d81fd19ed054e1db83d1077214e40ce801d0482054c8a141879736061c23b51b7846242528d4c32f173611dc1968187830e11ea681c4151c1125c62c78970940735046818a028fe30e74a158d070fe24b925cdd3591735196e6fd865aa3433efc9bf8fcaa16f008c20c90b69a5b307c696519f84224bb2796cf0f1e7e0a9c79643e187060f82681c1e91a0546667e98f5f054e3efa372c6e5099d10f622a843d211506660cc81309a6b1b9c8c882d7029e517a1eec65707b9196e472847b0cb611da5cfc2311f952e5e75982311e3509f613e8d34931f2e5c24d8b9e918f231c4c7518fa0ae11447bf518b97f252344b14e8981124cea13ece8904f9460e60a8e08903b20741995181a36e0cca8b4c4e912d13d5e1348b009e0f3c1c7ab80d9210545561928898a26719ac6bc513193f22854897c27911b52ace36c8ab29a3b3d8c68e4b5389362d4a895d13b25c9428e8518962a18f0bec2b98ea88cb7141425f865aa1232dcc8828b828887421422190909ac32e0c5be84e5171121e643c8d609ec33d8433d4099813244c2792c2f3157d09fe115827e997708bc8634c918caa3c9220ec4f90839108e0a68422848b1b2412245158db2145257acea915e92d3629b8b4c92674dac49947d188a21f42524c451197523e60188c9091e7292448248cf8942233a2c8c59104850fc647c83f107e623e447983f0a23304bc0968028a20f0b7c74682711d2143e617982d29fdb152c2278feca1ef51ac4a750f59802375a86ac2111801431e3328832940b1b645024fff807e04da43cc03510f113ae2758d16955742dc7044151a16e05445554feb842e0b527cacb85125a09e45b9408181020a6241ec83d09113e062468e089e4b0e242444f1592d223c427189609db325a45ff827918a12da65b48332983309e460c4ea784623d7a73dc857225539de0b08eb29ce73824737c391183d394613c8a709c8f446479d4dff800e37fa5c5cb8b06192ac61c88ab09c0f130483d4dff82620ccc08293869bef04244714de99be2301a185c3410615374e00c93f10a764fe26e1cf1304be07146fb4dbf8ac6347a6ccce330619347e2a68d1e9ae303241f34c67a312319a555c6d9155527064e08cb504e228d26a5cf4d1c1134fe1208008999f022c004423f847e0022658c3510e292e365c68bf8926311c44988430852f3c4c14b8cce938b465c77249c19382509c65889c49a4b3fac14d498199f62b1a498d41f08f523a64c088e9126133ee789841f199d2fa67898be9199f1bfc12f4c5d845608dc76c4a5f98ba3e0a4c1cb3d094a26e24a4c92d14be2e1249fd4711c1123a64c1893f0d66252246bc8e711ae1acc4744cbd802e080a658c499094a26fa63bc177050635c262ecec501b23c522a0c54112d1315e13c8bf29817198c54d4bbb88f611c408491c4973b4164830843f20b51fc629d942b0fe12e56201838321c12e3659c826f18912d468758b5096d700fc72988a296cf00fc95b4b519e2614ec6c346538ca62d3a395c72b1a152d3ea1891c502060b5a111c223060a087a5a2cebd1dca3b843d08ef4960725ec5b3830c958f097c0e281cb16050a565638294968310d482c4987930e31dc1378dfe963f0e841ea839c95e732a41304aef97da0e72451c2611e26097c37386e30dfe041c4514adb954604dc768810705ad0a56789825f03960a5437f4473a2024574239483f8b5e20fa064c0c501912ae624d8a1495671b6c2b948f387da23ca556c1e116812aae502848c90e701f414c41d598b6154c439419b8342066c0ea4aa3802e4e5a4d5c38707aa0f344d543d7853218f414d808107ae4f4a531c01f27f113ae52784eb15c5287e36c8a1e949b44ec6eb4a2582fa133a50fc6e10dce302a503d471080523de14d93d30c790fc647c88f707e22a22502c6e10dce1bac60549e9833a141a429c8530b4d2676828899d2085275e018804b15dd) (ReplayFast.packedGroup 6 0x3142601cbfb0dee2ffa3abd1c31c9a16721b5c03306d61f743ab88790022049a0c0c1811f663e247d88c03185131862a68c609807300c0c0c1811d95300e7c48f191f623ecc5b08f9f0bae03640358c03072203b44b24c0383023b2c7d98f891e323ec42f58b611f3e23e46014c619b6a002c5aa4c5da5424512614c8f91f39255e2ee80dd12ad06067d98f191f123ec42eb85491ee64514427912118ca4abc12881811ed1300e1c88f9c90e74574692927710e52f868e4940107d21b849e644f59092216c27a4bd181b63aba5d1c1c5037a069a5ced21705a12d064f18a1b85ea286a58ec44916811a8e3e986a30fa91a3e2e1868e91f300c447c4a759b924a62477ca75183223ba58bc6df06821bac19e939092970a8419f834106860cf44888901162e094c6db8d9b1b66175c1418bd104da252a58bc341067a0d0c48882a112260a0c65b8dfd1bf215242eb877892270cfc1a1833d163a244c58b4b698a4a148411c93ce96a308c48918d0a8d130cb4630428b8d120a2c9644b4f9b6a012c7e04b47a35e155c5a8839c968b3f447da8f1b1d023f0a598cd0317052cbe81a8f79054e4182070c1e7068e1f343a580e1016230a461184db1841066608281989623032c1884ad38b1e452c8a24107820e39f497d4aa9955249c45254aa9823e4ff250fca1f09110bce17981d305a9216633c88368fa30a8c07c87d08f3f0c4c3cf420ba1523d04820901b0b1e082c77b802d01b24eb43a18859271e429a105d0a92036163c7a0904115524274853820b271e3f64427818122424eda163c0db058d2aa669f8ef72152429c2a48aa9213e326c8208fd90bae1de4129901a955342a48538d3f1dee00c447c904090a7154442948f98bae152447c852310a52a7e2a4857f24fa4512531cc5d1b5118363428a9e87030e04011860c943b08ec18849e7807e4dd24efc39d079a0e824e6c85708051a3e347859c931733bc609497da19e0022486cccf1af5061e070865f030d242685b8e2e888743dc5fc40d381a6155c554443d973a10f422140a9a0a23cbc0549042812b025443c4907a6e24a842d44905920a032c74e83108117022c065490586824de418648f58a6e14cc53193f0919f45749a89306888f0d6c2234153a30a054a465d321232122f613a82f70699224e00480ec851f00fc0f8800901d2380c8ad80bb017a23b4741810914de3c7c14740eb999e03aa1f6cb3b16720fb459848778b1e0932435c8cb14d120ee137897d004907ae0f5883b17f107ae0f590ac8fe32fe450982ed17051e6617182ed16c90ec61d891790b8a17047cd46ed999e49b2249d1850dda124c48646eda30a45f2249d1851212124c483870f1ff217a42dc8f9b119e2412249c6ed230a1c3c2f489091b92124c48246eda30a11f445e46bd90d6240235cc2a71afd0e361c6848e8ca7194c77840c9838a032232dcdd10fe1194e0b08f848197032c07645f19aaa40ea065c6531b22032c0f68e030cb615a42968d7b018202f41ce84bb007e17c487046538ad2032c6c88d59026a4d0c1ff8d550ca60e7425d90fb1b11194e09a8d551b22010423580070d7915a60768e031b22032c2b4813515464ec40f6832d064e2324186823b0a5a34a46cf45699c063644065865b1ab208eca188569065e0c345a793492322341c23583208ad3032c6c88e030cb607f411d865306020c9494a91851c1615a44f94653807e0c346ff86528cb7145c6bd80bb223116c674d8bfc8ad3043c2528b1089fb07740ec89cc853b177414e44298ad228721e8c4a510ed0b1e2ea88f4857311741ba414998464a5c59c41158bba2f82073c0bd018238fca4240cb81ce03b41f58d9105b204546bd910b0176135c27e80cb008611741c88327065a238c84882d91c1216c41828bf91766284c61c8c4d17ae078c0a440cb8572039c08a823b044a0b6419680ed019635ec6c8910b07a213f426b83eb21222b4c6c28189019e0c9c8b08b451e5a4664805804b28850ae608a832d01ce364408a81ed221603b46bd84d701762cbc1f582d9230a0ae4021845d0722238c32d42b99b2207b488580ed1af6135c59783eb05b246140fd8f290f32196a08ac0e71c06364411d82c70086364c15c81f1267e0c041a89159022a3ca420c8e088573039c6c88429060a0ae437644ff854e400a15cc0e7058e1564214845d01da35546f884ff0746254c1ff8e0327e6135c11d8d911b260c1435c83eb05b216c45fc8c2316720ae41a346b985b21ae4376c4751aaa457435ed03b285d1ae61f5918509ae11749f9865b971a16c68828b2c89ff16747f88b68886300b40198ebc885b153c2a4909488530b1c0768e7306190b1e07382c703e24cfc180835103e203a405e8e03073a0cbc32d86ed12ed04560f888c9230a07ec1928f2911ee0452163c0e708ee364416383051aaa4574a17847b08ee03b487d84f715a219343258431003e0c861ff92e2858f039c23d8e031b2208ec8c2830d0d7a10a4199832106460b1c4498e0888530a4423b847b01da380c21683ff08520e72216c6e713be0b5a214c6b9059637ec661865913ce0e3a107c563041d108e4c58ee681cf039c19680e71af607ec1988f290852364488584ff08464382214c23b061a25646eb40e784760b6442083051be250749a181fd1aaa03b42968e031b22039ca17915d27e6)) (q (ReplayFast.packedGroup 6 0xae46e0822f0ac60d0419e89d90cba35e215cc30b04a60a841de856316260d0419e8cb304624e2429742538ae646142a083bd06820cf417284b913b2175c9b993a705420d041a1833d1b6e0ae41298b0d15f60bb44d942e58ae6033c2a083bd054208ac6ce8cfd05ca385a2b9c54119120cf41de82a10456158c1a083430d7a385c6ce85d7153d15061de8b130616150465788f91b6d15062a0830b84820c2a2a0c6ef0dbe0ef42f482a104a6158c589854d06aa0cfc1a08343067a36f4480891312220a0c2a08ca119ba32dc9ee878c8a831bbc36f83bd0bd22c4c150876b01b232ac4a543bd9626346401a8ddb05420cfc19e8ea31b661544957878b22421d04427937116c616a215cc2a127ca37f2123c58f10a505ee9d0938480931c147ee40478092011c313852c824f05ec88540478092011c312852c808f049c95680470666091c2ac8c9b14722c0a093c0490c0618148d782250ab21dbc64d8043067a0c1c1238351158e36e40d98ef31fa242247c38f3d202a07d40258d8d06b603ec017871a80930ae40938559077a18c43388da3235e0c1c31b846f00924ab4023833313f6273464a42b98ab20ef43188047235e0c146c083070c6e11bc02492ad0ede3644885942e824f15643b780ed0ab20ef431892ad0ce2368c8d7863708de10cc46e8049044a1dbc64d812703120ae4584885713f6325215ccfa31e0a437c15c8ff2877b0cbc29684630c562e2a024c6b700910ae607d804b00e9049e8d780471635012602391af0ab218c41828d810c6e11bc46e8d510dc61b84956876f1936010c02483910ae60fd42cd8b1b024e06666c8910a824f2ac4064840280934ab48d785590c620c1c31b846f086623746a886e1008e1dbc64d80ed16363c4c0c48a39091a1ff47798f3d2102036c0248f86823718d45ef8c94820f3cf406d90808147118c96d4075805e058431f4049805a058403a4047867e46bc11285590ede326c1938329008e032c46e852d08de11a49a880a30236041c7c390150092422208dcf17132a3d62083c02d204a3eac7fd90e7205a43b4025835b01f6094c0498cbe81474094784404786520c9c1928c9b0086156414b8313235e08943b782d9008e045c0838edf1de63b5c4d18eb90146476c06e87851e0a1dec1c88ce4820f011c98c8329064e0c9464d80430ab20a5c16c811b21263cf480a8fd1005a07dc04981270efe342c1598199020e04d4186832308de3552123c46f0c65049e683908906b6326c7e8804b0e4a03d48e2411b9a0e4d4408d8ffb1e46036478a411b9a0e4d44189811b1eb63cac94e82530efa1e1c8d9824704923d4404785870779046e6839351022e036405182531e2a40b2051c8eb122a243c4928efb0f921f343d2876905560a046f18c991239011e1938c9b0086156414b83130ede046c0238ec91ee23e1c7b38f1704a64a7488991da808f0ca419383251936010c2ac8297062646bc112876f05b2011c66f8cdb1dbe3bcc76b89a31d72158c8ed87850ef60834786804f00a63c0c05180dd07223c12051c8eb122a160c4924047865246bc1128c9b008600bc0238f2b1f76405406c80a3205610ec3998161206201d40c792592059028e06c91af044a23743999030808f0ca419383251936010c2ac8297235e089416c80471e7a3f44024908911ba425c03bc04b1b1a198c093404999363f44025809303ee00bc8d7822506b603ec6b94047a35e08942ac80430e7e3c8c06c80a300ee01240238a0905723fdc06c8d8b1b1e00bc1c885eb1fe610ec0b0854112ae01d42c1c1dd1106062c9f342b991ba400433181610b060e447f940a386b622747fb818f05723fea03bc09303ee01dc39d872f1b1901de01780a3031e3fec5678ff7289a01da39fc04b0e7d046e7d78f0b21263ff48178f5b005e012c06c81f504a6024c475890f113e476c08d92c08e7f3fd494e47338096198c9868127a24e39f203ac12700ea002c006873f0145049e39987310ea61cf46b2812681bf036406f8f549217151c87544938926242a73ec2311065169601b845b0b4939ce0a984029c7f05c49b0926f2816222c63d8047036d38ce11d8baa9c5f3c1c06d80df1e7d387e118947a997f158c65f4e1583ba33c26ffc6631f9d37ee4b290f312050236667808c8b4b169462d4381897a1ec41c04df99f5208dc762498581ba261205ac35701690436381817102190c7e8c28299063e23dc08588c89bdb16bc12e4dd1823e0ac26dacee3208641148278c6f009a158470a4b558b461602330c0091d79179611e80088a63024c2a8853106aa163c0c6818b005a35a4429887f16aa1bdc3e980d1224231942d785e510ce06dc07b804918f510be217845d06ea005c00c86609b5f19c438a4d418c06117c31b4b4d8a7e2d3245ec1e3117907460e88d409353006485b480b8a7626a232ac3fd10150e3632a838c818b03148784da9840a0a84385902696070f1458141ad87e606b228ac6e70a2926a629b89a89b3f0c144f2401b803640ea6cdc4e90e0605cc34181590bb223ea6bfc62b207505ee0bd8d909a53192c33d497184622e5c7da89711f8534968938d8c9a0f0104232922c81330ef404c83b691b307640ed81dd11b1340e065830899df128456e4cc3817e35da5b8c1e316e21ba2614cef101b641fa601c62d0cf11bee60187050df6) (ReplayFast.packedGroup 6 0x440c103cea1064a27aa087c0b9065e4d0c10381f103b20f2c59e8b8718a6313c08f8c4b1b3631146258c530312382420a8df307a2309c087884d07470e8c93b43cb840e02e419784a5189a2e0c896849d188230e49658bb30d660c945eb438ba68609b2103c20701720e2c063c32d018d0e2e1969343132229ec542832f150e185409a863318d20602063c0c7149d081e0ac820684fb28544dc826b134909b60c4813504de09b2103c18901720c9409a826f040e2ccc618826b15ae4d0c136ce3b04d9081e09a80b903e209f40c08e3b267e443455782d916ee186c1038c5104d62cfa13ec0b903e218cc3a2933f221a2abc16c821d0022081c55e426f83120484506842b139d048608f812116f909b6319818082b30cbc05cc0b9128e05645c680b90b621294a228bc682b302e40ac894684af0e74247848908ba119451c4229923e2fda0acd18502b2461411484a5231508a605c882c82b326e413688da817308a44fc80b9230a462c1148a7502b108a605c9185045209b44b1918511b64614387849b0942257c4ae91b50c4a18b46d140b9845202e41378a1504ae30ec24d8b8c84af0e2c05c827d045209bc50a8257077a30c42508b8c877b1c24315822a871709f411480b904de28545c282ed18a24cac3e487cd0eba20c43b487f7071630ec3268b8d077a2a0c66c915713790ef613e825703da333c6f980ed1c0630941f58fad091d0e2e05c822904de2ae45c640b993f22e3405c815989422fca05cc38b17e250e45fd8b8d0e0609f4114825701720564384862b165a08ae0df864d011619da05cc22907162fc405c943917f62e34381827d03d616bc12b8ccf13f235ec70180bd0176446409384d717220ddc24d822a82b32ffc4fc8b7314e242ec08f8ea1109a05645178bcf07462fdc0b5869b24e62cb21c5cb8d04fa333c1ff839f07062cb215bc1bf194908ae2138bf484532c8c1a2822904fa26e458082b705da08aa15bcccf13720fac1f680f1098e0e62115c9b916720d1412b822b09422cca12bc9b716e908ae0df8345045209f4667822b167e18ac02f8d9f1a0508ae59c91050732136c274864d166e296498e81cb1af508a61a291852532462c6e48209966612844dc41d58812090a052c9a91c1100ae2f58b0880230894004800d801a00ac0088035014a0754104822b0cb6175c49e8ecc841300340ea8ed5014a0044015865b198e1f4c89092af1db90756052802b002200d4006823701b208a47fe8cc70fba1d0c9d68fb8814b00ac006822503aa08dc1148451014a3d920eac02b001a075410484511d8d082611280a483ab00ac00682250456114475d80a5a462113c531402b801a08940158237045246bc7f4402b801a0894015822b235e3b4a015c225235e3c02008c011001a3adc1158eb080233c84006c00d1e7600347e7802b044a46bc8dc83bd2126331c3eb87830fba1d0c3e991210aa2012c0fa8dd91bba00c41aa9013229e46c42c78c65127a16a463d83130d0a095c10486f701ea44a43bb85fb0be60a7c81e400d805608948d791b9077a08c444b87d30fba44843a1800d140648c47e8838b172e0f2c7da8b4512e20574664914f236231942e980d70ece4832006c02b04623c6c15b838b005608948d791b9077a225c3ee87430e6e1f4c1188fd1001a01cc0958fbf079603ec0ea91610de23ed2006c3cb0062004400680a502321a7215bc02b044a46bc8dc83bd112e1f743a187d304622e5c15b8fcb01f60f2e01883551f6a31ec03793ac856f00ac1128b97235e46e41de854d0462180c0b0836b1f9a117c15b436b831e0daa1dec3bd08a2280a1dec2252462113c1c541d5973e421a015c225235e3b940ea8ef52462280c2288ef31de208940ea8ef526da2e5c0159231140646bc772854d198e1f4c3ee87d722421d0c3c18edb1d0246c449e8c65275a16a439181db031e1a148dd80af0e8d075630981d514063acc1128ecf1de23bcc8d78ee508b60d542b18cc70fa60ef41ac8eda877b089477991af1dca331c3e983bd1dda17dc7709161062646c476d41d5844a3bc48d78ee5071648fc7798b97198e1f4c3eb8783077a3bb408481d50a562de4777846102650ef67788ecf0ac6111c76d41d5844a3b3c77891af1dca00d41aa854b0ac607d43318e750ec2075424187d287173bd48db8fd28403288c1c5820100510d0e11d88f504050d066b5913b242d0cfe331818084ff4484888827e80830104003419589c61a0c0b981dd0f9a1f1c3b487c310e2064c0ca9265096e478407d88a6867b0cec41f430b8ac62d42172c307065e46b215cd07f2092420c41b8f7e854306fc045824284a709c4057865e845f2b8c52791850bd60fac1298325045e1f344188cd915b9094e2f583eb113108be5658a3119d507365548a0d131204944d041c791b2316446341bf845e46bc0df822f04a61bbc36f82b90bda0b941508205039a1bac121867b0726123c0e342e586860cf44bc822f008615641ba8341061a08bc0e686df06860cf4756863a857308bc12981bf039a1bbc36f86eb06860cf41c885e9091e1ff2129cccf1b79071e0df86ef0dbe0d0c19e83ca837f06fc1298ce71b8106fe11792ad045e094c6e091af067e06fc0e383410dd60ae4237938d034e43ec58d42b98a5a08ba129c2d9162d08be1298cf504a62c4c01a83bd0542))) (q (q (ReplayFast.packedGroup 6 0xc9c12481c7042a0f2c0a286db0dce44c402a82791d2a03643e4875d0dd201ac33d92a712750fb60bb83290df60c9c1248215079644c44b28bfb176a003c9ec814300d6101c3e44177842a051436d86e722621094102817717f62ed46d0867b189d05de89884b903c202e40a28425040a08541e585c904a209e45d38bcf17e20ce40a183ed05061444058824905760cc43d787ab1db21fdc0db87bb0d2605dc04b9224897310941028215028a1b6c373867b1275109605c825f018602ac0a28c670dce01540fe81fb1e4e1bfc03e8425042a0f2c05c81450b9244c425c84031d0d12e64b28bb517b2310c61d81e118ed12de51a82791969085605c92cd00a9051602a80b9259a44c405c83cb028a08544b2894f127225140f184b71d29085610a83311db205141e59131017209440f084b904f22e9c5e7828309c6081415d87af0f561fdc3dd922525fe14be04b92450a571a4c5f844e384c202e225cc0b917f62ed45ec8883096f0a0c3e487ad083b4b5415d4215828a0f2c89882490666047c10a841d04f22ed45ec814302e20a0c06a8c8f0d8e4f6220ec1bf023e2e9c5e781430506253406a8bfd1a7637ac38485d0842b09240e383cb226225944a780d9127225145208e94828b0f2c89880b9064e098c9228261038e09240558205028a003c4b2894f01b224e44ad83351d2a14443e487cd036e1eb40b982bb12c205fe1408de2828b08f402a40d980aa02e40a18145127243544af400f81b244c417680b9248a100c00740d984ee092402a80b901b20fb45e79431238a07f40bf82151b85036606c827704920ca45e783eda262047c02a80b9248a4b345f883cb27722e9a06cd13104ee092408f805501b2090a124ca831ca223c206cc055017208441e5820504ee44c475f83331eda0fb40d980d91276092433c40d99d7e0364788424981720c4c02a821504a20fd42c382490f162f143a0888687db10cc75f8f931f2214b447c8f8a84ef02e4358832d04ee01541f682110796107220fcba90cf1107613b80b90d624914201800f1d0e25921f6c24300a90f2e25c8e350f3244ba13bc27701720cc48e9832d0a5a065c3198e3b218642bc77e88f9218909de53a80b900aa488c31c8d510b7e07ec7a5841d2756090c9ac821503fa33dc20f8aaa84e727cc4e741b39862315c4ae4055896e0fac004827704e6015432e80b9248a100c05f8d7b1a02495c1f683cb14d21fd436d86e30b8e170c0d984e309ae139c360891910c9138e88289468367015432e8a6904e60f2c1f681b30812251a25bc00904ee09cc02a865d017212dc1968325065e45dc9228b09010e226477c8237216512de139889311fd09de02a865d04ee0c42247c9eb085712945eb4277801209dc8ad80b884ef01548f582730856015432e8277178d10ae72f805484e709cc3899223017109ce02a8e5f04e6461455a91cd00a909ce13985db00a910262749104836706cc5ff43ed896e293a1e5d13715b906ce628827515c5031e85d8bf880ab02e40d98ae100aa259c13b8273189e2b045fe405583662b8406380b9230a02fc627800904ea35ec5fe9177064a0fac02a8b868367031c1e58009036610241f6842b026a123a25bcb9b1505123e283848f150229ec8528c691bf1123e28381211bf2345c8528fd68857461405c8a1504ea456c4fc440980121ac405c43ed879602e4654925683670f2c4d28add03660fb42508ad687db32a405c43cb81720f2c57191d3120623fc56f832d064a293c5648abd044e2b721e5c22f11fe0cb4192826904ee314450a8a8317b22e140f083cb09d231221e5ca15023e2f0496c83cb176909a64b488db11e225144969243023e09a45e092d912720f2e1408aba84d313a44b1422fa3a602e2063c0c7253e031c0d9832f11fd06ce92b80b882b31c2448240c7817216fc0638c4f15c209d41978bfc818f02e42e185c71c3902e605c832f03660564063918512d22cfc1348ae28367031c0d980b882b3031c05c81590367043c0d987e082b30564063918501720fb411784a509420f2c204895c845f031c05c832d0d3e08bc0ac83ed094a0f2c06380b904d2128459984099b921f821f6c409134905660ac80c7230a0fb20acc0c70172043c05c8159064a0cb4540869f04da312c509849d187244b4620841517ae1acc89d8bb287db258c56e8269167105660ac83ec8813031c8c289b904d2236a1f6c0c7230a24b47ab8abc8797031c8c2896715c209a459e41599a26031c05c8b87021f0c1c5f740c78172031c0878965221e2b7c0ac8c51129231241e5832d15050f2e0ed84e928c6313c99f8307142a06ec192811f17b24b64a4382811b622ed2087c0b9021e0f2c1978b3e8797043c0638917017225241e5832d14b10f2e1e5832516310f464c18b388797089c59c410f818e02e4138810f11e20c941978945129225a437b81710d0a258c0ef8ea109d2176447d811f11b5043e19680b8818f02e419680b9018e043c9a1827d950a2644135c4a51501031e08780c70171043e05c810f04fa0cbc1e883cb081209ac56e84a509d22b845578325158a521c564426b84d60fb2204cb39094a13a459e8aaf064a2c3ca438b1887db31242748bc7155e0c945da948717b10f2e1e58b3e87a32cd40878abc879731441358ae2821f02e4087832f1432273c0f88a131be6) (ReplayFast.packedGroup 6 0x1e645b2811f047e03545d6861b25460abc0bf8bb0847f01fc0ca81c716ca043c5d38a67027a003c05c932d175e1ba424b806b04f62eb2115c769018601fc0ca81c71772003c533813d017202fc0b886d1175a495c5d48df0832b04f403f800f00aa02e46c9821105dd04f603f800f00aa02e44f082111b2501fe0079185021e030c37d80cf00aa02e403f899113f2286418b89cf05b64f6411f87c90f9a27ac3d287ad0ed2495c6c986e70db608149a28a0f045610cc06a8a170c8206541608a11027a4c72115c9cf04de283430d92a3055e05fc50840d5817e2ea4115407f821e035453881d90186050c159800f00aa02e40bb8b73023e092492b807f0dce1b6c3d7875f0cfe05a4035827b04fb2fcc2508bf884f706fc05f8ba9078d09265b98bff14e22f3c063948681ab02e402a800f05c6461408780c30df6078c1a487c90f5a0ccc03fd2571b261b8c10282bb05020c8c03f8d908187030c159810f0172015400783290d3e461412480d5170a273c5b98b6f09fa1c143cc83490f921eb413e82051b424d145c38b7f06720ef4137813516fa0604225827a84fb364c05c42498566461405c8991150629c45368a6103c61e6474a82830f921eb415d82051b25030e06181c704fa030c0e3869f01aa382a061c329057a2e82007c10f01860924007869f01aa3e52134c31b1289003e08780c3001d097e10891708187030c05c85bf253e097a061c055017245c4108822f0b7e098c0e293591aa20c8c8ae80b9018601540fd8aaa801f003c02a80b90666099611d81fd03f60a5a06ac26904ca0354194848f17b509a6087826501aa015405c8bdd18a609a476c8d93079608445dc42698172043c5ff805522e208141088bb91b422862132c0d5021e02e4132826917ba0f2c8e98ed8879702e40878bff05b607748c292571b26314450c86e3040a3a540a187c90eba1eb437482bb00d60a046c8832284d3071c08780b90e12474c1348339065206fc05c80bf179e2f644f581dd05b63a540a187c90eba1eb4374928500d60f1e6818676867318a43118cc284d302e48e9810f04d20ca45e7831b84f22f62134c329128909960e38ba106522ee206ac26901aa09940e382bd93c209940e3810f017201548e980d912722ecc250849b175a0ef45d7426584ca0af4177cbb7094a2eca15ec31300aa02e410888cb275243f2132c10f00aa02e44f08211251e364c89840d5821e0acc06a8265062e0af416d82ee862f07744fc42bd821e099411f828302e202e41288339057a27e44b3864117aa27bc9b1868103621f343e282050d961a2c3fb87b925da0c5c4ad8097078e45c4584423fa30a08fa15ec171021e099419c82830172094406783cb0f9a1f1464787f70f7206c418b92ff0636025c36486cb248a0af4102917107da09e429543ed984a2c241e343cb821e09941e589ef142d0f2e08789f886730a0c08787ab0f521eec3e2831b0d860d244fc4265850605c408f81431122323c19c8bd5057e2ff436293d881ab0a0c08780b901aa2e4c00780bf047e047c16e833905760814726826486730a0c3d587a3055508fe1418171017227e450a81dd05b63a543e487c50f5a1ee418d86c91b26081415e40d5837e0acc08780b901aa0ce41e585bf2262340c11f8d92879706fc19c810f01724a648988d03047e507219cc10f017218a43118f2719864a6489840d5837e0b6414182b302e2043c05c811f0286323c19c80d50d6e18a43118cb081ab02e48e981d905b20e8c1e580d50d8e356c6ab83490bae2fea1e5c94f1d2a25921d1c1bf199e340a19cc1350c5601541d6870901720a449d5868f03fa3fc2134c31304bf043c19941c780aa02e418292cc821f015405c8875064a043c197934304e60cb40e3825f18a61294626425fa6860cbc12f827304d210ac5ed4269a68609a45db930b290d09a625286b31765097e5338a8514da1acc54341c7821e02e4197805510ea0c949a1827316ca2e1c5c48b6f0d0a46145c286f70c820ce405c80bf248a495c12f8b7b0b5608142888646821f02e402a810f1c164cfc18381bd248e003a087c10f065e0cb405c832500aa21d41348307038d09a6087832f065a02e4192805510ea003c8e981c784d2071a087c32f01720154192887504e60c1c087800e84d3015405c887504d212945db4269894a2f6c6298a850a7a521a10ac9cf05b627820bbc7991c6905ae00781458172048605f890c801f003c19680550172003c43a832502421c441978273028a05ac0e34121801e0cbc05c832500aa21d40908273028a05dc0e3cbb312c62a043b18c4a82ef048402a80b9001e21d4192832f04e605140b5c16b094a4c8a0b5c4a5215505166698b868243003c197832504d2048450a8a1913d6273c4c882271425048600780b922e606f40908a810942107c53d4121801e0cbc05c832504d2015443a8121176a2d945d08bb3044e2ee2090c00f065e02e4192826900aa21d40a1812117062f5c08f82dd050603546f592fb1a7504860df800f22e606f40dd832f0172107c09a812113d242947d58f8f1f520b742eb8b84801f003c7ca40d9974e09e45da400fa26202e40a286e30b9208541e58177064e071c124811f07da03644a78ba717e2003c19c81430a2202c403581690eca1d640b581730fe60c8c5fb869322ba0e8a06cc3ed02ee)) (q (ReplayFast.packedGroup 6 0x4cc10f8d1102660f7491d8d1a843f118428584e3185d07fe2858c2e8267087c1ee8e1304f637840998e230d52107c71581ff1f4a35220ffc6a90a1611640ff882510aa4f546d64133843e0f7470981331c56113c1fc8e26826709ec6f085110a1e142c217845d1bde0eac3f788150266352422984a70952199c0b08e0d1f1a332a099c109026509ee287850b04f638ac2768e23087236544048811065611ac6a48c9f094e332c3338f8d1c190cae13d852d1c5509ee01a8d26846f30bc286850f0a1630e420a8c40843f087c11b8e3d006a0f742478ea4846f0f741c88e591d4a359c2b0854b0cc61c644218b54843f0f74288850f0a16087c1c88397065609ec1bd8663094e203c40987190fbe208c6b383ab1abe08da1bdc5110a1e395466b804d06fa1f9440a8fa5097109ee288850f04f61f941bd84411ca90dee287850b0cc6359c2538ad91c9509ee287850b101a20546ca84a70cc63a2a11bce45085e393a10fc3dd0a9e1444286850f0a16087c71b8035092e12dc8cd87eb1caa1f4c3eb8e690e321e0c1bd852316f23a5c25e8c40843f0f7410f8035091d087e1ee854f0a1e142c10f8cc1072a333c7108d670cc61f9438c88151086129c9fa843308a6112c112827a843f087c27e8e20843f0f7411b850f0a16198c10f8e0502ce12b440c873719c2371a10fc663046e143c285821f1aea01dc4198d3d109600fc40b84a7086610e49ba8e2c843f08dc2b880690476087c1288da518ca1e14422851f0bae371a11bc2371b8d13f65b08dc68973143c2858d5728ae4f1a13dcd3d1c6209ec8f844b7892e0f742a987eb006a144428684e318b612e43ec8ea51cd220946af83cd096e3a5a271c44f07b912e61ee8035081512de25e8c20892f0f7401a88511d16123e227840a88830df40268cd68857003c6e34425801e373a1fcc50f0a16198c253944907f1102e287850b0815107e286850b1a6611545ae441d8aa6316c8d587d50a4a4472209d14d1acd102e2be8c5a88130624a1844078a92004496843ed8a22143c9ca43dd801e379a1e0c50b17f10de61708db114d10d868708e611081006e53983c104a2006a13ac7090d1a030a090cb33003746146178c31080e0de405f8121001235ec506813506c20d1413a83ed09ae138434887c106220c24384852707ba170c00d436186f202fc09080091af604d420385071a2e102413a840b1f06289c1b08a8e881346145148a9118f231c417b840907d6224a205cd17141a0fb6203837904ea0bdc2fc849b07da30aa203c12115ad100624d8c2a87db4614599856f14ed0f2e1e3857486730bb45be412196660484667884116660f2c11d83391f7a495a19cc84116660de41a28339017e07f46bb86050c020f5e6c8942e8797364c59943c784de29ea1c0c0c30d2209a21bccb3317e602fc0f88ccf01d10c8e5288ae7159a1024576431f8e02132470a41bf837e0e0218dc1bf1a05046e0df811a863306fc18f4317837e447a17dc1bf1621034e0df80d2811706fc04542ef837e287a065c1bf01950b6e0df8568810306fc04042cb837e23da160c1bf218d066e0df819a857b06fc1eb4061837e0182157c1bf082509f60df850284f706fc2204277837e1662134c1bf15d5097e0df8c96849306fc4c9423f837e36e2117c1bf0a2908ae0df8a64844306fc110421b837e3252100c1bf0435060e0df8182800706fc00141e5837e0b2a0e3c1bf0c7906ce0df8596832b06fc2c9417f837e15da0b5c1bf119105160df8516827b06fc289410f837e102a06cc1bf080103560df8378818706fc17d40b9999e48ba052d31d082a2d7a022c1bf27620334022407f93f201cc565405583ca0764540400f80fe003c0878055017203640528bfd01aa030c4a780bf205235ea061c07f021e01540528bfd01aa2dcc0e38ba7017209945e7828313f20b6406c841d00fe043c02a80a517fa03545b981c7174e02e41328bcf0506030c5ff868523a62fec12887af0f561fdc3dd92ff0a5e0c6206cc07f021e04f406c8bfc827b043c03f80c317fe02e40078327179e1a142df816b05b21bec2e185c70db616ac0e38ba713f22dcc97a8bf51f3609f206cc10f00fe003c0618bff064e2f3c06c8ba70d662dca06cc07f021e02e402a800f0b7e05ac06c85c30b8e0844898849d17ea07f44bf40a580fe043c2ed407f817204f402a825f028a05fc05c800f0c721b6413b807f00aa0294867417f8172488c09e414580fe043c18640a5814a210209ec07f01720154087800f02d60c3410880b923123e8403f8055001e05ac06c84b712b2080460f40d9817e09046bd407f801e015405c879d045e035416c807f021e44c40f18e95103e312206ac00f0172474c0b5407f817201fc8e9800f021e015405c879d226101fe03f87c90f4a003c02a80b901aa0364117879d021e06cc7ca81230c3604f415740d994ea1f243d6807f01720154007879d021e3e5409e82bb040a036209ec00f05060c9c13440d995e602e206ac0c3001e043c02a80b9189a128461a8a750f3a3b62061c331001d01fe0e3810f017201fc49c91d301b101fe0a2800f821e030c03f8195038e299c5d38bb901aa003c77d40d5832a071c09e810f02ed003e09e807f032a071c53381d901862ee40878ba7001e015405c87c90f9a1d743d2876904562e8492b86e70db6) (q (ReplayFast.packedGroup 6 0x6ce23881b312610b9e33a8ae90c9e3e9a14fcb21089a3de213dc179071d041e11d8bec81bf037c083423791e245a44b1421f983251ca09dc21f027508ce31a864f060a162209dc60506520a7c00c92350c0a0ca414d86bb0d6e04ec29385570c6904ee3028329053e008c8b086bf027632741988d6d001e134c1e5421f8c0a0ca414d91612276408a0ffc18f1efd000e00184ba800b001419e41ef800a38fa0f2c0050a6106de002916e836b00143b641af800a45d20d4c0050f4d0686002931e82fb00143b94137800a06da099c0050e510406002877080cb001436a402b87d600aa01cc1e5073900ce4768e988043158c351400b8ac23f12002c50d0a163104002800b00660d94099802108be12fc0ff85070a16284c28585111846143c61c81330946312c7a7821b20cd0086287850b187214446118383142612442448c4b0dce128c0628c2f0a1e142c61c851118460e0c61b897d0739001600580050a16003c5408021031e3752010c00f007234c2005d41900721094019836504661b4c28681a9036a1b1c287850b001628e46208c39001e05f418b81a712c607bc1e080850f9a1f2c3a5886307fa0e0c62480210bc5002e286850b1882506421283fd09ae062401980050266184c36986cd0a1e142c27d800b1872003c6248c4d0706019473685e10a9a1faa032c005006600d4288850f0aa2466c3f587d310f20194722400b89f613e4a0c842507fa135c0c48039000a00cc01a85110a1e0f3425e81010aa2466c3e9871910f2002c1be8d431ce2392a080c03900660d94099861304661b4c36686c70a16356c72c83d907ba31c463a85df10be1aaa01cc133026e180c0809213277a040401c83f6826f04049de8039022e04cc285855b185e04dc0d086b509aa070c285851118460e0c24541a1822e00e49de850b020230bc09b85111846156c283838317c104de28581330c261b340d781a90d8e50345128c4d24822a02080d3bd007204cc287850b08da119c26684cf0dc2070c98e8c38807314442858c23084a0f341e7855b034200cc1b28133020232b406288410c9a4cec01c89de820310941e681370ab60684286850b0912124424586e1038613440808c6c834304dc21281330a1a142c233855b28320f34244848b0dc2070c2688c40826f143c2858c39084a50641e68133251a11b4248884081ab32743028329242501960058ce28067001403280d51a7a04dc2ad81a10066087a080cc8b094628da019c189006614342858c4109f230bc21d8e2d020212f4712421f80ca156ca0c8383026e001406a81a11a7a142c7188a390916113411b41a19a7a14442858c230266184c11986cd035206d4363850b07fe0e0c7108963001e2a040c78e310d7e141c62684330d5e09ec3a3406581aa019409b4101875244e46b1406582660e5c1c881010a5a10cc23484630342329c6628ccd15aa01920d0c1a104f6327c72541a182661554286850f0a16350c6ab8d531a9e0fb43cb87e50be6205441284a709e21974a29410182664ab41cb80050a5a0e4409985110a1a143c285843308c606846538d4f1a8604044b58d3701ea3534696935118f90406288850d020225ac19541a1831e334464f8e84826f03547158d49026e06840028e23031e04cc2aa85110a1a143c2858a8915322a5c1c18997043e00f40b08cca843f3dbc1ba41a1826615546a49259003200f46658c9f1bc2180c217858507c2506209bcd490266143428581371c4606846658c9f1bc210bc46e8c091881068672e8132826f06240d08ccb1c4e087c4108136843f1c646b383931b9906866a4844d0266142c0b08c9f1bc2118c51340d58266068406a83910855035609980d5222a38820d0d1151c5504de099850d0a1613bc27984350d3e23746f040d581aa04dc71e8e371ace1c6442185611c6e04cc29484071b8d04de1ce80d5a22a04ca032cd6707da335a002c13300ca33a400291151a09001600283a71a22087c0328ce902661434287850b0aae50c467c93e31012203440887d9094e346c335889719fe2bdc6514005800a3424687818901aa04dc01883aa826f087c20f40d581aa345410f850d0a160b9a06ac21f000a34240328ce91a1e04cc288850b08da00fc09a8137034203541ea8c54874f04cc0328ce906f700fc9bd421f800a34240328ce91a1e04cc288850b0866112421b8d151a224ecc2438135043e066a002c06519d204cc1bd87e30fda001422484371a2a34443018e411a1a0e9c690400586f61c643e987e5101a019467481330a1a143c01f937b1a2210342078521000a0db21bdcd671a35087e1ea8c2280cb346c1bd843308821f6440a840b1a2a087c6828d0f0a1e142c1ee806507f23422220c21f1a0a00dc1bd8433083d102e10f8d05006e0dec219840b0265107e68d84138a9a0db2205c45f1a3634442a693eb1c01087e1bd8433043d0fe60b083ab872a328a1bdc37b0a5a34121bdc451043e34141bd8ca30756342468d83dd882635121d5c3951a1d0dee10f8d050a1e142c0b084a9102a1f6462f85511a41087e68783970722328c13d8d088267087c2968133043e10941ee8433072234243ff8d1a86570e446a1427b8a1e142c0b08e9f07d9087e0998d0507ba154c10f81331a42345422a8d5f104a3aaa10fc13307ba341410f8ce9006e116c2058d1a843f) (ReplayFast.packedGroup 6 0x10763e08a16883311441e044118a9a10aa207cb1d210a10dc82d4215835e20d20bbce3502ee08521f1d0511dc6410c823858d11f900e68d3803887ab0cb409a437587fe0d041ce429d9be217042e283f4822b045414e43658b7e16ec2de8e1928590cf60078ee286333d2c5f642a78c9e3d4a0f7c5bf0b7a46f2095c331001903ce2fb803506aa0a9c43e80f90b4a44f43d083ab02561f4c0c686f502ae03cc0f786b885ff4b2c18642b99d522a4a05fc319017e0202107c17125f907fe0b08f8683a70f8c63f83e681ab382405ad4091e9a10646b84099801e000203cc1d321f101d67268c06800303548d780010a5a0352000c07901323bac0008f7f016a420c06a846320f603ec234907d086608947e4804b03fe01d203cc0d5193602641cf806901aa0dcc0008f7f1dd6058405a908308d241f4231904900f211048e1862b13fe27c204cc0d5044a0e4c11e80b521060354231907b20ca11fc0008f7f01f611a483e843320fe15547e48bbd0b6e18143f28719101a210c208840f0a4212c425993f520e2197404c813b12f503561d080011efe415c01b918f016a420c83f854d0aae1dbc824842b0a523f2205ac61300023dfc05a91af01aa3bac107823b20fe01dc7e4420f80023dfc30990490cce0aa458240d580023e3415c40b580023dfc2299057006e0e8401d907f0cc6104c1d587d52072211417f83431f92004441940018002156401f8375000215648ca8225041e03547e49081016a420c219846508d641ec83e85f50d4e21b4422883320fd083e05a946481ab00042ac80b52106420472990490cce19e45c382a5207240345b3843308ca11ac1ea400180020e8205ac0b5222a415a05ac00106ca0e82000d07f1a7e412405a9231044a08f47e480d520ae34e44219111067a000410782b3056a440481c433d9a7e412405a9231047a3f2483f80d520ae34e442587db2336420206ac0b5246208f47e482251a7e412406a846f072640e419e9065056a381a1ead07b1cfe41f205acd3f2092107483f9083054a40e41ea91af047a3f24840900d0b1e07dc11286630a920e4c41990652822210c2f980b4883b41fc841866305b22c1219ec1090c060cf20d0c55f03410f56824861320ae1534a1e8f35006a0db43ea8845197617947e442ffa092184c42c42a38cca1072146c72b112d01e6775815f20720a8c07c822520fe01e433582ff0f661ed4079884916d20a3203cc4491f920f5483f8eeb02be00bc81c82a301f20acc296843302521d44397807920ca35ac2248fc9005e40e407c815f054610cc09487510e5e01e48328571102219ac255847d1b0d0f5683f9039054603e41ea9056889341fc16c8205048640e415a82a3044a11240b1866b05fe1ecc3db91110eaa3f6c1074449847a3f241209049207241fc11282b50546045c8c781630cd60e4c17f9065162a1eca15cc6790571110608b82b9087704eca12443588662d248fa843c88574cd495e8412884b424c331909685d70bac1ce42c7805a1524163441fa066414c1d590428817003c3e041d983b2076c46a88d711a507fe0ff8f3487fb1c24148405780ae12546c643f988a6225214ec29d21190fde00784dc87e331441f98c4c87db220418843e1801e2a2a1eed217090a0d021ecc4b523cd0f562a68a48879f32148a243cba312267a1e0c00f1eed0ef64448a52876308947fc9223043b087400843ab8bee0a9c50043a985b2250413ac275032d0e9e8a0838f0ada2e7213ac2d917dd09aea3893a480ab3e5c94f400d932209ac5428a8107560f044c8849b14fa128453d8055199e0ea41d38275149e193416c800f21f60f3c2fc8a7106061c44667864d0ce64ddc5d5800c87532344326862d06e243ec1ce91c511c90e9e1f583b1221109d6540899100aa333c542849b14fa19342508a7b07820b641d5800f2686032c1de8a710c5a4ddc1e78383221217e202aca851502264424d8a7d0c9a128453d83c105b20eac541800f11e20fcc02a8a4f060e29c41d390fb0bf20f3c26b862d06e211ea02aca8107562a0c4788a851322126c53e864d094229ec1e082d9001e01cc02a8a79075202c45388fe50e220f2c87d83ce80ab26440398a8107562a0c1f98a85093629f432684a114f60154007947126ca299c2028415155a29fc52c81ad0b9209d454343cb8a6614d47cd43c1879629c44c883ab15062a0400783c114ce0b8c2bd87cd106201543818a850936128453e8a7b0c9a300c9a783cf0a3a0fac8848f4d22f10f3e26b9025014a10546488ea887972a1438883c114ce2644540800f064a298453684a105ba0a0c53d903318064f5c7b043c19502264402a83ab15062a1424d84a114fa29ec60f913b259651c44f28377080a29fc53c9109150e409434185ad268e519c9ed882887572a145408991094229d453d43a991e22a0c382800f14f20fc469743a794c2045c00782d9060a0c1c5338a71132204d40a181e30af61f243ae87a502d201ac1d48a87074e032c309911508da19bc23386711502226ca1d83a114da29fc1ff89c324ed0ea609a89910c561c248da8a7d09362a021d3c991060e29c44788135075a2a0424d8d2314fa135c812864d263a10549b281c30dc9035623780d486fb0df421d84511dfd0df676084371d8501de1188076867b00fc909833102710cae24886032235))))) (q (q (q (ReplayFast.packedGroup 6 0x52e10f896c81df0a640f7808081bb23a4583827110f5020e00480ef199e00ec06e8241010608f433c81fd065a0cbc0a583ad000e3e641058227037a228c4e0422783f242548298a8b085a3f4c8458e8d266a158c15a835b0bfa210c2418bcc8297037407782410cf20cbc19681fd047a333c0c0814b037a414c5458e911d1a058c5c3899b147e291c11389f6837b11f40de8e8d1fc63d248618563080e210c42587190fb6454c63190b1072642ba0decccf0076175c2ec90c321c6441c1ca8be88297037401e8a351bae0604219847722ba082c0a585d720a641846c284111fa5052e86187d121b103be66781d70012090411e8875065a19b4600943101de06ec0de841d0dce0c948b0848107260e5c1f383ee81df0024120823d0cda0cb4a188c0110ea075c667803b22e60c9436c86db22c2396c0a5848107260e5c6b883ee81bb333c7ae80dd21b63e341cb93370cf243941e490972912261206ecd3f218a425c7ae803521de08d406e90e5072a43742b0913281bb34fc862909721de08d46678f5d006a522406e947b092608f4800405ba30a016c4b9811f01dd105e2d7850882a328140a889a9082e2d2a1a1c343002a374a225c64d23822a4a220c92b170d10ae2b18a9e85f30be42bc8923069a1b3c264425b8aca4b0c12d441d9cb600221fec8bf14d10fbe58489c10001084e0118df6805300a41098fb6828f41747bc90611f86051c81a439b8d321672129c3f304a50d7e0188e1e864319445a6431f8c560ff217fc13b0789028e2aa80a285d71c1445e41efa30a07ba16dc2dd00910ae612f854484eb0d8c5a3427383ee2b4a135c00f1661081e667832083a7003c54e4149801e05220d6c1e9035903ae0168bd0816f0bb45b8409b85b221aa03dc277013501260078a13009201ec99780b713f2286400681d3142a4c0c46d925107d603b203dc1d3001e01ec881826b03a601ec8818049143202dc4fc8a13001e333c6bd81c5017602f492884d709ca442c88c8a0c80f7003c03d81ed018203ac1ff800081d70fac075407b83a6236c0248a19142a02dc4fc8a13001e49542d0807a816f09cc0f880b7065a003450980491432081c4e740b79426074c1f586ed016d09ce19289eb0092286450989cf03a62a84750826f865a0032135c403000101ee92289b880930cbc4fc81d3142a003c03d89a504de285c53485790092184c1988a13001a303418f8a0b0c8209ac4f0404983a6285403d89a504de285c19789f91426303450580491c12333c06083ff278215bc1c192610dce16cc2e0883d085e0e6a024ca1300f60cbc137831113f2074c50a8a69001e0cc400680490f9a20c4095870511b62a8469193e91c12135c50892031fcd04ae0068135088101ee03d88db065e04ac198800d03a628544fc8705001e273c92e87cd106209bc50b819714262a8424f919d27d2283470484d714224b2c19488cf13c24c044f5407b84de0cbc0cb80cf025608940078ccf1dc601ec398873d1e5e132c802412b83a6284c0958aa1220609bc6678a1705b6127c50684990c4e18bc1398a0e825704ac509832f13f20b6400791650f9a20c40e98a150e0a4fa450892df141a09d41378a1684eb197417f93a484e70e0c215426f84de0ca44f5426f8662074c50a8a130e0600340b882730c56188c314826f141a139c5178aa1220610ac1c18c4684e7284c00681df02e2074c50a8703001e09cc50684e7139e09bc8d28a2f22f60fac55091030f8e333c060925522ce27e2139c3fd142209cc19789f884e7273c0068a1303a62854007925d0f8a1ee413992ff13c109ce095800f139e49543e687690c9e2e3c87d8a0c83a7074c1978a131432273c0e9918511b60cb4192800d13d63a841f78a331415074e13a8a1313f2003c8b287cd10621c1c8c288db03ce074c7048841057209cc28e8803111909ce26b901f259610549a882728573074c4208a1313f2003c15c85f909ae015215cd18507d622342de947883a7284c4fc800f22ca1f3441881d314ea311a0e9c9f914261c1c8c288db03ce200406181d30a3a0fac1f78a0b0b7a45e2061c64d10021c3c3468ad10c523c7406141d39432407c2728a0d0c5a1054648901f05724cba06ac00f0222000201ec2eb0ab214b40e98393007a04442f5800f0002049c06a8b0885d7074c08885eb001e000409382eb15164c8a175c00f000244543e08aa083a703b4088c127072e0e4429680430ab204442318e0926ee0bbc471848b0dc21b9c9ac835f1c062ac41d9840282230e5c093800f151610742968391024e04447048c37065a4712088c52d08d611940078a8b0722049c50b8c4b022239bc24489d924063d0c629412783a60e5c33c91150c26470c1f5800f05d6017c2348463089646bc6c881270f8213440068a1314324bdc508444b9c9a4a640e9867905d6017c1cb911507d6003c225832d0f82003419289cf1426286475089ea88970bac02f81d308060e5c33c9115001e1f0492286fb03d6003c50a8a131432236c4fc89b90b420212175c1d3072e0e4417590e088933c9c2b5442b90ae386a205c9c91a2d074e0078001235e14b433c80ed0bd62c245508a5708160e4c0e981c5037a4cfc2158448881719e488a80ed0bd6102c55040ed999e03b2224ce5d222a0f0408f81a70019110613783c08857295c3f882ed21ed) (ReplayFast.packedGroup 6 0xcb438681f11c0636440b5915b01d2000c1f5800d113209b4121843303f63ca407a835307163b9475982171db50e2e1c583c520aa318483543c5805a0d5c02687392866401a1c5cf31190e3cca1a9cdbb1ad50bf682f8ef32126318479e425f86a207c46678e031b2205ac8ad828f00060fac8c2832f065a0c9444c80cb04be46b2147c011044a022c667915b15dd000e0f8934306a6022c66783eb073a2eac0088003051e18ac1969154851f333c045934303e20d4c1ce8bab0022007c6778048803f033c0904003a21a4d0c0f88353199e022c1ce8bab00220a3c1ff87110ce61fec32484bb0006007c17e81ce86d331a4024411195de004206ac2310e65022e2d1808b0fea044466783eb01960352045c5a3022219e40458a6f0722333c7018426867318c440590248223044488a855507220ce42348463235e0da41c591830c610e2e1978d9886d3333c0cc82d90c2618ac2488307001e0fac1b4862104d50da64a9918500921bec0068e6b1ba25104042436180920d2608f800c867315541c88ccf1c061c9c8704335a17a41342eb90be83ff07fc779432b9dc637d4821431d8b0e3352145c5f509e909562b8858b230e088a11ad1150cf106364c789da81ef024c2c785a7079e09cc427818b031a448463d887718ca03dc145825504690b8e04992c118c90b2e01f88ec857f444c63242bb8ab21dbc01e42a9a84a075c6c040c9819239ea152c0af04e23f9202cc05905520a947ba427f8fa6426484d901904fe3f5210bc0930f0101d6182821700e90a66676858b05310ad616580c101010a6e6ae826083bb0f144bd81dc8507103c03e4259807e0362107ce911d1a0fcc5a0844083bb1b744ec4191910a00020b7c403056905360c78906821704d44d683c081e30c1c1ed40c582e20bb40ee81430506323c1a486c30d8a1ef41074097826a23341e0407d821605345f9812103ce031416c800f068e1f343fb807d1866025c71d8633061a003c84b8b33024203c41128211233e01241e58fd3183a127483c91350bce30ac8748c3120c239bc2f5409780fa042c599812101e20cc404b8bad233e06440588c1c812f01f4062814d216901f606282d9029a2fcc007812103ce0d1c5be80f1060a01245d6814300fa0cc4194800d14822f4a03ec10b166603140788c3504ca03140788305175a012416c814d17e6003c09081e7068e1f143dc87c90f5a042c5998b7d17a60a0c97f9225057630b404b820500fa0f2c81b410b82de0c9c0a68bf30242079c5be80c505b205bc1988c3511061f143dc87c90f5a1e945e982590502458c616807d1c760ab203ecbd316fa031416c80f1060a2eb414c829b2842008c085853f00fa30ac26383ba84b305345f9812103ce2df406282d902de0cc461a88830f8a1ee43e487ad01e2089445c88bb001e096432e830500922eb40a18283057e40fc912903d0abe190c2c7854919a909660b78331186a1a140a68bf30242079c5be80c505b2220c3e2917f015e22ec0078c331c7618cc35986ad04162eb41438049093a30ac8c882051bda288412c842d0b6a09ca0b7c121015e05bc0c8c0c505b205345f9800f0242079c00683470f9a1da419a88b9117601241e3813504da0ca45e98171026e06440a0813f013e028438b87d306d214b47bc416f818a0b640a68bf3001e04840f38b7d001a0d1c3e680af066a03c411288b9117619741828049078e04d45d68f871f0a050c09b80b702e205bc0b6807100da1c5c38f88430f0e147c43b8d2a824303c44ae8121066200340628ccf0196003c0a68bf305b201248c28c310af61f243d286131ba22df2090c0f1018a333c090825105c6003c2058507078e504a171c0cb230a35ec31980c10ce2097c909414d818a03c41838840818b03c4062832f065a30d42058507001a30bc1b08c31071625748ce814d10522ccc3dc8875064a2eb45e9943f16f905362d7800f209a467492483f3015e20a406a8fe522fe07241168dec818b01245f9800f03c630bc383814d018a45fc3e28339069905360788b33024230bc00790e106c24634420864d21aa39348a48127175a492c00082e3172a3a246da40c581e2003c18e820523f6307487088410cf219341c18e4d024e131c195839d029a0314867431d97e60c745d68c0121c10c76617800f05c6459461780f121c20d84420864d1862274c61a85a126822572175d303001903c6024800901e2390c56b800f185e0bac5f982f71dc60f9c1f78309080246140908c310b5e35ec055831d083b08140084401985e1c1c02482f7001e25742008d2f188e51c460e4401a292195465c43ef8a0e102c77743e78662003c1f342eb9c86012417583ee81e3390c56b804900e625740788bf305d72abc5d68b7d065e0cb41928c3508160034a438bd281e32b5c0088ad7009201cc4ae918518620bac3e2917f024209447218c2f00d6003c1028bed23f630741ff80f1084e10021f7c95d15ae003c004804900e60cb41f3c3c7026a3af21e4c01115c10e4e3888f60853f2c8414f905a856b2c2404c424d9cc616da0e6cc3b12be0fcc61c41c7838e0cb40e641c795be0cb400484eb230a141c52f88f281df03bc0e34235826e1efa0e2c1ed038a02ec05e9119034d089e3268908843f135c92841ef8c9218420bec74902f9052e0a588ee837b48dc30685950499)) (q (ReplayFast.packedGroup 6 0x6c02d80390116018401f8112811702fc01cc039003e1b9c36c8033011608fc2ab864d0c96080c00a820680b700e400f86e70db200cc02d823f0aae193c499405b803650c401c801f0dce1b64001808b199e033c4a180610c9e0c6c17083c124ae016c17390431dc600445a74061803600e404a801f0dce00cc001808b062229a41e0925700b604ac8299043209611e489e87d3100e229441c401b8072007c37086d9199e46140f686b11b220184008809b00360c9c07382b48137007c37386d9006608fc325809a803700e400f8003199e006c64082fa8137333c6bd80bd003e1b9c36c8033011608fc3268206803707b401c8ccf0d62007c36c86e11b220184001809b230a35ec05e80bb1c06062404a808b018200fc52d80a908ee006a060c2031a3a14dc88c81a5151a048201cc01f0dc21b640458ccf0072032c15081d5027607b46bd86b11b2203040bf86590b2104ee09d8ccf003e1b8436c80390196075415081fd0c120b341178cc3275d04ee00f86e10066000c66783d6822704c4082942e807307f404a801f0066022c66785ff0072330c1ba824281cf193c6be4095803e022c6678e8f1c12025405fcccf003e000c327831b0cf1025666780030066007c303921308ce117c0cc8d9101161b9c37086d9047e193c239942e807319bc8d6401f8066007c01c85571a82333c70181130d6212340458375027600445374039807200cc0019185012a19e438a40958072333c0898d7b0312380c001808b03a202fc073813b06f2003c829904720864144797854f012904ee01c934081cf333c7018039017e0b4c08986b103da3644001808b019e08046b5817f044a486c4a189d9001e0caa05fcccf022600e470181ed064e02fc8b082d5199e1ac404583748073039c667800300722412073cccf000600e406583a3022635ec05d8d911c06051418b86b1003e00cc04586d7073a2fb460282cb064e45848df847701ce500a01ccccf022636447018145062e007c0198003230a155c6d78ccf0d6200cc0459185056e13e422f839d064e123401c838e8227044c00f84d70066000c0458ccf07d6033c28384330276003c006804904d6271408f8f0f1f0e372c7be413b800600cc1ff83330626007c40e84c328b2141c2198113199e380c04591851b5611dc24691ad0aae330c1ce8375027610a410d83c1240a164402d413b85b216441fe4113803e00cc00194311039007e019808b019e007c0078113027600fc09a8131086649ac812907320b6423c6e58f388277003401980030092003c1f581cf24c60562089cccf1b22022c0f68d7b034e07144f38282803f04ec667801f1af602ec10b401f8276044c0458217075a11ec1fd801e8227155c0a6853b000600cc19981931bc650449a88113119e04ec6678e0303e218c410c83051fd508661018017042f0ffc1dd41f1a6a214ec0458ccf03e2080c00b83bb071a0f620f8c0cb1fd5064e09d83ff076d053609d8ccf1b2200cc0018545230204ec6678d910066000c045814d06661a54967943108f1053609d8135199e3644019800306661a5496783df029904ee6678d910066000c04583eb230a14e429a853f02760b640c982770e2a19c466180cb22be080c8ca801522160fec11180110645064e29f85350a72333c6c880330006022c4618193270e0ccc6bd81c506ba04820e7c0330006333c0e74193801e333c6c885350a72230c29f803300060fac0c98b99039f06641994193809214fc1939411001a05668128c8d04d504ee29f813b199e36449c3941101e9053604589ed043201f209dc53f0a6a14e46678d910066000c045833303da35ec0d381c52426279c1748121801e10d403e40d3a4d21362019c00302b20484188813b00060564090830d0cae333c01983110326034c48c85870cb2003c0458331044a1a7c06786bf05fa05346ac8206829b36146b4900720ba3de482d8f311c2205320c9c00302b2048418886e7027708ec09d416b8c06293209dc1590242000c18680330276333c70182d6824300cc198862b026a003c35f808b019e0a7c09040d3a56a1b64069415982b2000c0b58a69066200cc095862f000629a40c991950781064e024800d023e382a0b5c0330c56056404589d30c9e193432581cf1c7200420acc15913a60564019855702d6064c0f892e70c6907c60b58ccf02b200cc2ab824307fe189c9bb8cc306520d4a0b5cccf07fe05aa0c9cccf1c0505ae045859082b300cc2ff81590aae330a0accccf04860ffc1ee808b199e0e72019c1590006065c019415987ca00ce1ff8032821b0edc1dc8535197900ce01983310652056400183eb230a0124086800c82b30cc40b581590066000c26b85b324060e0436b870907da135c024812b032602947044193894a2efa0b5c0330006333c1f59185019e05ac17d832900920cc4006810d09ae139c81d8c170241043600785f904d62fec0868bce82d71a7c0458ccf001e0f8a0accccf01961a7c04580c481eb003c074c7c10091031600790431dc641444a89004806703d40018331230a003c0248bf91706312400681590af60f043e683ad1ab21da4074920306522f5c0628bb3007e00ca0acc04906922e0a07ac003199e056417d40e989ae2e0c024800d0256047c0c984f7188101ee03d89548007003c0678ccf01160a3c17e832504be) (q (ReplayFast.packedGroup 6 0x309c59e898b23f5043e385810f0521016e00780270b9a14b4283803988164042013c0270bd609041ca8397001e4a643f08197044a173401c4027a6b217ac02682250b9a16e41ca8241007607f41cb9423004e3c74a3a816306420bbc60a8aa30842361428084e100b5058e9ac8241284638220adc305232209ea058c0b1015e2d0ca4784a51375050617d85f081ef1f343e287f722fe304c8a991fa80cf31748a7404d809a019c0ad85cd001e424c07b814082b729d4296404d801e019c2e6909301ee01340a0d05d0482214c0188ef081ef163c809404d8bd60e448358357072e3bc40338f3b212608942e6901304763f3c2b3804d1f0a44547d2842d212a09cc843404d8ace013401683571bb2015c07b9087014610b2099c21b12f5019e0078133004e01242f59359072a413ca118e0902c612240338f848267003c01e85cd20ba424c77890cd202501160cf8044818b003c7a180c4817300f40079042816f01cc17880b9016e04cc0a1832f177104ce039811f05e202e405b81e102d21d643d487b9065e2ee41928bdd02e2324a080c4a1064502de0c481e1001e000c05b8201036206ac0a187cd0ed21d2c98980e30a322eca05cc2f103c201cc00780b900060d1c05b87c90f9a050c3ae8769137a2eca05cc11f05e206240f08073044a003c09980b9061e05041a7803f064a096409881010156234424d84e91fca08c461d40b9823e062400783c101723b8a0a0c11f0cc104ce0c4800f026a1982080c11f17661d6c5eb40338cc63044a248032818f0bec33c407f887a01f2001c00317f2176c5fe8049094229d403e4003928e01fc02480c716462fe459684a100fa491400140c387064cc203fc07f009205045fc81e9001e0a3c0808bf123261d244178b2d094201f4174804902820a3c2528bfd0c9a07a4a1180c317fe0c249a392cb17ed04065fc804902020e0c594410197f20504024935717f612945fe807f001e2cb4250864d092201f4202933117ee06b487d8bfe818f0b340a08bf903d2003c19d80af0092031c3a6813301c6056c08040c797f201240a08bfb094201f4596894702e620d43fc919d0bce135c5f882e307060854063413397f201240078141116e22d45fd82cd094201f459689470c9a16bc057870303d21e543a691a30aca061c0718093009600b487d8bff026620a442e8cd9261e4f0c0ba91f282672fe4024814117f6128403e8b2d128e19340b987f31036179c5f8838326ca085499884050452003200fc1af0266342c00f877e82db02bc0b6417386ee05cc006821580922fec0a08bf9001e251c59684a10c9a124403e9331080a2fdc87d8bff035a01ac12b417380920ddc0a080af17f22fec38182cd03d2251c59684a10c9a307c03e9331174e2fdc9f48173042905b60b8816d04b50a3e4ba9357051d0b8e60b8d7e85af13a48ce882b10e245ec41487b9106a0fcc37c833726c24d2c0b892dd0d0a228404f86af0bee1c8416b82e30265043e087891885c702b41714323863e01f217dc62b0a5a18ac19881350d7e0bec007829e80f709dc03d431b8cc639f2118c70f076106462f581908427006410940e181c20a82010c23100410c5e22b836a8237155c08d42bd81de0af209fc3f1027d01fe03f814085a70bb46e8425f80d638ba10bc25f028a0002020c471008211d20a6c21705a60bb416e814c84cf395c1338f8485fb271400886531a3e158c76781611ebd0bee315807c85d3051404c421d9ff2474c10e42e7a3123c4c0fd832085af0cec057810085ab0e1455942738bea09ca133c267000100a619f8f848007000c014419180060642022c00300890b4e00189c6841f000c10741cd80060732166c0030885025e001809681bb000c06e42cb8006281a15bc00317290ad600191bc83b3000c0ec402b800600aa157c0031bf50a8e0018e728297000c0a541878006061a11bc003046d0a8600190a2851f000c87b42838006441a136c00314ad09ae0018c6a84bf000c584422f8006445a111c003219508660018cb4842f000c4934207800624ba100c00317cd07ce001886e83e3000c48041ed8006246a0f2c0031add07560018e90819b000c06641d1800607ca0e7c0031269071e0018902838b000c48b41a7800624e20ccc00312c5064e001896682ff000c4b7416f800624b20acc00311cd05360018936828f000c49041458006100a0a0c003129d04fe001896881db05bc001c00301d904ee08f8a9482570da403e40b5870602d2090c70f1b4500a64688ca9249600a4867837326b5044e8219005127a414205fca8b017e107c1e040bf9486051c0898037017e0602089c01102263e147e790950e9e40f2089c41105463f4a073ca8b0cf20f22067c3552412318a065c5cd065e0cb409a81c68183424c84a86a9211902fe7af8f8517d63dd205ed3c5280902ee2ea947a813700d454d4089812615440f28878804f4d5c198832d230a01ac2f583eb072a0ea45f7800f009238244a38841186e022404d8c5312ce2d0c013409b801e1a24252809b12c502262df800901123d2a04dcd2f184502560b08928811b155417f408b802e0074046406184760d0a022caa3008900e67979043006a00e202dd06915ca416a01cd045209e2b948214033889e12ba00fc13f02821c9200dc66f0ce21ec413b82ae8007007c37080330006) (ReplayFast.packedGroup 6 0x8c82f80451e7a00b401f9093008e425c91883a5044a2a6c7e840478046424c82f8c6f0faa211473e8fd100c240fc019c5f72126008c82f8c6f0faa211473e87d910b61f743a187d32242384479e802d089e187480a828501264dc406d80d7008e01cc01984e90379011e6bc851f0a461bdc3c7824a80473cf4849804d20a2326c0238fd1212e035401180de809b0b6401e4045a126022c0438045009a3bcc02d903f00c23f4400880271e79016e043804520be3e1c779805b212e377c0798f3c80b7021c708804520be3e1ca4587d301160d540268ef3005e016c008806f00c23cf481f80f918f6405202dc0871c22011482f8f8729161f7439b8ef300b64ca47e8405b809a021c708804520be3e1ca4587dd0e6e1f4c8908ef3005e08ec79e805b27760c5c836908f020e094435f9015248a242c3cd83bf20ed022e79e80871c22417c7c3948b0fba1d0c04580932029022e7c380451de600bc0534087809a3e1c0228ef3008e326c849909700ee3f4202dc04503fd01360228f871de641440af8048808b0aec7c3905f08a23e1c01b80091a7e414411e8fd10073104484940278ac6034406b80db005a012c0fa8ddf1c22417c1aa8d7910fe51ec46086fd0fa64444685820d02864c3c43088670f5a04dc60d80fd0121008e03591af04860e4402d401da636108a00bc04d002d006635485f8802f006400b801d06120c4401185eb14ea39bc8704023802e007400c831123a60c24387801d14ea320c2f4839d156e2d645f68d348033005c00e8023235e0062011c01d060629d410e80ca803300743fa8ac10221005e5f7803d001e013400b80270b9a0cf4823904320a216345784017a6ae00740228087021a46bc0078023002e006401f942d077614fc34b808b0e260cbc196827702661fec0a9949b07b200e2045c01d008a008c00b831106121c3c12481848047011400e82030a6a0eec011936d001e04348d785eb05463ffc6cb807c810f1dbc29a808b0775011600e810d008a021c026801d02aa0d9400e87e10bd21c3c5344087809a011400e815506ca4a7c2f4870f010e155c101897b1c51021e00e804502aa0d946a887e1253e03142628087034a3622043c045018a12f419e85cd0782296c017800f022500e62e68a8d007101ee20c80b880ab02b4071404d803a0022022c01d235d009e043801d801e009c022801d0b9a45c411d899d003a45c410891d315822762022c03d003a08ec8b8401d809a009c0078163003a0114779805500b741b4112823b0a5a011c7e890970a96198c03b83bd1f0e11948444045803a058c0078045009a015411d800a80ab0e442f54045809a011400e8163001e009c2f583eb0b9a0e4402a82250a9215fc423878310861c642a4823b228e3ba48318fc727f6351c3bc4055844a01342e68a9e808b058c11d801d0bd60e44007805b13fa0114567852d08c61194026800b0b9a089402a854b0afe212c42387350f0636347c38f6b27aa3e0a02dc01d0bd60134007839102c608ec00585cd004e089402d4045809a003c00e85eb0722058c11d800b0b9a009c112804500b73bcc028ca9f1db50116026800f003a17ac1c881630476002c022929f0b9a14b453a822500a2011c7e890c9212e449418d405191be15242bf88470f0601448a2900e80a315242bf88430e32014452990088017158c00540518a9215fc4218719088e0d6452985f3235a41ba022c163003a17ac1c8852d14ea4d5c2ac8043008a3c749ac823b00a21ec408786db00f63544607942f05260cca02ac00f004e013411285cd1e7e425c0c08fd30862152404a40458bd64d6438983010fc20c941a7807b04d2368c077841b22da496451d401d804e058c2e6800f00aa02c40268e11044a08ec022801d01c20eb402d8d85086629d40a98179284a4c5c8a1847d02360db4772919712523f0a08dc7d30faa201c4228e0f234103860228023003a07f402a8027001e4d5c0b1823b0b9a0e74058804d1c2217ac112832d064e03846a6815b061a197494c8dc90242006c28f8977154617cc21084b11086212c23e8d85100e1f6c08d844506fa24a457f89c4823710341b6905881c301140b1800f02a62a8c069404583f60154007935702c602c4a1683bb253225ec0a9805b008a034e521807c81630cc402a929f0b7a50b400b93590b7617ac3d8810f02c6008c09c801d0e160cbc0078027156e450c03e829f037e28aa02ac5cd004e003c0b1804d044a02c402a8ef31e7a417c016947b04763f42058c5eb07d6009c0079357073a0ddc0b182d909ae02c40698331065e000c4a985f91672308c6258c1327be33c2069c02702c60e74058935726b23544420815308be0d04a1281792256034c28284d503863e02069c163065a0c32058cd51253237246f88ab70b72500c301811a80ab02c455b8055108102c62e68027001e0e740b18d51009a02c418383011ad6038406981530aae0cb419c40e1a0b63bbc1af8fcc81631734013800f009a38440b182d9202207ac2f583eb00064d5c6a885cd01a629d405890250a7a133420a93a481630d1c3e2917f0f9a1d2c024818924d20a8407080b101c600b41e78149094a4282069c0d30815058e0138163007a0e720b1d359284617ac1f59357004e090c102800f1aa20ddc6b5806906820e9c3078163151650942ab8da882c7)))) (q (q (ReplayFast.packedGroup 6 0x11202ac0f300ae024404380551d4202f202bc2dd015a015c0588ea10189016605c860b078201ec91540078106016400382bb0bca002469f81fd0cf2025c1738dd6812f0484069408380b2001c15d806b065e0cb419285e51a7e0a6c33c90f50216020c5218a8b040e2ccc44782a518e5020e08580dd021a025c13889ae80b317940038b67057600ec69f89e7154619e41ea803313b2146c03e40079a7e016415d803b000e11dc8ae80090bca07f460088e105e5001e02c82bb007606740034059801e01640a38d3f0cf22e1c21982bb007601ac2f2801101ce07f44518083017e2eec26b814903aa0b7c06882a501aa0c944ec40d581aa0cbc5a04149802202e47e08dbf209d03564ec83330172413c829869f1fd902fe0c4832d13b202a2041c2f322820b4498280330dba1b6437391c5076a06940d940599a7e020c2f28059057602fa02cc0590025020e0a38d3f0076002411e81fd0cf2260406a866d0106043405c83c1227a0eac13f41458bae05120a3cd3f07c1013e2ee804e828b05144294021847600847af40718a9201c448341458a462a92017c0c1005d050e03d83c10172182c900410b81a2042a00bc017041d04fe00b81cc8217005c0854139802e2b7a06ec01701b904ce00b82b88107005c041412f802e0b2a092c017056d048600b89868237005c09f4113802e052a088c0170df5043e00b8a2c821b005c14140ff802e09b207ec017220503ee00b89dc81e7005c16240ef802e08ba076c01703e503ae00b85ca81c7005c0f840e1802e28d206fc01703d9036600b81e481af005c5c640d5802e16c2068c0171d19032e00b8714818b005c4fa40bd802e2f0a058c017147902b600b8998812b005c0a34093802e2ed2048c0171749023e00b8b568117005c52e4087802e29aa03cc017116501ce00b88b080df005c59d4069802e313a031c0171709016e00b8c4880af005c5224055802e2f2a029c0571a7e014c02a813480af015c918803f1a7e014c9628d590262040c02d8179060e07440c18b1f056a099458d405b86f6015c0298135007e04c408180691ab24b1469f805b00c6060a034cc3d0b1646b2031cb1f071d016e029803f0aae04c4081805724620e9402d834f1605016e18381d080af00fc029805701b20cbc0e8405780ae189c23782fb246200fc1d28d3f00a6072c03182e528620c3458f8c0480af04d4029c0172462014c097812d08de015c076838717ca3d8c4d5405780a634fc02ac46f0739014e19886330cde19c49d88d3f2426014c0ca911512ed014e01f837b0e39012e73b8048805f008c2168f3b1de200b40178f85009642340c789072025012e0178f85007a326c7e780111de23cec0258c29159e421c02b839120d5012e01e8c9b1f9e012c79d802d004610b405e9075085e421c1ad80fb0e72404a017c5592466425401e8fa5210e423421f80231e76326c7e7801100a640f461f906b072200bc0008c290a3205fa029c43f0bea3bc4016828116ce00bc83585b708fe159c12684c10fd21f940bd81650e86216c07f815d0d4e03440da404f8baa008a017c46f05760e440118001007a326c0178f3f1dea42541638fd2805f1194235846f007a326c0088023086600bc7238f391e6e3cec78d88330d520a2a017c46b007a326c1c8800100460aec0178eef211a0b1c7e6402f8722000415d8519005e30a40cc402f88ca00f464d83910002008c15d802f0baa3bb40758fca805f198c354846f085a10cc2fa861d10da211401e8c9b0722004437980008027008c02782810026418484a854d0302405c2c79061006e3cfc01780931ad2214c43c8685031e4d2c1a591ba809f405c0fb801320c242542a68181006e082c011858f1e7e00bc0498d6910a60a1c43c86f70b9e033c0c781a0805f418401b8f3f236204949e1401383020aec77a802f235e089484a80130046058421691e520de013c7e98c9b0cf205641c8825e809f158c0258d250b01004e5458f8d19363bd402d9095030200440258d8d0e5a444468582b3005e004c8ae8f3f21160d6c07d8c7b202d004e02d801100522a2c32e8023085a26d4331820b0cd2004c7c68f2d1dea00b402581611252405c6c685cf0e5a448488893931a160c540d44013965e082c07c8f2d0026090477a804b2041004e00b80371486104c3ee8023017637940278013055d013e0e080091de9004e01b835503ea047c0ed818b013e4d4c009804f00aa014c0be405b9bfe3f4a026cee71d7a3b3c77a83f91dd9011e00b8216808b005c0a240398aa244fc1b740339da20b3a013c1d101b1008e0118ef30bca3f440118ef305763cf482f80351a7e414401c80231de60aec82f8045086e113c844837b212d008e0228033222a011401985570046424c0138e530cd64142019c4250045009e0088fd11e7a424c82f8e11004e3992011c0451e7a00b401f90931bbe008c82f8e1118de1f4c3ec87d52242216c422804720a208e41168d792702147c7e885230a4a157c2ae906d00d2013484b8033207e2d9c4768433011e405430e86f700b6036c3c781b70d0a093a02dcb67086610245f14033809a00cc84b404da126008c82f804720a208b47e88c6f0faa211411c938120da3cf40168d790a461f4c8908c6101be01142ab8f3d007e4054049824b23aa09441898d6b06a632741e68078808f) (ReplayFast.packedGroup 6 0x29ba031c04901de005c197800306620bb43fa8add02020fda015c3eb073e38241c1802a80bf1c6489087c522fe4a5c3e687f70f921eb49ae80f7284246ca00cc05f00060c9400c405f87a22ce4104805f1672018c0e2832700de0bac59f405f80de0d14171805f09ae0b640f58e950f9a20c459c919d0389018e59f81c500de018c59984e5233a20ac4388b190d0a39e400b40639306006403180030c9a348c26b84db166e4cc405283890dae1a5c7cd406380c60e644df40638936012200cc04900c600641978b5a8033260c00c8aa7060e031c00c8aa701e22d4c031c32d001a2c640318b39004a0fcc0e24063812a01cc03c808f065a022c32283f300dd00661128b39038a2a9c02484a5167a018c006801903ae02dc00b4063865a0066037800f0046000c0e281e7154e1c140358b3907e606440228063167a29a400c82f880c72ce41f980710bf2139426d8b33166e0124031839880e30bdc024406b967e000c00781c506622ce4006898307e601ac3ba8b3280d7087c171405d8872414a02cc00f001201744d284a515c2193412b8383175609ac02c405d801e01c4600800305c201742fc806b08961fd2038c1c705b2000c13c83f30bf200040358a93082a1b849b2804480d70cc426f40638c9a030a02bc75707e900967508016803f0c94564401782de382c012801f002e2dcc0318b8306620c7c5c08d22804b005c5b98b8300c600949818b88804b015c0438063002e2dcc72487cb10c61f343a580ff17061c0c69585a104a6209c987802500e2276a02bc07b002e038c5b98b8303d2018c07f925b0f9a1d2c04385a1104e059c4ed401f80d601f200bc01717060cbc4ed801f031a12940788b86803f005c4ed801f00c62e0c07f8ac3094a2ab45c38b6d0e220c0c02b401f802e01ec1978b0a802f01d40078b8303d2018c38180ff0046167c043833b0b5e02bc196808309d2336400b8687054a20a441a928b0142027c8bf88ab115205b42b2801f1341020e03180870b5e01d40078a4b01061e4c20e8564810f01ec580407580f62e0c031870301fe0cb41928087115a22bc4d88a5515fa13a40b88075023228ba043cd13170e0c1c1968063010609c42d787930aca0814042c0070485020e0318b83106202148ce407b80f6020c1968085865e1882041c06301fe2dcc13c8001248a011203dcb8300c601ec04181d71c15020e5b28b8300c601ec041832f1711020e196800d064a2e0c031825100d603fc5b7919d105621c48bd88290f7207a4381868525ba4d8490688a1269645448dd80a101f23194144878b0f121d5442d8129094a187a03ad19d105645ec0f482d7023a4832035c16f00ea2e0c031806b00f7348c5b9406b970601ac19684a1131901d65c1849f170e135c21981411ac101ae5c184e700d601d41288b8301fe2dcc071925080d72e0c0ef806301fe139c97088350f9e01ac03a881f16e501ae0358075865e06242198b8309ce141c09a800f02563e0a035c2d90fce2e1c5c184e700c62dcc580806b0e120bec33b8d230c9e0532035cb731706077c03180ff09ce4b8441a87cf1a462dcc16c81cf029a33ac96680ec80b304bc00040579706276c0c684a528ba2e1a02ac5af03ce1c14042841710761f142a4830b1b0500ee003833c806f001c1d04033801e33c44e58068802f16bc13884e92491001e0198037000e0d8c00b805500764dec98b83c106620d8201bc007006e0dec019c00f000e4dbc1128529002e00cc1b180b9004640cc7978fc1209e412c01a80bb086e000461f8395208900de02a8b87000e0d8c00b80b90c164dbc11285290066155c1e0807b00b21f4c3ea9121100e211402b80f90286039424e937f00d600dc82589a70c0651f2035c60b1e8e3f8486090b910d2383c98b86bf066900de01b81451fbe3d14957901c80af426c7ea90992066158c2034055800e0d8c00b80b90a5219740078011209e3f0404d8f2e806700cc00b80070aae0d8c15d803b0a5244046c083c100f60c4c14b806b240a0c9c02a4033800e0d8c00b8557057600cc302936f0a5208cc966806b05fe10cc55f81bb039609f4a088313064e0f04902805581c6044c08f80d88067001c1b191410aae0aec01d85e50065005e03a80550cba001c2ab8363057600ec294805713b20cbc196829b262e25ec08683250cba005c000839505de0f0c32e82f513c5015e6008033859e1b7401981c3039614e429f8057013901d602a865d0876001a02ac0070aae015417f8083000e4dbc29483631c9a09848e1806b0c0a155c15d803b1e4a0a9c600852700ae01d416a8395010e000406b80d90936037a043c0fb01fa0bb41114083800e05dc035c32f064a0aa202ac007007601549b640578a8a0ecc02293e080ab015411e800700ae0bec0cb4057800e155c1b181dd164e05da02ac00f047a0894003855706c60aec035832f065a19b414d80870726161c1ae8757086601540488083072a015c282908d0392002c68f4083872614e4078800127c204541d780828123008c5e4905d1f8610ac8034055800e0d8c197855700d6003c196823d0cda0a6c0438393267e06e43ab853f0a720c9407884d7012e08dc048810f00aa201401540978c420b6c5d9409187e6000402b9024810f03440ea82df015e021c29e8fe4810f2e1c50d8a3e8107031c5924057875e)) (q (ReplayFast.packedGroup 6 0x1c0118633002600e47878ebd1f0a3d7c33e82bf1ed500160008007235e0014006839c800b00041978003002e46bc0118633085a004c57c801100c2290c002400380020cb4000832f0006001c00083a1073a0034005801512f6021c1a8823e802b00040038003073a003400580ad0022007c180801708ee45740078011016e004a006c3070606007c71980108017001c001839d001608ec0fe81fb014a022c058800d02f2020a006c09f08ed002e0038003073a0c3c005897b0aae2cac051400b802e000c00f8011061e0b0c2198943001e00160118d85165e3cb4009836d0fa6448463284ff1ed5000e001832f0001000e0018001235e0c1c1808371002e0c941a8800f000a05e44bd823f1a9602ca002c02300260d84006802903b2314c5db8bdb0d522f02001cc9b06e20dcc00c8001235e0c1c180809d013e02344398505008100060028001000600fc0058025018e19e490c937b002a3ffc09a92b70e8a040c2c58db121fe001c1ce8075027900560028003001619e43128c030002009490c8e4d007e001c1ce8571002a018c0504015814e01ec1138074801700040058015000e2f94092839c802b000c000800500160c140038be500a60e7401f82a3163e0e1c1c1822b004d002e002800300a637c401f8001003e0024007830900220e7416492190632042412a8027033604b403f4003801e000c00380e88007003c0018001002e0014003800b0ce20bec909839d0742180c0ca83d3002a004400f802300fa399c708806d0041005611d8dc4801700040698003800200dc007800500060004003839d001608ec219865d0129002e312862d05f619bc338801f26da004400a8571015a242c22483f500e2117c13b839b17460cca001c0050002005c23b800b0002001c001839c8017004c11283050476457405b4003803e0c24008812f21d50006002801b046a003c296801b00a600fc002837108d601240a080030002011c08d80b5018204fc027849b00b5000e024800303c60b64002801b08d60504088834d0f921e941b8802300a610b400b8397072200bc7d288df00a6355416c81170cba0aac15881f9050217dc0f791af1ca608946f4800b063a151200dc005024e006c296401d8002008c7b582671d7a019c787401b801e326c021855905b2005c00280490006078c1a387c90f4a007430986710cde0bec02c862508d20b4c156800d05020c9c5d18047003603249fb806e803b000c02481e305b20d1c3e487ad0f4a001464d809b000e005c8d78305044a0074000802d05024574155847506c2012c26b81a3064e0a64040813f01564bac0d38bb30126036c7f2402d804626d47969199009e0b1c2b18050803b000c02481e3068e1f243d282250cba0fac1c8802d003a0a048ae82ab02c2013200ec013136a4664005883310861c64888837f00be0072016cee702c23dea002c197000900960428024800b003c002802d006604d401f93750662412c319805d006100ce00b802d000a01b41e0402d800a00b41868311000e28740fd8033026a014c9ba93b115b60cc489d86e10cae450ca01807e80670c440fe830d000a00cc0b58634806700cc1988017062200b40028023085a004c01080350cc62312019c01706222874003802d000a008c319842d0026008401c8189006500d60038dd9011100ce009842d1b0a0894019803503823bc454d8ece8043001c75e8f851e1e3de40108c628073231430b89d10c3204ea01ac6630ca62742019cee51f86417403b8f78805b14b4002c0230866001434f803300763cbc016803d208600e42c7900480670c3449f8046800b00142198031807a02a43cf9204800b005c219830d06220acc1128a1d03fa01a4019800700a600c4011842d000a025a018cef5212a3f4c1469060800b001433180350cc60cec7f683671a3e1a8435287dd0fae148c2af855d0ac601943a187830b4e3b3c78d8791006201aa01acee506163f0a002d05d1e763bc47e7901306aa00d473289d70b1e091c7408cc9236207846b4868502e20012019c053062207f4003830d0566008c0248fa508d644ec0018111005e078c01987c90f4a014c08b82b1012e0864070866300a901a618881fd143a0c340349425160646440a78079000e25dc065823e80f3070c2348a3900f1025617e80488113417479d8f851de202248094069802e004c18881fb03fa2874003830d0566008c024800302220254329866300d2064c02ac5d5015e01548b540b79b0a26d48cc8c0b165d01e6a1291ad0c0250ba022c079008900661e580188167094409940b182a20062056c251020d029e9258018814b462400c40a384ea0062050c2511b4d027e67d8018813b260400c409b95e6006204bcb6b0031025614a80188123228c00c408f84a20af2045cfa10031021e12880ea8107361c00c407b9aee006203cd245003101d68c3801880e70944066407184c60062037c27707e901b603e81230091006e338866f06e201141c8829d07d20b0400d406b9bda02bc05980a680c719e402b84672276450a02cc0a305f62372012c011003f007c1378058803f018c00f8ae2800b02bc2d7833b0dee01b401287930f7e222c002825d22a20912012c769026e055c906401f80b203bc56e8025003d016600b804900060bb4077800300c604e40e38ae315ba074c17589d500b2) (q (ReplayFast.packedGroup 3 0x75c3888053060e355400f8d5904420042002c003000200240028085065e00fc0fe9431238a356409a83ad020a002c01e839d0ae23a4c1d391410a86277c8d68af50bdd002e004803d008a0e82004c005047607f4001803f000204c41d68d5900a60d3c12c809100e62c7c004802b013100261c882131c110016001803f003e04c400881090a8e3822001c00701ea0004196800f0002002418383010046005c0028003064a0cbc1a783510c6610b40098007047600e47878f851ebe3dac00e81f50ac6163c0478f750bee033c2968b2e8013001400f8009002251bc6794005801e000419780050002000c18380170476) (ReplayFast.packedGroup 1 0x41968007000600040028711065e0024a2e86791c9a34a40ca92131ab24b148a180568013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33782 : (runProg 6 (evenMask 217) (s33782,get4 s33782 0) p33782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7397 u118 118),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z5007 u76 76),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u100 Z2075 100),Z5730,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2943 113),Z6447,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3873,(R (R Z7550 u88 88) u118 118),(R u100 Z174 100)⟩,⟨Z1235,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1235,Z1235⟩,⟨(R u44 Z2193 44),(R Z5857 u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3126 63),(R Z6644 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4773,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1425,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1425,Z1425⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6056 u70 70),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R Z6845 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4899 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6278,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3506,(R Z7089 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R (R Z7450 u85 85) u116 116),(R u65 Z27 65)⟩,⟨(R Z967 u81 81),(R Z5034 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2121,(R (R Z5791 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2990,Z6535,Z2990,Z2990⟩⟩,⟨⟨Z258,(R (R Z4065 u76 76) u90 90),Z7614,Z258⟩,⟨(R Z1287 u81 81),Z5191,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2255 44),(R Z5954 u70 70),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3182,Z6700,Z3182,Z3182⟩⟩,⟨⟨Z472,Z4810,Z472,Z472⟩,⟨(R u94 Z1480 94),Z5453,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2511 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R (R Z6929 u70 70) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z710,(R (R Z4923 u76 76) u90 90),Z710,Z710⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5589 u38 38) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2764,(R Z6309 u85 85),Z2764,Z2764⟩,⟨Z3563,(R Z7155 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7500 u88 88),(R u65 Z70 65)⟩,⟨(R u82 Z1010 82),(R (R Z5053 u76 76) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2143,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4616 u38 38) u102 102),(R (R Z7685 u116 116) u118 118),(R u79 Z335 79)⟩,⟨Z1366,(R Z5232 u90 90),Z1366,Z1366⟩,⟨Z2328,Z5991,Z2328,Z2328⟩,⟨(R Z3224 u118 118),Z6738,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z517 15),Z4835,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5484 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6134,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z6970 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4962 u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z5643 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6354 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,(R Z7308 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7530 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R (R Z5106 u38 38) u90 90) u102 102),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2169,(R Z5834 u112 112),Z2169,Z2169⟩,⟨Z3082,Z6603,Z3082,Z3082⟩⟩,⟨⟨Z377,(R Z4746 u76 76),(R (R Z7830 u116 116) u118 118),Z377⟩,⟨Z1399,(R (R Z5283 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2355,(R Z6024 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z6793 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4871 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5508,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6168,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7058,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2024,(R Z5689 u112 112),Z2024,Z2024⟩,⟨Z2881,(R (R Z6395 u88 88) u118 118),Z2881,Z2881⟩,⟨Z3644,(R Z7341 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3699,(R (R Z7402 u85 85) u88 88),(R u1 Z7 1)⟩,⟨Z924,(R Z5011 u76 76),Z924,Z924⟩,⟨Z2095,Z5736,Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6458,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3877,(R (R Z7555 u88 88) u118 118),(R u100 Z183 100)⟩,⟨Z1248,(R Z5168 u112 112),Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R Z5863 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3137 63),(R Z6662 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4780 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5428 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2401,(R Z6067 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6879 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,(R Z4904 u76 76),Z671,Z671⟩,⟨(R u100 Z1799 100),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),(R Z6284 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3522,(R Z7094 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3758,(R (R Z7476 u85 85) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z976,(R Z5039 u76 76),Z976,Z976⟩,⟨Z2130,(R (R Z5795 u38 38) u102 102),Z2130,Z2130⟩,⟨Z3002,Z6542,Z3002,Z3002⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4197 u90 90),(R Z7632 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1304,Z5214,Z1304,Z1304⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5960,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3194,(R Z6707 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z483,(R Z4814 u90 90),Z483,Z483⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5460 u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2517 49),(R Z6100 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,(R (R (R Z6943 u70 70) u85 85) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4931 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),Z5605,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6316 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3572,(R Z7167 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R Z7505 u88 88),(R u1 Z90 1)⟩,⟨(R Z1045 u22 22),Z5058,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2147 44),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),Z6575,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4721,(R Z7752 u118 118),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z5249 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6746 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4845 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1629 u30 30),Z5491,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6143,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z6981 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4966 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2002,Z5650,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R Z6364 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R Z7313 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7535 u88 88),(R u65 Z130 65)⟩,⟨Z1188,(R Z5123 u112 112),Z1188,Z1188⟩,⟨Z2179,Z5840,Z2179,Z2179⟩,⟨(R u44 Z3088 44),(R Z6619 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4750 u76 76),Z7839,(R (R Z400 u70 70) u88 88)⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨Z2364,(R Z6031 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z6798 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z586,(R (R Z4875 u38 38) u102 102),Z586,Z586⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5518 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6240 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,Z7067,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),(R Z4991 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,Z5700,Z2029,Z2029⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6400 u88 88),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3651,(R Z7359 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R (R Z7407 u85 85) u88 88),(R u1 Z12 1)⟩,⟨Z948,(R (R (R Z5024 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z2107,(R Z5747 u112 112),Z2107,Z2107⟩,⟨Z2961,Z6472,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R Z7563 u88 88),(R u1 Z199 1)⟩,⟨Z1273,Z5175,Z1273,Z1273⟩,⟨Z2241,(R Z5871 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6668 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4800,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5439 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6889 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1845 100),(R Z5572 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2712 49),(R Z6288 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3540,(R Z7115 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R Z7488 u85 85) u118 118),(R u1 Z39 1)⟩,⟨Z980,(R Z5044 u76 76),Z980,Z980⟩,⟨Z2135,(R (R Z5799 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6555,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4357,Z7659,(R u15 Z309 15)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5218 u112 112),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2295,(R Z5972 u85 85),Z2295,Z2295⟩,⟨(R Z3201 u30 30),(R Z6715 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4822 u90 90) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5473 u38 38) u102 102),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2524 49),(R Z6115 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z6949 u70 70) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4952 u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R (R Z5620 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u63 Z2820 63),(R Z6336 u85 85),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R Z7171 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R (R Z7510 u88 88) u118 118),(R u1 Z101 1)⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨(R u44 Z2151 44),(R (R Z5815 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,(R Z4736 u76 76),(R Z7763 u116 116),Z354⟩,⟨Z1389,Z5265,Z1389,Z1389⟩,⟨Z2344,Z6015,Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z6767,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4852,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1645 94),Z5497,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2547 49),Z6148,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R (R Z7014 u70 70) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4972 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2007,Z5660,Z2007,Z2007⟩,⟨Z2866,(R Z6376 u88 88),Z2866,Z2866⟩,⟨Z3620,(R (R Z7318 u88 88) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3847,(R Z7539 u88 88),Z152⟩,⟨Z1192,(R (R Z5139 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2183 u108 108),(R Z5847 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3110,Z6627,Z3110,Z3110⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4759 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1408,Z5301,Z1408,Z1408⟩,⟨Z2371,(R (R Z6042 u70 70) u85 85),Z2371,Z2371⟩,⟨(R u127 Z3262 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4886,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1752 100),(R (R Z5528 u90 90) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2636 113),Z6248,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z7080 u85 85) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z792 79),(R Z4997 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2040,(R (R Z5717 u38 38) u102 102),Z2040,Z2040⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6412,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3668,(R Z7380 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7411 u85 85),(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5028 u38 38) u76 76) u102 102),Z961,Z961⟩,⟨Z2113,Z5751,Z2113,Z2113⟩,⟨Z2981,(R Z6488 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7575 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5183 u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2248 44),Z5890,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3165 127),(R Z6692 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,Z4806,Z460,Z460⟩,⟨(R Z1469 u30 30),(R (R Z5445 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2465 44),(R (R Z6090 u70 70) u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3318,(R Z6900 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z703 94),(R Z4918 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z5577 u90 90) u112 112),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2738 113),(R (R Z6296 u85 85) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,Z7133,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R Z7494 u88 88),(R u65 Z63 65)⟩,⟨Z990,(R Z5049 u76 76),Z990,Z990⟩,⟨(R u44 Z2139 44),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3017 u90 90),(R Z6560 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4593 u38 38) u102 102),(R Z7676 u118 118),(R u15 Z320 15)⟩,⟨Z1356,(R Z5222 u90 90),Z1356,Z1356⟩,⟨Z2319,Z5980,Z2319,Z2319⟩,⟨(R u94 Z3213 94),(R (R Z6729 u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4829 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R Z6955 u70 70) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R (R Z5624 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6344 u85 85) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R (R Z7304 u85 85) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R Z7525 u88 88),(R u65 Z115 65)⟩,⟨Z1150,(R (R Z5093 u38 38) u102 102),Z1150,Z1150⟩,⟨Z2155,(R Z5824 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z6595 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z365,(R Z4740 u76 76),(R Z7767 u116 116),Z365⟩,⟨Z1394,(R (R Z5279 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2349,(R Z6020 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z6778,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4857,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5504 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6160 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3432,(R (R Z7032 u70 70) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4977 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,(R (R Z5677 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2875,(R (R Z6389 u88 88) u116 116),Z2875,Z2875⟩,⟨Z3637,Z7331,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3861,(R Z7545 u88 88),(R Z165 u36 36)⟩,⟨Z1202,(R (R Z5157 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2187,Z5851,Z2187,Z2187⟩,⟨(R (R Z3121 u108 108) u116 116),Z6639,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨Z2381,(R Z6051 u70 70),Z2381,Z2381⟩,⟨(R u63 Z3267 63),Z6822,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4891,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z5540 u90 90),Z1783,Z1783⟩,⟨Z2665,Z6260,Z2665,Z2665⟩,⟨Z3498,(R Z7085 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5721 u38 38) u102 102) u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z6438 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3688,Z7387,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R (R Z7398 u85 85) u88 88),(R u1 Z4 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5008 u76 76) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5732,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2946 113),Z6448,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3874,(R Z7551 u88 88),(R u100 Z177 100)⟩,⟨Z1236,(R (R Z5162 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2209,(R Z5858 u112 112),Z2209,Z2209⟩,⟨(R u63 Z3127 63),(R Z6647 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4775 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,(R Z5424 u90 90),Z1427,Z1427⟩,⟨(R Z2397 u112 112),(R Z6062 u70 70),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3272 63),(R Z6854 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4900 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1796 100),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2672 u36 36),Z6280,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3517,(R Z7091 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R (R Z7451 u85 85) u118 118),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),(R Z5036 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2122,Z2122⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4067 u76 76) u90 90),(R Z7615 u116 116),(R Z268 u22 22)⟩,⟨Z1291,(R Z5208 u90 90),Z1291,Z1291⟩,⟨(R u44 Z2258 44),(R Z5955 u70 70),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3185,(R (R Z6702 u116 116) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z475,Z4811,Z475,Z475⟩,⟨(R Z1499 u85 85),(R (R Z5455 u38 38) u102 102),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2514 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R Z6930 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z713 94),(R Z4926 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1871,(R Z5594 u112 112),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6310 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3564,(R Z7156 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3793,(R Z7502 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5054 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2144,(R (R Z5808 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u63 Z3031 63),Z6568,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4661,(R Z7686 u116 116),(R u79 Z340 79)⟩,⟨Z1369,(R Z5234 u90 90),Z1369,Z1369⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6742,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4836,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5486,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z6975 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z4963 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,(R Z5647 u112 112),Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z6355 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R Z7310 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7531 u88 88),(R u65 Z127 65)⟩,⟨(R (R Z1179 u85 85) u88 88),(R (R Z5111 u90 90) u112 112),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2170,Z5835,Z2170,Z2170⟩,⟨(R u44 Z3085 44),Z6604,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z378,(R (R Z4747 u76 76) u112 112),(R Z7831 u116 116),Z378⟩,⟨Z1400,(R (R Z5284 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2358,Z6027,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6794 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6234 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7061,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4987 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2025,Z5691,Z2025,Z2025⟩,⟨Z2883,(R (R Z6396 u88 88) u118 118),Z2883,Z2883⟩,⟨Z3645,Z7342,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R (R Z7403 u85 85) u88 88),(R u1 Z8 1)⟩,⟨Z939,(R (R (R Z5021 u38 38) u76 76) u102 102),Z939,Z939⟩,⟨Z2096,(R Z5739 u112 112),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6460,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3878,(R Z7556 u88 88),(R u100 Z186 100)⟩,⟨Z1254,Z5169,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z5864 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6663 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4781,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1442 u90 90),(R Z5430 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6068 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z6881 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,(R Z4906 u76 76),Z676,Z676⟩,⟨(R u100 Z1800 100),(R (R Z5562 u90 90) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2705 49),(R Z6285 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,Z7108,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7477 u85 85) u118 118),Z35⟩,⟨Z977,(R Z5040 u76 76),Z977,Z977⟩,⟨Z2131,(R (R Z5796 u38 38) u102 102),Z2131,Z2131⟩,⟨Z3003,Z6543,Z3003,Z3003⟩⟩,⟨⟨Z300,(R Z4199 u90 90),Z7646,Z300⟩,⟨(R (R Z1309 u18 18) u30 30),Z5215,(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5966,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3198,(R Z6711 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z484,(R Z4815 u90 90),Z484,Z484⟩,⟨(R u94 Z1536 94),Z5461,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),Z6106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4933 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z5606,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z6320 u85 85),Z2806,Z2806⟩,⟨Z3574,(R Z7168 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z7506 u88 88),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z5059 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2148 44),(R (R (R Z5812 u38 38) u102 102) u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),Z6579,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4731,Z7755,(R u79 Z346 79)⟩,⟨Z1376,(R (R Z5259 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2341,Z6003,Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z6747,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4846,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u30 30),Z5492,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2543 49),Z6144,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z6994 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4967 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2003,Z5651,Z2003,Z2003⟩,⟨Z2855,(R Z6368 u88 88),Z2855,Z2855⟩,⟨Z3617,(R Z7314 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R (R Z7536 u88 88) u116 116),Z141⟩,⟨Z1189,Z5124,Z1189,Z1189⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨(R u44 Z3091 44),(R Z6620 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z401 u70 70),Z4753,(R Z7841 u116 116),(R Z401 u70 70)⟩,⟨Z1404,Z5296,Z1404,Z1404⟩,⟨Z2367,(R Z6032 u70 70),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z6799 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,Z4880,Z618,Z618⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5519 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6242,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R (R Z7068 u85 85) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2030,(R Z5702 u112 112),Z2030,Z2030⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6403,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3661,(R Z7360 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R (R (R Z7408 u85 85) u88 88) u116 116),(R u1 Z18 1)⟩,⟨Z949,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z949,Z949⟩,⟨Z2108,(R Z5748 u112 112),Z2108,Z2108⟩,⟨Z2965,(R Z6483 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u1 Z200 1)⟩,⟨Z1274,Z5176,Z1274,Z1274⟩,⟨(R u44 Z2243 44),Z5872,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4801,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z5440,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6894 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4915 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1848 100),(R (R Z5573 u90 90) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2717 49),Z6290,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3542,(R Z7116 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7489 u88 88),(R u1 Z40 1)⟩,⟨Z987,(R Z5045 u76 76),Z987,Z987⟩,⟨Z2136,(R (R Z5800 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z6556,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4359,(R Z7670 u116 116),(R u15 Z314 15)⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨Z2300,(R Z5974 u88 88),Z2300,Z2300⟩,⟨(R Z3203 u30 30),(R (R Z6717 u70 70) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4823 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5474 u38 38) u102 102),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2525 113),(R Z6116 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R (R Z6950 u70 70) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z737 15),(R Z4953 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1913,Z1913⟩,⟨(R u63 Z2821 63),(R (R Z6338 u85 85) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3581,(R Z7172 u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R Z7511 u88 88),(R u1 Z102 1)⟩,⟨Z1130,Z5070,Z1130,Z1130⟩,⟨(R u44 Z2152 44),(R (R Z5816 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),(R Z6590 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z356,(R (R Z4737 u76 76) u90 90),(R Z7764 u118 118),Z356⟩,⟨Z1390,Z5266,Z1390,Z1390⟩,⟨Z2345,Z6016,Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z6769,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4853,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1657 u88 88),Z5498,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),Z6155,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R (R Z7019 u70 70) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4973 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2009,(R (R Z5673 u38 38) u102 102),Z2009,Z2009⟩,⟨Z2870,(R Z6380 u88 88),Z2870,Z2870⟩,⟨Z3632,(R Z7319 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3848,(R Z7542 u88 88),Z158⟩,⟨Z1199,(R Z5144 u112 112),Z1199,Z1199⟩,⟨(R Z2184 u108 108),(R Z5848 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6628,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4760,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1409,(R Z5307 u112 112),Z1409,Z1409⟩,⟨(R Z2372 u38 38),(R (R Z6044 u70 70) u85 85),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3263 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4887,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1753 100),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2645 u116 116),Z6254,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3464,(R Z7081 u85 85),Z3464,Z3464⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4998 u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2050,(R (R Z5718 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2912,Z6416,Z2912,Z2912⟩,⟨Z3680,(R Z7381 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7422 u85 85),(R u65 Z23 65)⟩,⟨(R Z964 u81 81),(R Z5029 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2115,Z5752,Z2115,Z2115⟩,⟨Z2984,Z6491,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R Z7576 u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5187 u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2249 44),Z5918,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3166 127),(R Z6695 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z465,Z4807,Z465,Z465⟩,⟨(R Z1470 u30 30),(R Z5450 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2471 44),(R (R Z6091 u70 70) u116 116),(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3319,(R (R Z6918 u70 70) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4919 u76 76),Z704,Z704⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5578 u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6298 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R Z7134 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3769,(R Z7497 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z998 82),(R Z5050 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u44 Z2140 44),(R (R Z5804 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3018,(R Z6562 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4595 u38 38) u102 102),Z7677,(R u79 Z328 79)⟩,⟨Z1362,(R Z5224 u90 90),Z1362,Z1362⟩,⟨Z2321,Z5982,Z2321,Z2321⟩,⟨(R u94 Z3216 94),Z6732,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4831,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5478 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6123,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,(R (R (R Z6956 u70 70) u88 88) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z743 79),(R Z4958 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z5628 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6348 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R (R Z7305 u85 85) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7527 u88 88),(R u65 Z116 65)⟩,⟨Z1153,(R Z5098 u112 112),Z1153,Z1153⟩,⟨Z2156,Z5826,Z2156,Z2156⟩,⟨Z3068,(R Z6596 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z366,(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7768 u118 118),Z366⟩,⟨Z1395,(R (R Z5280 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2351,(R Z6021 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z6779 u85 85) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4868 u38 38) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3433,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4978 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R (R Z5678 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2877,(R (R Z6390 u88 88) u116 116),Z2877,Z2877⟩,⟨Z3639,Z7333,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3864,(R Z7546 u88 88),(R Z166 u36 36)⟩,⟨(R Z1204 u22 22),(R (R Z5158 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2188 u108 108),Z5852,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6640,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4766,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z5418 u90 90),Z1413,Z1413⟩,⟨Z2384,(R Z6052 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z6826 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4892,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6264,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,(R Z7086 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5004 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5722 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),(R Z6440 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3689,(R Z7393 u118 118),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R (R Z7399 u85 85) u88 88),(R u1 Z5 1)⟩,⟨Z917,(R Z5009 u76 76),Z917,Z917⟩,⟨Z2083,(R Z5734 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6455,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z179,Z3875,(R Z7553 u88 88),Z179⟩,⟨Z1238,(R (R Z5163 u38 38) u102 102),Z1238,Z1238⟩,⟨Z2229,(R Z5859 u112 112),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6659,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4777,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,(R Z5425 u90 90),Z1429,Z1429⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6063 u70 70),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6867 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4901,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2673 u36 36),(R Z6282 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3519,(R (R Z7092 u88 88) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R (R Z7465 u85 85) u116 116),(R u65 Z30 65)⟩,⟨Z970,(R Z5037 u76 76),Z970,Z970⟩,⟨Z2125,(R (R Z5793 u38 38) u102 102),Z2125,Z2125⟩,⟨Z2994,Z6539,Z2994,Z2994⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z7630 u116 116) u118 118),(R Z269 u38 38)⟩,⟨Z1292,Z5211,Z1292,Z1292⟩,⟨(R u44 Z2261 44),(R Z5956 u70 70),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3188,(R (R Z6703 u116 116) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z478,Z4812,Z478,Z478⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5457,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2515 49),(R Z6098 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R (R (R Z6932 u70 70) u85 85) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1885,Z5595,Z1885,Z1885⟩,⟨(R Z2775 u22 22),(R Z6311 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,Z7159,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7503 u88 88),Z88⟩,⟨Z1038,(R Z5055 u76 76),Z1038,Z1038⟩,⟨Z2145,(R (R Z5809 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u63 Z3036 63),Z6571,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4665,(R Z7687 u118 118),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5238 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2330,Z5995,Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6744,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4840 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6136,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3392,(R (R Z6979 u70 70) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4964 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R Z5648 u112 112),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6362 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z7311 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7532 u88 88),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5112 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,Z5838,Z2171,Z2171⟩,⟨Z3086,Z6608,Z3086,Z3086⟩⟩,⟨⟨Z386,(R Z4748 u76 76),(R Z7832 u118 118),Z386⟩,⟨Z1401,Z5292,Z1401,Z1401⟩,⟨Z2360,Z6028,Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z6796 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4873 u38 38) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1712,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2609 49),(R Z6236 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3454,(R Z7065 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z765 15),(R Z4988 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2027,(R Z5694 u112 112),Z2027,Z2027⟩,⟨Z2884,(R Z6397 u88 88),Z2884,Z2884⟩,⟨Z3647,Z7355,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R (R Z7404 u85 85) u88 88),(R u1 Z9 1)⟩,⟨Z940,(R (R (R Z5022 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨Z2104,Z5740,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6467,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3879,(R (R Z7561 u88 88) u116 116),(R Z188 u76 76)⟩,⟨Z1259,Z5173,Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z5869 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6664 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4782,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5432,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6882 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z682,(R (R Z4907 u76 76) u90 90),Z682,Z682⟩,⟨Z1808,(R (R Z5568 u90 90) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R Z6286 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z7112,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z7484 u85 85) u118 118),(R u1 Z36 1)⟩,⟨Z978,(R Z5041 u76 76),Z978,Z978⟩,⟨Z2133,(R (R Z5797 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3005,Z6547,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z305 15),(R Z4313 u90 90),(R Z7649 u116 116),(R u15 Z305 15)⟩,⟨(R (R Z1310 u18 18) u30 30),Z5216,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5968,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R Z3199 u30 30),(R Z6712 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z492,(R (R (R Z4817 u38 38) u90 90) u102 102),Z492,Z492⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5462,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2519 49),Z6108,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3351,(R (R Z6946 u70 70) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z5618 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6323 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,Z7169,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7508 u88 88),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),Z5062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2149 44),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),Z6580,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,(R Z4733 u76 76),(R Z7756 u116 116),Z349⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨Z2342,Z6007,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z6764 u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4847,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1631,(R Z5495 u112 112),Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z6146,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R Z6998 u70 70) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4968 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2004,Z5652,Z2004,Z2004⟩,⟨Z2859,(R Z6372 u88 88),Z2859,Z2859⟩,⟨Z3618,(R Z7316 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z146,Z3843,(R (R Z7537 u88 88) u118 118),Z146⟩,⟨Z1190,(R (R Z5129 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2181,(R Z5843 u112 112),Z2181,Z2181⟩,⟨Z3093,(R Z6623 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4754 u90 90),(R (R Z7849 u116 116) u118 118),(R (R Z402 u70 70) u88 88)⟩,⟨Z1406,Z5297,Z1406,Z1406⟩,⟨(R Z2369 u38 38),(R Z6038 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),(R Z6800 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4881,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u36 36),(R Z5520 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6244,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7070 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),(R Z4994 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2038,(R Z5704 u112 112),Z2038,Z2038⟩,⟨(R (R Z2909 u88 88) u118 118),Z6404,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3665,Z7361,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R (R (R Z7409 u85 85) u88 88) u118 118),(R u65 Z19 65)⟩,⟨Z950,(R (R (R Z5026 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨Z2110,(R Z5749 u112 112),Z2110,Z2110⟩,⟨Z2977,(R Z6484 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R (R Z7565 u88 88) u116 116),(R u1 Z201 1)⟩,⟨Z1277,Z5177,Z1277,Z1277⟩,⟨(R u44 Z2245 44),Z5874,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4802,Z455,Z455⟩,⟨Z1465,Z5441,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6087 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u112 112),(R Z6897 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4916 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1851 100),(R Z5574 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2718 49),Z6291,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3543,Z7117,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7491 u88 88),(R u1 Z42 1)⟩,⟨Z988,(R Z5046 u76 76),Z988,Z988⟩,⟨(R u44 Z2137 44),(R (R Z5801 u38 38) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3015 u90 90),(R Z6558 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4517 u38 38) u102 102),(R Z7671 u118 118),(R u15 Z315 15)⟩,⟨Z1343,Z5220,Z1343,Z1343⟩,⟨Z2313,(R Z5976 u88 88),Z2313,Z2313⟩,⟨Z3209,(R Z6719 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4825 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5475 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R (R Z6952 u70 70) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),(R Z4954 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1917,(R (R Z5622 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u63 Z2824 63),(R (R Z6340 u85 85) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3585,(R (R Z7293 u85 85) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R Z7522 u88 88),(R u1 Z103 1)⟩,⟨Z1141,(R Z5088 u90 90),Z1141,Z1141⟩,⟨Z2153,(R Z5819 u112 112),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z6591 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z359,(R Z4738 u76 76),Z7765,Z359⟩,⟨Z1392,(R (R Z5277 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2347,(R Z6018 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z6776 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4855 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6156,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7020 u70 70) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2010,(R (R Z5674 u38 38) u102 102),Z2010,Z2010⟩,⟨Z2871,(R Z6387 u88 88),Z2871,Z2871⟩,⟨Z3633,Z7320,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R (R Z7543 u88 88) u116 116),(R Z163 u36 36)⟩,⟨Z1200,Z5145,Z1200,Z1200⟩,⟨(R Z2185 u108 108),(R Z5849 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3119 u116 116),Z6631,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z406,Z4761,Z406,Z406⟩,⟨Z1410,(R Z5308 u112 112),Z1410,Z1410⟩,⟨(R Z2374 u38 38),(R (R Z6046 u70 70) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3265 63),(R Z6805 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4888,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1763 u102 102),(R (R Z5538 u90 90) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,Z6255,Z2652,Z2652⟩,⟨Z3465,(R Z7082 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5719 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z6420,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,Z7382,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7431 u85 85) u116 116),(R u65 Z24 65)⟩,⟨(R Z965 u81 81),(R (R Z5032 u76 76) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2116,(R (R Z5789 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2986,Z6492,Z2986,Z2986⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3979,Z7577,(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5189 u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),(R Z5942 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3175,(R Z6696 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z470,Z4808,Z470,Z470⟩,⟨(R Z1471 u30 30),Z5451,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2478,(R (R Z6092 u70 70) u116 116),Z2478,Z2478⟩,⟨Z3320,(R Z6920 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z707 94),(R Z4920 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5581 u90 90) u112 112),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6302 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3559,Z7136,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R (R Z7498 u88 88) u116 116),(R u65 Z65 65)⟩,⟨(R u82 Z999 82),(R (R Z5051 u76 76) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2141,(R (R Z5805 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u63 Z3019 63),(R Z6563 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4600 u38 38) u102 102),(R Z7682 u116 116),(R u79 Z331 79)⟩,⟨Z1363,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1363,Z1363⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨(R u94 Z3219 94),(R Z6734 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5479 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z4959 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R Z5634 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6352 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3593,(R Z7306 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R (R Z7528 u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z1154,Z5099,Z1154,Z1154⟩,⟨Z2167,(R Z5828 u112 112),Z2167,Z2167⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩,⟨⟨Z369,(R Z4744 u76 76),(R Z7796 u118 118),Z369⟩,⟨Z1397,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1397,Z1397⟩,⟨Z2352,(R Z6022 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R Z6790 u85 85) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4869 u38 38) u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5506,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6164 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,(R (R Z7036 u70 70) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),(R Z4979 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2019,(R (R Z5679 u38 38) u102 102),Z2019,Z2019⟩,⟨Z2878,(R (R Z6391 u88 88) u116 116),Z2878,Z2878⟩,⟨Z3641,Z7336,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3866,(R Z7548 u88 88),(R Z167 u36 36)⟩,⟨(R Z1205 u22 22),(R (R Z5159 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2189,(R Z5853 u112 112),Z2189,Z2189⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6642 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4769,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1414,(R Z5419 u90 90),Z1414,Z1414⟩,⟨Z2393,(R Z6054 u70 70),Z2393,Z2393⟩,⟨(R u63 Z3269 63),Z6828,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4894 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2669,Z6268,Z2669,Z2669⟩,⟨Z3501,(R Z7087 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5005 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u100 Z2062 100),(R (R Z5723 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2932 49),(R Z6442 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3690,(R (R Z7395 u116 116) u118 118),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R (R Z7401 u85 85) u88 88),(R u1 Z6 1)⟩,⟨Z922,(R Z5010 u76 76),Z922,Z922⟩,⟨Z2089,Z5735,Z2089,Z2089⟩,⟨(R u113 Z2952 113),Z6456,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3876,(R (R Z7554 u88 88) u116 116),(R u100 Z180 100)⟩,⟨Z1242,(R (R Z5164 u38 38) u102 102),Z1242,Z1242⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z6660,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4778,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1438,(R (R Z5427 u90 90) u112 112),Z1438,Z1438⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6064 u70 70),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z6868,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4903,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R Z6283 u116 116),Z2700,Z2700⟩,⟨Z3521,(R (R Z7093 u88 88) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7471 u85 85) u116 116),(R u65 Z32 65)⟩,⟨Z975,(R (R Z5038 u76 76) u112 112),Z975,Z975⟩,⟨Z2128,(R (R Z5794 u38 38) u102 102),Z2128,Z2128⟩,⟨Z2997,Z6540,Z2997,Z2997⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4093 u76 76),(R Z7631 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1298,(R (R Z5213 u38 38) u102 102),Z1298,Z1298⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5959,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3191,(R (R Z6704 u116 116) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z481,(R Z4813 u90 90),Z481,Z481⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5458,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2516 49),(R Z6099 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3326,(R (R Z6936 u70 70) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z719 u70 70),(R Z4930 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1892 u38 38),(R (R Z5599 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6312 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3569,Z7162,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R Z7504 u88 88),(R u1 Z89 1)⟩,⟨(R Z1044 u22 22),(R Z5056 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2146,(R (R Z5810 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4685,(R Z7751 u116 116),(R u79 Z343 79)⟩,⟨Z1371,Z5245,Z1371,Z1371⟩,⟨Z2338,Z5996,Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z6745 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4842,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u30 30),(R Z5490 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2541,Z6140,Z2541,Z2541⟩,⟨Z3393,(R (R Z6980 u70 70) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4965 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2001,(R Z5649 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R Z6363 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z7312 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7533 u88 88),(R u65 Z129 65)⟩,⟨Z1187,(R (R Z5118 u38 38) u102 102),Z1187,Z1187⟩,⟨Z2172,(R Z5839 u112 112),Z2172,Z2172⟩,⟨(R u44 Z3087 44),Z6616,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z397,(R Z4749 u76 76),(R Z7838 u118 118),Z397⟩,⟨Z1402,(R Z5294 u112 112),Z1402,Z1402⟩,⟨Z2361,(R Z6030 u70 70),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z6797 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4874 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5517 u90 90) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6238 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z7066 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),(R Z4989 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2028,Z5696,Z2028,Z2028⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6399 u88 88),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R (R Z7405 u85 85) u88 88),(R u1 Z10 1)⟩,⟨Z941,(R (R (R Z5023 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z2105,Z5741,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6470,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z3880,(R (R Z7562 u88 88) u118 118),Z194⟩,⟨Z1260,(R Z5174 u112 112),Z1260,Z1260⟩,⟨(R Z2240 u108 108),(R Z5870 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6667 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4799 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5434 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6075 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R Z4910 u76 76),Z689,Z689⟩,⟨Z1817,(R Z5569 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6287 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7114,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R (R Z7486 u85 85) u116 116) u118 118),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5043 u76 76) u112 112),Z979,Z979⟩,⟨Z2134,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2134,Z2134⟩,⟨Z3008,Z6548,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z308 15),(R Z4315 u90 90),Z7651,(R u15 Z308 15)⟩,⟨(R Z1311 u30 30),Z5217,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5970 u85 85),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3200 u30 30),(R Z6713 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z503,(R Z4819 u90 90),Z503,Z503⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5463,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2521 49),(R Z6112 u85 85),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3352,(R (R Z6947 u70 70) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),(R Z4935 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R (R Z5619 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6328 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R Z7170 u116 116) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R (R Z7509 u88 88) u116 116),(R u1 Z100 1)⟩,⟨Z1049,(R (R Z5064 u38 38) u102 102),Z1049,Z1049⟩,⟨(R u44 Z2150 44),(R (R Z5814 u38 38) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),Z6587,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4734 u76 76),Z7758,Z353⟩,⟨Z1388,(R Z5264 u112 112),Z1388,Z1388⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z6765 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4850 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1644 94),Z5496,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2546 49),Z6147,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R (R Z6999 u70 70) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2006,(R (R Z5654 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2860,(R Z6375 u88 88),Z2860,Z2860⟩,⟨Z3619,(R (R Z7317 u88 88) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z147,Z3845,(R Z7538 u88 88),Z147⟩,⟨Z1191,Z5135,Z1191,Z1191⟩,⟨Z2182,Z5845,Z2182,Z2182⟩,⟨Z3101,(R Z6624 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4757,(R (R Z7852 u116 116) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1407,(R Z5299 u112 112),Z1407,Z1407⟩,⟨(R Z2370 u38 38),(R Z6040 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3261 127),(R Z6802 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4885 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),Z6246,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R (R Z7079 u85 85) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z787 79),(R Z4996 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2039,Z5705,Z2039,Z2039⟩,⟨(R (R Z2910 u88 88) u116 116),Z6410,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3666,(R Z7368 u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R (R Z7410 u85 85) u88 88),(R u65 Z20 65)⟩,⟨Z952,(R (R (R Z5027 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨Z2112,Z5750,Z2112,Z2112⟩,⟨Z2978,(R Z6486 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R (R Z7566 u88 88) u118 118),(R u1 Z213 1)⟩,⟨Z1280,(R Z5179 u112 112),Z1280,Z1280⟩,⟨(R u44 Z2246 44),Z5882,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3164 127),(R Z6691 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R (R Z4804 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1468 u30 30),Z5443,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6088 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R (R Z6899 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4917 u76 76) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1857 100),(R Z5576 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3546,Z7131,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7493 u88 88),(R u1 Z44 1)⟩,⟨Z989,(R (R Z5047 u76 76) u112 112),Z989,Z989⟩,⟨(R u44 Z2138 44),(R (R Z5802 u38 38) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3016 u90 90),(R Z6559 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4519 u38 38) u102 102),(R Z7675 u116 116),(R u15 Z318 15)⟩,⟨Z1350,Z5221,Z1350,Z1350⟩,⟨Z2318,Z5978,Z2318,Z2318⟩,⟨(R u94 Z3210 94),(R (R Z6728 u70 70) u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4827,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5476 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6119,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R (R Z6953 u70 70) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z4955 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R (R Z5623 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z6342 u85 85) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3586,(R Z7297 u85 85),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7524 u88 88),(R u1 Z104 1)⟩,⟨Z1142,Z5091,Z1142,Z1142⟩,⟨Z2154,Z5821,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z6592 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z364,(R Z4739 u76 76),(R (R Z7766 u116 116) u118 118),Z364⟩,⟨Z1393,(R (R Z5278 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2348,(R Z6019 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z6777 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,Z4856,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6159 u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3420,(R Z7021 u70 70),Z3420,Z3420⟩⟩,⟨⟨Z758,(R (R Z4976 u76 76) u90 90),Z758,Z758⟩,⟨Z2013,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2013,Z2013⟩,⟨Z2872,(R Z6388 u88 88),Z2872,Z2872⟩,⟨Z3635,Z7322,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,(R (R Z7544 u88 88) u118 118),(R Z164 u36 36)⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨(R Z2186 u108 108),Z5850,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3120 u108 108),Z6632,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4764 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z5310,Z1411,Z1411⟩,⟨Z2380,(R (R Z6048 u70 70) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3266 63),Z6817,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4890 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z5539 u90 90),Z1765,Z1765⟩,⟨Z2656,Z6256,Z2656,Z2656⟩,⟨Z3467,(R Z7083 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5720 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6428,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7386 u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7446 u85 85),(R u65 Z25 65)⟩,⟨(R Z966 u81 81),(R Z5033 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2119,(R (R Z5790 u38 38) u102 102),Z2119,Z2119⟩,⟨Z2989,Z6534,Z2989,Z2989⟩⟩,⟨⟨Z249,Z3991,Z7596,Z249⟩,⟨(R (R Z1286 u81 81) u90 90),Z5190,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),Z5950,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3177,Z6699,Z3177,Z3177⟩⟩,⟨⟨Z471,(R Z4809 u112 112),Z471,Z471⟩,⟨(R u94 Z1479 94),Z5452,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z6925 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z709 94),(R Z4922 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z5583 u90 90) u112 112),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2755,(R Z6304 u85 85),Z2755,Z2755⟩,⟨Z3560,Z7144,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3773,(R (R Z7499 u88 88) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1004,(R (R Z5052 u76 76) u112 112),Z1004,Z1004⟩,⟨Z2142,(R (R Z5806 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z6564 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z7683 u118 118),(R u79 Z334 79)⟩,⟨Z1364,(R Z5228 u90 90),Z1364,Z1364⟩,⟨Z2327,Z5990,Z2327,Z2327⟩,⟨(R u94 Z3222 94),Z6736,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4834 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5480 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R (R Z6958 u70 70) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),(R Z4960 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z5639 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6353 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,(R Z7307 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R (R Z7529 u88 88) u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5100,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2168,(R Z5833 u112 112),Z2168,Z2168⟩,⟨(R u44 Z3079 44),Z6600,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z372,(R Z4745 u76 76),(R Z7821 u118 118),Z372⟩,⟨Z1398,(R (R Z5282 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2354,(R Z6023 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R (R Z4870 u38 38) u102 102),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6167,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,(R Z7054 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z762 15),(R Z4980 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2022,(R Z5683 u112 112),Z2022,Z2022⟩,⟨Z2880,(R (R Z6393 u88 88) u118 118),Z2880,Z2880⟩,⟨Z3642,(R Z7340 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z173,Z3868,(R (R Z7549 u88 88) u116 116),Z173⟩,⟨(R Z1208 u22 22),(R (R Z5160 u38 38) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2191 44),Z5855,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3125 63),(R Z6643 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4770 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1418,(R Z5420 u90 90),Z1418,Z1418⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6055 u70 70),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),Z6842,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4898 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6272,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,(R Z7088 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u82 Z906 82),(R Z5006 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u100 Z2063 100),(R (R Z5724 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2940 113),(R Z6444 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3691,(R Z7396 u116 116),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33782 ok33782)
