import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s17239 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107814964) (lf 155655) (lf 155655)) (lf 92487031319405306755432466) (lf 1892547) (lf 3195205)) (node (node (lf 95118293049483) (lf 108860778528776) (lf 95118293049483) (lf 95118293049483)) (lf 138001260109979) (lf 139104396091627) (lf 113262785298476)) (node (node (lf 12282159239) (lf 111062083518506) (lf 12282159239) (lf 12282159239)) (lf 1053962173398212802) (lf 1117027414004498644) (lf 131953878761530)) (node (node (lf 15369347241) (lf 8707854095871248138296) (lf 15369347241) (lf 15369347241)) (lf 16443416725) (lf 1153060609606975724) (lf 837755296893321244))) (node (node (node (lf 1409392645) (lf 131953878106170) (lf 1409392645) (lf 1409392645)) (lf 33538930286613) (lf 1941733) (lf 3539297)) (node (node (lf 13892706443) (lf 129751768203276) (lf 13892706443) (lf 13892706443)) (lf 35738221977629) (lf 16175194319) (lf 13826023488)) (node (node (lf 12550627475) (lf 115461069619256) (lf 12550627475) (lf 12550627475)) (lf 565261) (lf 13872528070710259515448) (lf 1135043455203901560)) (node (node (lf 1035927981531660455) (lf 9003002007648207601732) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 2040021) (lf 1958111) (lf 92363272126504))) (node (node (node (lf 10134560903) (lf 105012487749640) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651826838) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 5570453523) (lf 101165002326036) (lf 5570453523) (lf 5570453523)) (lf 96718788228421268288241696) (lf 7852679251) (lf 138554572824700)) (node (node (lf 121506572181645) (lf 127556503011396) (lf 121506572181645) (lf 121506572181645)) (lf 133605361361107) (lf 9445854497302812360888) (lf 16106553368)) (node (lf 32438747504683) (lf 6241869909) (lf 3350935) (lf 1116987273641361452))) (node (node (node (lf 11342585993) (lf 14966931530) (lf 11342585993) (lf 11342585993)) (lf 66524279119913) (lf 16712016041) (lf 138551552508028)) (node (node (lf 83417800140907063963435012) (lf 9003001981259928535060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1468229558381068294) (lf 66528305913909) (lf 1134992877669023772)) (node (node (lf 1564815) (lf 129757942218856) (lf 1564815) (lf 1564815)) (lf 64327672045637) (lf 68727329366109) (lf 1117009263874179096)) (node (lf 1351139265865949196) (lf 121510666338460) (lf 3457325) (lf 1135002771930906670)))) (node (node (node (node (lf 1204357) (lf 1135023662652096564) (lf 1204357) (lf 1204357)) (lf 133603213598867) (lf 1089999768121016514) (lf 3162439)) (node (node (lf 95118293049477) (lf 134149546344456) (lf 95118293049477) (lf 95118293049477)) (lf 1126004372998013082) (lf 132507057823917) (lf 13826023476)) (node (node (lf 10330428900450345598996) (lf 129753781469226) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 614469) (lf 8121147447) (lf 16107307072)) (node (node (lf 15302197380) (lf 1098986069003108412) (lf 15302197380) (lf 15302197380)) (lf 134704470204565) (lf 1153060609204256988) (lf 954848888547180572))) (node (node (node (lf 1122437) (lf 9298113878533520130106) (lf 1122437) (lf 1122437)) (lf 11363716797751741530132) (lf 7047274567) (lf 3342691)) (node (node (lf 7600842263877932630150) (lf 7453313345080875483148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 68723839311901) (lf 16040911055) (lf 119860593451098)) (node (node (lf 14698373275) (lf 134152767569976) (lf 14698373275) (lf 14698373275)) (lf 7315628101) (lf 136905775554745) (lf 819747494782369816)) (node (node (lf 1384489) (lf 9003002010946742485066) (lf 1384489) (lf 1384489)) (lf 121510733439179) (lf 8658067577) (lf 1080963977401778216))) (node (node (node (lf 11208417415) (lf 12819152934) (lf 11208417415) (lf 11208417415)) (lf 31339772813353) (lf 1621361843598311464) (lf 3416479)) (node (node (lf 14161191059) (lf 120956211920916) (lf 14161191059) (lf 14161191059)) (lf 581699) (lf 16846332147) (lf 13825605656)) (node (node (lf 990878240020267148) (lf 129755660517446) (lf 990878240020267148) (lf 990878240020267148)) (lf 8929206034056162730178) (lf 8255135803) (lf 100059853537304)) (node (lf 129205167038635) (lf 8389369941) (lf 3326217) (lf 7822257251347178405932))) (node (node (node (lf 11476770955) (lf 15570821224) (lf 11476770955) (lf 11476770955)) (lf 66524816023577) (lf 16846266603) (lf 107214597963800)) (node (node (lf 117108525670533) (lf 11140562982) (lf 117108525670533) (lf 117108525670533)) (lf 15503909063) (lf 112434676543674628493180980) (lf 113261241565228)) (node (node (lf 2214830105) (lf 882806686598266936) (lf 2214830105) (lf 2214830105)) (lf 14832804051) (lf 114852675792889672658419804) (lf 774704901304713244)) (node (lf 15906218125) (lf 1827035) (lf 3359031) (lf 131953609588788)))) (node (node (node (node (lf 1597575) (lf 136355548954676) (lf 1597575) (lf 1597575)) (lf 133053390676114) (lf 7852630117) (lf 3359067)) (node (node (lf 774704907479523466) (lf 93467883945996) (lf 774704907479523466) (lf 774704907479523466)) (lf 68723839311931) (lf 9298240007368016167084) (lf 113262785380406)) (node (node (lf 1269787) (lf 107764085456946) (lf 1269787) (lf 1269787)) (lf 6241738821) (lf 16712130743) (lf 16107815056)) (node (node (lf 56628540203047) (lf 1062970465587003452) (lf 56628540203047) (lf 56628540203047)) (lf 1540295949585793046) (lf 2105591) (lf 131955221037084))) (node (node (node (lf 13221601413) (lf 1135023662652096576) (lf 13221601413) (lf 13221601413)) (lf 101717107957927) (lf 16577798375) (lf 3342697)) (node (node (lf 720655664502898824) (lf 8117450174931155845132) (lf 720655664502898824) (lf 720655664502898824)) (lf 68723570745373) (lf 132507192107241) (lf 963886881576763476)) (node (node (lf 85837127663781805736280084) (lf 14093533244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 131405532717255) (lf 17249018101) (lf 1116985074618007576)) (node (lf 57728185999369) (lf 9224371956933029675162) (lf 8658034753) (lf 1116985074618204200))) (node (node (node (lf 1122313) (lf 945860936517435434) (lf 1122313) (lf 1122313)) (lf 35737953558553) (lf 16712016103) (lf 107212853870620)) (node (node (lf 14161240211) (lf 828743699323617300) (lf 14161240211) (lf 14161240211)) (lf 1663171) (lf 16846315731) (lf 138548129792024)) (node (node (lf 1319067) (lf 134153975529546) (lf 1319067) (lf 1319067)) (lf 8929206034056095482002) (lf 16980598971) (lf 102258876825624)) (node (lf 1053937981860438154) (lf 8389369885) (lf 3424537) (lf 954857684640202796))) (node (node (node (lf 11476885643) (lf 1062954527768805432) (lf 11476885643) (lf 11476885643)) (lf 12416630952) (lf 16040943787) (lf 16107724824)) (node (node (lf 116558232961156) (lf 120957419880486) (lf 116558232961156) (lf 116558232961156)) (lf 1908935) (lf 139104664576213) (lf 9664200756)) (node (node (lf 270361) (lf 1044936275599523896) (lf 270361) (lf 270361)) (lf 121510330785941) (lf 139105067245805) (lf 9150359765465805717532)) (node (lf 131403384971407) (lf 843877) (lf 3350935) (lf 954865381221548084)))) (node (node (node (node (lf 873778601320824964) (lf 131953609670710) (lf 873778601320824964) (lf 873778601320824964)) (lf 64325255864371) (lf 16443580645) (lf 3408225)) (node (node (lf 9731956871) (lf 111060070252556) (lf 9731956871) (lf 9731956871)) (lf 33539064438813) (lf 1135039063399366828) (lf 1135014320695902262)) (node (node (lf 10537361555) (lf 134152364916786) (lf 10537361555) (lf 10537361555)) (lf 6241738765) (lf 16577781943) (lf 1135023663994601556)) (node (node (lf 127005338443943) (lf 8117513256112264724548) (lf 127005338443943) (lf 127005338443943)) (lf 14430036119) (lf 2056431) (lf 9298140883638609985564))) (node (node (node (lf 2617319431) (lf 131955758317654) (lf 2617319431) (lf 2617319431)) (lf 100617327796375) (lf 16040911015) (lf 3309941)) (node (node (lf 87970662154376) (lf 8707854071681992327180) (lf 87970662154376) (lf 87970662154376)) (lf 1564859) (lf 140753663541484) (lf 131955758227542)) (node (node (lf 121506572230797) (lf 16375513148) (lf 121506572230797) (lf 121506572230797)) (lf 1071978770998050958) (lf 16712114361) (lf 1116987273641295896)) (node (lf 12416524425) (lf 6241869909) (lf 17249018097) (lf 837764092583641132))) (node (node (node (lf 9731907719) (lf 13154902084) (lf 9731907719) (lf 9731907719)) (lf 35737953542185) (lf 16712016101) (lf 116561319952468)) (node (node (lf 29139004497941) (lf 9002893894868871446548) (lf 29139004497941) (lf 29139004497941)) (lf 15369674949) (lf 2007157) (lf 85771571167260)) (node (node (lf 1269911) (lf 134154512400466) (lf 1269911) (lf 1269911)) (lf 51132995624981) (lf 16846250171) (lf 136347495432216)) (node (lf 33538124898317) (lf 121510733455517) (lf 3162407) (lf 131955221168172))) (node (node (node (lf 1155085) (lf 93467615510536) (lf 1155085) (lf 1155085)) (lf 16644513960) (lf 9224444023324234301610) (lf 131954482839580)) (node (node (lf 5838675991) (lf 101166478721066) (lf 5838675991) (lf 5838675991)) (lf 1908873) (lf 139104664461525) (lf 136349106503732)) (node (node (lf 319523) (lf 8117450199120411656248) (lf 319523) (lf 319523)) (lf 16443482325) (lf 141304224719069) (lf 954848888547082268)) (node (lf 1071961176664260750) (lf 1990885) (lf 3506497) (lf 116553870213172))))) (node (node (node (node (node (lf 155659) (lf 136353267253300) (lf 155659) (lf 155659)) (lf 102816619585683) (lf 1990891) (lf 3227973)) (node (node (lf 86321394720901) (lf 120955406614536) (lf 86321394720901) (lf 86321394720901)) (lf 855786745484361882) (lf 132507057873069) (lf 954870334929666092)) (node (node (lf 14429642887) (lf 115460130095146) (lf 14429642887) (lf 14429642887)) (lf 981897982089117834) (lf 1135041812513980628) (lf 1135009370343440442)) (node (node (lf 11544100996) (lf 909834881834975292) (lf 11544100996) (lf 11544100996)) (lf 134705007206597) (lf 1153060609606975708) (lf 1080966175619760156))) (node (node (node (lf 4630683653) (lf 1116994970222854202) (lf 4630683653) (lf 4630683653)) (lf 64325524332597) (lf 16443547845) (lf 3162467)) (node (node (lf 11745222791) (lf 134149814779916) (lf 11745222791) (lf 11745222791)) (lf 68723839311925) (lf 16175194287) (lf 116561319460928)) (node (node (lf 14698111123) (lf 120958627840056) (lf 14698111123) (lf 14698111123)) (lf 893021) (lf 13872528070710259417144) (lf 85766202163224)) (node (node (lf 1035923583082487942) (lf 8117513259410799607882) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16644751572) (lf 1958079) (lf 131952670048296))) (node (node (node (lf 11208302727) (lf 12818939916) (lf 11208302727) (lf 11208302727)) (lf 9076653868811560468630) (lf 1908841) (lf 3187075)) (node (node (lf 10134659219) (lf 9932603412) (lf 10134659219) (lf 10134659219)) (lf 11806492703664705601568) (lf 7852679219) (lf 85771570872344)) (node (node (lf 720662262378037388) (lf 129755526299716) (lf 720662262378037388) (lf 720662262378037388)) (lf 120410819158163) (lf 2056315) (lf 136347495333912)) (node (lf 90068884532266470469812234) (lf 8389369947) (lf 3178761) (lf 1135001672419278892))) (node (node (node (lf 756683911430455428) (lf 14094426194) (lf 756683911430455428) (lf 756683911430455428)) (lf 66524279119897) (lf 9150666052579048063144) (lf 107213658325016)) (node (node (lf 83418980840614172431630340) (lf 93469628776486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 14430101703) (lf 112434676557187077582389332) (lf 113260973129768)) (node (node (lf 1826959) (lf 134155988795496) (lf 1826959) (lf 1826959)) (lf 51132995510293) (lf 68727329366077) (lf 131955757334552)) (node (lf 11611234445) (lf 138553297944732) (lf 3162419) (lf 837769590141796404)))) (node (node (node (node (lf 1597573) (lf 131955757334580) (lf 1597573) (lf 1597573)) (lf 102266796662930) (lf 7315726437) (lf 3359063)) (node (node (lf 6346382602072256233604) (lf 828737102253850632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 35738222026805) (lf 139104396091565) (lf 16107724852)) (node (node (lf 10330428896601853558792) (lf 134151828045866) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 761931) (lf 7986667575) (lf 136349106503744)) (node (node (lf 15302230148) (lf 990902974870536252) (lf 15302230148) (lf 15302230148)) (lf 9003002017000365523092) (lf 1007735) (lf 131951864840220))) (node (node (node (lf 13221568645) (lf 16107814976) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 7047274535) (lf 3178857)) (node (node (lf 79724190736521) (lf 8117396131735627300876) (lf 79724190736521) (lf 79724190736521)) (lf 33538661785629) (lf 16040911023) (lf 16107815107)) (node (node (lf 1286173) (lf 13153894460) (lf 1286173) (lf 1286173)) (lf 6241689613) (lf 16712130793) (lf 92363272028184)) (node (node (lf 31338833174537) (lf 9003002015344788996178) (lf 31338833174537) (lf 31338833174537)) (lf 138003542139083) (lf 1056893) (lf 7822257249148155150376))) (node (node (node (lf 13355901063) (lf 12819185706) (lf 13355901063) (lf 13355901063)) (lf 31339772813337) (lf 1621361843598295080) (lf 3359103)) (node (node (lf 12013723795) (lf 127553281785876) (lf 12013723795) (lf 12013723795)) (lf 680003) (lf 16443662547) (lf 116557896908824)) (node (node (lf 990879889489035404) (lf 134153707094086) (lf 990879889489035404) (lf 990879889489035404)) (lf 8043744303020015894674) (lf 16980599027) (lf 954863182198259736)) (node (lf 129204227498123) (lf 6241820701) (lf 3293461) (lf 1080966176693501996))) (node (node (node (lf 13624254603) (lf 15839256684) (lf 13624254603) (lf 13624254603)) (lf 66524279021593) (lf 15906726091) (lf 13826023448)) (node (node (lf 85771907383428) (lf 107763280150566) (lf 85771907383428) (lf 85771907383428)) (lf 15503777927) (lf 112434676557187076642734132) (lf 954857688666898476)) (node (node (lf 4362346525) (lf 891813885987225656) (lf 4362346525) (lf 4362346525)) (lf 14295916741) (lf 114852675792889672658419772) (lf 6862963500321660567580)) (node (lf 129753983303820) (lf 1827031) (lf 3424567) (lf 1116992771199516724)))) (node (node (node (node (lf 1204363) (lf 138554572242996) (lf 1204363) (lf 1204363)) (lf 1089973376620322962) (lf 7315693637) (lf 3391835)) (node (node (lf 774704907278172292) (lf 101164465455116) (lf 774704907278172292) (lf 774704907278172292)) (lf 33539064504365) (lf 1080994218402152620) (lf 954870335600754742)) (node (node (lf 3959660571) (lf 115460666966066) (lf 3959660571) (lf 3959660571)) (lf 7315480645) (lf 16577880279) (lf 136353267449976)) (node (node (lf 88859811084653856798556166) (lf 7748542345840383574084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134471) (lf 2105583) (lf 1080980469271134236))) (node (node (node (lf 1220741) (lf 131955757334592) (lf 1220741) (lf 1220741)) (lf 101717107957911) (lf 15638257863) (lf 3244397)) (node (node (lf 79724123619464) (lf 8707745985290935238668) (lf 79724123619464) (lf 79724123619464)) (lf 532543) (lf 141303419347177) (lf 981901280086278228)) (node (node (lf 85837127663781805736280076) (lf 14764703804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 131405532717199) (lf 141303956283577) (lf 94561490010136)) (node (lf 12416524455) (lf 9224371956933029609626) (lf 1056833) (lf 131955221135400))) (node (node (node (lf 1188972292462395396) (lf 12819251250) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 66524816023607) (lf 15638257833) (lf 13087408180)) (node (node (lf 14161436819) (lf 9002839851673342902292) (lf 14161436819) (lf 14161436819)) (lf 1728707) (lf 16846315699) (lf 756690508969213980)) (node (node (lf 1319063) (lf 120960372670546) (lf 1319063) (lf 1319063)) (lf 1744981) (lf 16846315739) (lf 1135009369000722456)) (node (lf 1053944578930204810) (lf 8389369941) (lf 3490073) (lf 131952938582060))) (node (node (node (lf 13624369291) (lf 127556167467068) (lf 13624369291) (lf 13624369291)) (lf 16644513974) (lf 16846250187) (lf 138551552344088)) (node (node (lf 954848892909928580) (lf 127554489745446) (lf 954848892909928580) (lf 954848892909928580)) (lf 1630345) (lf 139104933028069) (lf 116557896908852)) (node (node (lf 532513) (lf 1062950674377441336) (lf 532513) (lf 532513)) (lf 117112149942421) (lf 139105067245789) (lf 9297933718055750565916)) (node (lf 131403384938639) (lf 106994141370981130044981282) (lf 3408193) (lf 131953878057012)))) (node (node (node (node (lf 872488965) (lf 1116992771199598646) (lf 872488965) (lf 872488965)) (lf 33538661834773) (lf 1908965) (lf 3440993)) (node (node (lf 11745239183) (lf 115458116829196) (lf 11745239183) (lf 11745239183)) (lf 68723570860077) (lf 1957999) (lf 113262785413178)) (node (node (lf 10537361547) (lf 12348522552) (lf 10537361547) (lf 10537361547)) (lf 7315480589) (lf 16577650871) (lf 1117010364996714582)) (node (node (lf 100616656707719) (lf 8707809066472044118084) (lf 100616656707719) (lf 100616656707719)) (lf 9076798001593970114710) (lf 2056383) (lf 1117024659453181980))) (node (node (node (lf 4764803079) (lf 136355549659256) (lf 4764803079) (lf 4764803079)) (lf 7010591510958326464662) (lf 16577781959) (lf 3252619)) (node (node (lf 1204243) (lf 91269397528596) (lf 1204243) (lf 1204243)) (lf 1564855) (lf 140753663541480) (lf 1135024766928781398)) (node (node (lf 88521223348365) (lf 111063828348996) (lf 88521223348365) (lf 88521223348365)) (lf 1071978770998018190) (lf 17249018089) (lf 100059182432280)) (node (lf 15637881001) (lf 761947) (lf 141304157634800) (lf 94562295382060))) (node (node (node (lf 11342520455) (lf 14966882372) (lf 11342520455) (lf 11342520455)) (lf 35737953542169) (lf 16712081641) (lf 119859854835802)) (node (node (lf 46731190542357) (lf 8117477200926966628372) (lf 46731190542357) (lf 46731190542357)) (lf 14295801989) (lf 66528306159669) (lf 954848892573876252)) (node (node (lf 1269903) (lf 127558113624156) (lf 1269903) (lf 1269903)) (lf 64327135158341) (lf 16846119099) (lf 138546787123224)) (node (lf 59927477723179) (lf 139103053766813) (lf 3211559) (lf 1080980470344876076))) (node (node (node (lf 3020136461) (lf 101164197019656) (lf 3020136461) (lf 3020136461)) (lf 33539064487979) (lf 1941613) (lf 1135014318951071772)) (node (node (lf 5838921751) (lf 11408998442) (lf 5838921751) (lf 5838921751)) (lf 127556637982856) (lf 9298276040563618513108) (lf 138548129792052)) (node (node (lf 352291) (lf 8707746009480191049784) (lf 352291) (lf 352291)) (lf 14832803989) (lf 141304224653533) (lf 131951864741916)) (node (lf 1071961176664227982) (lf 1876163) (lf 3522881) (lf 16106651700))))) (node (node (node (node (node (lf 1106053) (lf 131955623100468) (lf 1106053) (lf 1106053)) (lf 133603213631667) (lf 1925315) (lf 3293509)) (node (node (lf 95117487743109) (lf 127552476479496) (lf 95117487743109) (lf 95117487743109)) (lf 1126004372998078634) (lf 139104127639725) (lf 954870335063883822)) (node (node (lf 14429905047) (lf 120957688315946) (lf 14429905047) (lf 14429905047)) (lf 1053955576127045770) (lf 1135043461982748884) (lf 13825605696)) (node (node (lf 15302230184) (lf 990899676335603772) (lf 15302230184) (lf 15302230184)) (lf 121510330671253) (lf 1153060609606910172) (lf 9150422815860589019164))) (node (node (node (lf 9463472261) (lf 1135009369000771642) (lf 9463472261) (lf 9463472261)) (lf 64325255864341) (lf 2007269) (lf 3195235)) (node (node (lf 13892706439) (lf 828739301277106188) (lf 13892706439) (lf 13892706439)) (lf 35738221912093) (lf 16040943823) (lf 116562058567764)) (node (node (lf 12550627467) (lf 127555697705016) (lf 12550627467) (lf 12550627467)) (lf 761869) (lf 136905775554793) (lf 131951864545304)) (node (node (lf 1035927981128999046) (lf 9002956974950468698186) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12765696388745191374922) (lf 9445859000902036996286) (lf 819747495453573160))) (node (node (node (lf 11208351879) (lf 1062972117002059788) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 1621353597059760168) (lf 3219847)) (node (node (lf 10403094675) (lf 107762072190996) (lf 10403094675) (lf 10403094675)) (lf 11806492703664705568800) (lf 7718199347) (lf 9664102424)) (node (node (lf 990879889489084564) (lf 134153572876356) (lf 990879889489084564) (lf 990879889489084564)) (lf 133605361377491) (lf 8389615707) (lf 138546787024920)) (node (lf 102816082665643) (lf 6241869853) (lf 3211529) (lf 6863008545114027376684))) (node (node (node (lf 9597722763) (lf 14765514844) (lf 9597722763) (lf 9597722763)) (lf 35737953443865) (lf 7315742763) (lf 107214061027352)) (node (node (lf 83418980840616371454885892) (lf 97867675353126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15503843527) (lf 112434676557187077582389300) (lf 131952670801960)) (node (node (lf 8191210140627507527822) (lf 134156257230956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 64327672045589) (lf 68727329235005) (lf 136355548954648)) (node (lf 15906218155) (lf 1135028616763703452) (lf 3326259) (lf 100059853537332)))) (node (node (node (node (lf 1138823) (lf 1117010363385823284) (lf 1138823) (lf 1138823)) (lf 133053390700723) (lf 7852597349) (lf 3408215)) (node (node (lf 702640716170477700) (lf 81373255860236) (lf 702640716170477700) (lf 702640716170477700)) (lf 35738222026797) (lf 139104127590573) (lf 136352529055796)) (node (node (lf 10330428900450345598984) (lf 101167015591986) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 893003) (lf 16712130803) (lf 138548129792064)) (node (node (lf 1368103) (lf 1062960569982206012) (lf 1368103) (lf 1368103)) (lf 1540295949585891398) (lf 14093889000144529899582) (lf 1116978477548437532))) (node (node (node (lf 10000375941) (lf 131955623100480) (lf 10000375941) (lf 10000375941)) (lf 31339772796967) (lf 6912794663) (lf 3211625)) (node (node (lf 88520417976457) (lf 9002839847275296391180) (lf 88520417976457) (lf 88520417976457)) (lf 68723570810925) (lf 16040714415) (lf 136353267867768)) (node (node (lf 33537050976269) (lf 13288128572) (lf 33537050976269) (lf 33537050976269)) (lf 7315431437) (lf 16712130745) (lf 954855485616750616)) (node (lf 57728185999399) (lf 9224371956933029675210) (lf 8658067521) (lf 954855485616947240))) (node (node (node (lf 13356032135) (lf 105014769451050) (lf 13356032135) (lf 13356032135)) (lf 66524279136309) (lf 136905372803303) (lf 3383707)) (node (node (lf 14161207443) (lf 129752305074196) (lf 14161207443) (lf 14161207443)) (lf 1614019) (lf 16443662515) (lf 16107307032)) (node (node (lf 270359) (lf 120959835799626) (lf 270359) (lf 270359)) (lf 8929188018558074372242) (lf 16980599019) (lf 131953609588760)) (node (lf 837765199746654346) (lf 1024093) (lf 3326229) (lf 9150422824656682041388))) (node (node (node (lf 11476787339) (lf 16376127604) (lf 11476787339) (lf 11476787339)) (lf 94300641405253634983526424) (lf 15906726059) (lf 116561319460888)) (node (node (lf 954848892909928580) (lf 111061815083046) (lf 954848892909928580) (lf 954848892909928580)) (lf 8486466157489704943750) (lf 139104933028083) (lf 131952939237420)) (node (node (lf 270365) (lf 909828284765143096) (lf 270365) (lf 270365)) (lf 16443416787) (lf 114852675792889672658288700) (lf 774704902110019612)) (node (lf 1433647) (lf 1827023) (lf 3326265) (lf 1135007169977434164)))) (node (node (node (node (lf 1597579) (lf 1135043453861691444) (lf 1597579) (lf 1597579)) (lf 33538930286643) (lf 7852564549) (lf 3318163)) (node (node (lf 774704907479523460) (lf 9395732492) (lf 774704907479523460) (lf 774704907479523460)) (lf 33539064504349) (lf 1135039063399415980) (lf 963877534855512118)) (node (node (lf 6107144219) (lf 120958225186866) (lf 6107144219) (lf 6107144219)) (lf 5033730061) (lf 16577880247) (lf 963886878154211412)) (node (node (lf 88859811120682653817520134) (lf 8117477227315245695044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14430134423) (lf 2105535) (lf 9298113862040845713436))) (node (node (node (lf 13221666949) (lf 136355548954688) (lf 13221666949) (lf 13221666949)) (lf 135802102669491) (lf 15638257831) (lf 3482023)) (node (node (lf 87970662170764) (lf 8117477196528920117260) (lf 87970662170764) (lf 87970662170764)) (lf 516155) (lf 1153054011731837160) (lf 131955624009812)) (node (node (lf 86322065875085) (lf 15570108476) (lf 86322065875085) (lf 86322065875085)) (lf 1071978770998051014) (lf 16712114409) (lf 94562295316504)) (node (lf 11342766217) (lf 9224371956382669815962) (lf 17249050873) (lf 1117024660258488360))) (node (node (node (lf 9740061028098481635332) (lf 12819300408) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 31339772715033) (lf 136905372803301) (lf 13087408192)) (node (node (lf 7748434236364146507923) (lf 7748515297854340235284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1613893) (lf 16309182643) (lf 774704907478728732)) (node (node (lf 1319055) (lf 127557442535506) (lf 1319055) (lf 1319055)) (lf 51132995625029) (lf 16846315707) (lf 116553870213144)) (node (lf 1053944579064422538) (lf 6241820701) (lf 3391773) (lf 1116987273641459756))) (node (node (node (lf 13624500363) (lf 76974940848136) (lf 13624500363) (lf 13624500363)) (lf 136351858475176) (lf 16846250155) (lf 113262785167388)) (node (node (lf 116558702747780) (lf 129753513033766) (lf 116558702747780) (lf 116558702747780)) (lf 1908933) (lf 139104933028053) (lf 117657408553012)) (node (node (lf 10805813393) (lf 1098979471933276216) (lf 10805813393) (lf 10805813393)) (lf 134704470319253) (lf 139105067180253) (lf 837755296490618908)) (node (lf 855780147877691534) (lf 1892581) (lf 3440961) (lf 1116994970222805044)))) (node (node (node (node (lf 1409359877) (lf 9150539923744552026166) (lf 1409359877) (lf 1409359877)) (lf 64325524299827) (lf 16443613413) (lf 3490145)) (node (node (lf 13892722831) (lf 120955675049996) (lf 13892722831) (lf 13892722831)) (lf 68723570860061) (lf 16175194347) (lf 954870335869190202)) (node (node (lf 12550643867) (lf 107764488110136) (lf 12550643867) (lf 12550643867)) (lf 761925) (lf 2039929) (lf 1135024763506229334)) (node (node (lf 127005875314855) (lf 9002956971651933814852) (lf 127005875314855) (lf 127005875314855)) (lf 1761493) (lf 2023663) (lf 1135039057962696732))) (node (node (node (lf 4765048839) (lf 1135039061720793172) (lf 4765048839) (lf 4765048839)) (lf 9076653869361651925158) (lf 16577781927) (lf 3375481)) (node (node (lf 3422724115) (lf 93468420816916) (lf 3422724115) (lf 3422724115)) (lf 1564847) (lf 140753663525096) (lf 131956026663002)) (node (node (lf 121506840682645) (lf 115461874925636) (lf 121506840682645) (lf 121506840682645)) (lf 8781650092016033906830) (lf 17249018041) (lf 4295393304)) (node (lf 15637749897) (lf 8389369947) (lf 3187075) (lf 954857684640104492))) (node (node (node (lf 92918464454789) (lf 13289119814) (lf 92918464454789) (lf 92918464454789)) (lf 66524816023605) (lf 136905372803241) (lf 16107724944)) (node (node (lf 46732801155093) (lf 8117513229723985657876) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276495052932) (lf 68727597867093) (lf 131951865495580)) (node (node (lf 1564827) (lf 129757136912476) (lf 1564827) (lf 1564827)) (lf 46734814781461) (lf 9298289549712696230074) (lf 16107814936)) (node (lf 59926403964941) (lf 139103053717661) (lf 3309863) (lf 1117024660526923820))) (node (node (node (lf 86321394720907) (lf 9127297032) (lf 86321394720907) (lf 86321394720907)) (lf 94905178124558541550600218) (lf 8389500973) (lf 113262785265704)) (node (node (lf 12282159251) (lf 107763548586026) (lf 12282159251) (lf 12282159251)) (lf 1663051) (lf 1135043461982863588) (lf 954863186225037366)) (node (node (lf 417827) (lf 9002893914660080746552) (lf 417827) (lf 417827)) (lf 16443416773) (lf 139104664527069) (lf 1116978477548339228)) (node (lf 1466419) (lf 1925351) (lf 3547567) (lf 136347495432244))))) (node (node (node (node (node (lf 1138821) (lf 1117009263874179124) (lf 1138821) (lf 1138821)) (lf 133602945163411) (lf 1990851) (lf 3342661)) (node (node (lf 95118293082253) (lf 129751499767816) (lf 95118293082253) (lf 95118293082253)) (lf 1126004372998078618) (lf 139104396091621) (lf 131954482987054)) (node (node (lf 31337759285257) (lf 127554758180906) (lf 31337759285257) (lf 31337759285257)) (lf 1053962173196812426) (lf 8121147479) (lf 116557896908864)) (node (node (lf 125355869667460) (lf 1062957271447273532) (lf 125355869667460) (lf 125355869667460)) (lf 134705007206549) (lf 1139548161054703836) (lf 9297996768450533867548))) (node (node (node (lf 10000343173) (lf 1080980471284400186) (lf 10000343173) (lf 10000343173)) (lf 64325524299797) (lf 1876165) (lf 3309923)) (node (node (lf 13892968591) (lf 7231952416195958210572) (lf 13892968591) (lf 13892968591)) (lf 68723839311917) (lf 16040943791) (lf 117661570195542)) (node (node (lf 14698111115) (lf 129754720993336) (lf 14698111115) (lf 14698111115)) (lf 892941) (lf 16712130805) (lf 92362466721816)) (node (node (lf 1035927981531652230) (lf 8707854105766852788298) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12765696388745191374874) (lf 2105473) (lf 7822239234749645635624))) (node (node (node (lf 13355835527) (lf 12819005460) (lf 13355835527) (lf 13355835527)) (lf 35737953558581) (lf 13282196222757368004648) (lf 3391869)) (node (node (lf 12013707411) (lf 115458653700116) (lf 12013707411) (lf 12013707411)) (lf 565315) (lf 16577896691) (lf 9664200728)) (node (node (lf 990879889489084556) (lf 115462009143366) (lf 990879889489084556) (lf 990879889489084556)) (lf 133605092909203) (lf 8389615675) (lf 837769590141796376)) (node (lf 102815948431499) (lf 761941) (lf 3293449) (lf 837764092986343468))) (node (node (node (lf 10403029131) (lf 14967079004) (lf 10403029131) (lf 10403029131)) (lf 66524816023593) (lf 16040960235) (lf 13086654488)) (node (node (lf 117108525670547) (lf 101166210285606) (lf 117108525670547) (lf 117108525670547)) (lf 13893165191) (lf 112434528969722038816768052) (lf 1134999474738790440)) (node (node (lf 1318945) (lf 828760191998033970) (lf 1318945) (lf 1318945)) (lf 64327135043605) (lf 68726792364093) (lf 1080956280014962716)) (node (lf 130303739125901) (lf 138553297895580) (lf 3424565) (lf 954863182198259764)))) (node (node (node (node (lf 1204359) (lf 1117012562409111604) (lf 1204359) (lf 1204359)) (lf 133053122240658) (lf 7047258181) (lf 3424599)) (node (node (lf 774698310208405636) (lf 91268860657676) (lf 774698310208405636) (lf 774698310208405636)) (lf 35738222026781) (lf 1135039063399416036) (lf 138546787147828)) (node (node (lf 10330428900450345582600) (lf 11945869362) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 614413) (lf 16712130791) (lf 116562058149972)) (node (node (lf 30239724216359) (lf 1098989367538040892) (lf 30239724216359) (lf 30239724216359)) (lf 1540295949585891350) (lf 2105595) (lf 1134992876326354972))) (node (node (node (lf 1155205) (lf 1117009263874179136) (lf 1155205) (lf 1155205)) (lf 93696104730989123407757334) (lf 16040927463) (lf 3309929)) (node (node (lf 720655664502898824) (lf 7453367388276404027404) (lf 720655664502898824) (lf 720655664502898824)) (lf 68723570810909) (lf 8855513644349823500462) (lf 138552291123324)) (node (node (lf 85837127537679366701088780) (lf 13556596796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7315628045) (lf 141303956283625) (lf 131952669949976)) (node (lf 57727112241161) (lf 8191345281055680184474) (lf 1056889) (lf 131952670146600))) (node (node (node (lf 7305658333200028598407) (lf 882810541734133802) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737953558569) (lf 16175145191) (lf 13087408152)) (node (node (lf 12013756563) (lf 134150351650836) (lf 12013756563) (lf 12013756563)) (lf 1630403) (lf 16577880243) (lf 136349106503704)) (node (node (lf 221207) (lf 129755928952906) (lf 221207) (lf 221207)) (lf 8929206032956583854226) (lf 16980599003) (lf 1116992771199516696)) (node (lf 1053944579064430763) (lf 761885) (lf 3375385) (lf 9297996777246626889772))) (node (node (node (lf 13624270987) (lf 105015708975160) (lf 13624270987) (lf 13624270987)) (lf 136901614297257) (lf 16040943819) (lf 117660831105048)) (node (node (lf 116558702747794) (lf 115459861659686) (lf 116558702747794) (lf 116558702747794)) (lf 1630405) (lf 136905641320661) (lf 102264245534772)) (node (node (lf 4362346521) (lf 990893079265771576) (lf 4362346521) (lf 4362346521)) (lf 14295916693) (lf 114852675792889672121417788) (lf 1080958479038251036)) (node (lf 131403384971431) (lf 193522637176864) (lf 3391803) (lf 102258876825652)))) (node (node (node (node (lf 1597587) (lf 954863182198341686) (lf 1597587) (lf 1597587)) (lf 31339638579221) (lf 15906709733) (lf 3375457)) (node (node (lf 9731956875) (lf 107761535320076) (lf 9731956875) (lf 9731956875)) (lf 68723570860085) (lf 1135037413930598572) (lf 131954483052598)) (node (node (lf 6107389979) (lf 129754318340146) (lf 6107389979) (lf 6107389979)) (lf 7315628107) (lf 16577781975) (lf 131955623592020)) (node (node (lf 100617059377319) (lf 8707773037675025088580) (lf 100617059377319) (lf 100617059377319)) (lf 16577650887) (lf 2056439) (lf 1080981568782778396))) (node (node (node (lf 1613957) (lf 131955624099924) (lf 1613957) (lf 1613957)) (lf 101717107859607) (lf 16040911047) (lf 3178869)) (node (node (lf 87970662170760) (lf 8707773006888699510796) (lf 87970662170760) (lf 87970662170760)) (lf 516151) (lf 132507124990184) (lf 1135023667417153620)) (node (node (lf 121506572230805) (lf 15838576700) (lf 121506572230805) (lf 121506572230805)) (lf 999912930287337614) (lf 136905641238713) (lf 131952938418200)) (node (lf 15637749927) (lf 1810525) (lf 17249050865) (lf 1135039058768003112))) (node (node (node (lf 92918464454791) (lf 1564732) (lf 92918464454791) (lf 92918464454791)) (lf 66524279136281) (lf 16175145189) (lf 13826023568)) (node (node (lf 1220629) (lf 8117450179329202356244) (lf 1220629) (lf 1220629)) (lf 11953940565910645915652) (lf 9224480056519836713138) (lf 85771571068956)) (node (node (lf 1564833) (lf 129756465823826) (lf 1564833) (lf 1564833)) (lf 64327672045651) (lf 16846250203) (lf 16106651672)) (node (lf 1417261) (lf 8389369885) (lf 3490077) (lf 1135001672419377196))) (node (node (node (lf 7453250302387237781643) (lf 81372987424776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 136351858475176) (lf 15772246187) (lf 954870333855924252)) (node (node (lf 3691192343) (lf 134151559610406) (lf 3691192343) (lf 3691192343)) (lf 1613961) (lf 136905641205973) (lf 16107307060)) (node (node (lf 10805805200) (lf 7453367412465659838520) (lf 10805805200) (lf 10805805200)) (lf 14832804037) (lf 141304224719085) (lf 85766202359836)) (node (lf 1071961176664260774) (lf 1925349) (lf 3473729) (lf 1135009369000722484)))) (node (node (node (node (lf 4630585349) (lf 954865381221597242) (lf 4630585349) (lf 4630585349)) (lf 64324987412501) (lf 15906676933) (lf 3514795)) (node (node (lf 11745222795) (lf 127552744914956) (lf 11745222795) (lf 11745222795)) (lf 35738221977645) (lf 16175194343) (lf 131954483085370)) (node (node (lf 14698127515) (lf 111063023042616) (lf 14698127515) (lf 14698127515)) (lf 892997) (lf 66528306077753) (lf 138554572406908)) (node (node (lf 819750800968704134) (lf 8707854102468317904964) (lf 819750800968704134) (lf 819750800968704134)) (lf 2040023) (lf 2023615) (lf 819747494782468136))) (node (node (node (lf 9597689991) (lf 12818907144) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925142) (lf 15503777959) (lf 3424633)) (node (node (lf 5570207763) (lf 97866467393556) (lf 5570207763) (lf 5570207763)) (lf 11806492703664705601592) (lf 1990771) (lf 1135026965952036954)) (node (node (lf 121506840682637) (lf 120959433146436) (lf 121506840682637) (lf 121506840682637)) (lf 50033618231379) (lf 16712016057) (lf 116553870114840)) (node (lf 1044936279962468488) (lf 6241869853) (lf 3219847) (lf 131952938483756))) (node (node (node (lf 11342520453) (lf 13557555274) (lf 11342520453) (lf 11342520453)) (lf 31339638497305) (lf 16175145129) (lf 136352529252472)) (node (node (lf 46732801187861) (lf 9002956945263654748180) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 68727597867061) (lf 1116978479159509020)) (node (node (lf 1237135) (lf 134155183489116) (lf 1237135) (lf 1237135)) (lf 64327135158293) (lf 2072701) (lf 131955623100440)) (node (lf 59927477723149) (lf 138553297944788) (lf 3162411) (lf 1135039059036438572))) (node (node (node (lf 95117487743115) (lf 107761266884616) (lf 95117487743115) (lf 95117487743115)) (lf 102816351084699) (lf 13429788191944845590572) (lf 131954482937896)) (node (node (lf 14429642899) (lf 108863060230186) (lf 14429642899) (lf 14429642899)) (lf 129207314800843) (lf 1135043461982863572) (lf 981886983012565050)) (node (node (lf 11611218053) (lf 8117477220718175928376) (lf 11611218053) (lf 11611218053)) (lf 14295802005) (lf 9445872513900345131228) (lf 1134992876326256668)) (node (lf 92487031301390908245950482) (lf 1990887) (lf 3178821) (lf 138546787123252))))))
set_option maxRecDepth 524288 in
private def p17239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade011863a845f0acc16241c382f6070a100c2b7045d06560bc8194832705e40c9417d82fa0802160c2b305810afe15982be85c30b2417045f18bfa17ea2ebc61f0bad174e30f85d28b9317c42e445e58be217922f0c6350bc1179e32085e68c1f190430746258c92191a2f7c6490bdd1636326858c8c231934308460b8c9a182a2f4c64d0bd1188e32186228b1b192c2c643f38c4a0fca311c62307e518a631483f28c4f189c1f94a79806a0e1416e427d856a09f252dc2cd14b5295e1f48a5694a705cc529460d836e1832528c2b914a114ee1f4853a948706d452149b1859a26c2520c2cd148128d615c8a34947f0b4c51f49e78b66279a4fec2d113f927fe16889fe9413135450449f385a227ca4fbc2d113ed27c61f489f093af0af44eb49d58572275240dc3db1035273e01989ce83ef0af40fb433d87da0cf253bc2d113610eb61f483ac85bb0b3416e430385a20c0a180c2d106010cde1f68336866b0fb419a433b87da0cea11ec2bb0479090615d824084870aec121434985a60d22142c2b905090a0e15c828286a30b4c1a8434b85a60d2a1cdc3eb073508ee15d823a847f0aec11f42ed859e0bb2182c2d106090c1e1688306869f0b4c1a743b587d20ed21d8c3e907610ebe1f483ae87670fa41d949bd85a226f2051c2cf014529162108a4494eb109450649e1857627822f6c0350bd929ce25184ba94e302dc02281a294df0424536c61b0ba319042e841f9833e069421c81f894d7008c16b4a69870213fa533c3ff09f917ae32085ea94cb128c25a4a63833e068400283f50311298616b86050c71297e1bd80ee94bb172c31c4a5b883e0b7252cc481090e102252bc1270a75028e026843f05d9027e051809f00310b5e16382d694ab100400881a294a716cc1f749b9824a26e21a6c2d30699184e15e809b13ad183621a8a07000a06921d3c35f13310e3e2d783a7067e1844309864d0c92185c30683ef029a0e3a411c17310450e9e08b8549067e0e9a528c5510509127e24f849d0811293e08c8018949b186c31fc6410c7d284e0b683cb07dd26ae21a84628f9b109c509478d817217fa3c2c8e113420d744d5434d89aa0d323b8c7cd0f1a1e1414687709497046c0408142949316dc2458580948f2514467835d12b10d36069834c904716cc1f789eb05851f3641187d5051e1f32522c02f03d2061a143c2b9050d290e014804300c5290601b82dc947f03241a74a3d801600440314a3b801e018a21ec43d0872169251cc1c5050907fe0be81fe90470a641528822946f0b4c064834c946b154414349e58b6e2792519c2d30699185631785c78c2a171a518c43503410a2615c8288945f0ae42a88288945b04740a3456d8b52137c2b64a2b82ea021c05a41fb857a07ea514c42503152246448889503b6228245cc40f088d1fae0fb84a78956129c204474f8e9e1fac458831311711fae3a787eb062222ca513c40f05ad22d60d9823f034d1fae18b874f916e22d419488ae8e870c94190830f1329095e3a7874304ae1f9413487ea84af094412b87fc8e871d3c3a1873b04a61cf2512c03301d5288e47581af12810c6618c8315133d288615c84c9099a0a12302c6150c09287e21380370311287621284fc8b9718542e54a1b805e060a50cc02f0315285e1bc84fe942b181c2e6c5f10b99284e01b818694230fdc1fc855c941f16b41604589810e02042c480450031178e4fc85b50b4902e632185e2816702e40aa80b2941b00cc0c44a0b813a02c2504c0d306a117162e28600940f106c0c349e78566279a502c2cf008e029c1764a038032271c103823e940300bc0c349ff80d60c0a4fec11f02360c0a4fdc6190bab19242ea49f98a9a152c2044095813602da048c091000e02524fbc06b060927d62a783db0b090ce61f680a7067127ce035830693e3154c1a083b093df0f6c2c349ed882e11ac24949eb8bf2187630f861c93d30adc12789e782e60b124f2c49d0b49191626a80d3041d052e26384090a1e14020a4c14902a2052a31dc21f06ce02f407245c58c8a17122bfc5b70afd18ce31d863293c7158c27449e18a36041411f49df896612c42d249dd89a6156c10849db86be02fc072452f8a4a14bc2d249d9894212e24ebc4a303f514ee2a783b081eb106c0c240ef81ea0024077452b8a5614ec2d244bd85a2275a25bc4b70b2612f24ebc47700ea0c124eac5590509274e20484af099216924e8c0c5018605924e7c1b3030518b6210818a8bb318b42ec4339895a0ce24e6c2bd03f126ce1f684ad0679162609a813b0102059406189b28b0f161c2c785889367023400c8135027626ca4e5c3ed06711826213818a8b7b16f4304462d8c8618aa2f6c2cd1395177e32185de8b8317042f645bf8b7e18b22edc6450bb5272e211838905b907d615e81f49393190c2ec44998856111a081c0ff0206006224ac49907ee12524e3c10101fa006240dc54f023e0ec2282c4b9082e12ea161c2b305850176063820e80af015c02e801889ff14141fc84fe8e9f1d3c40d8263049a1d2240dc74f1036092c3ac474f84ba091c12d874e938b0a4c40f49c3818e2706266820e937f054c0ac8146937b046c08f8306937705540ad8146937316542c781c7051126de2ca858f023a0a1a4dac045136701240b249b180620b724d7c02d01e526b60ef81db1121) (ReplayFast.packedGroup 6 0x83420182bd0416004c0ea8627108e12fc05d847b163e084c2cd85950b02064442788510c7221320c8c22508ca06442b18856832321240bc82bb057a1f843ff87ed0d1e064412986230c6e1392313cb27108e0ae415d820b041a100c15e801303aa12fc05d8ae916522c1c58f821310b2218c1b382c708f621240bc859b0b2a160431c886f109a06e40dd8465108221cc30f842b0c4d18e61b380230572089c2b188b90fee1ffc31c828f16052c1e15c82bb160d2ca6594886a89cf078c2734b2995f6210a593c2b905761a3258fcb1f082a216258fc2b9057621b4583c4cd0419298e006808e93c70024009808c84ef14fc13b48b986be13044f1485f86f603b2029c0530c2a111242ec4290889212642482bb057a21740db8a308b8b007c16b85c500a5217642f884910ba22e40d9885491730aec15e8a6290bb0aec15e8a63163e20fc583885d10b222e443445c380a62c9c2e148b9835222e2593c4290b7a0b8245cc42905762c9c45c851d04ad2c9e01d801f164b18bc2e38052833f0aec15e800502fe067a591c25710a92c861fe8496963f06d45704b1d87fa123a58dc41d09f6100c2474b19863a2192573c46b13ed1e7e573879e962f00ec02a4b158a3e0462589c40309f92c46002800f01e12c3e01d810700a92c361ef83a907352c2e23b807503a9217e213885e961311943114b038b960392580c1b31419217e4248a411602217c581859b02ba0dac1bb83b090bf0ddc432830b10bd2c1e15d82bd160b10fc02681a696070aec15e830106060ff400681a69603168c0b082bb057a0cec17282e7034d2bfe006808c95fb108c1c189b084270ae415d80d309aa084a52ec46b091d139e15c82bd0399038e0718a5d09cd2bee21081e914312be614787f695ef0aec29c827295eb106428049af828226ba015c41f00552bce1d0827295e31ddc3ba82910efd073603481cc95df1474139437586ea2bb606480f095d7108c1be802a95d30ae415d820d04160fe40048188805700ac16e4ae795ce093c12a873c95cf1c9c12887a095cb165415d859f04e21502571c029084a0622570c2bb057a2b7e021819e868f0d1c1cd456f8b72117425a44cf89a6133a2a3c5470add2b5e2c8859d09692aae094855b07612a2e04b809900312a1e28c824294fb142c07d820082670f440994a4f80d2024a515ca8707dd2776082839a936f05c408649a78a0e1482068c74f0632265419689a6819b034406681648f330f341e783bb0f3120561e683cf078e1e52408c005001a024a2ebc0a50942175a407c11d051114162c785550ab2141420445ef81f6142c55585f484fb12b4053833a822f07041468549022e2a2c13e85ef0be52036034846d03a1201e08e8a349007133428047fd883a13f23fac0390329183e256860e8f8315142b7477d8422277426a83b08df303f411d468d818e082a308c2d305a20eba307c0a703f50e9600780ea871b048c0b2408b805a022a17ec19703ee07d42ce815f0481058e0538a7c82331df40b188110d1a1be40ba8803013a128419d82e705c60bf403e8083003204640a280e707450bf604e8175141605244df8147004e057408d838c816305244dd814705fa02c21c6c3ed067605941738a4e85fb009c02c8ac482c71df41db86f910221ff456b8163102a0f6c1ee880f100e05cc2d98803013a12844e5833b05fa0b7c171880d067e0fbc30d86170c1e18441c6858b0749058e3fe81750d1a0a9c14887c10fea021c51582b9023a02cc0a18163012e2b640638287136e166417c84ba95670ae45594ad9804e00fc00c4ac1807e018a55cca7b07dd1df656c87fd0efa2b0440a83cf102224cc2db82a5051e1f043fa848b15712b063fe8ad915821df256ec15b016d2b6656c88110b6e1ff43be880309422b7456bc3b715ad2b761528ad50f812b6e2fa822e95b30edc40a877d0ffa0aa456bc8230ff92b5624584b895a705844e54ad1818e03c2567c3f7080614020c2c42503092b360c18185000e0fdc0e84acb805218b22ebc2e706750b0e16181330bae17e2564c069005e023a563c3f714312a762cc8a9c80af046408d8056958b046408d8018958703dc0864ac187a20aa44994abf823a28ba55ec11901ce051255dc5910b2e161255cc5510b092ade44e88970622226255ac5130b492ace2aa8287099f133c2d24ab188da10842494aaf8066062a556c5590511275e0cb824102be275a555c60f07212aa64e38240954f156c1da4aa588be12ea551c48908112a86042807f00312a7e016808c953b07144e64a9b80c202ca54cc45f096d2a5e04e80b6952b010c0d14a93886a068a548c0f902192a3e2108184951b047c1d945f782b602c22f0c1290ab60eca0f0c2c303c217842fb4a8b8b660b0a544c02903112a1e4fd8132950b24fc190889c950701ac0494a81863e225a2e9c5d30bf129fe25189cc94fb12b44e64a7b8c4a186251cc5f90c3a294a313c6050c4d289e0198a0f88360622501c92713d32474196889293cb163430b48b585da0bea01fc03f008205923f5c4a10675193600680628c97128425d46498052060a323c35b1189190e06984d50421162601685888c8322d40d1463b8576280a1c7c507071d18d615e87ea863716bc1f7431986360c6230fc01f144d17f62a689e48bf70af451c42b38566283a162c5b313d1)) (q (ReplayFast.packedGroup 6 0x1e0e3e5876f051a1e0a46bc8dd06b6235a4c5c3cf1139191e32388c68f970a9414787ca930b261418e830b130526164c583091309301e1fc8210980b107431e474f86ee2d32381c2a30e05168637d86d7173e1bc218cc5a30b4211c40ea807100da0592068c74f01a20c64197832b132d300e38682af0de1300601e8194852b0a5414b878e97ff00940464bfd88ce123a381c28b0e052fee24684088ad318942b44bf993c603aa069c0d3069d2fde5fb8bf90e16098c3634bf984b609743674bf782321bc413486c497eb2fd415182a90dad2fd637082a10df52fce173804e95ff001457f4bf1828e0dec0a14ab987a22ae25f7c41d091d2f8e0dc81b5048101c60388be297db03240764beb87260bea5f4c43705d92f9e04e833697b72f6c3fd8821052a1e2a5f2c04917a51c8e0b9816d02e21c8a5f1c47103a92f860ba8087015d2e5e5cb87fa93d7054c4f544af87ea12ba0cdc00d000a066c4e3804e92cf25d4468821f12cd18ee3fa863a97bf0a2c15082a30f0d2ede0a98bb696a703e45a94bdd818e2f72257c3f7095d1dee40982a90ef52f765458407041d2f6e5ed877b051e1fca5edc2a105161e0a3cec2a105461e725e9c5a30b3216842c98bd297b3133450e4bd780ce01940b24bd588e207425e9c43d034d2f4609a809295bb054456e4bcf88de27da5e6c3770b052f2e00980ec979305c4131856c978f16a41e683ee976b054c5da49e593ca0efa4fdc09d00c202da2b6c4df0b5e15b2099c3d113f604ca5e2c471039d0d061ec834094fb063c53e4bc38afa125a5e0c2f901652efe1ff8403095d2ef612d81188f7316642c98582830f28040c3802901651dae3b58769051e1ee23b5c2a105161daa5ddc23f047a04040d14bb993c20e8a098c5ab01b204c25dbc15f016d2ed60af80b494db29b41f7413187a204c2075c02d01d504c60b483ef0c3618642e885d5026204222b6c56d07dd2ece21784629763119c2494b6189522d825d7c00b002a024a5d6c25b16a51db6157876c86830d045bc4b5382de03641508b5294df16642c985808b1705c406d8a6f14250d161a283e0815302a40b2456d8c36186431f86250a42162c2b64bab80da07425d4c39d01452ae655c85468ad718fc31284df0ad51cd61b483b48e671cd4134825d0e651cd639a82630f7529c654a8a70951b0f6c5464ba7820a090a5d2c3b506d20f9a5d1cba517461dea5d2c0d901b620125d1c0dd0f2527ee4fd83ee8ad715ac2c58520974305d45b74b9f87a20aa415f452384a6148a5cec3b3075a048c5194b6d8ba62db201dc03b164a217213fc5a30b421674121827f02c92e6e0678164973304a4090834e829b0414120410f8b32164c2c2410b821e05340854131829e04c2502c0a3140a07d25cbc75704c620d25cac26b0ead1ea639787af04a21ea25c9c06b011d296e0dc86488bb301340d144458856296c2ec8444972310ac2224b8f93a203aa4f5c15f015d0afe52989eb057d27962a489e48a4714242914b8d83de12ba314c6290f9f2e34151828b0f9d2e363e382970fad01a6034808e97170a244078125012518a63e186290f712e26012808e96ef05d40a147db87421f6a05ec4c3017a05f25bac175015d179616585e48a0b1664282463b880e18ea271c41109c504ce0b68132963f10bc5bb43bf82da0efa010c021163d1fd60808b748a2706bc3fa43478a260d1a30fc2c70c3d0afe2d982be940f00a4503480d83ce20325c3c09d0fd5206e1f4881a970b05440ad80b497070ea41834b8193a203ca058c17501612dfe01380f096fb10bc21885a496f7106c0df4a07837a281a5bcc11f07612dde23384170811011e023816496eb066c1204b7382ea02640b241938856064a5b8c4cf04212dbe1f6809d02c92db60b7810896d70b3c21f89f8877f0efc1f7466f8cde10225b4cb6906520c4c4c54b69930a0c5c4c14b6796ce2da43fc80d90ea92da606f80db0e792d9e391877701ba1e225b2c47700ea0f6c1834b6395f612da5b0c4a508110e361f4838c8c7b133427e460b934e182c31e4b5f884a06cc0c44627884a189a587c01d161d2d7621189b094830df42118a4096b706cc50f4b5988060fe424b4b5780d20742584c17b08162c225aac25b16a704242e982c08bcb030426285e489c715842714b51802603aa5a7c0c701d52d362138a4094b710ac01c81af032528e623681d2845f05cc2d98a39045d00d601a8a5a969713345a4c0c704212d1e0dc8a88968b10945a1c02903152d061f483ed13fd0b8601e842d05c12c861fa8b2094f3107c53c4b3f899a084259ec42514312cee1218272967328241c54b37806628a259ac42114192cce0638a24966303241a54a0985a62822597c42115112cb62108aae96570fa41f68b2988d60c02593c55b02520a2255bc743156d17de0a885f6963f089c09689da960f153c1d64b0388da124a574c46b060928fe1fe81a293bb11dc18348b987be047c1f3487387be0f9c437c11f0769214611881a4909f15442c047f588561fd2214c429088d2136118820e9083146c4ee41c7838e049414147e18026024a161c3a9147d05ae0b582c28d1f10742814003800605f231cc46b092d18a614887ba8c4f14e428046238a7213fa2f2c17d0bca18a2272c2a90f9d084e1fb840309f50646583886d164e2c1c59482bb0572) (ReplayFast.packedGroup 6 0x268c1ae88da82d7195403c85b1051e05aa1c7c65d071e196c1678b870d510e3e32e8655077632042a485b7056a148406b86a5071e1a44284844304a6122c15f828d0d01110e2d78a530c36185c31f858d0a46126c221465f859a0b3c63f465d8cba30dc355461d85f202da290c5210cbd17e616882d3076a22e41d640d781ae197c06b8521859e0b445f386ac81af0e7406b86b901ae3204353433d859e0b4419e43bf8b5e0efa06bc65301ae19ac32742c182ea021c60640d781f2098c28386550b6205bc06b8adb04c6174431f8109044e148206bc16f0b62098c16682d305822d542fa85f901ae18fc30e852109b20e2c1db8a5287a30b3c169850707a1321612f826b02312f1e0b88bc698032e145bb4691859e0b4c34888410d4d19ae61b866a87a314241e845698ad218625efc2a90ca90cf604e833c95f30a4432a46bb8a2208f234cc11d05051a265ef8af88ca7194c61b8688885b10b460046518b2e1602221c44309690f4634c88410d750ef61db83d1077a194261bc2cf05a22f9a350c2d105a630da32ac2cf05a219545f386a099070b3c19a4c81859e0b443424c7f80c20bea63ec0a70d4131ee2ce81f6960f0f2c1dc86518ca2047c32d49b385a20b4c58340a7895a0b3c16880a706791a8e0ac815302891a4e22d82fa8d0b128419a411f823e18422f9c3d307821afa08bc2cd05a219dc08b8ab683a70b3416880d0822f17cc08f86b3023a1a740ad83fb002a101416682d10d461964043868303a60eec146811716d226443428a7f092503de16782d301ee03e434946b1814e26ca349c69310821ac263ccafb029117ce00b800b01e205140ba8658889b0fd41ff844d0be531de268834897bf0aa455a4af9956a2f7c57c47a58af615d42d245478522151a125c25b04961e92233c46708d21692054cbd701511e8613187a0963b0fd458e4c75883a132c2814c7397461c9406f8740816b2b140ba8165016a01f44e34b1387ee2c4a3f4c7e918e6094412587fa8f6b13b427984088eb71ed413187a28ea31d6c14b875098e71d04123875690330abc41247e98fd21d3412d881898e306e45714c6f8b7228aa036c46d00d931b604e8097060931ae2db84ba947302045e541cf83c62d5a0e1c5910b3a12ea001c27b0006070a036ca39039e01b40fd4c69813607ea633c5b908b629ca0ecc1d911212e9e28d8ba6947f0c1c6338a3e875711cc1d5830698cf27740b18302982f0eac60b4af187ee100c2814ab595e22f7c14a878087d70fac55a4c6587f2123a631c41d0925318603d816a81c7130405f80e287070e0c62fc42305b9317647c890d04f6246a62dc1750289316628a82790481315e3e682fa8b8b103c2e24c5587ea0ffc28148dd91ba25120ffc0d31081030606081fe9277315418783211275315644b83091131314e235830692ef24ac1908894915325dc4538309115125de190830f12ed2e561338b9498a31d941328834989f11f441e4b9b87fa0fdc23140fd857603f45cd8c4d8a2208fa5bfcac5028517ce24f84b48ad727445bf42b38b5a097415985f50ad617ca516c807023a28b40a28c4b805a2b42624c4f709de1022255c2bd095616920a3c175010e051a515c49f0975049e0b68a2a8247049c0914c27804a309a623c5b90b6e13ea622cc3508120bfc1d94c438252156c1434c4182a6050a61fc41909f530ae168841d185530f622d84ba8247048c00c4c3b85ca12a419d4c39866a0cdc2ce815f073530de2a783b4954f04a45534c358aa6155c2044c338942272a618c09d067530be03983069797001c5e54c2d806201ac0464c2b88d61022614c3fd09250b0e1b882c2984f01ac00c4c2580ca01ac4e5403586fe00d20ffc4c503fd182601b860888ff158c208847e952b2a241fa8a9498472c2c4e54c2189da13cc5b04c1f857614442d24aa389062a8a4eec07513b926d64da81a6983b132426385a48ab31094281450f93e6156423b82888a1b143c286840897f712145fd4a598b72296428684ed0a810bf60f282fc981f26dc2e9c5d313cd271622889c4830700cc0c149c588b227e240fc26913cd10ee21d85a48fa3248c493856112511f2614b82a3103d1ef63e889c50f7a0a2c3e449c5853e0a343f847d18fa227143fc48c9981e24fc4af83671191306e1b1893c983324fc4a9835d1191305e2398300982b0f742c34c138b32163c25a4a8d889e115c4fc445588aa11344fc490988ba16e425d411782e6045a1c7c3b9071d10e623884389167050448443418aa60d022ecc54f1519053628d814c868f10fc2ec40ff81fe0d1a457c8b3063e0c9c18688ae98232474190889294c30be425b4997863a0c2c49d433f8d721af419f86b4916f11bc18048b391660c3c1908996916722cc18488b6948f105c24944eb882a008c1b38a6109d5237619088a28c8f23743238a46981f303c46783611189303e1b283631289303604d80ae971b206412a875691cf11c40f5443988722e3243dc87b124a06bc4734bb388362eca605c7830fa5295e52b8ae89763107c5d84c09923a249c189891e834710e40d14bed924e2f5618f891c935b0e6c1d14909805a0dc45f648dd948e0d7c1b3893c8fc300243f045e5894a27cc5f341ef83de2f52069c4d501a505ee0bd827b0bc91f2e186831f1275077647d81dd126d07660ec89ad1211))) (q (q (ReplayFast.packedGroup 6 0x107c24943ed800a298a1f4c3e907da27fc19183251089162e2db8ad48b13001c3264521804a2b02274c41b0a41000e26184110ac6119427486370bbe02e4001455b884e2aba071c225020e038a197c32f128515262508aa488b327242df8513045611622a3cba704e511de2dc8c3c88b32bbc223404b8832140a023c04b008d0d3622c8451059904a6094855b15560d34143407580ea11dc0e84543814a0062291c0890102040a290c1bb141914362a785808a17019c5e8444b896a11262ce85930a8110ee1b88a3687e3112c1f88448886f10dc21d400b801631ba05ac00b0169142600587b48a0b002c5fd444d8016113226ec00b1891129e0058c26893f002c622449b801630d2091c00b024511560058b7e8887002c515440980162b12203c00b1389101600584548803002c52c43fb801614321ebc00b15510f560058c2087a7002c54643d180162a8a02bc00b00ad066e005819a8793002c5b040b1801602c21e2c00b163d0f0e0058a8a8783002c25343bf801614121dec00b15b10eee0058aa08773002c24f438f801618d219fc00b0b110cf600585e28297002c0a542d3801627e2168c00b13a50b3e00589c68207002c081401980160062166c00b08110b162cc84ba82d716b40b542018b62080215ac1b51529027e005809e852b1794618420184d22d4a0e9c5150c7504c61578130831f0a2c14a4173814a2fca099c1631409049e04e89ca823f0a1c141847516ad045629385310b4904460a0806b153d04360aa815b028903ee4cb894d061224fa07bc29d0ffd005e1da83af0a9e0f9a00ac01505460a843ca401590120aa43bc4011882a0b5a005c01500220e8408f80170016045416886970d721ad433880fb0caa16cc117858b07920ee433c86c10bb21af200bc6550222045411783b7160e1962008c01701ee002c0868655023e004420081a503a6184c08a817313ce17d42e885eb024e1a545488668824f045420383fb080a1004093866f14fa1992093c115158504360058697002e03dc08a811f0d7219c428580fb136e173c2e885e90bea08040c78687058a31f200bc67f021a28f400b410d859e2e1c33e40f780a2045400a83a1024e1ad41e3822f0ca9005e00a82cd059e1a4c33f400b801601440938132801700540868539002a002c32a8115002e0e8407882b50cda03dc60742b5859a0b4c32341338caa0b3c16988410ce21ae434580f9022a00541d086b501ba2db44f3410d8cba043409981d3947a049a099c015021a319c22d8a55096e035c5228bb4821b195408681330223044400a4133802a14440998115002a08bc1db83bd160e198427a8658821b195416782d31082045433886b902de03e408682cd059e074c17d410d80a2174c08641d388c2005208ac11503a60054230865e822b045432741d38caa045433182590ccd04ce2dc845d0a81049e00a82cd059e1a4a08fc39f0029045e23081be822b195412d86528223117432f40d78a220902053c5ab07dd005606b80a7002a045420383fb09f6045c64081110a420b3416882d30d362a9c1ef86af023e137418489a0802b045c640811101ae005420282d105a616dc093869b154e0f8455f865702ea04cc04381d114e6026c30e41338b6e005420282cd05a222bc24581d1178229ca093c2cd05a21d0c09381171902044406b869b0cae04cc184830d1162267c2458baf02ea28b2099c1171902044434d8127014e035c00b83fb00160eec08f8803100e03b2093c3c7014d047e16682d105a626544d1835b1351045e08880d705a20b4c34f8aa7022e0cfc16782d105a630e435541178a42029c088869f05a60b4455386bd0782047c06b82cd022e26644c9899d07be15f4186899a822f1484053811f01ae101c1fd8501022d047e270868a822f0b441698309134904561ea83d3023e19ea089c5970b05029e06b86b501ae044434e81130d6e154420383fb014e140452440a78a4219542d880d705a60b44088869d154e1acc34180a7022a19da053c0d702261adc088869d002a101455f81d1014e1a9208ac115078a0a94630411381ae044434e85210b52157c08982d305a22a9c35983c307be045c1df86190c4a2f7c3e0411781ae045a089c2d305a22a9c35983c30abe0b3423d83df01a2045c03c811517be049a088c521022616a41e68111063e074a088c11101ae101c1fd84fb022614842d48133079a0b3416881d30ac60c344c141d38caa05ae2a38a7b14a504ce09982cd15f22622099c2d106122be44c7411f876e047c2f941138222044c33d81330a420f4406b86b7056a0b3c16885af03a61afc1dc816b0c2e163424d83350d5d074e08886af0222044c33d82d105a621bc2cc8c8282d70c6c0b8867282670b4416985430a9221bc35f411383a60a7429085a9022605b455c813308f601e40b541d382220e3c15a852107a21afc2d789e509361abc19e81d287ab0f5c1ea86b6871f04ac08880d707ce17e43088597071d0c465b4898d130e0c444c8438f859e0564169839b01ae0e8a0e9c443002a002c095808d02d611ec08885210b5e05b455c866082d7035c088812b07ce074a088c523071e26cc1db86a1022214840b58509071e2e143504523871e1a84169881b02b60b3c16883370ce914261c786a102b60b3c16883370cad110e147865487770b3416882d3132a) (ReplayFast.packedGroup 6 0xd9c49545d987fe1762135c26b0e96205c12a875492d3149c298846717dd251e48e88c106ba2482470c22f0e0d237e0ab814291b70f2419d48d987ce232246bc3f518512356570804315be026c0fc48b18a320f5a3bac40318c91db60048a3a86bf0d1c21f813281c70d7c0714003843a000a3b5c7750ed50aae155876c8eeb0a7c3ba401180460042455c1e31591229e2d78a129127017c02d8018887b063421e489186a631ca222c1af0889219e574893a8a4304fc09c852090c312241e883b908811f565978a60839300945318062824304840e4479590c21f523c4c2cf047d0d8e1ac836313391cae3958a8111411cae19383211285061e3c4872b030e02143ca84570311218618e832312f51cae39584b68f131cac53080b2899f12c42598435099d1cae395878890b71e644914789830e12243ca8a8901650abe41882af0f111ed617980b28cc30ed421d866084c7098c417473384ba096c3b0445d8f6a1ccc19288a6889b1174245844c903325cc18f89688393072414447d593020c7c4bc472d819e0592135c26b0e591e3e452832112d11e16435832d10851d2e132824f0e951ce62dc85408e671ed44bc466f8b0e143628683e08393072433782868e5707a40c340f781ee1fba0c7c18f103115560f18a210ab114de202853714910e9e3c28555074e0c2a34acba507c517ce1e683cf0f1d061e39581868adf1ccc39c8bbd0fa9061e0c3885b096d11362db869515ae11342b785f30a11216e0308734908b2d641d94841959606fa1f5c3eb0b491dce2dc844c85531f0c15487ba8edb1dcc3b687d685670a8c15947c787c203ea3b4c4570599020e03e80830031061e0c384b6853b0a743e344e5851e1392154c2a90ed11dce15182a10ee506860c681a1087b212421e41878842061a410c40d00a51f0609183ae8eff056403b82ce8eef0aac3bb82a70efd13ee20e84fa8eeb0a3415287748f5b0aec167801902ca033c12147a7824630ba3acc01315d10ece2dc81c3001610742a0426b8f5a09443d34261990a09ac12c82610eb109ae135811886d30ecc1da8369146509ae13582670e791ed618e832111550c26184891e8f1b247c3c3c30912391e06284858087fb0ff4176473195d61502029c1af00a5038e00e80e28e571e5436b8bc081831e34060429985321e1c3c0829b0f1d133e15d82cd0a32133c5dd47278e4e1cac12e87308f4b24d443e81af11d10776449892703be246a0ecc1d903ba22423c3c28d054e1e1a3caca9b15f62a62158c95b1246147c4af4299854a0ac414c88248e87212c0ed886a8e6b2bec059465b8562196a155c29f05560ab43c747298b6e121c2214719881e102c4a146f587862dd2379c519047d137e37a84df0e391b7e28c82428daf106c50046cb88362aba285c02d0a1511e62cb847886a303341a8447988f21462362c5b709691b0e22082cc892310745898490889716e4225416182ae058405742c58b1e0b12360cba318e61d7a35fcaaf07f22d2235ec61d14391ae61b58b4c8d6f14642d246b585f60e7c5f446138b6a184a359c7e101d51abe25182bd0b720fec2d246ad8b4a10f428c81a486c70d8c185455586160d9c3c2451788d2155416643eb87d6145c16646ab8db61c1c5cf87188d530e7409982fa8d4f0db431346a587420f9a28cc5190a2a0b321cbc39701451a8623985a48d3f11b4166469d81aa027a098c72102621b7a34dc52d0a7a169234bc78b0532208234ac5950b4612d2349c4970a960b32348c3fb0a811a2e56e8c5a8d0f17dc5bb4683897a22ba340c07315d115be224856e8cff0e845a6467d87c60f9c24d87348cf716d42c0467982aa051233bc5970b1e150233ac13f02720592339c393014519c620e8bc28cdf0824166466d873e0bb2029c0390856014a1dfc3bf0511069e21e81a68cd718940474669883a125a2b3c0c7003115862b085671271037e334866b0d8a037c361466b81b6037436b46698d961bcc06c86da8ccf048c1d8466587fa0752331c2c90596251a330c49b0765178632185e11411197e2fe88108cbb1f2c4a783091285196e15287fe8093012402281648cb3056c4fe89bd094a0cea32bc1e3167919561b88b30893306c45874415881a126215bc41514d500461b382b7142a0042329c01301e1193e1c389ae8c7f009c31f430b8616193c46f836111a9193e1aa835711b10c2e46b88e086070c1418184730761011e18580468c9b0c2c56045218616148221bc30b086d045618581148c7f0c2c5c740a9861602a2233c30b08cd18ee18587a4816b0c2c05a452b861614aa255c30b095515ae185856a81fb0c2c07e463586162dc2312c30b17ad18761858c1c8c2f0c2c4da46138616307a308c30b170117f61858b728bf30c2c5be44cf8616133a066c30b01990ef618583bc8beb0c2c559403f861600fa2f9c30b0bf910f6185843c867f0c2c19f433d86160cf2297c30b0a5d17ae18589de85a30c2c16845e9861627422d2c30b0b49059618581648bcb0dfc5a6430b86160c24430830b06420c7c5958b411089178e1c3814101dd177e29a83a28bb30fe4231430b8616216a2e9c1e3158e2d5a2e7c1e3143513062608b088b630ffc280430b86161d3c43343a5800a0e922d6c729048e1caa2d4c53f04f10fa620183f909250c2e1f4830b10c10fa659583e88b1b)) (q (ReplayFast.packedGroup 6 0x3aa053c1710ada029c14b85450dfd0a161e38284826304c43674359890a141415784cb098e26b21abc2bb04e10c9649e894506ae24fa175cc1906b2306a0d1c5f70db62dda075c1e503d2068a056c15b02a20e7405640c5805a03ac5a780c50505068e0598325083a0bac29c88030eb1029619b8335014a068a275cb0505f5123e0198ad081a709bc2a34015802a03dc069830a864b0bac122848f09d611cc323832511c113ae21086b705f6123c175855f14a21d6428e852d09d62f6c0a4897b0dee24ec46e86d9044e211c31d44eb847624e446184eb12551d6613c87558366151a247c42105d603bc31a8033160203c400780c70192151c29e852d073e0bec3aa8b1d091e29745fe82ed15a6119a3aac81b0ea7314c49d47518a0a0b4c26b45478a8e0e8a0e3c1c70be90bae17584210d6f297449d42eb8e7a1cfc3a88bdb145e049452883a115e609e40bf82fb0d6e080c28282eb00311d461a9893510fa24ac30f83a115e617fc13c822b139206cc28988e88e7f0f740a4473d86f61cee5428325864a0c7444b472d9666289406182428dbf301434e428b8516215a34ecb130dbe09ca0fac1f502b6057c34e46f582b605540a1409f98f6027a36dc0e701d21bd2344c63501e20b3c0638242813f0e3c0fa815f132a027a151ca210ff90a2e15c80f6831f1d4414582a30ea503de07b8ab50d12063a07bc68901ee2ad22a1c33105f5028605085428db30cc459446b7840a2942335c33b0142314a089c5910225194e52b8b288c9b0d2451987591739192621e85048c7f04f409b81648c6b001c32944d389a6203a140c165050203322fac2cf048516b62a78c768b13003c42844d18f9220c41458828850b0f3c3bc40d3964e034c142828309a22e62239c0d3164e190a1dac47313ed094e09d866a815304fc09c80a8849b126c1da4247849a094c12e8247103909361298817049a20ba17fc2ff0a31094e08c87f904a61f9a2b4c2d30b0109262fa824881c7147c20680e28a431d843aa825d0e7d13e6456832112f9131627c84c50b7215a435d85110a8213341d985208ad313e40df852101fa2bec608452189f212da053c5ab0ad2029a27cc45b098b131427c845f04c2131227cc1bf04c1131660884f9037e131227ccc1108be13165228bec897b050454f447997ea300c36c406f80de0c1a1c6c15f0efd0d960a48b370b0d0d461fc818a865f165c220404781ce04d40238018855f13c427c82cc84eb022404083d684d7187461f4129805e283a07ec0fd02521e7a12fc07b0db5095619d80a51525092e28c824084932ab416642378a3208f20ffc9431256077c44b4129849616b207ec24901fa1cf4127873a81fb099412a87e481db0f2409340cd8c9a084205ac3c9066902b61f183510715005600a82af0ff1020e2bb85710d6d018e0ac8c4080b32844257869a80830be417b804100b202d44cb806301062b8c5724083815602b4041406380c602d40208997015602b402c864907420bcc5718a890776097c22483f701fa0334618864713ee09ac3c64063816a09c42888041132e02ac056805903fe0094324807f0f59010605a83a105ee265c012876d008203b41b2814116322162020c7d5016a0e7c1d082f7132e009403180410eda07fc09480d715c62a241fc820f1466191c135832f100904a605a839f07420bdc0ff8997004a018c57f8997004a018c020827105761db42908237023a04a428780fa846f14441218c07151107fe05a8997004a010c03180ab015a19241dd82f707420bcc0ff80fd15be235413e81e7097a19720ffc997004a010c03180ad01562b841dd807f010e07fc0f188d483ff08dc1c68a3f0f8d02d617b80b482fb167423c40bb87ea299a05ac261132e07fc05580ad00b202d413a8855124a24742078649010e18fc460802312360eec05d80cd0c9a251c490890d05ae131410d85ff017205f42e78c5c83ff098405a8275123a265c01288550b120234290831d124507260ff83a2818308445df8634816b02d415d822b132e072402c80ad0156021c31f827904c2249448e88c1081e008c48d83bb019a19344a38921121a0b5c10d80c08d2f0e7459c423b918624e410f890e8393265c012806300861624167876d04f2316411d83d70422165c57f89970b9e203a05ac279039201644cb826101560aec01280b50f0e2a0c48f40838bd2020c31f410382060bcc1cd464d81961cb21d3c7830d2e302a1b2c025026a04ec3264363918624ac49c8011121d07260e4899686170e9c185836506c5097e2cf85950a81092e12f824a933711bc18048c7918a0d54463474988de0c1a197c8c11252087c486425984b2225c197893e84b30964194832b114109664ae832d1139092612f825904921d224cbc2f7132d143628683e6933316d42a04997965e1caa350c4cd0a0511be23786a0932326444644995840e090a4c9c22f0ff126461d48646931f14e450b47a196262fba085c10b02e229b2393caf117dd098613087270f421ec61348bbc8f431e843d84319866e0cd413e815502be0c624c6c57d0921253e15d851108cd226644c894f11412266193830d1131253e187894e8d23123434849898b6a1a424c3c5b50b051ade15d86b693071a0c0f5497b87b605223adc97b0eb61cba4bdcb9518a125e62ce859909ae0f223a5c9391186) (ReplayFast.packedGroup 6 0x2fdc0f28b2706c5059e5fb813081ff01dc0dc816701fe059c2aa807705e60bdc06f83d903d2117c0e18483001a018c37a87eb06021e345f1825682cf155422f8077058a0bcc02f82f700b6037c241837b06de03a4333808113761fac081c301156d02b637a88a90fd62ca203bc55508be01dc06f82ef06fe0ddc1ce800d08f602b4122810302631c8c23c85a10262059c15985f30ad9059e100871c8207037c03b837706fe03fe0f48148815b06a40f4814917ee11e44528971111625d44b5801b081a00ea03bc1030aaa117c06f8483091205fc0f281e900ee0a2c07f81b315e61464162897701ee2c9c0e380ad051103fe03b81e903ca05fc2aa80df073a0034053891b01ee2c9c1f1885a814f117c0df8257033a0f440e982fb12ee028c07b89b90a9101de0f481e50206155422f80df073a120c244800d08f6018c0a483b707b201dc12281b315e6146412181fd058a203c0b580ff014e0afc363870b17921c32053c18f044e10ec38580a70e1903fe4bb818f02e203fc2d585b30e1901de2aa81e5020607a437a8a7f08be0a142aa845f037e079408181e901be05241ec83b700c605fc1ce84830912003423d85190fea067411f845507a213ac0fe816703a601dc18085490b4e2fdc0b584f9033e089c3c7419f81fe2342081c0df03d21cf207fc18f07de186c2e885e7021208a407c84df0e35037e06f800d04f2155422f80df09122d1c5a6800d05f60b140e181e907460ba41c982e307a2135c247824501fe0f9c18586aa81ff126c0a440df8aaa003407f82610082120c24481e5148a2d340c48a0d098a00140cf80df0dea07e453f84cf068503fe2aa845f001a05fc0f281e9169a197c17981b50386218417983a3029a040c07f825711261a441f3845c8d2305240318b0d00ed197e2aa800d08f613140e182c505f610fc1e8865f07ce00544bb465f901e0e8c1c984d715a205241db865e8ca7095c4b744d381e22bb426941038c6a2bb40814555801a033213fc95306b6257a006c3a1169a09fc24485b908b6003402084bb09421ad400281888a0f194c2aa427f8a0e09fa006cb4d03d20032329c3c7079a2022006c27f0a0e120c24484610b7215241228b4712121ad40068305156e126e1db822f0e0910ee38182be84ff126c13f865308c210ec3a844bd947212f221dc48d141909fe348843b03ca2d340f48149002a09fa348cb35073e118422486770876126c31a80ef0eea28dc5bc8c5303d226ec4e587108877126c21d465f8c8e08842aa449b8912120c22d83fb0e7110ee21d83e715f6108437a86d1071910ee1f388b907be2c743ba865f0876105c1cf849a887719dc1cf843b10dd197e2108a5c8ca719dc32f898686870bec1a384c4849b194c3d383c9049a236c0af834280ef1bd403b466192d22c6a125c24b0e42194a324c4f10ae215dc324401581de00520b5c6f10df605ac377465f890a15ec348455590121fc40b587f8894f155459e43ed8cbe0fb2238caff094d011635880448007076c001429385261f3a0f8c47103e1126e24d866087670ecc25b463b8b6a1e02305c729096d145e20b845305990e36110880084970e3412544eb8a2e203a270c2f314861102173c2e704990ab60038b50823718d408d8bf085270a7c14982ad104903a607480e70031037e06f847911a1134e061839a86c703dc48d4333818e0174269820a850b13ac0df427f84420a14499420f840a0e8a0bbc38d047d034e3298ab6819b1d645968759019a2a3a067c20f041a033c51740cd8dee09fc3ac84210926062c0048b0306c60fa4066825704e6083c4b389d50ee21ef43b584e10db103360bb8421092611ac304809107d2125411081b301a6033455b427f8dee1d64210849303160024581836307d209fc12b8273041e259c4ea8bda84ff0d8c3ac8421092a124c0c58009160618241f4822104fe27545ed823a84ff08443058b270af61a5a066c23504660aec1f0857b0c76182c13f8473164e08440668013019e005c199830484ff0aec0f8827f019907c60f88baa86c72bec3ac8b2d06c5065e0cb814c86c704ac3ac83e9092a05244bd83dd0842062c3048b0300122afc1a782110c8e1ef41b1476187fe14545dd414586ee051219fc18d10920cfa3acc5070eb10bf613082fd04ad1d660f486f717ee088401a8c108ea3088437b47218a320b341e48453033a0b9422046d197fa29744e5422184421b42090c20f02420832308c0330c211b8648d8929043a243236ccb6711a5088636c88cf044224e236cc223044a230a368c91b1252089c46042018dc21c3436882010e411b3e17284a9066901de08d80768c170aec11a84668a0f0ce433f80ea8a0b06bc45d4343802603541a18306867303ac17a8504814b0ce41a380a4808b0cd419b804517a5141613c86db01d6107c0d98273006e141417786ce824b2ab44ea815102b6049411a804f0f590e4628380f90c160e42282c41f090a14641bb82ef06d61ee436c84410a0a081c12687108dff0bbc22046db969a03aa36cc11308821d42367c77514ba02d438846b7801221341ff8850849b028419d4123824609322b5c56b028503ae075867983720102253c9e3094d018603080408b53031407b40478276011a102c2e30e21071e10281c686332c2c18c45458676196433c40eb8a8a16a407545458376)))) (q (q (q (ReplayFast.packedGroup 6 0x2b745db80170c12062c1fa813f02ea17f45b7839d116904fe541865c802f2b7400a80b3036606a4043818103c6005c09f824901ee073a124c2890b2e163c2cc86ff0491026604c809d07fa31b209fcadd06a604fc07b82aa827f2c9c28782830512165c2c78599049211041f180dd87160e4c2f040178b0e0ddc04381e315ba28bc1a981b30352061c5ed82aa802b02cc0d981a915ba005c2c38c5b002a182409f401595ba316c2c381e3169a00541b04017976e02cc01781b30352005c06e860903160fdc09f83010ce9073e49a88c311d221f449c801d104104fe0d481fd06d1037604381e307ca2d3459380f71256230c15583671271005e059802f036606a45378c69002e18240c583f707f2073c56e8a2f176e0db409f83db16de03743de864717d60d2206ec18705561d7440080dd11850db60c38bdb06d3061c15583639122230a00bc1b315ba02cc0d4808703c628bc5a68bb715ba061c1f0850d0b2216d4139824308e6005c5ed899105550d8646482aa86bf15942b08964853b0a743eb43598822102c4b14195885606521a8c46f18d90bfe17f817c86872c94223433f8a6a0cbe2ec8af4863b06cc50d407182b601c4611430b809615cc29742ed974e2a1c1764305946a19942b442d585aa1972180cc6d0cb90bf6465850510ed0836461893106ba24aa105c20b041a0ba6004835085cf013400c42bf87ea16c2155c87d11d200e4495887d0b8a24d20fec2ab03f90ad6017809285530db406a41fd83fa0aa2159c22516290a8e2c8859715760e1c2c0428b8b321b0a008c94312ca245c00888cc850f251447e89110006250a142c15f01aa0282135c8e511ea23dc00188e284a724cc4af895d122a000c482424d926624dc125c329125508de1d080f1096e117c13c4229925624dc1968894840300bc0c441f9835e258a0f3c7991265063e18e8942826316041978568822f01ac32e410b8afa0332078c131037204c4085846105f60b7c1cf826f0742079c0068421165a062c004818f0a72091432380f0821700340f381f9083a045c1ce810a822f00340f381f9092215c42bb898d04e60e8c15d84f1040210dc08b4201801a079c0fc898d02620bec229811683fb196c3bb41f983ce0332078c0f10e0d079e09881e70b6e1524243800d1432062c003886683cf0034098845f03ce163c17d81f916b2108450c8497031611ac0048ab707be22e4439839306d107e6098845f03ce0bec2c8800d073a2bcc5ac8b21084206cc24b869f031611ac002800905da30cc0ad815f04862ab410841e7801a2d64098845f0842110a0d0c091005a094a0cfc303075d063e1f48a3282d70d841aa895882cf08bc3dd4131801a2a3a091c2c50b05045e61580fa82170fa42804103883a2d6427e40f18dfa1c542f789e6819f003424a40a7835e23ba02fc875035e223a02dc00f05cd0036006805f00b603c45a680a7001a107402f84850ae215dc02d80cf05fa15f40f4845c81e3107432484f103ca0e3a067c50907f612aa05dc02d01e1020e177833680b70034520805f014e020c0f4800d0aee15c4242857d083a016c23084f50a1213b41fd839f087a045c27083d50c9a034a02dc05f014e020c0f4800d090a15f420e805b0a2e06dc06740ad921a246c10d88c080b7020c006805f03ca07a40bf80a7015a0ad402d848509160bcc05d857d083a121428080cf899a08dc12b845c817715f420e82af070213c41b6824b019e09343678710815b15dc2b88485083a06fc0c686491092052c28085a5099a2ee42b88577037e10f45828be506b1029e006805f09162904075408383d2079402f84850916003420e8a75015a06240028009143e15f402085770ae2107405d84f50a1213b4228843d073e28cc053808307aa1ad2053c04101fa270452880a68177098422e40ad943e03aa02fc00d00be1e841d08726814f21ec62e89470f55017e00680ad014e017c22f845b096612c41358b4d057a0aec518807385f2131202fc0a7015a120c006841d017631d427f8c550b72152403985ed0c6a04c4182805b00be048c1ef81e9156d01ce0068483014e13fc34784c9015a02ec2dc854918ea07940f48b4d02fe28840988051021601cc081410b88f60edc085816b0e0a096c364410b8f1e042c4a385068217063c26880dd021616cc382413189fe16e42a4839f037e03fe05182fa8177029c0568483001a107427f868f0b72132426680410d5e1d840d08b4d0989029e006837d015a120c006836d07020e841bc839d0ffa132405d80a700be01cc3fe84c7083a18f40f281e9036a0a8c0a4823d01ee1e6432940a7815a11ec0f4817f0292029c09840bb801a0e843fe84c9098e02ec0568041098a063442485eb0686079435440ad801a14e40068a69001a14e400684ff0742003420e87fd015a117c1628a1701fe06cc36f81590d4627c43cc40ff883a18f40d986df02b21a8c14380f71265037e1d08278815b003429c827880cf0df417d400d801a019c24580cc80e70ec433383ad00e6175c182406781be0e74006847b02ce019c06f800d0aaa07a41308279015a0ddc1bf8148815b01041ce84c508ba22a41bd83d913ba0d7c056407781ce0cfa033c077037203fc2aa845f00ee0b1417b819f03ce2ffc23880670d2a0a2407b8984833f003407f8077033e0bdc39d419f87c6) (ReplayFast.packedGroup 6 0x21b400185e510b20d6c0b588b310c5000e0b5814100f217940c8802d09ce05cc42988571096000c43581e90126004c42f4173801221b20b5c4e700f217940c8800910ca16542cd8583057221b4429884b10ae08742b2827b0fed002659b865714ea05ec0dd817302f62cdc0f48595070214d427f816b0012278c327417b966e07a432b802d04c631c415d89c306ea215c42a88490b2a0aec2cf82570e6221a4429884b10d6218c38c842b042a05ea131ca751092063457b81be849317d4121808513d5054615c815102b60474308421f81360bfa102c293040a1ffc3e1828d0fed08162af862905360a9c3f741fb823a0ccc14141f1866a07c419b41f5802a09e20f3c1870eba20ac134883a83ab018439a41d188d616320e5c2490f65072654e85fa837b10740d18114834f19ac59441a58e261c1413386e2834711a4349419786ce0ada0bbcb3702e70e040c380ef010e003c39381ea81d714444cc4095812a03aa0acc1bb141d054e0dc80148243061c17a80f0805305042c3853916be0e045a58546801f016c0078121005227a20a6c5a5022a2b3c0a54029815e016c00780290f2a30241ee83db0ae627cc4ff8acf094a04540e88858824302bc0078926805300a40438c01005202bc60a800905ba26641d181210b2a161c0a68153010e0e8c3da839a829b057c0a68be0805302bc60a800905ba26641d181210b6e016c102802882a700cc155402985f61bdc01484d3044105360ac815302be148c2b54121815e29bc60a85810aa2153409080af001229bc25a86f7015e16042a58551001e1b845a48220824305d4043812103d607546068c69036a0102090c635149504165b288ae801f003c12b80fd089a1fa206bc9f30cb902a602d81eb16ca1972044c2f3037d003e057800f182a13d4044808717ed02260578c1507021cfa007c2bb015e016c0078261074627840cb81050a361fd404483db03920b8c05489828113003c13083a3029a06744f080af0b0e2b3c26684250599003e00485b50a221504279800f0ae60b4c06b819d14ea022206bc51104ea26fc06b408984020522007c0090b6a14442a084ed09e602bc4fa82bb0b0a16941dc83c1079222dc0908439157e02246268b3f001e07ac054c0870151022611c8173011202043c4417382ee00cc03141218a2209d406b86bb091e018a058c52101621ccc13140b1823209a43fc40af801a021c600800d00c2003404380af0af60cba057c0b116220034160808702ea122c02d800901d6121424680af13d605844dd85750066283456881bf0de6069a058c00d010e068a02dc05b001a021c0908a790161048602d800d010e1bd439f802b17c1016e02d812108460df415f412182421cfc5a641218bda016e60a8b4c80af29bc36240098012079c02b858700b6050404381a501cf06ec3a8405b83ce015c2c381eb16ca30545a6865c80af016c09089bf137605240f3810f157600240f58461036e06ec0fd82411386201c02b8acf04fd015e0f381210012016c4df81b702fe06f4229814900ae07ac0d282af01ce072c00c81730e21048600481e700b607ac1ed89dd02fe0e0c02d81e7115d016e0048461043e0e8c0d2808703ce07d408787110112016c0fa808101d21a8c09080810112102400c80e90551087e00481e703ea2aec2308523073a106428084cb05e20e6a090c21f03ce07d455d84190012114c16984cd037609d4090421f836e00220fac009028204e42bc83dd0112114c2308419034a06dc0dd86570a022b3c0a5821f099613340fa8b2305a20a1433a852307450cbe4dd8be083cf0034043830080130024043800d03cd0c962a289f683cf00240f3841904010b762c8865083cf00240d281e713de2e6c4f982f50cb9002620d8009144e1cfa004c2f9144e06945078009065e0c94219846305a616d416e432f865e057446f432f834a0cbc29281490ae615e42be85a50bf2239c2844325864a16d420382dc864b018c4bd81a508c61764218834f135905ee232817a85bb1a1c0068580857f022416e41a58b6e122c1e9858507ba2d3415f83d31492115c227845f08b60c9416684cd141e04a4544800500c609e437981a509890c9624e858a857f0f4c524845f14e909fe31a81d482d7161c2c282bf084a0b4a0a3c32502d609fa02bc147010e015a1b6c53910050a7e150829f06c1015e2fb805700810da61fc83f50b122132165c2cb098108de0c3823686c31dbc0c386d486a311ac63143019536010405942ff808202da176c36f15d90aae1b88aec8493061c3ae82651055087e11e84cd0599079e203867a83cb03ec573873a83a30c7c438411f80c22a5a064c4b5093a1dcc609863a817b087c05e4095830e03c203ec1e51561016630480f0802b016400a818715f6074459681a30db5016600a81d100b2161c0a080b280b302cc03e852d0a7a00540e881350282021c0168175012a09bc0c38bb7016e0fb45b783c317ba0d44064811f0f8201640c541d180fa00541d080ee80fb01f405941cf88ea07420bec8a3065a251209fc17d048501f603e84e9002901f657d8015005a04fc359850b00fa2edc1f6856701d21d5209fc015010e06cc0c081e301de04fc0168b4f074a2edc139872d05da0a8c17f85a907c6079a09fc37f05f500560dd8014802f0a94415401581662bec00a80b3005e)) (q (ReplayFast.packedGroup 6 0x57604d85d3005e0f0c0638177005305ec014414583ae051449b860902af0c7c495414583ae051418e809b0ba6055c001831d005e0f0c055809d0136025c0af815502b6061c50d8609167a28640db83f5095e185c0ae82fb0ce60e5c051839d0f122b4432380b082bb313433b8613040608120abc92703b623e20a2c02f03ae28a40558157028a106c50c4145828a315a0abc02f03ae28a405582f1143605160018153037d01de001857d0cc101b621389b08007000c5a6806d0006166c15c859510ae01dc5e680f680ef000c0ab815d06fe0512036ca410007212415c82bb00da21540cd81911086214c00184e7045a211c425821710ae09ec3f1406d80da216442482bb0cf209cc1ab883f0a3a06a40bc406d90d2215c42482b9057601b403c800309ce0644423884b10a6059410d827b10aa08b43f1406d80da21643c28077001901b642b8849031a0ae42d1817300da21a40cd819110920ae415d884b1086214c001827b108e05945038855107e08b4083874683370c8442c417385720af40cd8079039a06443a1886910920ae415d81651096214c0b9885483371e1442c4165837605920bcc039003e103c215834282e708b413d87c482cb0aec13b4163883a0ee408a41618a3e06c421440a181420cda02ec05d010e2cca0a8c37906d9004e01985390702004c0b54141828206ec50f8942828306ec0948321114104fe19388968277061c397413586ce225a092cc4314a20f8a091c31312a1045e01781e3149d03fe46181db117903ce5128b330186313206fc2cd05a6119c2c240c58fb2061c37440c1843e29c204fc003034101f60c3807c811f0034249407780c20582024c3010019011e20f8638807f27c424f4025804a2e4a016c39d0b6e15240c3802d01e2122c22f8acb01fe1312016c37d06ee16dc22f8122801322ac0168009166e2bec5fc81410b0e04ec09a8609000600fc0b2824d040a1a6411981fa807f0024001815f034100b60048b370c122bec55783f917f2050401f8a1b16f6012403b802d05da011c04783a10c690126001813502760124016869903f6203c2b3823900ca0a0203bc7d10b0e2d2406f4047800604d409d80490282161c12b8147016203a4035862504720c4434c8204807f002457d8609022e2bec0048a1b0d96000c25b802d17f204d409d803f036a06e40a08b37077a159c37c86990fd2161c0b14029921e24e410c891a801301740c0817303c607a40168009008e01dc0778ad115da0afc0a880290c46051c1298827107a201414b8561126d01de25e804780ba00240dc81b309d206a40f48047110e258447a835306fe10ac38c89430c3e17fc22c8600808f01dc02e8009036613a40f181e9008e027c079814112b60dfc1948940813f2bcc004404780ee0174004817315e606e40d984e90302078c0f48003005a09bc07981410276020455e80e9008e066c05080c5024a220c4408329013e0302062c2cf06a623c409f80c50bea09ac151869c827f100c1a08307062e23b2092c00303d2078c0798081005a011c115840b06a613a40bc842b0a2617742ed86050c3e030406284bf09aa198c04f83f308ca23fa079c72d054616a2060c35303c607a4001802d028204d404082cf0bea04fc2c8859d05460c0c35e8373050d027e16f81e3005a027c27481e90006031c11a8b33018a13340e38c150b760302062c233046a2d24092828b101d01de02e8009037206cc27481e311d221f403b8b33018a08ac19940c5926a0d4c062407780ba00240dc887d09d206cc487807704e624d447483530456031628982630bb901de274893500ba06cc474842b03d224dc0f188fb0a3a01dc49c84c317f20d4c001802d028202040238933125a138c1648b090c6d01de2f1838900ed0026062802d01e60e0400440c5833e0844040800902e6078c016800f018a2d2c3fd87f318ba0a443a2826904a204643f682cf18990316108800903c603120cfc05d030200241088381001e00b41ba85ed028207a4568819f094e0854268891512220d5448940c58d3203142534211801217b40a081e9049901de1258932801307a4004891b126e24e403b890f04322fe40a085871266158437d407780ba06040f1802d189601dc063805d005a1a3410881d301020ab2004c02d00122b4400481e9018a305459940c5818e017401680c50d1a084407b808103a5031602e818103c600b403bcb33026a02041998077155a22c2004c1e300121a64062400983d2078c0bd800906a609d407b814104a60d7c37d4275982a2fe2004c17b03d200243f887f905220a3c404877904cf05042c3400980ba0604016800901ee050415f8aed028d00260f48587028200220a8c1510505098e302861f06fe24aa0f9c1e90cb903ce4f180f2833f050415f879481770dec5e5405d94ea078c0f4820107f202ec02e8bf9028207ec2c3827101fa058e3e880df8dc231743fb40bb943e07a405d80df04c22fe40a0879481bf02ec28883a1005a2b4451c87888177037c13c851104020fe41fb83f514ea078c0f48003005a2b4407780bb15da28e45888689028204d409d8699018617a4320858702c607cc0cf855d0d35088e43c81b1120d05ee3708215044624620b9c1730836117c100417383d212da0b5c27304f206cc34440138b22165c2ce814c8013278c4d740038012) (ReplayFast.packedGroup 6 0x13e57d8013006208541778add0bca2d343a786b90742013c14a81e70d162b7402782950b0e27fc3cc897f061a2602009c031042a004c00a8a1e809f0ec41d7859900d630c4181401380620bd41778afb002630b44f180a10129004e0188afb0e9e109c50f818b169a0e8435c81b30bca0bd4177808100261a8c027801908120354139820711b60252038caab161601c41d740c78216033a03ac9f307b20d041e4832480c709f418c4029806a031c087806300ea09141028939126a0acc28f88c302321afc0144075823a044c0828245018e00d40e184b713ae21040ce8b59077e203403a869f083e24ea089c10f04ad018e0878245006a095c50e8b3d17b22cdc2638063047d043e01a810f0226100c1fc8497030e00340874113848a031c1d9410f818e12da082c245018e00d413085b9020a2b5c3b9844b14ca12d407e849d1776137402c4105830e003412282610b72031c01a80fd0a22253c3348738818f116c22f8260805b117c01640bf824201ca016c02d018d02be2008481090e0ffc0b18988815308bc5b3405b8b2616740cf8a4680b313342ac4057805a2d6201ac05900ae061401a405980ae00d402c857d166e31e202cc05900ae00d459e836480b3016401a85790ae60f74212814c80b3043c02d80a9085e00d420c8057095a0f5425283c9055e13344038bc5021e0edc02c81d90ade02fc0b381bb015902a601a80a9095212941578059015e02fc2f68258817f18d42c9859d006a0f6c0e285ed115d02be01a80a9015e133421283c8815f00d402c8063015212a41ea84ad00ae16742128b4303160014057818d167502be02c80a9095a12a42ce81bf00c60632054c10f00b701642c9859d07b606ac44c405980ae2cf401a40139376004c086405780b2003c057805b006a02a402b8081017e03d606b818f12b9035e18f8323127d02fe1ed83dd0af227cc0e28529159d02a601a8059015e047c019800906ea07ac40d89dc80b302bc02d865c80af003c01a80630e7e109429c827910062b3c13981b30296090a01ac0bf00b2035c02b83dd006a123c014405980ae02a408f8b2d00b21bda02bc057023e00d43a840578152117c02b80d707ba2d341ed8afb0c5a001c3a940d781ae31e42c340d78b0e03d401a80a9023e035a07ac0a90b6e117c3dc8b2d0969035e08980cd08c2266205fc035001d016622f8056806b00d405481bb00ae02fc06b4035817e02a40dd81b9006a047c02c820f05f5016660a8035023e0ce402c4035823e00d40578058806b14fc01a80bf80b6182201ac0a90b6a047c01a8181017e29bc2b481b302620b9438840358b6a213c2c380a904de082c1ee83db006a0e7c07a403587ba0edc01a82450c8e1ef411d899281eb0d2c1748348806b00d416e82670152041402d818103d606cc2c38c1514de00cc09e8137091e046c0b585b501ea0c12082c03504ce156c39540f583ee183c34140d7823e03c201ac11f006a03c2054c0d70152060a06bc0a9151e29bc06b80f50dea27340548609020903d60548a1a81af02a450d80a9023e2b340ec80f500ae1bb2054c00f015e09e433d854d0b0e27bc02d80d70151051617588c71831047e0ba811f02ea0c040438061018a02dc57d81448027004c00441638ae2058a10ac37d18bd0846006835083f71efc23e881283f3061c5c6818704ca093c3a641f5878a0322063cc130afd01ce17882f5018e01ca0f8cc25056907360a280b6820b041412c40df8806236a001c00301bd058e00181628397000c5d0414d800605320a9c00302a506f600181bc802b000c00a41c980060c2a0e3c0030c7d07160018748836f000c23741ab8006266a0d0c00307d504560018114833f000c233419b800618720c8c00316dd0636001864082f7000c19e4179800614ba0bbc0030b4905ce00186ac82a30a641b084e5053904b60c381ca81f3221c08388cc81cb086c10e88ce8193000c295407d88da01f40068496817f14dc06440a781de230a02ec0f90b662eb2010c05d0041025625b871080bf08ac322405d83520102010c1a902f2287c511802100ba227c57d831f12c1017601081790352063443d8a1f00ba258404a8a8e80bb05e40d48a1f065a288a010c1790352287c51181af00420bf459a88f502ee06a401082fd14ea05e459a8183035e287c511817b0b9e017413587a4804305e40d48a1f144605ec30f86030c6606bc02f81730042223c57d85cf143623d43d288e303ae119423f402180be05cc0bc81a9143e288c0bd861f0c0e17340d7832d062a0cac47a88ed11e2108423581890f4a001c0108b83014d017e0bc81a9031a21ec50f8a2302f6187c30385cd035e007c212820100be064447780bf0f4a04b4072821b11ca0cac0a888f0832305e40c6887b09961a9a0bdc35302f2063443d819105fa0d9c1ae817302f6029a0c8c179035200cc53a817306b60bb4053418d836206ac47940a7814e25520bdc4cb0c4d05e64428179005e017c0d48a1f064221fa0bcc1a9143e21fc0c48421063e221a0bbc32d00bd05ce44481f911ed05960d983690311057613e807503e1031e250827d04a903060c3877a8157097c3754097838a0a0c0ad81c88027004c04e81871001004e001802f0786031c055809702aa05740098015030606241fa80c104e207d428882488027000c0ae84250025))) (q (q (ReplayFast.packedGroup 6 0x32401380a9123a00d424b846b0611009e0158031169a00ac2588027009203240578844804f061c014802b09620bec01385930062023c024849d01220e8c02180570ce21cea02bc647068a2322021c187005200ac25882fb004e164c018808f0c1613ec46c4031809212c4014802d0222015c21083b8805701240c38091019211dc015802d1822061c5fb402b80562a942db8187006211dc389845f0092032408483e7102a0ac2015c029005602d4088402b805600c60248029030e1284342833b02ba010c25d815b02aa0b142db803105f6009c144811f028605444bb4029809203240328b2100fa0bcc17784c5009a02fc06983e716b219b427d80a3073219cc0c3870f018a191c014809f1821034e0328b59019201f405f8b2105e60bbc262804d0cda13ec3398187028e1c3a05fc2f305de2ea4262407d85e6040c09080d30b72164406482ef098a0b94171804900ca108403e8497017e04cc2358b051866056c0af823f0746037433e80a91151040e06985b900920194081412180922cb2069c2f10c95019606484870b6e1204177806509420bcc262804d16d615240b9406585de032403282f309890196177848b090216dc2438187019201345b580a30ce606842518035068e2f4c048806501a5047e6128b888223010417d410f819206fa07bc0f7118503060c3879d018103ee1ea817a81e310d420d82d3149210d420d82d31356012433d40db880a05e2058c717016203c408940b181b605d404380b1106d03c606d817503aa018406f40db81b620b43af825b1009036e06d882c81cf042c05940db8f260f3c11740c981e200360ea800d0c1102c60308a0a811f061c38784a113b2010c25d40738dca1ebc09d807304b61e8a039c10f045d016e06d810480970bc417a82f90056012c02d865d0e5601cc0478c31176e0a542ce83a9073602c406483a101ce00540508bec81cf00ac178808f01920e8461880731765032601582f500960be404782f1186216745db805b0cba1cac14a83a9073602c456e859303961432058c3790bbd023e17a802b0096016c32e872b00d601cc04783790a6a02c427f8035011a05fc04840b186f20cfa047c2f50056012c02d872b02520bd4015804b00b61974395811100e6039a02dc04303aa0482025c0f503aa03ea015c2f50056079407a402b85ea0be402d818703aa02cc32e83b5179e27fc4fb80c908062e6c0258087005600545f680b106f60e32015c3790055012e02d818705f202cc17a81d50cba27dc5e783b501922e6c201808f06f2012c01a802f1505023e0ea801503ce2fb202dc2f505f2047c20b80f1001a016c090844f096613140d18177011e1454306408f88be023c2358a4512750486006841711ae0fa406381a303e9047e38882f50cba305c3958bcf019227dc20183f713fe044422f84b9034a2fb411b870f188e264207dc0f501f6003402189ec80e7116c22f827900e503c60ea80f0816303bc4c880b0809307a40244017818a005c3c8411d830e1d5c3c580d90ff5046e0ea82dc800b059400286b68227046c09583cf0225046e3e9811b0e6e096c3df411b82361f7411783c70fb5046e1b0811b0e6e2f1c31085f1103e1f4a089c7d30226208a08dc0350fbd044e3e9829f0f7d043e0878035079a1b9c0c383cd0f6d043e1e78767030e1b4a086c88d026a228a085c01305f502f605e891081d3269c526831a81cb089c45f40cf81ca08ea061c4990c2a217205fc187012200bc0c38b93002602fc01a8afb182601a45c58205007d02fe22f86d68053075c014408b881a058202dc4b100b5010e22f80be8057072457a402780860be4006802b0c6a009a015c00d0086042c015837b001202a422e404380560ab452f800d01161cea013c041004e042c420804305e6006406182ed006a03a40678b5903860ecc4d6410b81e200ae1bf802a821310745908497037a084a082c61b0c3217442ea8109029e04ba06fc1cd016503562da83a10cdd033612d882a816b00b45a640a9806a00a424a40a1972e1ec43a0825d0ec902560be8964811f113c3b4408380c21c42040c51107ad01de1bc807680eb104c4e4862b172101c650d8b3d02a501960ea857d00ca01c420b80eb019901c603281d50af615f4038894f019901c603281d5011d019603181d508be02bc5fb40538742014a031c03500c60edc1d080ef01522302031c0630e9e061c2be8575149200d40488c1080c715f4029c1d50199013e07786c11181006e00d840b00a5011e33b85570aa60d32022c3bb13d500fe497892b062624da018c00d008d00b6022837706d60bbc17a82db05b200b43f586850942056c01881a7096d00c62eb81870cce14ec01f8c13001a2c82016c2ef06d60ddc02282f50062011417a84b700260df41bf8377008a061c006804f005a1f32027cb29009e05243cc404f913a0c3c4a6404586ee0dac1be82ef008a1c4416d82d904fa013c031807113ba0cd405080b5041225e2027c06505de01140098711009e07aa032c2ef008a1c44027801302ba0764376404f801a07445d88334808b004c17b80b2806312dc16283ad0762056c3f5868080270bdc3a782f516c6013c0098c2d05de196403585e5084e2d3435c830300ea043406f40138026109c1004013809e004c17a803105de06fc2138711010602d4022806503a5) (ReplayFast.packedGroup 6 0x10c57e81f2808700dc01e8009169a010a00ac03700b200f421281e3001229dc00a8043828a132c2ac401587be00541d4820d0086011c13d802c8087010c47e402d805600b2023c91112260d7445f404392060d7445e4041808200bc01a8018808301b40f94037805602c401b8b4d006a002446483df132207ca01ec02b016100de01781e900da006432e402383320b3200fc011065a22bc037889a8023004444382f7003e00243954011803e1794008401f8046007c00888868047008c00f8887119a014c4b082ef12922d6c47a8039143e06a400e85c28047007c4438927004606c44b082f50021008e00f8887124e004401182f512c1008e01b88cd003e221c083801d05de252458b85c90c62022c10a8964803f010417b81a91286233417c89610e32008c0dc81b5124e23d41798949007a1774302801f05ad00f6011803d085a245c115864512ae0d7416b85ff0b7a0b82008c011003f0d4c4a1872b05aa03d4004802f119a00641ae803512ae0ea41ef40119286007c02880430e560b5407a8009005e018403588cd01f200641d58937124e04ac01a81390512014c4b0898f0c3e25940088607044e190c2e689db12ad010e0158042803301ac023400b9112089c43b4003809613d45a684f300c6062400c800b09da16d4293800300d2161421e810e80d314e4279801900c6062417d8b6b0111018e00785b50016001c01b802f0a4e16142a781c501a1006600c811515d6002c03184f5006a0e7c2d680ef0289006627984ed07920ee4041400b89da13cc005801900c613d401a80ef06c5006603884ed09e601a41dc83c9006a1e44150801880e313b427980690772005a034c5730229018e031811509ea13b427983b90161002e1dc80db0015018e27a8599009631ac058403d835a00f2029c0c90281009e0d78074802b1a64092400f816a01fc013800f0afa2bec0388ab6801f003c0138052801f01240148081006a0124022800f002a018c1e5807b1139018e024804500d2262a00ac035004e0052007c027001e032402483e90aea07d403b80eb0fd2018a040c049004e044a03fc049005101f62568bd280f3132433b406f87520b0c32a8403072a2e0c03781c70175003e00780c680e3003c1084069801e02aa004c00f00110096007802480cf003c38f4065801e1c12030c00f115501760078b9280b7003c0344057801e2fda023c00f0119011600780908087003c366403f801e1bea016c00f0e0100660078708802f003c37b40158dba003e03080b3001e05d4043803e801f01840078017002a13640258245030e006401680430e4a019c172805702da0f3c3ab87630b6603a40228764808700b400c801700b6015c02181871065010e021802d0032003c03080170096005403382e5008e0f3c0078245045d016e021802d0032003c03080170096005403382e5008e061c02d883500ba046202dc3a10031011e016801900c2003c00b8015030e1e6c022c4dd0a5214cc27b84ef008d010e016801900c2003c00b801509b2012c1228187008a019c02b82df00861e5a022c5af02e200b400c8061001e005c00a84d9060201e412283cf063603a408280d9008a015e0078061009600541718066808b061c40540438b5e0e42016c00f00c2005c0258301011e0b7c0c3875d0032005426c82450a720e7441d85af072220e200cc00f00c2005c0258015060201e4122818716ba006429c83a305c61e443ae883b106e05a445383cb00b5005e0078279001e14fc021800f04e200b40c380210462011404b8bdb0742005a022c02d060200841a3808e8087003c0388300807f003c0648061008900b60c380728033018417d4017830e1b04053400f801e061c0ea8301005e005c0168117012601ac612859917160e9c009803e802f00b40c38019107616bc3ae882b02de079c00780c5060200bc0498791002e01ac03e830d12d900b60ba81d5005a003c030818701be27ec3ec401980c200b400c817506021184085839f0086026405b40438cfe075460480a3005a1184180800f0085006601684610602075400781870fc22044017801900d619fc01f80170087010c0934047836e03b2022cbb715ba037c0c880c4805b012c03080b300c200b408581d5030e1ecc00980470cba2fb407a875b008a0cc403583ab0c261a92023c047005a061c04e87b2805b0084030802d01360d1c073402d805a011e0ba8056805b011c030802d009f24d40d8887c805b003c016806503f900b6016804783aa249c00787cd17a9003e0c381d5001e0c04042808700fe078c023804f0102230408e80c103aa004c40c40818b5220644b98385064625ba023c1870fd2028c04f806115ba2edc04080f3189a1a94023829501420b9c10180f68147061c40080cd0eb902860c383a10d81011e59386430efa0ec410383a10ab2011a04fc187014101160c381f90f5100b60c3875a801f00b40c380a10b6a003c07e812d0a22011404e8c3b014a06dc28480f10a81003e1cf800f03aa018423081bf0166042c21f80a30302035429380fa805b075404f802d17d9027e0ea8b4d17d90116030823d048204040658044807b08b401e8194811f0184085407d854a01ec0f04065830a046c4cc405780c202da021cb3d089100c601781588057012c01384b6800b06cc0024029892a009e21080b50092)) (q (ReplayFast.packedGroup 5 0x14114400f800e005a006c0150019002600780090039003605a8a0280030004015400b801a096c0324007801600540038afb05ee00943e58942800f0c7c57d80108003004c0eb80010012003c00380110066077401889cf06f62b442a340138002003c008800900620dec000848f048a075c59b80b50012003c0038011003e0e8c4f082468017003c00e4001800200840eb8029003900060eb8afb0022002c05a8021000223144a2892b044e00b2000c01b000206cc0eb8a5b1432106c1fb81a915f600440058019002621dc46588bb01fe00e4013819303da174a00cc1d71112258c47b89390072009c0c981db03da2d5c4854013832e18042df85ff058e006c00081b303ae286420d81a915f600440108061005a089c49a88e911f610ac20a84db1611000657d8011001600840008929123608842b1803e8017003c01081d7167a001c50b800a8003003c02580110002076c00e802f03ae004c02e806111fa0c4c480400180020044461892d00320bdc0ab4019926a102c43e804f0185000600e82f300320bc402780008033007400881db05e600bc0eb82f10002016c11140078032075c0ec84250a62012c29c8b45030a062c0df800703de04540cd84750046073a00cc021016a004400f83a1003100c623d800a803f00d423d803103fe0d6c00f800a806b228c0ef8938806304340ef874a8043003c01a81d7008a007605a872a8037005450d400b816a0962000cafb016a004400480150016005c17d804d006200dc48e887f118a0074083801b128a147c071822507e224f431786310ce6172c2e385c100aa09b4000822b01c201f409581f08037005459e400b802e06fc00540178076005c05a887e802f032400880430076005c0d48021143e04fc00a831c802f0324008840b001606cc00d8013002a0024475802b167a28644628b91088a25141fb862b03da02e45ab88fd0382005c05e401b8192004400581b3016a23ac00d8896808700ec05a89408077032401bc31f002100c618f8940805700ac089402d805607ea00cc02b189d0036015875c801700ac0394005802200341108037044e0014446802d1176232c00c82f70036002a00cc00d044e0064008402d8376287c029803100332314196888c802f10ac4e482cb0a26017c49e400d801a251411080c90022025400a802f00ba048a006c2f512c6233c17b8a1f111206a400e800d00220d6401d82ef1295005600a81e9005e00d400c8042802b00ac0f4801100260054017804700320c7c06b892b07b204e403380170a1e0a5c016404783d2010e00880130f9501060158016806f08ec06780e5123100560208015006e) (q (ReplayFast.packedGroup 1 0x1a8428184cb015a01e408a8007007a051443985430015004e0068539000b01240078015000a0102008c3a10019003e33f800d80ae0124007800c800b) (ReplayFast.packedGroup 0 0x804b001201040078013001a001400184250022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17239 : (runProg 6 (evenMask 217) (s17239,get4 s17239 0) p17239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u48 (R u40 (R u38 Z2032 38) 40) 48)
  have u56 := (R u48 (R u40 (R u38 Z2044 38) 40) 48)
  have u8 := (R u48 (R u40 (R u38 Z2045 38) 40) 48)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17239 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5563 u39 39) u56 56) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1260,(R u113 Z2532 113),Z3633⟩,⟨⟨Z281,(R (R Z6797 u24 24) u88 88),Z281,Z281⟩,Z1492,Z2781,(R Z4284 u39 39)⟩,⟨⟨(R u79 Z555 79),(R (R Z7403 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1918 u102 102),(R Z3015 u90 90),(R (R Z4846 u8 8) u56 56)⟩,⟨⟨(R u82 Z903 82),Z7683,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u108 Z2178 108),(R Z3225 u94 94),(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5660 u56 56) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1300,(R u113 (R u82 Z2574 82) 113),Z3764⟩,⟨⟨(R u79 Z341 79),(R (R Z6957 u24 24) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1512,(R u127 Z2840 127),(R (R Z4524 u39 39) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R Z7506 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u40 (R u38 Z1937 38) 40),(R Z3094 u44 44),(R Z4903 u8 8)⟩,⟨⟨(R Z965 u81 81),Z7765,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u108 (R u100 Z2282 100) 108),(R u127 Z3260 127),(R (R Z5224 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5986 u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1392,Z2645,Z3861⟩,⟨⟨(R u1 Z426 1),(R (R Z7083 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1629,(R u49 Z2920 49),(R Z4728 u56 56)⟩,⟨⟨Z715,(R (R Z7528 u24 24) u88 88),Z715,Z715⟩,Z2115,Z3119,(R (R (R Z4976 u56 56) u76 76) u90 90)⟩,⟨Z1025,(R u38 Z2353 38),Z3328,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z6372 u24 24) u88 88),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1409,(R u100 Z2693 100),(R Z4048 u8 8)⟩,⟨⟨Z480,Z7169,Z480,Z480⟩,(R (R Z1788 u36 36) u39 39),Z2981,(R Z4767 u8 8)⟩,⟨⟨(R u79 Z754 79),(R (R Z7564 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2153,Z3194,(R Z5040 u76 76)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z2396 u102 102) u112 112),Z3531,(R Z5430 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5571 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1280,(R u113 (R Z2540 u81 81) 113),Z3642⟩,⟨⟨Z290,(R (R Z6805 u24 24) u88 88),Z290,Z290⟩,(R Z1497 u94 94),Z2792,(R (R Z4392 u39 39) u90 90)⟩,⟨⟨(R Z588 u44 44),(R (R Z7409 u24 24) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u40 (R u38 Z1925 38) 40),(R u63 Z3025 63),(R (R (R Z4856 u8 8) u56 56) u96 96)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z7696 u94 94),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,Z2182,(R Z3229 u94 94),(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5692,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R Z1312 u18 18),(R u49 Z2597 49),Z3774⟩,⟨⟨Z349,Z6974,Z349,Z349⟩,Z1516,(R u127 Z2849 127),(R Z4632 u39 39)⟩,⟨⟨(R u79 Z660 79),(R (R Z7511 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1941 38),Z3101,(R Z4924 u76 76)⟩,⟨⟨Z970,Z7814,Z970,Z970⟩,Z2326,(R u63 Z3265 63),(R Z5244 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6238 u24 24) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1396,(R (R Z2672 u36 36) u56 56),Z3875⟩,⟨⟨(R u65 Z441 65),(R (R Z7091 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2943 113),(R (R (R Z4743 u8 8) u39 39) u76 76)⟩,⟨⟨(R Z722 u94 94),(R (R Z7537 u24 24) u88 88),(R Z722 u94 94),(R Z722 u94 94)⟩,Z2130,(R u63 Z3140 63),(R (R Z4980 u76 76) u96 96)⟩,⟨Z1058,(R u48 Z2360 48),Z3359,Z5356⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6390 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1413,(R u113 Z2731 113),(R Z4072 u76 76)⟩,⟨⟨Z503,(R (R (R Z7309 u24 24) u88 88) u94 94),Z503,Z503⟩,(R u100 Z1799 100),Z2990,(R (R Z4791 u8 8) u39 39)⟩,⟨⟨(R u15 Z759 15),(R Z7633 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 Z2163 108),Z3198,(R Z5074 u90 90)⟩,⟨(R u82 Z1121 82),(R u127 (R u79 Z2443 79) 127),Z3572,(R (R Z5518 u56 56) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5584 u56 56) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1286 u81 81) u90 90),(R u49 Z2546 49),Z3733⟩,⟨⟨(R Z297 u102 102),(R (R Z6932 u24 24) u88 88),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1504,Z2801,(R Z4440 u39 39)⟩,⟨⟨Z618,(R (R Z7491 u24 24) u88 88),Z618,Z618⟩,(R u38 Z1929 38),(R u127 Z3051 127),(R (R (R Z4880 u8 8) u39 39) u56 56)⟩,⟨⟨Z935,(R Z7728 u94 94),Z935,Z935⟩,(R (R Z2214 u44 44) u47 47),(R u127 Z3249 127),(R (R Z5169 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5737 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1369,(R u113 Z2622 113),Z3800⟩,⟨⟨(R Z401 u104 104),Z6997,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1520,Z2886,Z4652⟩,⟨⟨Z694,(R (R (R Z7516 u24 24) u88 88) u94 94),Z694,Z694⟩,Z2015,(R u108 Z3109 108),(R Z4935 u76 76)⟩,⟨Z990,Z2344,(R u63 Z3271 63),(R Z5266 u96 96)⟩⟩,⟨⟨⟨Z141,Z6326,Z141,Z141⟩,Z1400,(R u100 Z2681 100),(R Z3980 u8 8)⟩,⟨⟨(R u65 Z450 65),(R Z7107 u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2955 113),(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R u79 Z742 79),(R (R Z7545 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2135,(R u127 Z3154 127),(R (R Z4991 u76 76) u96 96)⟩,⟨(R Z1072 u81 81),(R u48 Z2364 48),Z3434,(R Z5366 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6486,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u113 Z2739 113),(R (R Z4112 u56 56) u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7316 u24 24) u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u108 (R u100 Z1852 100) 108),Z2997,(R (R (R Z4815 u8 8) u90 90) u96 96)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z7640 u94 94),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2169,Z3208,Z5086⟩,⟨Z1171,(R u49 Z2509 49),Z3613,(R Z5525 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5605 u56 56) u96 96),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1292,(R u113 Z2569 113),Z3759⟩,⟨⟨(R u79 Z331 79),(R (R Z6951 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1508,(R Z2805 u102 102),Z4468⟩,⟨⟨(R u79 Z645 79),(R (R Z7500 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1933 38),(R u127 Z3062 127),(R Z4888 u8 8)⟩,⟨⟨Z950,Z7755,Z950,Z950⟩,(R u108 Z2224 108),(R u127 Z3254 127),Z5186⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5825 u39 39) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1381,(R u113 Z2633 113),Z3848⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z7032,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z2909 u88 88) u104 104),(R Z4684 u56 56)⟩,⟨⟨Z706,(R (R (R Z7521 u24 24) u88 88) u94 94),Z706,Z706⟩,(R Z2027 u104 104),(R u108 Z3113 108),(R Z4950 u76 76)⟩,⟨(R u82 Z1010 82),(R u48 Z2349 48),(R u127 Z3295 127),(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z6362 u24 24) u88 88),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1405,(R u100 Z2687 100),(R Z4024 u8 8)⟩,⟨⟨Z471,Z7136,Z471,Z471⟩,(R u100 Z1752 100),Z2965,(R (R Z4757 u8 8) u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z7556 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2143,(R u127 Z3165 127),(R (R Z5010 u76 76) u96 96)⟩,⟨Z1084,Z2381,Z3498,(R (R Z5394 u39 39) u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z6779 u24 24) u88 88),Z247,Z247⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),Z2750,(R Z4180 u56 56)⟩,⟨⟨(R u15 Z519 15),(R (R Z7399 u24 24) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u108 (R u100 Z1864 100) 108),Z3008,(R (R Z4824 u8 8) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7648,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u108 Z2174 108),Z3215,(R Z5108 u90 90)⟩,⟨(R Z1179 u88 88),(R u113 Z2527 113),Z3618,(R (R Z5535 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5564 u39 39) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1273,(R u113 Z2534 113),Z3635⟩,⟨⟨Z284,(R (R Z6802 u24 24) u88 88),Z284,Z284⟩,(R Z1494 u94 94),Z2783,Z4288⟩,⟨⟨(R u79 Z556 79),(R (R Z7405 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1919 u102 102),(R Z3016 u90 90),(R Z4848 u8 8)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z7689 u94 94),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,Z2179,(R Z3226 u94 94),(R Z5135 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5661 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1301,(R u113 Z2575 113),Z3765⟩,⟨⟨(R u79 Z343 79),(R (R Z6958 u24 24) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1513,(R u127 Z2841 127),(R Z4528 u96 96)⟩,⟨⟨(R u79 Z657 79),(R (R Z7508 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u40 (R u38 Z1938 38) 40),(R Z3096 u44 44),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R Z966 u81 81),Z7804,(R Z966 u81 81),(R Z966 u81 81)⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R u127 Z3261 127),(R (R Z5232 u56 56) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6046 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1393,Z2647,Z3866⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1630 u24 24),(R u49 Z2921 49),(R (R Z4733 u8 8) u76 76)⟩,⟨⟨(R Z718 u94 94),(R (R Z7529 u24 24) u88 88),(R Z718 u94 94),(R Z718 u94 94)⟩,Z2116,Z3124,(R (R Z4977 u76 76) u90 90)⟩,⟨Z1048,(R u38 Z2356 38),Z3351,(R Z5339 u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z6378 u24 24) u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1410,Z2695,(R Z4056 u76 76)⟩,⟨⟨Z483,(R (R Z7293 u24 24) u88 88),Z483,Z483⟩,(R u100 Z1796 100),Z2986,(R (R Z4776 u8 8) u39 39)⟩,⟨⟨(R u79 Z755 79),(R (R Z7565 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2154,Z3195,(R (R Z5044 u56 56) u76 76)⟩,⟨(R u82 Z1108 82),(R (R Z2398 u102 102) u112 112),Z3553,(R Z5509 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5574 u56 56) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1282 u81 81) u90 90),(R u49 Z2542 49),Z3716⟩,⟨⟨Z294,(R Z6818 u94 94),Z294,Z294⟩,Z1501,Z2794,(R (R Z4412 u56 56) u90 90)⟩,⟨⟨(R Z589 u44 44),(R (R Z7410 u24 24) u88 88),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u40 (R u38 Z1926 38) 40),(R u63 Z3037 63),(R (R Z4857 u8 8) u96 96)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z7708 u94 94),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,Z2187,(R u63 Z3237 63),(R (R Z5145 u56 56) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5729 u39 39) u56 56) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u49 Z2598 49),Z3793⟩,⟨⟨Z380,Z6978,Z380,Z380⟩,Z1517,(R u127 Z2850 127),(R (R Z4640 u39 39) u56 56)⟩,⟨⟨Z671,(R (R (R Z7512 u24 24) u88 88) u94 94),Z671,Z671⟩,(R u38 Z1942 38),(R u108 Z3105 108),(R (R Z4926 u76 76) u96 96)⟩,⟨⟨Z978,Z7839,Z978,Z978⟩,Z2329,(R u63 (R u48 Z3267 48) 63),Z5251⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6294 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1397,(R (R Z2673 u36 36) u56 56),Z3880⟩,⟨⟨(R u65 Z446 65),(R (R Z7092 u24 24) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2946 113),(R (R Z4744 u8 8) u76 76)⟩,⟨⟨(R Z723 u94 94),(R (R Z7538 u24 24) u88 88),(R Z723 u94 94),(R Z723 u94 94)⟩,Z2131,(R u127 Z3151 127),(R Z4984 u76 76)⟩,⟨Z1059,(R u48 Z2361 48),Z3418,(R Z5360 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6394 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1414,(R u113 Z2732 113),(R (R Z4092 u39 39) u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z7310 u24 24) u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u100 Z1801 100),Z2991,(R Z4792 u8 8)⟩,⟨⟨(R u15 Z761 15),(R Z7634 u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u108 Z2164 108),Z3199,Z5076⟩,⟨(R (R Z1126 u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),Z3575,(R Z5519 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5585 u56 56) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1287 u81 81),(R u49 Z2547 49),Z3735⟩,⟨⟨(R Z298 u102 102),(R (R Z6947 u24 24) u88 88),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1505,(R Z2802 u102 102),Z4444⟩,⟨⟨(R u15 Z621 15),(R (R Z7495 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1930 38),(R u127 Z3056 127),(R (R Z4881 u8 8) u39 39)⟩,⟨⟨Z940,Z7742,Z940,Z940⟩,(R u108 Z2217 108),(R u127 Z3250 127),(R Z5175 u56 56)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5740 u56 56) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1370,(R u113 Z2623 113),Z3813⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6999,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u63 (R u15 Z1563 15) 63),Z2896,Z4656⟩,⟨⟨Z695,(R (R (R Z7518 u24 24) u88 88) u94 94),Z695,Z695⟩,Z2019,Z3110,(R (R Z4938 u76 76) u90 90)⟩,⟨(R u82 Z998 82),Z2345,(R u63 (R u48 Z3274 48) 63),(R (R Z5289 u39 39) u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6350 u24 24) u88 88),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1401,(R u100 Z2683 100),(R (R Z3996 u8 8) u90 90)⟩,⟨⟨(R u65 Z452 65),Z7117,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2956 113),(R Z4751 u8 8)⟩,⟨⟨(R u79 Z743 79),(R (R Z7553 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2136,(R u127 Z3162 127),(R Z5001 u76 76)⟩,⟨(R Z1074 u81 81),(R u38 Z2365 38),Z3437,(R (R Z5370 u56 56) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6522 u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1443 u76 76) u90 90) u96 96),(R u113 Z2743 113),(R Z4120 u76 76)⟩,⟨⟨(R Z510 u90 90),(R (R Z7317 u24 24) u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u108 (R u100 Z1853 100) 108),Z3002,(R (R Z4819 u8 8) u90 90)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z7641 u94 94),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2171,Z3209,Z5087⟩,⟨Z1174,(R u49 Z2524 49),Z3615,(R (R Z5529 u56 56) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5606 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1294,(R u113 (R u82 Z2571 82) 113),Z3760⟩,⟨⟨(R u79 Z334 79),(R (R Z6953 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1509,Z2806,(R Z4484 u39 39)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1934 38),(R u127 Z3063 127),(R Z4892 u8 8)⟩,⟨⟨Z951,Z7757,Z951,Z951⟩,Z2241,(R u127 Z3256 127),(R Z5190 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5835 u39 39) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1388,(R u113 Z2634 113),Z3854⟩,⟨⟨Z406,(R (R Z7054 u24 24) u88 88),Z406,Z406⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2910 u88 88) u104 104),Z4692⟩,⟨⟨Z708,(R (R Z7523 u24 24) u88 88),Z708,Z708⟩,(R Z2028 u104 104),(R u108 Z3114 108),(R (R Z4966 u76 76) u90 90)⟩,⟨(R u82 Z1011 82),(R u48 (R u38 Z2350 38) 48),(R (R Z3316 u96 96) u112 112),(R (R Z5329 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z6364 u24 24) u88 88),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1406,(R u100 Z2690 100),(R Z4032 u8 8)⟩,⟨⟨Z472,Z7148,Z472,Z472⟩,(R u100 Z1753 100),Z2969,(R Z4761 u8 8)⟩,⟨⟨(R u79 Z748 79),(R (R Z7561 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2144,(R u127 Z3166 127),(R (R Z5011 u76 76) u96 96)⟩,⟨Z1085,Z2384,Z3500,(R Z5400 u56 56)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z6794 u24 24) u88 88),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1452,Z2753,Z4188⟩,⟨⟨(R u15 Z531 15),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R u100 Z1867 100) u104 104),Z3012,(R (R Z4825 u8 8) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7650,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u108 Z2175 108),Z3217,(R (R Z5112 u56 56) u90 90)⟩,⟨(R Z1180 u88 88),(R u113 Z2528 113),Z3619,(R (R (R Z5539 u56 56) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5569 u56 56) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1274,(R u113 Z2535 113),Z3639⟩,⟨⟨Z285,(R (R Z6803 u24 24) u88 88),Z285,Z285⟩,(R Z1495 u94 94),Z2788,Z4344⟩,⟨⟨(R u79 Z557 79),(R (R Z7407 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1920 u102 102),(R Z3017 u90 90),(R (R (R Z4851 u8 8) u39 39) u96 96)⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z7693 u94 94),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,Z2180,(R Z3227 u94 94),Z5136⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5662 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1304,(R u113 (R u82 Z2576 82) 113),Z3767⟩,⟨⟨(R u79 Z344 79),(R Z6971 u94 94),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1514,(R u127 Z2846 127),(R Z4624 u39 39)⟩,⟨⟨(R u79 Z658 79),(R (R Z7509 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u40 (R u38 Z1939 38) 40),Z3099,(R (R Z4918 u56 56) u76 76)⟩,⟨⟨(R Z967 u81 81),Z7807,(R Z967 u81 81),(R Z967 u81 81)⟩,(R Z2316 u47 47),(R u127 Z3263 127),(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6096,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1394,(R (R Z2670 u36 36) u56 56),Z3868⟩,⟨⟨(R u65 Z437 65),(R (R Z7085 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1631 u24 24),(R u49 Z2932 49),(R (R (R Z4737 u8 8) u76 76) u90 90)⟩,⟨⟨(R Z720 u94 94),(R (R Z7530 u24 24) u88 88),(R Z720 u94 94),(R Z720 u94 94)⟩,Z2121,(R u63 Z3127 63),(R (R Z4978 u76 76) u90 90)⟩,⟨Z1051,(R u38 Z2357 38),Z3352,Z5340⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6386 u24 24) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1411,(R u49 Z2707 49),(R Z4064 u76 76)⟩,⟨⟨Z484,(R (R Z7307 u24 24) u88 88),Z484,Z484⟩,(R u100 Z1797 100),Z2987,(R (R Z4781 u8 8) u56 56)⟩,⟨⟨(R u79 Z757 79),(R (R Z7566 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2155,Z3196,(R (R Z5054 u56 56) u76 76)⟩,⟨(R u82 Z1109 82),(R Z2399 u102 102),Z3561,(R (R Z5510 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5575 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1283 u81 81) u90 90),(R u49 Z2543 49),Z3718⟩,⟨⟨(R Z295 u102 102),(R (R Z6887 u24 24) u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1502,Z2797,(R Z4416 u90 90)⟩,⟨⟨(R Z590 u44 44),(R (R Z7489 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u40 (R u38 Z1927 38) 40),(R u127 Z3045 127),(R (R Z4858 u8 8) u96 96)⟩,⟨⟨Z917,(R Z7710 u94 94),Z917,Z917⟩,(R (R Z2210 u44 44) u47 47),(R u63 (R Z3247 u47 47) 63),(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5735 u56 56) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1343,(R u49 Z2610 49),Z3794⟩,⟨⟨Z390,Z6981,Z390,Z390⟩,Z1518,(R u127 Z2852 127),(R Z4644 u39 39)⟩,⟨⟨Z688,(R (R (R Z7513 u24 24) u88 88) u94 94),Z688,Z688⟩,(R u38 Z1943 38),(R u108 Z3107 108),(R Z4930 u76 76)⟩,⟨Z979,Z2342,(R u63 Z3268 63),(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6306 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1398,Z2678,Z3881⟩,⟨⟨(R u65 Z447 65),(R (R Z7093 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2947 113),(R (R (R Z4748 u8 8) u56 56) u76 76)⟩,⟨⟨(R u15 Z727 15),(R (R Z7542 u24 24) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2133,(R u127 Z3152 127),(R (R Z4988 u56 56) u76 76)⟩,⟨(R Z1070 u81 81),(R u48 (R u38 Z2362 38) 48),Z3420,Z5361⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6398 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1418,(R u113 Z2733 113),(R Z4096 u76 76)⟩,⟨⟨(R Z507 u76 76),(R (R Z7312 u24 24) u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1817,Z2992,(R (R Z4796 u8 8) u56 56)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7635 u94 94),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u108 Z2165 108),Z3200,(R Z5077 u96 96)⟩,⟨Z1129,(R u127 (R u79 Z2447 79) 127),Z3587,(R Z5520 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5586 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1289,(R u49 Z2549 49),Z3756⟩,⟨⟨(R Z299 u102 102),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1506,(R Z2803 u102 102),Z4448⟩,⟨⟨(R u15 Z622 15),(R (R Z7497 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1931 38),(R u127 Z3057 127),(R Z4883 u8 8)⟩,⟨⟨Z941,Z7744,Z941,Z941⟩,(R u108 Z2219 108),(R u127 Z3252 127),Z5177⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5750 u56 56) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1371,(R u113 Z2624 113),Z3830⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z7012,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2907 u88 88),(R Z4664 u56 56)⟩,⟨⟨Z702,(R (R (R Z7519 u24 24) u88 88) u94 94),Z702,Z702⟩,(R Z2024 u104 104),(R u108 Z3111 108),(R (R Z4941 u76 76) u96 96)⟩,⟨(R u82 Z999 82),Z2347,(R u127 Z3291 127),(R Z5310 u56 56)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6354 u24 24) u88 88),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1402,Z2684,(R (R Z4008 u8 8) u96 96)⟩,⟨⟨Z455,Z7131,Z455,Z455⟩,Z1712,(R u113 Z2958 113),(R Z4752 u8 8)⟩,⟨⟨(R u79 Z744 79),(R (R Z7554 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2141,(R u127 Z3163 127),(R (R Z5005 u76 76) u96 96)⟩,⟨(R Z1075 u81 81),(R u38 Z2366 38),Z3452,(R Z5371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6717 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1444 u76 76) u90 90),(R u113 Z2744 113),(R Z4160 u39 39)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z7318 u24 24) u88 88),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u108 (R u100 Z1858 100) 108),Z3003,(R (R Z4820 u8 8) u90 90)⟩,⟨⟨(R u79 Z786 79),(R Z7642 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2172,Z3211,(R Z5103 u90 90)⟩,⟨(R Z1176 u88 88),(R u113 Z2525 113),Z3616,(R Z5530 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5636,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1295,(R u113 Z2572 113),Z3762⟩,⟨⟨(R u79 Z335 79),(R (R Z6955 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1510,(R u127 Z2834 127),Z4488⟩,⟨⟨(R u79 Z647 79),(R (R Z7502 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u40 (R u38 Z1935 38) 40),Z3071,(R Z4893 u8 8)⟩,⟨⟨Z952,Z7758,Z952,Z952⟩,(R u108 (R u100 Z2270 100) 108),(R u127 Z3257 127),(R Z5191 u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5851 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1389,(R u113 Z2635 113),Z3858⟩,⟨⟨(R u1 Z414 1),(R (R Z7068 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u127 (R u79 Z1599 79) 127),(R (R Z2911 u88 88) u104 104),(R Z4700 u56 56)⟩,⟨⟨Z710,(R (R Z7525 u24 24) u88 88),Z710,Z710⟩,Z2029,(R u108 Z3116 108),(R (R (R Z4968 u76 76) u90 90) u96 96)⟩,⟨(R u82 Z1012 82),(R u48 Z2351 48),Z3318,(R Z5333 u90 90)⟩⟩,⟨⟨⟨Z179,(R (R Z6366 u24 24) u88 88),Z179,Z179⟩,Z1407,Z2691,(R (R Z4040 u8 8) u56 56)⟩,⟨⟨Z475,Z7159,Z475,Z475⟩,(R Z1763 u102 102),Z2977,(R (R Z4765 u8 8) u56 56)⟩,⟨⟨(R u79 Z749 79),(R (R Z7562 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2145,Z3175,(R (R (R Z5033 u39 39) u56 56) u76 76)⟩,⟨Z1086,Z2393,Z3505,(R Z5415 u56 56)⟩⟩,⟨⟨⟨Z275,(R (R (R Z6795 u24 24) u88 88) u94 94),Z275,Z275⟩,Z1471,(R u38 Z2773 38),(R Z4224 u39 39)⟩,⟨⟨(R u79 Z550 79),(R (R Z7401 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1871,(R Z3013 u90 90),(R Z4831 u8 8)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7651,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u108 Z2176 108),Z3220,(R Z5113 u90 90)⟩,⟨Z1235,(R u113 Z2530 113),Z3620,(R (R Z5540 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5570 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1277,(R u113 Z2537 113),Z3641⟩,⟨⟨Z287,(R (R Z6804 u24 24) u88 88),Z287,Z287⟩,(R Z1496 u94 94),Z2790,(R Z4360 u56 56)⟩,⟨⟨Z579,(R (R Z7408 u24 24) u88 88),Z579,Z579⟩,(R Z1922 u102 102),(R u63 Z3024 63),(R (R Z4852 u8 8) u96 96)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z7695 u94 94),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,Z2181,(R Z3228 u94 94),Z5137⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5690 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1307,(R u113 (R u82 Z2577 82) 113),Z3773⟩,⟨⟨(R u79 Z346 79),Z6972,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1515,(R u127 Z2847 127),(R Z4628 u39 39)⟩,⟨⟨(R u79 Z659 79),(R (R Z7510 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u40 (R u38 Z1940 38) 40),(R u108 Z3100 108),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R Z969 u81 81),Z7813,(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2318 u47 47),Z3264,Z5240⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6114 u24 24) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1395,(R Z2671 u36 36),Z3874⟩,⟨⟨(R u65 Z440 65),(R (R Z7089 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2940 113),(R (R (R Z4740 u8 8) u76 76) u96 96)⟩,⟨⟨(R Z721 u94 94),(R (R Z7533 u24 24) u88 88),(R Z721 u94 94),(R Z721 u94 94)⟩,Z2125,(R u63 Z3128 63),(R Z4979 u76 76)⟩,⟨Z1057,(R u48 (R u38 Z2359 38) 48),Z3357,(R Z5352 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6388 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1412,(R u113 Z2727 113),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z492,(R (R Z7308 u24 24) u88 88),Z492,Z492⟩,(R u100 Z1798 100),Z2989,(R Z4783 u8 8)⟩,⟨⟨Z758,(R Z7567 u94 94),Z758,Z758⟩,Z2156,Z3197,(R Z5070 u56 56)⟩,⟨Z1112,(R (R Z2400 u102 102) u112 112),Z3566,(R Z5514 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5579 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1285 u81 81) u90 90),(R u49 Z2544 49),Z3719⟩,⟨⟨(R Z296 u102 102),(R (R Z6918 u24 24) u88 88),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1503,(R Z2800 u102 102),(R Z4419 u90 90)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u40 (R u38 Z1928 38) 40),(R u127 Z3049 127),(R (R Z4876 u8 8) u39 39)⟩,⟨⟨Z922,(R Z7711 u94 94),Z922,Z922⟩,(R (R Z2212 u44 44) u47 47),(R u127 Z3248 127),(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5736 u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1366,(R u113 Z2621 113),Z3799⟩,⟨⟨(R Z400 u88 88),Z6993,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1519,Z2855,(R Z4648 u39 39)⟩,⟨⟨Z693,(R (R (R Z7514 u24 24) u88 88) u94 94),Z693,Z693⟩,(R u38 Z1944 38),Z3108,(R (R Z4934 u56 56) u76 76)⟩,⟨Z980,Z2343,(R u63 (R u48 Z3270 48) 63),(R (R Z5265 u56 56) u96 96)⟩⟩,⟨⟨⟨Z139,Z6310,Z139,Z139⟩,Z1399,(R u100 Z2679 100),(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u65 Z449 65),(R (R Z7094 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2953 113),(R (R Z4749 u8 8) u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R Z7544 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2134,(R u127 Z3153 127),(R Z4989 u76 76)⟩,⟨(R Z1071 u81 81),(R u48 (R u38 Z2363 38) 48),Z3432,Z5362⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6450 u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1429,(R u113 Z2738 113),(R Z4100 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z7314 u24 24) u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u108 (R u100 Z1846 100) 108),Z2994,(R (R Z4814 u8 8) u90 90)⟩,⟨⟨(R u15 Z764 15),(R Z7639 u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u108 Z2166 108),Z3201,(R Z5085 u56 56)⟩,⟨Z1168,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3591,(R (R Z5521 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5601 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1291,(R u113 Z2568 113),Z3758⟩,⟨⟨(R u79 Z328 79),(R (R Z6949 u24 24) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1507,(R Z2804 u102 102),(R Z4460 u56 56)⟩,⟨⟨(R u15 Z634 15),(R (R Z7499 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1932 38),(R u127 Z3061 127),(R (R Z4886 u8 8) u56 56)⟩,⟨⟨Z948,Z7746,Z948,Z948⟩,(R u108 Z2223 108),(R u127 Z3253 127),(R Z5180 u56 56)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5820 u39 39) u56 56),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1375,(R u113 Z2632 113),Z3842⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z7014,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2908 u88 88) u104 104),Z4672⟩,⟨⟨Z704,(R (R (R Z7520 u24 24) u88 88) u94 94),Z704,Z704⟩,(R Z2025 u104 104),Z3112,(R (R Z4949 u56 56) u76 76)⟩,⟨(R u82 Z1000 82),Z2348,(R u127 Z3292 127),(R Z5311 u56 56)⟩⟩,⟨⟨⟨Z173,(R (R (R Z6358 u24 24) u88 88) u94 94),Z173,Z173⟩,Z1404,(R u100 Z2685 100),(R (R Z4020 u8 8) u39 39)⟩,⟨⟨Z459,Z7133,Z459,Z459⟩,(R Z1736 u36 36),Z2961,(R (R Z4754 u8 8) u90 90)⟩,⟨⟨(R u79 Z745 79),(R (R Z7555 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2142,(R u127 Z3164 127),(R (R (R Z5009 u56 56) u76 76) u96 96)⟩,⟨Z1076,(R u38 Z2368 38),Z3456,(R Z5372 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z6734 u24 24) u88 88),Z244,Z244⟩,(R (R Z1445 u76 76) u96 96),(R u113 Z2745 113),Z4164⟩,⟨⟨(R u15 Z518 15),(R (R Z7319 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u108 (R u100 Z1859 100) 108),Z3005,(R (R (R Z4823 u8 8) u56 56) u90 90)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z7644,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,(R u108 Z2173 108),Z3214,(R (R Z5104 u90 90) u96 96)⟩,⟨(R Z1177 u88 88),(R u113 Z2526 113),Z3617,(R Z5531 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5656 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1298,(R u113 Z2573 113),Z3763⟩,⟨⟨(R u79 Z340 79),(R (R Z6956 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1511,(R u127 Z2837 127),(R Z4504 u56 56)⟩,⟨⟨(R u79 Z648 79),(R (R Z7504 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u40 (R u38 Z1936 38) 40),Z3086,(R (R Z4902 u8 8) u56 56)⟩,⟨⟨(R Z964 u81 81),Z7764,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u108 (R u100 Z2276 100) 108),(R u127 Z3259 127),(R Z5222 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5974 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1390,(R u113 Z2636 113),Z3860⟩,⟨⟨(R u1 Z415 1),(R (R Z7082 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1628 u24 24),Z2912,Z4708⟩,⟨⟨Z712,(R (R Z7527 u24 24) u88 88),Z712,Z712⟩,Z2084,(R u108 Z3117 108),(R (R Z4972 u76 76) u90 90)⟩,⟨(R Z1021 u88 88),(R u48 Z2352 48),Z3320,(R (R Z5337 u56 56) u90 90)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z6370 u24 24) u88 88),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1408,(R u100 Z2692 100),(R Z4044 u8 8)⟩,⟨⟨Z478,Z7162,Z478,Z478⟩,Z1765,Z2978,(R Z4766 u8 8)⟩,⟨⟨(R u79 Z751 79),(R (R Z7563 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2146,Z3177,(R (R Z5039 u56 56) u76 76)⟩,⟨Z1096,(R (R Z2395 u102 102) u112 112),Z3517,(R Z5416 u56 56)⟩⟩,⟨⟨⟨Z276,(R (R Z6796 u24 24) u88 88),Z276,Z276⟩,Z1490,(R Z2775 u56 56),(R Z4244 u56 56)⟩,⟨⟨(R u79 Z551 79),(R (R Z7402 u24 24) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1911,(R Z3014 u90 90),(R Z4844 u8 8)⟩,⟨⟨(R u82 Z902 82),Z7663,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u108 Z2177 108),Z3224,(R Z5114 u90 90)⟩,⟨Z1259,(R u113 Z2531 113),Z3632,(R (R Z5541 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17239 ok17239)
