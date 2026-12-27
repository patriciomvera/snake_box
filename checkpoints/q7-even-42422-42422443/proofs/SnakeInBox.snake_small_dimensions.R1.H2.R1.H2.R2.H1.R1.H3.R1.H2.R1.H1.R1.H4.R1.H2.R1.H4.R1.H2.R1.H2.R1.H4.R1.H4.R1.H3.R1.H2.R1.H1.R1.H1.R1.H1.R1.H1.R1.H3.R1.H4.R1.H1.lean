import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s38489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 8707800044979138199594) (lf 57349)) (node (lf 6509830169) (lf 900812289282998296) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 113254932578350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 1062954528037240892) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3211625) (lf 1098979471933538360) (lf 900799099506311300)) (node (lf 3020251149) (lf 6715371533333206204444) (lf 3020251149) (lf 3020251149)) (node (lf 6241787979) (lf 7516717108) (lf 6241787979) (lf 6241787979)) (node (lf 7584161873) (lf 7231970428395444469768) (lf 7584161873) (lf 7584161873))) (node (node (lf 114909770817673) (lf 13086654510) (lf 1062958370959097926) (lf 114909770817673)) (node (lf 64324987412501) (lf 7896134290838605381660) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329751240) (lf 1117009263874179136) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153058410315284712) (lf 7305757406889440149516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959660571) (lf 8043555114444149587984) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 9298113868637915480104) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1062954524547579912) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 882786896999645204) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3440961) (lf 7453367409167124955186) (lf 1089541)) (node (lf 1409156) (lf 109955994992664) (lf 1409156) (lf 1409156)) (node (lf 8486466154191170060422) (lf 113254932676654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 1062960575552520266) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3277173) (lf 114361826410556) (lf 11476885643)) (node (lf 1062952877763674252) (lf 7379472334386467536924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241689613) (lf 136347495825460) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 116561319460928) (lf 13959397456) (lf 14161207443)) (node (lf 135802102669491) (lf 1134992876326748188) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206034056162730178) (lf 927851481917931592) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 7674755338759085572108) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 79169132593168) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 963864884029014060) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369941) (lf 1062954524816015372) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3244363) (lf 8560136028093227171896) (lf 1613957)) (node (lf 7046766631) (lf 1008906378532012056) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077006856) (lf 981901273039798318) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943787) (lf 1099005865245966440) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3473789) (lf 108864805060676) (lf 95118293049477)) (node (lf 4362444841) (lf 837755296490618908) (lf 4362444841) (lf 4362444841)) (node (lf 131405532717255) (lf 1116992771199991862) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105300) (lf 9003074032256896827400) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 83418980840614172431630340) (lf 136352529055856) (lf 15838576732) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 92366493302824) (lf 66524816023607) (lf 66524816023607)) (node (lf 12544308438262509764628) (lf 1008919573745631310) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139105067245805) (lf 1062926485121892364) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386137229) (lf 1008885487811166224) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198956) (lf 7822257251347178405932) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471084095471648) (lf 909832139498405930) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326229) (lf 846767995585265702) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 7674755362948341383224) (lf 13356032135)) (node (lf 1400875) (lf 109958679560216) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1008906378532012084) (lf 1663051) (lf 1663051)) (node (lf 138554371817644) (lf 81372987424776) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13892706443) (lf 13087146008) (lf 129755526299716) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 837755300114546716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 9298276008120105762874) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 6936741460621285212172) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 8264843985735028801552) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 900812289283194920) (lf 136901614297257) (lf 136901614297257)) (node (lf 1108007568553951430) (lf 9298167939321234718810) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007735) (lf 7748461254658811691028) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 1134986279256981520) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 9298059827641410191404) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 882810542673657912) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 101166478721066) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 134151828045866) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1008898681950502936) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 7516618798) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 936856487451033668) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3342697) (lf 7674728343549600366652) (lf 1138699)) (node (lf 7315365933) (lf 7600815248872875294748) (lf 7315365933) (lf 7315365933)) (node (lf 7315480645) (lf 1008916274136809524) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 8560136001704948105224) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 116553870237742) (lf 936859779342139466) (lf 936836693155233932)) (node (lf 64325524299797) (lf 8043735265026314502172) (lf 64325524299797) (lf 64325524299797)) (node (lf 123159329702032) (lf 1117010363385823296) (lf 123159329702032) (lf 123159329702032)) (node (lf 1153058410315186360) (lf 846753701934104588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361547) (lf 819734300642885648) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 9298140890235679752232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 860280996711710732) (lf 6241869909) (lf 6241869909)) (node (lf 8658067553) (lf 8560181044298291658772) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8707800049377184710706) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 136347495284760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 123151745286190) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093864) (lf 1098993770618060882) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1155085) (lf 3408249) (lf 9002947960054632546364) (lf 1155085)) (node (lf 61026049777679) (lf 9297933718055750565916) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285802479628) (lf 954863182198341686) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727329169461) (lf 8707773004689676255240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 7516717091) (lf 1044949469739319376) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 774711499179786280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929206034056095482002) (lf 9298113886230101524552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 8707773006888699510796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85835946946058649289785356) (lf 79172353818640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 1135001672419229740) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 860290892853379092) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 1062930883168403476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 7453367412465659838520) (lf 4764803079)) (node (lf 7046766601) (lf 900822184887795736) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035271) (lf 1135023662652096558) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907479523466) (lf 3383707) (lf 111063828348996) (lf 774704907479523466)) (node (lf 7583834157) (lf 963856087936040988) (lf 7583834157) (lf 7583834157)) (node (lf 8191291231262545068174) (lf 1008908577555349562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 819734300642705424) (lf 134156257230956) (lf 85771907383428)) (node (lf 35737953542185) (lf 837761893560385576) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 963886876006727764) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719037) (lf 91269397528596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 846764701413228684) (lf 8265042144118633463824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516155) (lf 900814488306450476) (lf 516155) (lf 516155)) (node (lf 140752589668512) (lf 1044940128319766570) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490073) (lf 111061815083046) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 114361557975096) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 113257214492696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107521035) (lf 102258876825652) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 8707610875103090622472) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 107212853215260) (lf 8707908145663846449220) (lf 1140973581)) (node (lf 133602945163411) (lf 954848888547180572) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436416017) (lf 981894675969933376) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943288) (lf 8707628891700623392780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 756683905322778640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 1008898681950699560) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798001593970114710) (lf 860268901815189512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 9002839851673342902292) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 819740897712504856) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 12348547128) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 7674692304856976687146) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 7231952437086679138354) (lf 1597573)) (node (lf 319523) (lf 94561087356952) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 100059853537326) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129453998121) (lf 1098986074036666436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033385995) (lf 3375473) (lf 8707746011679214305340) (lf 5033385995)) (node (lf 15906218155) (lf 8264898035527627112476) (lf 15906218155) (lf 15906218155)) (node (lf 7315480589) (lf 113257214492724) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 7674728314962298044424) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 138546787147828) (lf 127556905664586) (lf 3422724115)) (node (lf 11363716799950966136852) (lf 963856089681149980) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120410953392339) (lf 1135026961187029056) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615675) (lf 7674728317161321299980) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 954842291477266448) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 1134999473396514856) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869853) (lf 882810539720867852) (lf 6241869853) (lf 6241869853)) (node (lf 8658034753) (lf 8707773011286746021908) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 129754318340146) (lf 10000343173)) (node (lf 100066833784966) (lf 113254932578328) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729259986953) (lf 954873077803057198) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 15570821224) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946263557) (lf 3506553) (lf 129754989428796) (lf 1946263557)) (node (lf 3154485265) (lf 900805692213280796) (lf 3154485265) (lf 3154485265)) (node (lf 43435743043599) (lf 1116992771199598646) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676543674628493180980) (lf 8707800026287440527368) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465171) (lf 138551552344128) (lf 9003056057440805912656) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 819747494782418984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158341) (lf 9298167929425630068808) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329235005) (lf 8560226075896518934540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 837748699823554576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 954857684640104492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 1044940126843371540) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 6936741474914936373286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 882806688208945208) (lf 9597689991)) (node (lf 15637749927) (lf 113254932676632) (lf 15637749927) (lf 15637749927)) (node (lf 114912455598217) (lf 123152819290158) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 107212047761424) (lf 114362363281476) (lf 3154255887)) (node (lf 7583637521) (lf 1134992876326256668) (lf 7583637521) (lf 7583637521)) (node (lf 1712209) (lf 8265042167208377647162) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 8559955859918876213260) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747780) (lf 79172353589264) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279119913) (lf 981877083783725096) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098995421161226388) (lf 9298167936022699835476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345131196) (lf 8707628896098669903892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270359) (lf 927820695592353808) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 981879282807078956) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 882810542271004722) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 11140825126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 9002947957855609290808) (lf 79791760605869320014209028)) (node (lf 129205167022219) (lf 117655261069336) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509461643) (lf 102262098051124) (lf 129206509461643) (lf 129206509461643)) (node (lf 110620845065368920025317422) (lf 97865662087176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 107213658914856) (lf 909835982554611782) (lf 5435957257)) (node (lf 133053122240658) (lf 1116978477548437532) (lf 133053122240658) (lf 133053122240658)) (node (lf 62128917192777) (lf 1135017065582231616) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872528070710125199416) (lf 7305739392490930634764) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 8264898028930557345808) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94902964506261946789871642) (lf 7896107275837910876200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357961242) (lf 860290892048072712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 846758099980615700) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1008892084880637976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 117111478853765) (lf 981879284283686956) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1062954527768805432) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 8707709972986590625834) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3244349) (lf 7674692309255023198258) (lf 1204363)) (node (lf 11544100996) (lf 1116987273641295896) (lf 11544100996) (lf 11544100996)) (node (lf 127008023044231) (lf 102258876825646) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751456828358694338600) (lf 1062958376529264710) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3482023) (lf 7674755365147364638780) (lf 11476770955)) (node (lf 12684992653) (lf 774704900902060060) (lf 12684992653) (lf 12684992653)) (node (lf 7315628113) (lf 117655261069364) (lf 7315628113) (lf 7315628113)) (node (lf 16846315731) (lf 9002893888271801679880) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 107214866874426) (lf 8707908148962381332554) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008892085954936860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410819158163) (lf 136347495825472) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599003) (lf 8707745985290935238668) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 79172353769488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 837764092583591980) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 12818939916) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 8707800032884510294036) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3342663) (lf 7453331383668640809016) (lf 1155205)) (node (lf 126456052375686) (lf 136347495333912) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729796874249) (lf 1135017065582231598) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 15838576735) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293049483) (lf 3375485) (lf 1098981670956793916) (lf 95118293049483)) (node (lf 7583686697) (lf 85769423536156) (lf 7583686697) (lf 7583686697)) (node (lf 131405666967755) (lf 927841586313281590) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028053) (lf 129751499767816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46730922074117) (lf 117660831318102) (lf 129756465823826) (lf 46730922074117)) (node (lf 31339772813337) (lf 927833887449923624) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995510293) (lf 8265096221399022469198) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658288700) (lf 9395994636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 927820693310537744) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 819749697698054188) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 860285396771553322) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 8560118003799113007142) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7674737348549831868472) (lf 11208351879)) (node (lf 12416524425) (lf 7516717080) (lf 12416524425) (lf 12416524425)) (node (lf 936859236700815496) (lf 1135043453861691438) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 6789068426640514777096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301985295) (lf 107212047908880) (lf 9002947964452679057476) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 9150404801462079504412) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5436465169) (lf 8265123232001670463546) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 6936723446222775697420) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 702640710196887568) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 819747498674798632) (lf 66524816023577) (lf 66524816023577)) (node (lf 12618104422856248573974) (lf 1008923971792142422) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609204256956) (lf 9002812830075578630164) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 188431) (lf 981863891120898064) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1135001672419377196) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1044940128856637490) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1062940778773053478) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 127555697705016) (lf 92918464454789)) (node (lf 1053944578930204810) (lf 136347495825432) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053955576127045770) (lf 116553870213172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 7674674271766769500168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 107213926957100) (lf 13288308806) (lf 114908697059465)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573321) (lf 1117005965339246656) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956283625) (lf 828739303424589836) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345582600) (lf 774698304234946576) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648939) (lf 9298059825442386935848) (lf 103916399648939) (lf 103916399648939)) (node (lf 999919527894007962) (lf 9127583752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 92362064068632) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 100059182432302) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 945860937725395004) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 909820589391822890) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 11409260586) (lf 155653)) (node (lf 4362346513) (lf 954855485616750616) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 116553870114862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1098983325056270396) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 3228009) (lf 8707908139066776682552) (lf 900812293645844612)) (node (lf 7315234859) (lf 6862945485923151052828) (lf 7315234859) (lf 7315234859)) (node (lf 7315529803) (lf 136347495432244) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991999184976) (lf 7674692286165279014920) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 13086752814) (lf 9003056051943247773766) (lf 720655664502898824)) (node (lf 33538930286613) (lf 8265069172313467502620) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791167120) (lf 1135023662652096576) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302812360888) (lf 7453331359479384997900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 8264916043329066860560) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 963862686750916648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321755) (lf 1062924286098661384) (lf 6510321755) (lf 6510321755)) (node (lf 2105473) (lf 8560172037099036901396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3473729) (lf 107764085456946) (lf 872488965)) (node (lf 1368103) (lf 116553870065688) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 116553870213166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608430249) (lf 13960208464) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624369291) (lf 3309941) (lf 936852082760745020) (lf 13624369291)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 7315431437) (lf 138546787516468) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867093) (lf 7674755336560062316552) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 117660831105088) (lf 127557308317776) (lf 12013756563)) (node (lf 135802102669479) (lf 9298275991627431346204) (lf 135802102669479) (lf 135802102669479)) (node (lf 8043744303020015894674) (lf 8265096218100487585864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250171) (lf 111060070252556) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 900799095143563280) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 1008900880973807660) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820701) (lf 1098983321835044876) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391821) (lf 8707709980683172020280) (lf 1105927)) (node (lf 57727112241161) (lf 100063074762776) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 1008922871206674478) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 1099008064269221996) (lf 16846250187) (lf 16846250187))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 8560181070686570725444) (lf 6346382602072256233604)) (node (lf 3020234769) (lf 85766202359836) (lf 3020234769) (lf 3020234769)) (node (lf 113813078204559) (lf 1135007169977909302) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 702640708586242064) (lf 16375513180) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 1116985074618056744) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470319301) (lf 9150593980134220103758) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245757) (lf 8707908114877520871436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 79172353916944) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 837764096207568940) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 945860936517435434) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375385) (lf 8707709970787567370278) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 111063023042616) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 1117002666804314136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107553867) (lf 100063074762804) (lf 6107553867) (lf 6107553867)) (node (lf 16913375404) (lf 8559955857719852957704) (lf 16913375404) (lf 16913375404))) (node (node (lf 13892706439) (lf 136352529055768) (lf 134153572876356) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 9150422815860589019164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843434513) (lf 927851479636181056) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440393833) (lf 7231889365801174908940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 702640714223419408) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 927833887450071080) (lf 12416630952) (lf 12416630952)) (node (lf 999917328870719638) (lf 1117015860944175200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007727) (lf 101165002326036) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 756690501989793816) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 7822347323339725979692) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 891817741928415288) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 8560118005998136262698) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1062942977796309034) (lf 1106053)) (node (lf 15100813469) (lf 92366493253656) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986823) (lf 136347495333934) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642341) (lf 13154115652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3244397) (lf 107764756545596) (lf 2885787659)) (node (lf 7315234829) (lf 7822176177757792567324) (lf 7315234829) (lf 7315234829)) (node (lf 5033730061) (lf 109958679560244) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 8707709954294892953608) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233928) (lf 13087146030) (lf 8707800062571324244042) (lf 936836693155233928)) (node (lf 11363464596172608782356) (lf 8265096193911231774748) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1728595) (lf 1008926169741606976) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 8560136003903971360780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550643867) (lf 837748699420803088) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1008898683024703528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 860285394758287372) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 8707754996888236507156) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 9002947954557074407474) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 100059182432280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 7516717102) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541313192) (lf 1564764) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1946263563) (lf 3424633) (lf 8707809062073997606972) (lf 1946263563)) (node (lf 91277957943849737030778894) (lf 85765397004316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124504285802430476) (lf 963870381587300406) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 112434676557187077582389332) (lf 114358336749576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 7516741696) (lf 1062963868517236816) (lf 1220629)) (node (lf 9076653869361651925158) (lf 774711502401011752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8265105225299742343240) (lf 1744981) (lf 1744981)) (node (lf 70926889558125) (lf 9002920912068589207564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 1134986279256490000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 819749693805723692) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 882810540257738772) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 1098959680724238356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 7674728341350577111096) (lf 2617368583)) (node (lf 57728185999369) (lf 102262098051096) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 117655261069358) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 6936606350433440595976) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3408255) (lf 909834883042984004) (lf 774704907278172292)) (node (lf 7583670289) (lf 981870486713958428) (lf 7583670289) (lf 7583670289)) (node (lf 8781650092566125297806) (lf 102262098100282) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747794) (lf 79169132363792) (lf 1062977062656868444) (lf 116558702747794)) (node (lf 35737953542169) (lf 92363272126504) (lf 35737953542169) (lf 35737953542169)) (node (lf 134154714497220) (lf 8265123246295321624660) (lf 134154714497220) (lf 134154714497220)) (node (lf 141304224653501) (lf 8707610881700160389140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 846763051944411276) (lf 900799097828081680) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516151) (lf 927836086473326636) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 1062954526829281322) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522841) (lf 114360350015526) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 936849883737489464) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 1117005965339246616) (lf 102815948431499) (lf 102815948431499)) (node (lf 58829979639883) (lf 900822184887795764) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 6936741458422261956616) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973577) (lf 107212853608476) (lf 9003056050843736145988) (lf 1140973577)) (node (lf 133603213598867) (lf 981870486714056732) (lf 133603213598867) (lf 133603213598867)) (node (lf 7584096337) (lf 1008916274136809536) (lf 7584096337) (lf 7584096337)) (node (lf 13872528070710259515448) (lf 97865930522636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759301641) (lf 756683906530738192) (lf 31337759301641) (lf 31337759301641)) (node (lf 16644513960) (lf 92366493450280) (lf 16644513960) (lf 16644513960)) (node (lf 51133398278219) (lf 860280996443275272) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 7231970434992514236436) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 837755296490422296) (lf 1826971) (lf 1826971)) (node (lf 5704851525) (lf 954857686519414828) (lf 5704851525) (lf 5704851525)) (node (lf 1892455) (lf 12819300408) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 103365502009386) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7674674294856513683506) (lf 1138823)) (node (lf 352291) (lf 94561490010136) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 900819985864507438) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 13289119814) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033517067) (lf 3408241) (lf 108864268189756) (lf 5033517067)) (node (lf 103915460059277) (lf 756690506821730332) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241787973) (lf 1008922871206674484) (lf 6241787973) (lf 6241787973)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 107214598045750) (lf 129755928952906) (lf 5570207763)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 123152819290176) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255135803) (lf 107761535320076) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 963849490866225168) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 9298275998224501112872) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 891817738975625228) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 7748569341049868779540) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122437) (lf 3342661) (lf 134152364916786) (lf 1122437)) (node (lf 126456052383911) (lf 116553870114840) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729796874309) (lf 1008916274136809518) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 15570108511) (lf 7315742763) (lf 7315742763))) (node (node (lf 3020136461) (lf 3539321) (lf 134153036005436) (lf 3020136461)) (node (lf 7583686701) (lf 954848888547033116) (lf 7583686701) (lf 7583686701)) (node (lf 100949364644900102929465358) (lf 8265042165009354391606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 115457848393736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 927851487487967304) (lf 9003074071839315427408) (lf 29139004497941)) (node (lf 1515577) (lf 837761893560336424) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 1117002666804641864) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792364093) (lf 8707800028486463782924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 7379535378184181071888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 94565516607532) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1062954525352886292) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 6936804525309719674918) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 101716168335497) (lf 116553870213144) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1117015860944044078) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194605) (lf 8559919828922833928200) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 79168327147536) (lf 936856480807256132) (lf 5301739535)) (node (lf 7583834129) (lf 819740898383806492) (lf 7583834129) (lf 7583834129)) (node (lf 5436465225) (lf 9150485882748046737466) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 8707529812508821061644) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1116971880478343184) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1008898681950601256) (lf 66524279119897) (lf 66524279119897)) (node (lf 134154714382484) (lf 1117009263874408532) (lf 134154714382484) (lf 134154714382484)) (node (lf 1153060609606975676) (lf 6789203541226405904404) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 4362575929) (lf 1008900880973955116) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 891817741525762098) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 127554489745446) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 115461069619256) (lf 92918464454791)) (node (lf 102266125508746) (lf 119854284357656) (lf 102266125508746) (lf 102266125508746)) (node (lf 129207314768011) (lf 1135009369000722484) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 6936804508817045258248) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 107213926809644) (lf 114362497499206) (lf 82209907356971112272592904)) (node (lf 133053390676114) (lf 1134992876326354972) (lf 133053390676114) (lf 133053390676114)) (node (lf 53331750363153) (lf 963883575726948416) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775554793) (lf 7453313345080875483148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 756683909751963664) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665770) (lf 8043681228427855724584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 882810539452432392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8560136008302017871892) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 85769423388696) (lf 1318945) (lf 1318945)) (node (lf 116561655931074) (lf 1008900882047959084) (lf 116561655931074) (lf 116561655931074)) (node (lf 6912794663) (lf 1098983324787834936) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 7453367404769078444074) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 103366038880306) (lf 1597579)) (node (lf 1409192) (lf 3490037784) (lf 1409192) (lf 1409192)) (node (lf 8486466157489772093634) (lf 954865381221548078) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487591464) (lf 13557555274) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3506545) (lf 111063291478076) (lf 13624254603)) (node (lf 15906349229) (lf 774704901304713244) (lf 15906349229) (lf 15906349229)) (node (lf 6241787917) (lf 1008926169741606964) (lf 6241787917) (lf 6241787917)) (node (lf 16846315699) (lf 7674737322161552801800) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 109955995140131) (lf 9003074068540780544074) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361377491) (lf 138546787516480) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 9002893890470824935436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1116971880478523408) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 94562295332908) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402717) (lf 9396019212) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 9002947938064399990804) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 7674692312553558081592) (lf 13221601413)) (node (lf 1384489) (lf 100059853537304) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023300) (lf 954876376337989678) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 15839518828) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3391869) (lf 8707908141265799938108) (lf 86321394720901)) (node (lf 4362461201) (lf 1116978477548290076) (lf 4362461201) (lf 4362461201)) (node (lf 114912858300559) (lf 954863184077553718) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105330) (lf 134149546344456) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46732801155093) (lf 119859854573658) (lf 134154512400466) (lf 46732801155093)) (node (lf 66524279136309) (lf 954855485616799784) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327672045589) (lf 954876378217087054) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 127552744914956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 954842291477413904) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 9150404810258172526636) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 860290894329774122) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178773) (lf 7231970444888118886438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 108863999754296) (lf 13355835527)) (node (lf 15637881001) (lf 136347495432216) (lf 15637881001) (lf 15637881001)) (node (lf 1044945627757707400) (lf 100059853537332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16913375466) (lf 6936642379230459625480) (lf 16913375466) (lf 16913375466))) (node (node (lf 9731956875) (lf 107212048302096) (lf 115461874925636) (lf 9731956875)) (node (lf 11216124835160998084624) (lf 837755296893321244) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 53331750412361) (lf 9150566947541339553850) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 91268860657676) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 702640711002193936) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116164807) (lf 1117010363386036310) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 6936804515414115024916) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1008885488885170192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 7822320301741961707564) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1062954527366152242) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707908129171172032550) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111941) (lf 3162467) (lf 129754720993336) (lf 110512261111941)) (node (lf 128655344099466) (lf 138546787516440) (lf 128655344099466) (lf 128655344099466)) (node (lf 1053962173196812426) (lf 117653516058676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 101164197019656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 94565516541987) (lf 127556637229126) (lf 88520417976457)) (node (lf 64325255864371) (lf 900805694897848348) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858284177) (lf 981901273039798336) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303956283577) (lf 8560117989505461846028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 774698305040252944) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8265069178910537269288) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967331868826) (lf 1044940126038065160) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 7453367392674450538516) (lf 2023615) (lf 2023615))) (node (node (lf 6509830173) (lf 92362466721816) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 102258474123310) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 12819333180) (lf 15638257831) (lf 15638257831)) (node (lf 3326257) (lf 8707773023381373927466) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 127554758180906) (lf 90119)) (node (lf 6509830161) (lf 963862685005709336) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 119852807651374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 891820491177246788) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294115631238) (lf 3260777) (lf 9003074058645175894072) (lf 900812294115631238)) (node (lf 59926403964941) (lf 756690503600504860) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436432397) (lf 138546787123252) (lf 5436432397) (lf 5436432397)) (node (lf 1990771) (lf 103363220307976) (lf 1990771) (lf 1990771))) (node (node (lf 7674566190327676371080) (lf 109964249595950) (lf 9003074066341757288518) (lf 7674566190327676371080)) (node (lf 64325524332597) (lf 927827292662120476) (lf 64325524332597) (lf 64325524332597)) (node (lf 123159329751184) (lf 981902372551442496) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410315284664) (lf 7674692288364302270476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389979) (lf 774698308261478416) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 9298122875837170237480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 1098983321566609416) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 8707745989688981749780) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 108863597101106) (lf 1409359877)) (node (lf 56628540203047) (lf 123151745138712) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 117653516058670) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 13959422032) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 3252619) (lf 8560226102284798001212) (lf 13624500363)) (node (lf 3154468879) (lf 774704905331245084) (lf 3154468879) (lf 3154468879)) (node (lf 7315628045) (lf 837769593765707830) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867061) (lf 111059801817096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 119859854393408) (lf 129756331606096) (lf 14161240211)) (node (lf 100617327796375) (lf 774711497971826728) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 954873079682203720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 909804096717406220) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 954842291477315600) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 94565516558380) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 860280997248581652) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 9002857885863061717048) (lf 1006706695)) (node (lf 3825541129) (lf 1116992771199516696) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147973) (lf 116555749425198) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3539325) (lf 9002902928456405270596) (lf 702640716170477700)) (node (lf 7583670313) (lf 900805692213329948) (lf 7583670313) (lf 7583670313)) (node (lf 131405532684431) (lf 900822184887844922) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147495) (lf 6936642381429482881036) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 79167924404240) (lf 129757942218856) (lf 117108525670547)) (node (lf 66524279136297) (lf 1134999473395974184) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112149942421) (lf 1117005965339525198) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067180221) (lf 9003074034455920082956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 720662262378037388) (lf 1116971880478670864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138551150084252) (lf 9150422824656682041388) (lf 138551150084252) (lf 138551150084252)) (node (lf 140752589668560) (lf 12819185706) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408153) (lf 107763280150566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3391835) (lf 909828285973217336) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 1135017065582231576) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7181295691) (lf 1116992771199516724) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 8707529810309797806088) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 756690501989851164) (lf 1044942872669552708) (lf 927820697673220230)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 954873077803057216) (lf 6510223433) (lf 6510223433)) (node (lf 66528306077753) (lf 93467883945996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 9297861653864642740240) (lf 14429642887) (lf 14429642887)) (node (lf 16644513974) (lf 954855485616947240) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568553951382) (lf 1135030259722092640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 8560117993903508357140) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 85764994203672) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 8265069181109560524844) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 909832140437930040) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 8707691958588081111082) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 8707908131370195288106) (lf 1138821)) (node (lf 15100813457) (lf 1116985074618007576) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 138546787024942) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1044942878508122180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3211631) (lf 882808887232200764) (lf 5033271307)) (node (lf 12684992683) (lf 7895963154052764991516) (lf 12684992683) (lf 12684992683)) (node (lf 7315628107) (lf 1135017065582231604) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 7305793433487435923464) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155217544) (lf 13086752820) (lf 115462277578826) (lf 936836693155217544)) (node (lf 11363716799950966136882) (lf 954848890426392604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 119854284357696) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 8707709956493916209164) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 79169132544016) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 860288693293219852) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 7674755343157132083220) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 11946131506) (lf 4630683653)) (node (lf 100616656707719) (lf 4295393304) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 136347495432238) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355079848104) (lf 778332) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1946296333) (lf 3449251) (lf 12617220156) (lf 1946296333)) (node (lf 3154485289) (lf 837755296490569756) (lf 3154485289) (lf 3154485289)) (node (lf 1695823) (lf 1008906378532094006) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 936823495458422792) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29138736029715) (lf 13087146048) (lf 1098992666073071696) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 9297933724652820332584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995625029) (lf 1008916275210747976) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366109) (lf 114358605185036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 819734301314039824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 837764092583641132) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 891817739512496148) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 8707908119275567382548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 7748515317645549535288) (lf 2617434119)) (node (lf 12416524455) (lf 1135009369000722456) (lf 12416524455) (lf 12416524455)) (node (lf 128106595147913) (lf 119854284357678) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194661) (lf 7231754255613330292744) (lf 7584194661) (lf 7584194661))) (node (node (lf 774704907479523460) (lf 3506559) (lf 8707773037675025088580) (lf 774704907479523460)) (node (lf 4362412049) (lf 1008892084880834588) (lf 4362412049) (lf 4362412049)) (node (lf 8781650092566125265038) (lf 1116994970222854202) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 81373255860236) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558232961156) (lf 954842291477086224) (lf 1099005860212703324) (lf 116558232961156)) (node (lf 66524816023605) (lf 900812289283096616) (lf 66524816023605) (lf 66524816023605)) (node (lf 117112082825364) (lf 9298140914424935563348) (lf 117112082825364) (lf 117112082825364)) (node (lf 139104664527037) (lf 6936741465019331723284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 846764701413179532) (lf 9150485859658302554128) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516143) (lf 954857684640202796) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1098983323848310826) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 936839988132839462) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 8560226100085774745656) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 116555749425176) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 954865381221548084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 93467615510536) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 107213658374184) (lf 9003074065242245660740) (lf 1140957193)) (node (lf 102266796662930) (lf 1008892084880932892) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510223377) (lf 109958679560256) (lf 6510223377) (lf 6510223377)) (node (lf 13872496543863466164280) (lf 6936804511016068513804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 7822176171160722800656) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1116985074618204200) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 860285394489851912) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105583) (lf 7453331363877431509012) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 85766202163224) (lf 1237135) (lf 1237135)) (node (lf 5704818693) (lf 9150539918246993887276) (lf 5704818693) (lf 5704818693)) (node (lf 7449944167) (lf 105015709237304) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 846770194608521258) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 101167015591986) (lf 1204359)) (node (lf 417827) (lf 94562295316504) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 1008906378532012078) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 13288333382) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9597722763) (lf 3441009) (lf 891816086486958140) (lf 9597722763)) (node (lf 130304812884139) (lf 9150341751067296202780) (lf 130304812884139) (lf 130304812884139)) (node (lf 7315529797) (lf 116555749425204) (lf 7315529797) (lf 7315529797)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 107214598438966) (lf 134153975529546) (lf 5570453523)) (node (lf 31339772796967) (lf 981870488190664732) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211795902611) (lf 1117015860944044096) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599027) (lf 882782498953134092) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 981863889644142608) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 94561490026540) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321749) (lf 909832137485139980) (lf 6510321749) (lf 6510321749)) (node (lf 8657969217) (lf 114359142055956) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7231970454783723536440) (lf 13221568645)) (node (lf 126455112851590) (lf 123151745187864) (lf 126455112851590) (lf 126455112851590)) (node (lf 44535120437257) (lf 109958679560238) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 15838576703) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3187075) (lf 1044938474623041596) (lf 86321394720907)) (node (lf 4362461225) (lf 963856087935991836) (lf 4362461225) (lf 4362461225)) (node (lf 100949364644900102929432590) (lf 900819988549009462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 9127559176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46731190542357) (lf 109964249923656) (lf 14093615186) (lf 46731190542357)) (node (lf 35737953558581) (lf 92363272077352) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135158293) (lf 1135017065582559304) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658419804) (lf 9002947933666353479692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 837748703044780048) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714830349899516968988) (lf 1135001672419278892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1827031) (lf 1098983322371915796) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 7674674288259443916838) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 8707746009480191049784) (lf 11208302727)) (node (lf 128105521160359) (lf 117653516058648) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 136347495825454) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 8707493781512778776584) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301723147) (lf 819734300642795536) (lf 8560226106682844512324) (lf 5301723147)) (node (lf 11215908652483279650832) (lf 7379517370382741323804) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510223439) (lf 9298059835337991585850) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 9002677717688710758412) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 6198808649475800924176) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 92366493351976) (lf 35737953443865) (lf 35737953443865)) (node (lf 12617996332616565440534) (lf 1135023662652325972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606910140) (lf 6936777493816350752788) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 221207) (lf 954842293356625936) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 94565516705836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 936853737799548978) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 129753513033766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 9002956965054864048184) (lf 110510650499207)) (node (lf 128655344107691) (lf 123152819290136) (lf 128655344107691) (lf 128655344107691)) (node (lf 1053962173398212802) (lf 109955995140148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 94562295316515) (lf 8560226107782356140102) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 7600959364060951412764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62127843385361) (lf 1008919572671742016) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905775554745) (lf 7674674273965792755724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428896601853558792) (lf 9297915697060171284496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 8265042157312772997160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 8707709960891962720276) (lf 2056431) (lf 2056431))) (node (node (lf 2214830105) (lf 1116978477548142616) (lf 2214830105) (lf 2214830105)) (node (lf 954873085387358340) (lf 1116987273641852972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 882810542942093372) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 107763548586026) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 846774592655032370) (lf 1597587)) (node (lf 11544100996) (lf 100059182383128) (lf 11544100996) (lf 11544100996)) (node (lf 7896134315035445444742) (lf 102262098051118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 13556768842) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3539313) (lf 909830484996472892) (lf 11476787339)) (node (lf 15906218125) (lf 6862963500321660567580) (lf 15906218125) (lf 15906218125)) (node (lf 7315529741) (lf 123152819290164) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 109964249595968) (lf 945870277131780176) (lf 14161191059)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605092909203) (lf 1135043453861691456) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 108861046964236) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 1134986279256440848) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 900814488306303020) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321693) (lf 14966423564) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 115458653700116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1220741) (lf 3424585) (lf 103366441533496) (lf 1220741)) (node (lf 3825541159) (lf 900819985864507416) (lf 3825541159) (lf 3825541159)) (node (lf 12101424440460528091144) (lf 113257214492718) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726059) (lf 16376127604) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 3416479) (lf 9003056046445689634876) (lf 95117487743109)) (node (lf 7583834159) (lf 1134992876326207516) (lf 7583834159) (lf 7583834159)) (node (lf 131405666967751) (lf 9150539923744552026166) (lf 131405666967751) (lf 131405666967751)) (node (lf 136355885498580) (lf 1062924286098636808) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 46732801187861) (lf 123158389456992) (lf 1062964968028864594) (lf 46732801187861)) (node (lf 35737953558569) (lf 963862685005758504) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 8265105228598277226574) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852565098911132447113276) (lf 129751768203276) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638229) (lf 963849490866372624) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 837764092986343468) (lf 139100905906333) (lf 139100905906333)) (node (lf 12986944728738600452128) (lf 882810541734133802) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 7305757421183091310630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 15637749897) (lf 138546787123224) (lf 15637749897) (lf 15637749897)) (node (lf 1044949476249747592) (lf 900819985864507444) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371817644) (lf 7231790284410349322248) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9731956871) (lf 13086654488) (lf 13154091076) (lf 9731956871)) (node (lf 1466419) (lf 7379535384781250838556) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1008908578629353530) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 7822122127965194256400) (lf 5838921751) (lf 5838921751)) (node (lf 94298575369917379513745432) (lf 837761893963087912) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 118211661586583) (lf 1008926170815397978) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 7231952420594004721684) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 9150593946049359642640) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 8265042159511796252716) (lf 614467) (lf 614467)) (node (lf 133056612319426) (lf 860290895269298232) (lf 133056612319426) (lf 133056612319426)) (node (lf 3490079) (lf 6936804527508742930474) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261177481) (lf 3309923) (lf 134152767569976) (lf 110512261177481)) (node (lf 1417261) (lf 756690502392545308) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 119852807749684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 8560117987306438590472) (lf 7584194665) (lf 7584194665))) (node (node (lf 114908697043081) (lf 94565516730412) (lf 129755660517446) (lf 114908697043081)) (node (lf 33538661834773) (lf 9150485866255372320796) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573265) (lf 1008922871206674496) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641238713) (lf 8707691942095406694412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378259) (lf 7379472327789397770256) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 927833889731887144) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967331803290) (lf 1044909887320743944) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 7674728321559367811092) (lf 1958111) (lf 1958111))) (node (node (lf 2214797329) (lf 819747494782369816) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 4295393326) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 105015977672764) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 114360618450986) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 129753781469226) (lf 155659)) (node (lf 6510092321) (lf 981877083783626776) (lf 6510092321) (lf 6510092321)) (node (lf 118211393167559) (lf 123151745187886) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 909834889686761540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294115631236) (lf 3309929) (lf 7453367414664683094076) (lf 900812294115631236)) (node (lf 4094009357) (lf 7379454319987958022172) (lf 4094009357) (lf 4094009357)) (node (lf 6241738821) (lf 954873077803057204) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 846751502910849032) (lf 7852679251) (lf 7852679251))) (node (node (lf 936828446616682632) (lf 116553870065699) (lf 114362765934666) (lf 936828446616682632)) (node (lf 64325255864341) (lf 9150512887853136592924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229322158224) (lf 117655261069376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 103363488743436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361555) (lf 79168327237648) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 981877085260431400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 860268902083624972) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 108861583835156) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 936846585202606130) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 7516569624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453701) (lf 119852807749678) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 14094426194) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 8707800054874742849596) (lf 7453250302387237781643)) (node (lf 3154436111) (lf 9150359765465805717532) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285802479684) (lf 900819985864589366) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 66528305913909) (lf 909801897694150664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 123158389325888) (lf 134154378182736) (lf 14161436819)) (node (lf 135801968418983) (lf 774711498374479912) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206032956583854226) (lf 9150539933640156676168) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 8560199054298754662412) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 1008885487811067920) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1116987273641312300) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369885) (lf 860288693830090772) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1044916484390486036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 7046897705) (lf 102258876825624) (lf 7046897705) (lf 7046897705)) (node (lf 110514274869385) (lf 1117009263874179118) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 6272523563778688778248) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 3359103) (lf 7674755369545411149892) (lf 774698310208405636)) (node (lf 4362444817) (lf 954848888547082268) (lf 4362444817) (lf 4362444817)) (node (lf 8781650092566125297862) (lf 954865381221597242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 79168327057424) (lf 134155988795496) (lf 117108525670533)) (node (lf 66524279136281) (lf 819747494782468136) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470319253) (lf 1135020364117442638) (lf 134704470319253) (lf 134704470319253)) (node (lf 141304224719085) (lf 6936723450620822208532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846764701413228692) (lf 1134986279256588304) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 532543) (lf 9297996777246626889772) (lf 532543) (lf 532543)) (node (lf 123709957996704) (lf 11409285162) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424537) (lf 108862791794726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271621) (lf 3473755) (lf 8707773031077955321912) (lf 13745036271621)) (node (lf 90068884478223274941366282) (lf 1008919572671741976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214667) (lf 1135007169977434164) (lf 5302214667) (lf 5302214667)) (node (lf 7584211051) (lf 91268592222216) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 756690503801831452) (lf 1062957271447470148) (lf 1187857)) (node (lf 133603213631667) (lf 900805692213428252) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965257) (lf 963880277192015936) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259515496) (lf 8560054939110678544396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 6346436645261274316816) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 981877083783823400) (lf 136351858475176) (lf 136351858475176)) (node (lf 1108007568553853078) (lf 860264503768612872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 85765396856856) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 927836088755142700) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 936853738202202168) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 7231970447087142141994) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 6936804531906789441586) (lf 1204357)) (node (lf 123156108116112) (lf 1134999473395925016) (lf 123156108116112) (lf 123156108116112)) (node (lf 118210990497927) (lf 837769590141796398) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 1062957277017636932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3285391) (lf 8560172059089269456956) (lf 2885804043)) (node (lf 11611234445) (lf 8043537106642709839900) (lf 11611234445) (lf 11611234445)) (node (lf 6241738765) (lf 1008919572671742004) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 7453367386077380771848) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 13087146036) (lf 13556744266) (lf 1204243)) (node (lf 11363716797751741530132) (lf 9298113862040845713436) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102158438020455122562727954) (lf 1117012562409111616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 7453367388276404027404) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 900799095143514128) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1116985074618597416) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369947) (lf 860290892316508172) (lf 8389369947) (lf 8389369947)) (node (lf 8658034785) (lf 111060607123476) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 127555295051826) (lf 9463472261)) (node (lf 127005875314855) (lf 109955995041816) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 138546787123246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 1826908) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 3473785) (lf 127555966140476) (lf 3020038157)) (node (lf 4362461229) (lf 85766202310684) (lf 4362461229) (lf 4362461229)) (node (lf 44535523139655) (lf 100063074844726) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434528969722038816768052) (lf 8560226073697495678984) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46730922074131) (lf 136352529055808) (lf 8707908152260916215888) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 92362466770984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045651) (lf 9150593976835685220424) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329366077) (lf 936825694481678348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 819734304535265296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 94562295382060) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 12819005460) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 107764488110136) (lf 4765048839)) (node (lf 11342766217) (lf 109955995140120) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 1135026961187029038) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389533805) (lf 7674476113383164837896) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 79169333870608) (lf 9002920942854914785348) (lf 1171471)) (node (lf 7583834153) (lf 85769423585308) (lf 7583834153) (lf 7583834153)) (node (lf 8781650092016033906830) (lf 1135009369000771642) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 666609716838957068) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 1008885487810838544) (lf 9003074085033454960744) (lf 954848892909928580)) (node (lf 31339638497305) (lf 954855485616848936) (lf 31339638497305) (lf 31339638497305)) (node (lf 134154714497172) (lf 1008922872280514644) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153060609606975724) (lf 93468420816916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270363) (lf 8265069165716397735952) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 963864884029161516) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 860290894866645042) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707800042780114944038) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 8707800052675719594040) (lf 79791760605869320014209030)) (node (lf 129204227498123) (lf 1117009263874179096) (lf 129204227498123) (lf 129204227498123)) (node (lf 129207314800843) (lf 1008908577555300404) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 8707628889501600137224) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 107213658521640) (lf 111063962566726) (lf 5435957261)) (node (lf 133053390700723) (lf 85769423683612) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 1117002666804314176) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259417144) (lf 7231952416195958210572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84626873552489231146975240) (lf 8043537100045640073232) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 1134999473396121640) (lf 33539064487979) (lf 33539064487979)) (node (lf 104575551798932480008470554) (lf 860288693024784392) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 103364025614356) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 900805692213133336) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 963864885774172204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1044940129259290680) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 8560136020396645777450) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 9002839868166017318962) (lf 1597575)) (node (lf 11611218053) (lf 94565516541976) (lf 11611218053) (lf 11611218053)) (node (lf 127007486173319) (lf 100063074762798) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 1044943978019749958) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3457393) (lf 8707755018878469062716) (lf 10403029131)) (node (lf 130303739125901) (lf 9297915703657241051164) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436383245) (lf 1135023662652096564) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 8707745983091911983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 107214866481210) (lf 1062960569982353482) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 9298140883638609985564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361361107) (lf 1135030259721961536) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1008885487811018768) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 819749693805674540) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 945860934504169484) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 8560226080294565445652) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7305757431078695960632) (lf 10000375941)) (node (lf 1035927981128999046) (lf 7516618776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259970569) (lf 1117002666804314158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 15839256684) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3219847) (lf 1062952873400959036) (lf 95117487743115)) (node (lf 3154452497) (lf 1008892084880785436) (lf 3154452497) (lf 3154452497)) (node (lf 114912858300615) (lf 9298059833138968330294) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576213) (lf 127552476479496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29138736029701) (lf 113262784806990) (lf 127557442535506) (lf 29138736029701)) (node (lf 31339772813353) (lf 900812289283047464) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327672045637) (lf 9298276015816687157320) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419772) (lf 115458116829196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 900799095143661584) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 819749694476828716) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827023) (lf 12819152934) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 128104447402121) (lf 123151745286168) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747652) (lf 138546787516462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824881924623630630956) (lf 9002641686692668473352) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723143) (lf 79169132453904) (lf 8707800059272789360708) (lf 5301723143)) (node (lf 11216124835161132335144) (lf 819740901605031964) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 7583965263) (lf 954865383100809274) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 6272640659568023879692) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 702640709794234384) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 819747495453573160) (lf 66524816023593) (lf 66524816023593)) (node (lf 12618104422856248672278) (lf 9298276022413756923988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1139548161054703804) (lf 97866467393556) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 221199) (lf 963849492611383312) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 1116987273641459756) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 12819251250) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 134151559610406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 12348784696) (lf 110512261111943)) (node (lf 128654404575370) (lf 1117015860944044056) (lf 128654404575370) (lf 128654404575370)) (node (lf 981897982089117834) (lf 113254932676660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407344877774) (lf 7305739390291907379208) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114908697059469) (lf 94562496806956) (lf 9002947965552190685254) (lf 114908697059469)) (node (lf 33538930286643) (lf 7822320292945868685340) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192721) (lf 113257214492736) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775456441) (lf 101164465455116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598984) (lf 774698303832293392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 900812291967615016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 12818907144) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056383) (lf 9002857866071852417044) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 1134992876326060056) (lf 2214830097) (lf 2214830097)) (node (lf 109964384813188) (lf 1135001672419770412) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577798375) (lf 891817742196850748) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 108863060230186) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 873778601320824964) (lf 3408193) (lf 9002857882564526833714) (lf 873778601320824964)) (node (lf 1376388) (lf 4295344152) (lf 1376388) (lf 1376388)) (node (lf 8486430125394151096454) (lf 109955995140142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 14966931530) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3178869) (lf 8707773033276978577468) (lf 13624270987)) (node (lf 130304812884109) (lf 774704902110019612) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315628101) (lf 1135030259721961524) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 113262784528448) (lf 8707809073069113884752) (lf 12013723795)) (node (lf 101717107957911) (lf 1116978477548830748) (lf 101717107957911) (lf 101717107957911)) (node (lf 133605361344659) (lf 8265069196502723313736) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315707) (lf 9002902897670079692812) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 819734300642934800) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 954857684640055340) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 1044940126306500620) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304157634784) (lf 9932865556) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 846777891189915704) (lf 13221666949)) (node (lf 2751782921) (lf 954863182198259736) (lf 2751782921) (lf 2751782921)) (node (lf 12101532530700077023240) (lf 963886874261880878) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943819) (lf 1062977068226936936) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3441021) (lf 7674737355146901635140) (lf 95118293082253)) (node (lf 7583686673) (lf 819740897712701468) (lf 7583686673) (lf 7583686673)) (node (lf 114912858267791) (lf 1008906379606097974) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554908754132) (lf 8707908112678497615880) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 83418980732527781374738436) (lf 1117015865977405536) (lf 15570108508) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 1008898681950552104) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308438262509879316) (lf 8265123242996786741326) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792886373586534460) (lf 134149814779916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914654638221) (lf 981863889644290064) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916332482716) (lf 7379535393577343860780) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976450695200) (lf 891817740988891178) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293461) (lf 103365233573926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 1044936279962468488) (lf 1008916274136809496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249731208) (lf 954863182198259764) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906717868) (lf 7305577260705321746440) (lf 15906717868) (lf 15906717868))) (node (node (lf 13892722831) (lf 13086752792) (lf 127556503011396) (lf 13892722831)) (node (lf 32439284441139) (lf 8264979100320919928860) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192783) (lf 9298167921729048674362) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150697582724241866934) (lf 6789167508031340363788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 7895909104260166680592) (lf 12282159251) (lf 12282159251)) (node (lf 94300641436780481776877608) (lf 837761897184313384) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 7674674278363839266836) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 1116971880479064080) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 900814490990870572) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 846777891391242296) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 7674674290458467172394) (lf 3522847) (lf 3522847)))) (node (node (node (lf 756683911430455428) (lf 3178857) (lf 1062950674377703480) (lf 756683911430455428)) (node (lf 4094009387) (lf 756690502795198492) (lf 4094009387) (lf 4094009387)) (node (lf 5436432453) (lf 123151745286196) (lf 5436432453) (lf 5436432453)) (node (lf 7584194641) (lf 8707691939896383438856) (lf 7584194641) (lf 7584194641))) (node (node (lf 114909770817677) (lf 107213927350316) (lf 134153707094086) (lf 114909770817677)) (node (lf 64325524299827) (lf 9298059818845317169180) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709085524113) (lf 116555749425216) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 7231970430594467725324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378251) (lf 7895981161854204739600) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 954855487496159272) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1062924286098399240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 4362346521) (lf 92363272028184) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768226848834) (lf 109955995041838) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 1044940129527726140) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 936842187156095018) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p38489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c0c081aca5071e3c2cc89fd250307ec93fc879035a1f5e41487d68ae30614389850d0ae1170e2d485c2a4fb21c4455c8ad115527f62d481fb0b3216fa1a2c34524fa27fc1a089fca4fb0d641a38b56868b0d6c1a28357147549ee2fd86289e5712242518f2a978b1dac3b9874e96b70f6401681410f820fba292c69d0a4929165ad8a44954f2f145788ae307222a9a93cc1890172070a93bc5b50db210342b34525824e149293ac5a30b2a2c6a939c45b08be12dc211526987ca191c2ee4bc5a4d22f5c1c98bc4996300e414e821c870f0f3c1c34b5b99620d5419f8b5a99632db41a18cb0a4e301041fc4a45948a283419e8a5aa4df1db431b8754a4db180c2ff878085c30854170526b857e30b2934c39d074e3332933c71b070d49961f38524a4c717bc024861900da498644387b590d61ed292fc5dd0c6e1d42119c5fb04650e261e78388a4bb0f3c38d8388a4b7062c0e442798c8e029413c52598f0a1a9439c5257841202fc0845255a4aa3b841418f0ca4ab0a2413f8ee8a3070a1c8c152538bc61862928c2130116098a927c45f08b612f4211524da49a437c21890c0a49b10dc21590faa48f3bdc0b68ecca48b49149238f1509123d02923d245248e121c78c524b886e178c1f75249849a0cb411c5247891a49167948f25093e3c3a8c2c49b092e12148654c6581de03c47244a39a30a28e49228c5b06b23192922c33f068e320a51cd185147228ac1a08a2ca48700f40a452418ee61da4384523f879e1a3c349838aa47b123c24590e6a4770f3c3478693070948e6109809304d148de14c9230a46b1b04348854c906321ac41852338082087a3dfc86b0f7d48c601c8220a45f1d3435d47c19066206c3e0522d80820872915c49f09423952914c13d0359489e8a08489092243748aa8f38912722ec45e8892a44b1e2c1ea52238b521e4c27b85c08eb302fc05c875900b2007a910d1fd0f321e0290fc6f70dfe1e023fec09304cd043645a87fc820f04340f08106a43b00f410f521b85720b3c4c6521981be041286bd21921ae17a489952198bca179c86c52178bba1acc32d5215824e14a218cc3cb0631484e3d7882ca423434424f9120a41f007c8c782e90659483686884a31e59482e01c821ca413026c23b5207831a062423b47f391921fca902c1e303de0412901c5a90b8206ac900c86f23ff22f43e751fd8e2e1c542ee40cd8c7e19da064c0c9001a03328fdc09b08f147ce8fd90d723e6431a8fdd1fb0916122479951fba216128c7904ea39d223ac42448ea2a3f31bf431451f78e321d528fac1830ae547ce24884891e2147c604d847a8a2f1c7428b857aa3df0ef43ab4e4f9d223ac42518e4ea3db47b486b84a11e6547b624f84a51e2147ae797912b0946434a8f4c63b0cbd479e412887590ee21d28f2c03722b2007a8f1c713030a0dd22e4c5b10b9147862d983cf0e4a1e028efc03f07ed477610f8041007a154a8edc61f0e01476635c8752a3af1a7409382f0839b1a342ee86cf0d79072e0e581dd03994756180853d0222050a8e9c0a10baa174413d818f003d1ebe45b87aea3a300dc0a4470b89fe172a383c70b0ed61c1a8e7c85b11921f0a10cc03304314736251907a9117229444551cb89463bda8e4c2a31fc1471e39786b0a38b19f430b47a98f52228435851c38dba059c19651c1886641e28dfc0ed1cf546f6009800d010146ee34d872505e546e629a8113028546de36e81670ac946d60fd81db0b7e1f64464886c8f7b223c3de51b38de61be43c051b180760fda8d7c15b0d8e05dc8d6c6ef02a31f2443b88b082971c642bd408782a2003c0a54085810e002c04245cb8b62172a8d4c3e5235146ae8ac8148a353191c0528478a34f1c8c1c251a58bba19dc3478780a2b3046408b81f08fc346943f04759836a06ec05c81f1022e45623abc7570ed21d628acc0c5003e06d40dd9158906b46440f844cb8b6e132a3d1c7a31069469645a887e908b226442251a187c246823f5c8b50fd522062f784028f4f1e9c440519f87c2467a3f1c8b70fc5468e1f0844f07ed46862a483f8a33f110c1fb519d8fc622dc3f6519b8f1a1baa8ccc8b50fc1465e3ff87ef914a1fba8cac8730f7322643dc5193841202ec0e2519182c2059400f518f82c6057c00f518d8b66037c06e801f0a3215ec2bc864308f1462e38c818d0af5462608d82f0a30f01cc03c801ea30b46148c38353067628ea8c3d18519620ce452d5185869a0cd41a58a44a3070a2c1408ff0a3030e5c663517fa09e14b4839517d8d0219fc841517b823645e634982f0a2ef077c0f281c8a0cb45dc828848b20c945de24784a120911dbe3b7876d07c60f94267502ba056419c2519048a05712442459054a033128c8435013a03240ac80982ff20e140ae18282f72055406680c903b05f642a28bac1e103ce07228b9c429086e3a728b8c31d06c945be845843508663a228b6c5d305ce08e28b5c7710ed209ac1c4516991a224b446c82bf12052346468890b0576236a8b3c11b003e176c1795165857a458e169898aa2c319fc34090baa2bb347c8ae915f9a5a13b44e5515d89ca13a426989ce91c70d2c1a688e29a3f139c27584d71a3d234615e82d311a1456e02c915980ba07c28abc2bd05a6266a8aac03b07f1454e8a98f3d094245028a9c4a3093e3ce28a8c20707a9) (ReplayFast.packedGroup 6 0x5329a6c20d26971e6c2e553498bae1af299cc26b26714d1e0198220a68b217443853438faa20929a0d23b0d794cfe3cd92d8a67b07842e5533b90b621b42e1533985ca007a99bc79b25614cd60c38189230d4c0e0c09302a66701940bb5331830e062400f5303873e4c0a997c15902ed4cb6111832ea6572194424532983164972993c187028a071a992c5c326474ab40bc53218ed61dcc3aa531f8f361c6c3aa531d8f36172298dc25124394c6636a8780a62f118c98ac66f09654c4e38f83870d2f1a5c3c05311807a0882987c64504f54c363918388a61706041c981ae8f731ee443985bca613167c983c7890b814c160a591d724cd4c0e3888376a60318f413a52ff840e1e5c2e152fd8e764bee446881ea5f3081403492238b864ab40bb521b8f26486c91152f7865e28e297ac03b07e94bce38984630ae54bc603c80bd020d4bbe1ea922502ed4bb68c7832ea5d701f408352e981b212d2973c4d10b894b96392857e82fb05f40d652b9817a02dc00f4ca18cd64ae2641c00f05e1302e6508c83057a302a966c64f0f0e169c0c1870f08c61cec9668572a5c71f443e38172a5c3065c2be48c58e761f5e3eb88c4a5bf486c2e052dd8bf608d296dc15b02ed4b6610585caa5af06342be52d58cd612ca969c60508414b460f38104a59f1c3c2b952cd9036230a965c74d0aa54b260cb87250af94b1e20384c8a58b101c26692c38ef2159a960c1fb0b814afe41288750b854af62da851123154aee8f385c0a573034c25952b78136032a95ac1af24021702950c7190af94a3633583fd096949ce10685c8a4c700cc10f524ba3fe1f12924c4ff247b08342e552258f92209290dc73b241f223443747dd90621f72901c7df10d947d6028805303e147b600487dca3d7076c43d51db8bd24a828ecc4070acd47563878896a36b1e242cf92b2a31b049c34e82f2a2a3223439f4a458152041a3acc0370eb1233606d918c91970f9493948c9a49208d2463c3d1241d22f62d491b4917710c493148b783f6480a2dfc78f0b7d22d68f691ea915b0b0494645718b5615c2452c49124792286013924a868b0d14522489985a2486a1e3c3c724491ff631a87fc912f16ac8fa488187b6220243bc02d23a921ae36791da90d31e648ec426584260992134c21304d1099e109826688db0f7423645c18b5217021ffc3db07fd10161ed840486370f2c18d422b842208aa113c211044d08a61088228862f0f2c18b437387920dca155c3cd0555098e109826285c708541714829878e45421eac3c707a910061ed840088070f6c201456f8b5615ba2b9c5ab0ae512ce2d784b28fb720a43ed48279052209a406c82910191f2e41487ca83b721dc0ed47d590ee1f52427c877109d206e43b88688f9321dc3e447fb90361fea3dbc81b0f6d00264358008911f226444b484d9132213241fc899107d21664568858900722b4401485d915a217241ec8ad1079223645e88ba90cb22f44324857917a215a421c8bd1085204e45e88128fbf23243ef47ab91921eaa431c8c910c5216e464885a908f2324423481191922042403c8c9100d21f644788a0901f223c4074841914a210240cc8a510311fe645287f88ce322dc33847f7916e1fda2e7c8b50b9d1e8645a87a090a722d4429476791961d9a43dc8cd0ecd1f7e46387668ce3223433845cf90f6173a3eec87d0b9d076e3ee81da8fb71f7c0ed47d98fb6076a3d5c7d903b500263d580088f4b1e9400447a18f4200223e7c1fb0b52170443788bd0f9e06040d688bb0e221ce443688c910220c041ba437187920dc21bac3c906e90dde1e483768aaf16b42ab45558b5a15522acc5ad0ab112d62d784b48a1f0f7c28752b38b5216fa2ddc5a90b7516f62d485bca53316cc94c528f840e4a3a10cc24f0431052e2d9814aa4df1dd4937515587c24552938c3e124e1499e1e79266a447081491152398c6a48e2903c3e5240d48261f29208a42b1a7490a51f187ca47c2958c20b0b91478e1e491e2a3f70f948fd51df87c2477a8d8c3e12361145e2d98516a34f0f3c8d344cf8b6e133a1fbc3e107ed15de2d9857687eb0f841fa43f987c20fe21f9c3e107e511f61f2847c88ef0f9423b447587ca11d2264c5b70991131e2db84c6899b16dc266432b87a20caa197c3d1065d0cc61e883308a430f9c290438b879e0e2a1c2c3cf07090e0e1e783828a530f9c294452387ce148a210c3e3084115a62da85688acf16d42b345658b6a1592194c3d106510cb61e8832c88470f8c211441f87c6107a20dc3e3083510761f1841c88f30f9423c447b87ca11ea293c3e70a4d15862da85608ac716d42b1457f8b6615fa2bdc5b30af515e62d985788afb16cc2be45c78b62171a2e2c5b10b894a561f19294a36f16d48db51c387a2470a8d1c03b2345468601f91a0a55f05cc956c8710f8f22b43e352ab823a053a954c02d07dd4a9e2e986ba90bf21dc42f4809915a2022952c18b03854a8e118800b043d4a8635783ef1062228a94fc11116b54a763df88a2a537180c2fd8702a53306540a5529780aa018422d529580c218142115293a40227f21f7c3d907dd4a462ea801704694a3e2d487970b7d45ae0c9916aa51b0b0c16289c2a51714ac2929286a5131e5c2cc813513fa48049425287a50e14d42988f7ea50f3e7429e90da8a4b0f9c292528583f2)) (q (ReplayFast.packedGroup 6 0xbdca2f4219a80e35cc10c80ed053a3642a03c24f280d086610c8d7301da50bc6c8546d8ba2196aa35c5d70cb551a60ad93bf28cf05440b9546585a60afc611540d8c7647ea5a3d40d168d4a7e29e929e97ff2ffc63a54638dca302aa30c0ed00d5517e1e7836f08b631aaa2bc5d70d755156348811d0a8e4992a29c00b002a0532a26c04902da01b2902c3cf07a20bbc17685d322bb005411c4e27879e0f4470894331ba1388604c827a9c37378c21491c49103191c052827a8f7f17bc1ed87a30b9e220431a8633095a11e471041438f7e050a6bbc24d2815357e126921c90ab174423c456b9b6e1dc41e8877b22ba01041fb920528aa113c2b5940b0e120d146f5456b9b6e48146af856b1aed1aae1e783d1286515ae8ae927100820fdc9029455089e1aaca2b856b1b5e012411d842507a238c471e85ef28be1784444944d0c3115aea2a844f28ae0124212852b079e0f442a194611b5e38c47158e270226517c41c8855110212b4a298e1b0ad6143c342868b05de375aa2fc02504760f443db806d02da0d946f554578ee21dec12687089abf36dca2e8e128d5749c402083f7084a14aca2e91a10a8a384c0f187710b9207a43bb857b0ef61c0411d83d11c6238f47158e270bde1a1ca2685e10c32221443e86ab0b36163c6af5455a8ba0f44a2a823308b95156a2e83d108ba09543128a391bcd48168ae8041240a0fdaa26c36528a948162288e22a2bb49c426881ef0efe5174266877103c6513401a803b07e248142e5915ca89b1344a2e83d107ee5134a2f945328ae51863bb81e90a8615eaa2fce2b0902386aa2ec3d128b718140308238a8af515ca2cc2510465515e268877103c6172ca26877b0e021174a03807d04a62774a2acdeb1c7a1b94718545387a2514623a8477289f17440098238a89b1dfc0f783d1099a10242058238a89718ec8f85449889e477aa23c0130189511625b91a887ff17bc1ff544380ae1082a20c0490011202e40587c902e550fe1e783d105eb049c34e82f4a87b18ec32d543b806a0fdaa1cc88b0cad50861e7942097772f5c19f8bbaa6030f3c980543786820cfc0a0929d0d5d50d664082bb181150ce34982eea86350bca13c3cf03c607a414d9426a85f0a74918542d872631caa15c019029950a634886bca84f07141df542583860684a11cac315820e545685421813209ca202c4310bde0124202541f885217bc929541d8bf210825ffcbff057a322aa0dc547283304740a6541798ba28bc19f8c74a82b0f3c1e882ed001e087aa09c03508a60fdaa08c03507f1503e3a683c0a81b503419e8343145950364fd833f1695502e1e88362a8131dc43bd8700a80f0f4402a8230a80b0e941e3540387921c443ef46cb8d9631d41ca8c6a8d970e6c1d28cc482bb0e540ae86cb05be0cd418c83c72803201c40e53ff8a3a15a234bc69b0d2d4ff6388873aa7f70d343529070a7f31b1c37353f789fa1db42e553f5a4fa1bc298ac0d926294fce2518f7ea7e31b1c0ad8558a7df065c392857aa7db1e6435c8704a6e31e249b853eb8f3a1c129f4c20100d213cc99253e781b6037400f53e58f3a4ac2055c0ab02fe06ba9f1c3b924b94f8636d8330a7bf1e242c285c0a7bb160c23184d522114f6e3ce85030b950c6e365815d06354f660ad86c70aad23162d388c4a41f483c39f48c5873e23129ebc87110e622ac44793d58dde1d94341480d8b864f244068878a7a746442b351e5813247929e8c09901954f3e2c9858d1aa14f3627884db16094f2e26f8afaa77b0d1c9de53c9868e0564364831aa78f06940d38ecc972718345c953c582ce15a29e1c70f25bd4f061008176a77f1b1c37553bd82b24eca88bd245114a432c2519116a77742c433e90ae8243049409081f0a773166c2ce8583162d4ede2678500a2a7454c86e53b58b3616742ca8b0ea7671e3c911c20124454ec6005801301954eb60ff93aca75f082c2e353ad874a1e2c1a583d4a7570f3c0c581f0a753062c1c453a780d24cba6a1c4d71a854e769ce8d6293bb27746b189df09c235124eec9dd09ee138c6a149dd93ba137c4e953a5837a45629d1c813103d4e8631e8276a6530eec994539f89d64e7626a8d44a7334e644ee84eb13bd4e6e0c59266a73313b42778d62a72f499c9cac6930d794e4e105925aa723108426747d98a221592075c181079207dc07581a901d203b43ec87c702dd03ae3e887cd0f8e1eac075816ea71f011c115538d83aa05ba9c5c13303ea06b29c4c1fb09d64c229c3c70f0e754e163e4880aa707204c3e252e3a5c606ca58dc59b0b4e2c6a8ddc2f323761a742bd5381806202029bfc15f06514df64268872a6f7061c0a281c4a6f30b7c8f1537785be0dd29bac11b05d94dce0b38566a6e34acc9078738a5bf1e2496f536f87ce0f942bc535d89e64d729b6c01502913eae354813d1f55492e92581a8a6d71f6c4285369918e17729b3c19103e14d963eb81ae918b060438888c5035d030e01b80c28f9f167c3e75363879220443d5837502a60b7419653618a2246da9afc0090fe105f6098817ca6bb0ce497c535b80ca088c304825e80eb072c8ba81c9020a00c403a9330a6b31c8c1368388a6270f3c9895357806247d400f5355a1663dbc29e908aa6a7079c085470b841a1e6c385532383f604d499189fca6a306340e4534f8236) (q (ReplayFast.packedGroup 6 0x166c375927d256536fe03092d29b6b49f43754db3a79a4f2c57a4db1849247126d6c1dd25a136a602782289b4f17e420f47bb90a61eea6d2c7190aed368e31e82950cc1368631e865e9b3f18ec23c4d978c8e11ea6cac5ef086201242014d938be24e3a6c6c5ef086218626c5c7e30f49362605180a50711361e36e93c49b0b106c211805708bd36061dd93929aef09ac0c983829aeb08a416c8d6b8ff21f92633c01901952fe63c883d512231a1437548a38f56207244fd35f24711f7615f82288d5b0e545d74685904e22ca112c4490c4d050e6c9943f043208441e783d11ade1aac6b582ed05de505400c86850bae09ec0a18d751b6a368c7148dcd07b248dc29986331c060a8c1128df304b2096c6c287dd1c8108961818dac82870f3c1e882ed05de175c00c827b0d0a043c6b586ab1ade364c10c88a31aee050c91b8d910d5a36220a1cd6f0d5635ac1e883cf05de175c176801904f6228c6bb8685021e192c6c9943f0eee1dc43a882251b7a370c0a18dba844b0c1c10c8633044a1cbc6fa86ad854614f4016830707a22fe4a1b8bfc844b086410883d1181a32146338911044a0d042e7889f0d5935de32582190eee1dc46c38da5246e1d446d483051acd228e1e783d105da0bbc2eb801904f650546b5864b0d5635bc10c87770ee2228c6c38da71b4a48dc12d87511b5236c439782a30cfa315a451c3cf07a20bb417785d7003209ec342810f282a35ac32586ab1b2650fc10c87770ee2228c6c88dbd246e1d446bb8df49acf1cbc1518c0c9147192c10c87770ee214f46b392370ea2228c6fc8dc31aef0a8c184872f1819359e1ec8219042236346c4825904b618cc6b387dd1b3d228e29e83d90c96086410887770ee21d440a18ddd1b76096412d86331ae237fc3eec8a10be21f720a1c53d005a0f3c184872f1aee31cc64288a30726050a6b5c6ab1b1635bc6ca8d971b66368429e8d811be20c1c6b54db7851e50826b5c219079e0f4417785d71ad648dc6e58db71c0136061ec8219079e0f4417794150bae08ec12c825b1ad6360471f8dc11b95365e1ec8d6f287e08646f7942f1b2e36242988dbf1b1a505411d825904b6359c6cf8dc1808e22842f882a3105646641144dbfa862361c1838def1b1208646c78db7854636b61e98bfc9b27364c2f485e51b2b3644a178e0e9b270f3c1e88d750bce50cc6c5cda3285e390a6bdc00f003203126bbc5350d0e471a6bac2dd1c4d35be1e783d126e90b5e15182d69ad70f3c7104979896e112c28148d78bde19ec216861691ab01ac469d2610c2d15ae2b58027004636422b5cd730056359a233c2b1058e30aa232c5ef0c2d09d615f82d3143d08666db83d128b20862125c02707de484c03542198ad636dc10c8d6f049a37aa10cc3d125465174a038e31043235d413a9205049635b446984651ace0a64147846691a70a4414d84679ad6517c6b8446589463602125c275240a5174a038e31043235d40f781e30496374c2338e190cfa11940818d9301da1efa232c299051e11923dfc3cf07a226a44da82df135d119e148829b08cb36fca2f8df6849709d4902823b28ba501c71882191aea25e46bb81ef03c60f442f7846508ce040c6c5824b01da235446b833511a5119e13e83cf053a0a641478ddb1b9e36e433e83d30c66185c6408ccb11060e6ca1c4465843235dca038e31047609d44bc821504960a7414c828f1b5a0854013945d1aea08ec6bd83ef0a5601241ec94710dc2507c43f84650d7e1dc43bb875488cb17bc3d18403095a0f442e986850bae08e42e791fb002611943df8dc08497009ca2e8d751af60fbc12584669af717bc1e8882d0f4e35ea233c3d10a5651bc02485ef004e0f641e8941f117621fc0b687a31b0e100c0a684ad021e006400a87a10472119c2e884791b2936b61998dec849717bca2e8d7507a2092c6bdd46f24a5092e0248027110e1ed4a30421984ea38c4a03945d1c0a35cc0248431049635bc10c9205110e37443da8d7b1b22008ca304d7b85320a3c6fa945f1b7935be1e892a292f30f440058217046109d67188d77280e51746bd823b049a09d46f08e051ae601242188219110e1ed41108021007a01b40b68daa8433517470294071ae610c42f7824d1bc208ec6bb86190c2e1b9433e82191c1d09d6a2e94071aea37946bd824d04ea25e41104d69868e0d645db4979804e5174a038d751af6093411d803d007225e46b480ed1b0e51346c94d6980d601c4024816d1b5925e66f18d8d0092518213ad4071ade0884a0382751ad607bc0f1803d007235a46b38103240a0a046b682f912f22e5415d8bae9bdb1dc41e8877b0e0628e26bac429086e35d26f2c7b7111251746bd823b049a513c70d865f0c7637b42438de4a89f1edc444944ea8e30f4451c544f87a2513ca37c6e11471513e6bd823b07a2494c2f58239281f002c1104e1b9be2378c2f78e1a9c2f17443304d7b87a208c4005821c84eb0f3c1e88275289e09ca6bbd46f1c1a179c71f8d771af637246f7c291260135eea378e0d0bce38fc2f48e4128ba385ca038d7b08560f3c6f792051bb2517c6ff829b281d51bea03945d07a2177c2f185e11c0a383c6b9843125460866a03945d049a378410c946f260236f40f781e3285e08847138d91020600f4140897905f236aaa37c29b052237d46de8e2728bf) (ReplayFast.packedGroup 6 0x1baa8f5c6c902b247aaa78d4f117a954a61039528aa5707fca94c4db257d549e3c795258402170aa91c0df2a4313ec085551f89aa54626b5c2291ad60b52a8ec4bd0ced500625e8061083d22be9e4940107a920fe41f88aeaa371e3ca7e551983fe4afa77dd05309463beaa8bc77f0efa0bc4177837b023e07c2a8aca15057a2842a89cbaf057a2e52a88c13316534abc2e14b2596520af41678b2496532ca415c8b9aaa1f07540d4550d840e4afaa72d4e5115d542e0f68102a3cf4a3c8f38828a57f1e5c95f8828aa134984035550797aa261415d8ba4973b2f2415e8b9caa0b2f5c5d3c2bd174d540e3729148a4071c4c90152e383ea4b8aa80d501057e0af44bd550197360b4c4bb54ff8eda1de438054fda4a6170aa7dcbaf06a62852a7ccbd9057a2ea2a7bc6c90ddd369e22680571b4d0b0e16382c316d553d6a7a897b059e259aa7ac2d105a62ca2a79d27d0b8553c615a8ba4a9df0e1c08f9186a9db1e3436494eb8d061bbca74c8ab1129539e43994e5911e1a0aa70d4e129ca0d341a58a78a9cb302ca71c359146d538668c8c8106a62962a6fcd1b1a321a9464054dd874a2fdaa6dd4d71a31536660589a10c1a01f463a54d785920acc61646ad8d5a2f1ea6b83a5071e2f1aa6bcbbd07362f6250ccbd718160d2c50c4f039e06122477f54cba9964242a6ac099018d53265d994c91785534e54c82bd153d5346754848b1ca9533e0ee81e70205446e876911b09163d12109c2a3042646749e654cd823e0bc2356cbb50d5a2eb2a65cf0d0916427aa64c38f17a9531e0138437298b011c9e687fd00d5530e10481c2a97b12e48fd4b2da97a0b245b783af16952c9e5968b27074a2ca2a60c057083d52fe344811105c552f6a5e83af07523202a5ecca30742346aa59d4b317ed52ee10481029c5f044471754b9859a2f52a59cbb3074a2f523eec047105620cc41691990f6e1e9c3ee4d898eea362413b83849fd33fa4144827f20013fa685382831fd123360f388cc8d6314d4358532584024c92a58c63f08f5231e2ed88c6a94b1b54a584db18bbe36c29e1c58527854e9e0fe93a69f5716947d552f989e64be23e7c39b0f9d52462fa9130a79f07eca4848d78bbe235a98bc587279d4bce06c9316830b0614979528d89ba4a322dfc5a90b7d0a1614294b29f4f058c7d34d938486364a9ffc6d527fd4d461059350a61307ec98448a187b22282414c7971051462e01994a48b6716cc8c554b783ba079c08454b5878a062c1c552b780764adaa59c08b0c66099aa58c5db2322007c2078566a95f45640a74075841201d2a56c6dd26e552ae2fa85f70f0152a63648318a94f17049be84b4a7131444a51520f8f26193c9079388a94b097410e54a3831a15eaa50c5d50c4d527e02f841c885f527c21a842f2181527e74e84271d2552760f281df0389526e31f847ca26318dc2ee50c38bfa107a85fc05b03e113a627284e909ce276a7d3c22d065d3a7e74f80f101de394274fceab01da3cb274dc20901ba07c2748c5370a7a3e9a746ce8d1d22430c2188e9e9d233a3474d8e91085a3a52746d0bf1d19440e12c8084a17f430c85f8e9e9d1b3a6c74650bfa18610e485f4e9f9d3e4352861c435218543de87b8429084e44c287bd103086643da87ac5f10451430e21b842b21e93a7e21c842f21853a6e74f8eaf08523a6a74fc433084e3a7aa4cc25d24c5525e34b82f28b6f16dc06f81f0a92b07fc0b9549387c618148fe54918b0e4acaa47c1f9040607fc4a1548d8b323e7aa44d489291631e40998a52a91704f409a8a2ca91327b4561813b15d1521e1c7839315992b261c783931591521633985dc81a7034c271866b0969520e3b687750e9d4d9e3cc8700a67716cc9b3530b83f606b294ec1f9261538ee3c793be9c5f1a241704e1f8f1e080499d93d89b3b36747178e1f285e38ea70fd29d091a387aa40c6910a5151fe34986ba9ba7374c585547da77e216c453547b849a087aa3cc25901052dee26b8b7aa89b0094a2654778236053aa31c30728c551d61279262a8e70e3c5255471849a48ca5adc02d07de20ac086811105c24f245ad546f8d720f123fed1990f5919862eb86608427084c13f82a30ff90a5e31e829728c3026413b48398f6e20e26f6cd7b248536766f68d9ca8bf0bc41c5544f86964f160b99225a44a0f526f6d3c51bda513aa2cc23b2465513e71d84a51c5d50e63538d54a86f0a8c6ba54318032053aa0fc0190291505608d8148a80f332c15f8c18a79b17c4023824304514dae9b584b2a79718f432e53c59c5e123c70f53938d264b4e08d82f2a5a30a449884da38e9a368a951c25924c54a762d985b72411100e02785f308051ac634386b12371494e93e86eea42b056c1008789105f4abc95947a98f5220ba909c451287548162e982f0a38f0a6c110519f9a06355415e8c489c871a4c1794e418082467a06bc4eb14d1035606a80d70f4138fe97d87369c6337c4714d42f0389389e19883648d634a743584e1b865e0bba70cc3bd0ea9380e97d87389c030a8c1144885823a14a243ec87d110937e608d92429bef0f9c90a4df38536086a3eec6170fba01aa6f8c29b262137b62d985b71bd718ec23a4de580ae10726f1c7890e7d37762ac84310ddd374e58785851611373e3928197071137361d5839f148d370e14f80c89b83)))) (q (q (ReplayFast.packedGroup 6 0x1bb2b1ec6c70ddd58ee2898560ac73177428991b6ac4358846175637801608e2b19c7892c6558d61d796318b361a943c796309b6b1e3c35385951b69571e10383a32b8d58ce2cd85baac6316ecb17c87110de22ac44686eb2c5b1d8492c562b8696302ab14c4a51e2534a669b8d290d4e3232879d12321a210a48795627830a4cac9795625827604d455556238fae06b2b10cc2d0d46308ab0ed61d188e587e3548c0aac3b1a943518c02ac371354a53561987520d641e3561791562234af9551986b25462af9c6a52be558262d083eb02761aa4b0481729957202418c4bab874a479a0bbc7890402170c43c882710e21f1c0bb8cab02b24eb45d55615a8c2584e13b809d020558463c293ad074a1a948a854fb8dca448a82cd06d20b210a48254a13a9f60d641a68a12a1ef43dc875842d218936d66da85baac1f01f422f560d8f0a166c10093710ec23702b05d18d0aa158262a088570f894aee3cb81ff0b364aec9d656078f1e1a942cd86eb0ec21cd2b02d4670dd5195605981330ca94d8e38893628cab19542d381b10fae1cfaa7ac13329e9580e3c785c2862f201c18b47b980320054072437390e221b4404831790220c5c151837281e71ee40795601a55e16f2ae9c13306a61e3cae98b28abff059c198530982660ec4984859f10e221bc3e391ff02e2075498554f5876253d2afec4f129d957eeafe95fb159d57f60998135192957ee09d8b0cabf3056c07555f7826604d45d854c5a98a2ca2afac2010b8621bc8ff813316524c940ea80ed03514a0694085c090730124202883900d554ee4d789b502b254eaaf9c7370ec21baaaf8c1f52bdd53b630694eca9d31a0ca7486f0abdf04cc0b955bd89e256f2af6c1590f1a4ef49e086810f9222c4a7b55eb89e2576aaf4c1dd0af50b1e52c82c712a1579e0ac95a4abcb04cc2729324abc708242db55e182762ecaaefc59f0756479aaeec4df2bb70804ad5550185825402addc4631e4956b6ad695baabb30feca5655d789e22e72aead0f721b1574e0ea88b6aba3079419855cf82b252a23d7c06b0f4b1ebc3d255cd8c1a081cad555cb87425432ae3c59d2b8d57263cb95c7a57620a2ae2c78f1019570e0ac924b8266492aae0c88d11512036100880cab7f1e4c2e154eb8f2616ea925c1f5249605ca926c78d29d545ce9269172ab5b0acc16495af2b5a30a250acb9d17bd284650a8a11057a285aadec60d2b5556e6adc95bb85660b2450f55b994b20abc51355b78092542423255b5a2b205a226ec4dd19e932ae911815302b2056c2b38caaab5b080433295ad2b5556ce27e923cab631b241a386eeab5f0b2415995590c1a30b2ad6c4f12abd56ae3c994e70b8556a675b867d1d71569ea5684070ced56963cb9222a44b07fc09983a3244a05d29fbc20d27ed568e09181f0a2a3454440f55a18f2613c4911559f8f26488aacec4fd0b9540ae8158efd1dde122477955978e661cbc84054d1ab2e5342acdc3a323cd566615e8ba2ab2f12247525595a1e610ac868559397460af45e95591832e063c293558f8f1e05dc0a886eaab1b2e9415d8bd4ab17059c19755898f8e05d2ac3c4f11305541e1609506ab0b08142e19195a32a03ca6d4c5f31b51541ea809506ab07077c2b35581871a0e1a88cd1191e86122c874437b82460deaabfc1f907560f1aabdd1451e76128c86f5531820654c4083536583064d949c354f19d72438421590fc964b0ab45924b2b841a1db42e44b2596562c94a7841cfa97206c60d881cf036552e635287870fa21f5445588c324b21cfc3b094b896572c9459541d1aaf612d20bcc6f111621f240bac17903a205d29fad3f50b8555f60ea81acaaf70fec2b35579824e1532a7ac59f261248040d954b98cfa1ba2161c2c329ea2caca5c89848f9f1e243e744e1992226a42708c9caaef159494a5575831e461aab9c79125dd55c6ab88c0b18c60d1c51b5571aae20d4c19d8a42aae3330419c8a78aadb55b4ab8952aaadb0b24159956caae355bc157834d18a955be52c83531a3155b6a6b8a1f06a62ff28bed17d20de19f4836556b86962d52ab4cb7d09aa2e2aab3ca0b16d60cfc5ac556594e20ff453452ef83fe4bbaab1c09b018d55865a68a0102662a1aaacd5592abf0b241598c1eaabb34d46768d2d15f6167c8f342ad855a0b2415982c51669556e68984d519ed556661a82af19d9555e0cb838a855b0ab45b582af168155560308234aaa733dc26d8d128583554c16042c3aaa60b0a8d6c6c9235a4e9aaa9c2b305960b244c655518be24f343f08616915f1e440ff88aeaa9f274426a89daaa9b07fcaa5c3d50d0a1bbaaa4ccff2a1a353aaa3cc812a1a3272aa2ca5923ce29d2aa1d1152292122487155418d4e04ec7d254398d4a50e28b9ceb722e63a4a1bdc37b05e53eae64e8b191a9e3eac6b2553f9a260abc628552b99020abc604535d9902322c64e8a372a563242233c20108cd22b60ac935c88cf1b240ac878f2a7d0b0623389c3055e2662156c2c1055a30aa161c2c3115a25caa9fc5c310e254f63e38809115654f2a62c025298954f6a54817306021baaa9bc7ad00d53e5ea9b8f96aa770b7ca545539a24619f48924faf9f063a447d755378d0219fc7d64f979f3219f47cb553584121404085553382761a9c1885531841a1402a97c76d0ef21c22a96c7850d4a) (q (ReplayFast.packedGroup 6 0x59145ce83f30b2a0fac82846adacc604ecac9820102fe13ac3c985c310f2209c437888d10e221643e3886d2a0208243ba94f90b2e1aa49d6853f11f2142c41a833306725a0c44f817100ca27f41c686ad27521904b0a49fd8b2e193c6f1489fa9f208042d4877903b20754a20966b178e4d8a41ad6630276564ca7c8597040213ac3c985c310e22164354853f0a161de4417921502a61594b36417fab2605fca8994d30f262c9442f8779106a1ae4b2f95d72a225a0c1b093ec906b534c09982010f265404332877929f20f142cf83b1256659bc438886d10de0ccc1a583390f8e1fcc8ff8b9b2d064c2c0eb818303022f44b358dcf27ea09840ef932d055505fea69959304021e4ca8086650ef2598c09a859913fa21c4436886f0f8e1fcc42391ff106a0ccc5dd9513010e0d2c19c922926462e6c47a88f72d063d6498581b102fa075c0ea817f015205c40328023020e040c26881ed01be0cbc5e5822325d24c541558049113d3d6610085990f2627f443791ff026a20d41999513245259ac19c9683069623e45cd886d108e21c442c885f0eea0bdc182853f0a165104a7b8bcb0cea19cc2ee86b305ce3d62a7bc3cd0f26137c06c9315117a11840bd818329ed510659287791f4e217c3bf87750efa1db40a9815b065a0cbcb3682e724da59146c385dd0ce6430a9fac2010eea4c2c0d881d502f602a40b8838900ca1904b09532383be077441a83330f2627f443791ff10da211c3f988710f8e166409a82010efe1dd43be876d0cca1de41a58339173623e447a88f72d060cb4197822324da48a4b3582e70bba19cc3208bcb24ba137c06c92e9262a0e34155930b036205f4049923903aa1fc40b88023288148a60c0839924512eeea699663026a53e4a8983b1078a23ce0438f6e906b1e4c4fe886f23fe21c442c8599026a0804592885f2a021dfc3ba877d0eda1de499192af2cde01940ea815902b60e340d596832cda02a41b091c32b16533c083964524da50046c3850b0d3a591c29f86410d420e24479839f2cd5074633287791ad220d406781ed03a120d63bf877d020602ec0dc80b5106920be100813b0b2e20ba42fd5010eda2eec2e985d70cee56cca828a132a0a564c10084eb2c0621bc446887111562eecafb885f24fe53e46c49512a4ff1dd43b686b70e9d3626327960690bf5414ac996852d060804592885f09d6580c43888ab2a0208243c68bbb0ba6175c33b80df0bb61dfc3bc96632c8259b40b385b70312061c8c3810b097a159a42fd50514265414b42968329a608043c695011776174c2eb867701be1dd4a8996752cc649fc353885f071a0e649fa966d2cd6101c27d82e71b121322b33c4070ac14e1609982df02e64e14a544bbb8eda5414b338bbb2d065a14ac992b12a265414b338bbb2d06534cb4094f92bee07d436481590f1a04cca4196878d425812b40d6852b2654043b6866524925a045ce568589d6119ca895683972e0af45db56818c9e139ca76567f8b3e59bab3bc6370cb9599e3b696672562564c10095050f1a13ac2e1887111561dd43b68a132cfe59dcb368e3b0d4259e6afb874eacef08043c685c310da211c33296772cf2520c1c686a1295a54649fa83fb080e2e6c9748bcaacff544ca82878d0d7653e435293bf0dda59b433e96772291599e3b6950124e65414b3396752b2559de332864b0c6e59dab3ad4d303ea1e343bc8a132a2604ccb3a86a128d259b40b393f52b4e159431f86370a86151cb3ecfa31f1e12247bf53f58f1a2e74aeb860d27e959ee93e86ecacf31dd43b686650eaa49bc3259677ab4e56f45ce56758f1a534c0fa8a132a2658bca7c81332cc20e34b39c59d2cdd569e0b395a6acc31dd43b69660ac5f0ec4b175671a31a46dab37c1f5256621c443787c723fe55f6abe8172ac5f167c352962f2565569e93b95a6accf1dd4b3395052cc659b442fc78d1426544c09d86a7277e51a445881ff03ea217ca6993d90a161434a518bd0acdb2e8415e8bceacd72ef415e8b98accf599cac98b2b2a0159a62fa8626accf059ca82966309d6599c8e182dd2cd1497e3c986a30b2e597437687610cfa1cd2479c76d0efe1df43ba926d11e60af447c925f17b123ce3b6877f0efa1dd493688f324be2ea2b34c2010f26170c43888031426544c187c13b0d4e0c3ab33cb252cc65414a89813b0d4e599a54cc2bd1531599ea89833304021e4c3bc85c310e2200c18782dd2ccb09341985663973e0af45e656618ea257de31b865ea4ff0804afb92af0b3227f40ea927ea90b19d4a42565f8eda1de43128700acbb1e1435186eaacb711842be8bf0a55b4ab40b856599efe3e1c2158e609ecf0d2c9e24f659ece19f47b2565787622a7ab2acfa30cfa3e82b29c67d21c105460a894949dab04f40568ed4aca341ec8e5d1cb209d4f160ff93c4ac9f04ec3539604ac9b02b477b564b82664fcaa88c15904020ce4a8853c582660e8c9e254f78afe2f426b4c3e707c615825ddcd6917755316221810a901b0564af6880d298a53dab24c167066246dcb23c3e70d3a1772961c1df258559163b687792c871894384535b901a4ef49ad94f6ab031a442b252af840204d495789fca51307741048aa5251216645e191e705ce5602b20c15b1c3e4efc29a8b28ac7f108c22d53f39f464fcc76646f18afe2fc2376c6f10eba) (ReplayFast.packedGroup 6 0x22acb208bfd184a165410086a70276580499285410a7e07641f6850b1072361ca5384071841203660886531019495604882c9056630b46148bfd0f1a0eb40999672901b13acade880c8ca30244a6b809105660b243b6950124aa30bc3289677249259a4ad79144a4ab024415982c9185230bcab682b3059213acb1a8bfc927335a449c525382b61b1c1a9964ea307088c1b2825e9fcb1b1c0ad94670ddd3d6609996549b0b1a8c9cb4bbb83ea3d625d6c6c122912e96306907891ff23fc144827f1fc923fe7ee8283208523f68c1925491f71a8434986ed06660caa45bc59d116d2036100960310e222ac3c9880c90970804b018871105f200c1a995328de304d49414555868e27f2286c12b272d115e0ac86c92a790ff62cc966e8273580c3639252826f361422b412f8f1220ba048c137174a2eb43b68a17012204bc5ef8bbb0272143447f86750ce6177435a83fd17a910f61b0870487fb2ecc272834b0f2e07fc2e18879104e4eb4a868bf7071a598209ccbd50eda04e49398bf282732f9c06c85af03fe2f7c1e686650ef216e426d87970272170c5f7886d108e4ba41fd8567295a15840a981ed177214443d5833f17e256940c180652a6a2a92097c091026e23fc5d68bbb164a5914b2f83330d6a1ae4a5994850eda49245f98be717aa1354a864091826e285c5d287750eda2fac5dd8bd501222f7c097843d07fa1436ad98bf287fb2ee419f815917d607fc3cb84e507f910f65dc833f02b22fac5ef8be7176603642d781ff079a04ec0b987c3108e1eac0bd84d325e6596c98a43fdabc22ca2097c137142e2fac5dd809117aa2c945d6876d025e2fcc106959d026e2eb45f58091164a0d8410688fb17de2f7c5ea81ff174a19945f3850d00ca134c1fe815b25d2212c3e3883d10ba05c421e85330aa9143609b8bad17d602445928361041a23ec5f78bdf17ce0ff45d280d90ef23e9c861815b17aa07fc1e687750cca23f42fa80cd0a1a134c974450d8b5a212c428885d0fb615540bd850b0a1a1bc247ec13717d602445ea88fd06962eca47ecbdf1cee417421b83f3208d23ee3b68779295a562c2e585fd280104be1b08beb142e2f7c0ff88ff174a1db433287790f2e04bc5f787050e1217d409c8be70ce617743598bb317ee0d2c5d5413989b60ff49be85c2825f0d845f588ff0efe1dd43be876d0ef2562c8e1926d025e19cc06f85dd2c8e1a4c6c38bb30e0650041a582572512042a097c77906c23e9c86194ac812304dc5ea81ff164a08ec5d2876d0cca1094924807d17e61e5c0978bb902b20cfc9578091154a2f9c1049522825f2eb45928361164a59145d6409181ce23f447d84d50b52170c594922310da04bc09c8090aafb17d4315537da6fa4ba2a8ac1f907460f5287bd0f72ba95446413839310512eae2cb8baaa9f30d34acd54f783f20eac1e386852cb953962e985d70ced4bbe0ff8791280a16841d28911103e49663b0888d24b12eb69778baca99304cc1d194c8a5df04dc3b6958d24e626126eec15b0d8e07fc3c883ab078e4bbc410885d11563772a64c1f529920f52a69c13503fe0eac2d283c72993208441287c70faa55f23ebc1ad0fae49629cbc1590d9258125d6c137142e04dc5fa8137175a2fca991d1cf27b12eb65d693231426534c09b87750eda23fcafb939724fe1d541c6951f290a2f9a9cbcbeb0b2a479c1c694c90ea2062c9cb54d3826e2f52a20c51b0b654fd626a92f2a6e7482c10e8033020d2eb6509813726e62f5254eca9d15360e4c5d64a9d87460e3c54e5373954a2ecc1d193638b3a479a991c13717e6284c991535b8d922442991c13726454cb6196832b02c608d2991cbd517ee2ecc5e3c3a5178d464e3c481332cfd41460f6810a9eb304cca334de383da04225e3c6a52c1924461ac93ad0d4a24424fec2012c0649f44fe4bbb826e261409b958c973b01940b749fd8f1e4d6a47bc5130ac923d60769308913f021c7b147f38f0a1fca09bc1372a29217e3c686a50c9e5394374483583ca052a3f9c1fb2c5d04dea80876d24e604da155c13507d63dfa0bbc5610a86116a09bc85f0eea1db415581370d7259e209bd513164a217c155813706665914a7c9593040213ac3c985c310f2209c43688470eda19943bc93ad067223e4b418fa702ee19d433985dd0d6a193c38186092bb505de5cd8b9d0ef22f2c86180d9251a4dccb364137aa2659dca7c82ab2b26080427587930b8621e4413885f0eda19943bc93ad11f204dc0bb86750ce6177435a864f2bb605fe304870082ef2e745cd9593040205fc27587930b8621b442395010cca1de45e580d925d24a341fd966d0ace52b40f6817700ca54d209bc8f711ea23e45cd82ab2b26080459284eb0f26170c43685a90476217ca8080e70cca109403e86252c8a597c1b095a90d6a5a0c0ac8b29025a04dc0489485179502461e6884701b24ba498a87ab009202443d742ab8556544a356c5d90ced0aaeb319593040205fc27587930b8621c43e3950102761ab441a834b06722e6cb4182ab02e2019491882212622533c8c942ab86662c943bc9593040205fc27587930b8621b43f98871107a217c33281d902a6056c0b5832d065e59b4111964505562e741309329231a361c1fd83eb087920d6b31813b2b26080459284eb0f26170c43887c710be05cc0ac968306c2))) (q (ReplayFast.packedGroup 6 0x2f43bf877d0ef20d94126968f231e0cc4b5bd5a325715ad684d908b2d67122485856b1959e32041d58ca2ad5f346c1d88aeead5b42bc84584371d09195632a8a5eab2b2ffcb3a96452b295aae320827aac8b59d4ab683b119e1565657c96450caa04ccb4d442f885e565475556318eda0744b1881070eea0a643aa56a9ab362bb2b53ceab21a210dc89156a582da3e52b51d0d1224a1224883563183a25a84b3481d12d2e037cb0984bd0ce619d43bc956f0eda1dd43aa81d12d2e037c25e84fd0ce619d426882990eda1dd43aa838d0e9e584c081821703e658c404381490d6e00742ee56a1842e0fdab09c209017e040aab7c33322e6085c5ff956f1ad2597400c80b706960524b09569fa572542ab4ec01905e52be657c8ceaad371e4cb375699aa7a33b4696878f2b8d5a5e3b69695a4e61402b49c5fd08355a468c6854caa17077ca85568f81ba058c031568d98160d2cb3cd67914f15a2e009800b045a463c031556f97fe55bcb358d32ac8b34d4676964514c15a26713825e9827329c15e8c12943b28ec15e8a1cad0b340415e8c46ad070bf480b56819a362bbc1cf8ccaacff41147ad8301201d23263bf877924fe232412f55adab5a2bc2b3cca5b057a28a2925c1f5249606a40ad91ff1a0e207c3c89514acc35984516567595622b9ab2eca4f057a2882af8c30d100a20043e4884f102233ccb2e815b2be159ce51689ed07622972b36c1f903fe27cc15e89e4acd70d641a69661946e0af450d4f8d9f1a3e642448f7cacbb2b6c8f18aeaac9729d4b258a56ab07041c3bc80df097a560c081565b95e6161c688564b857a28929e9d0f9227e10c475a53699f4e231a6b4ca3911ba3e9c9b448e39ad24f4a46ed64b11c6302c1ac88dcac972434497835311bd59163c594c8ac83177417492b895cb0e3c1d183a515c941460ef905099bf521c66f8adf076231ba32aca630caa29924f8c1ff03f2081c4f84d2b94ae07d45764af994be34bc6448af91a561e44b1ac15b278958c68b99613257e297c644964b15f15866b328364ac2b0d641a68a2ea9671a4ca595613949e31d4b258ae6a80350041b25607853a041aad7d5af19dd58066828ceaa6a74d4c6894d059a0a34b2af0c7910f2a34ca558cafb057a2ac2aebcd25057a30c2927d24f0bfa116aaeac3a32a2a4d0c0d955b385420e1c13d555baab613ac26b8cf4986f30dc15e8d32ab5f0af461b55ad95760af458f559bab362c62acecca307562b3aacdc2bd156d336e0c1818119b5564e09e8f80ab1f07e41d19515268606a2aafc3a3071e2b8aa7bc5db05e1303655583ab18193eae7d5950d2abe326464a8acf19461b1ca7b558d87460e3c5564c71ab1a2b3c1c98c70ab1b0e8c1c78ae08d5b1754356556daabe2af615e83a3074a2af2aafc3a3074a2c82a6bc77f0eea1df43b694d6aa7f0e2c1e1553d9ac6543468c55358c7e11e2a91cd132c62346aa90c0df0a01314e6b18d15057a314a682c2bd1865301e64e82bd180d33ce6128cf325e63412a8fc097012a07c2a80c05b083d53a605081f0a9af49b411c53638d421d429a9cc811a361fcc577527f8bea17fc12f5255884611724f7c585184d074604881d12b71212e50d834d143d19564f787f3145d19460ee935283a32c9432a80910ca20abc0e8925529ae3464ab694e9109649fc689820104121dd43b6880d19ee57dcaad874f2c061a84438886d1156211c71d92f31a0e4e24686527f81220abc49695f724fe521428093629097024432882af03a21954a6b8d1929d2344c100878f2ada54ac3ba876d19fe1a9c09d9253272e341c657884b2bee1d4435e8691236d212e0e894d7012219441578d192a5633fca748d1324aa0e3442584d126c553a699b8654a9af024432882af03a2535c68c952b2ada2bbc6898133075a1e3cb3954d79656495232ac0910ca20abc0e8876d1a363464a95956d29be0ebc32a92b12c1a344a32acd1b075e34643c294df0caa2bbaa69c54d0aa61a4435d54b3ac8e1542a33c92709aa247aa00d64706614f3e1a98b4aa6fb10dc7284f6d9eda12047b85363844248c403c8106a56b1b948a1465183a24954048876d18aa4ad455c95f726fa4d8c615835912161dd43b68651188a49fca428755187a0e34a8f465198560d640ff82090b2a16fc8f3887107221f1c60e932903161904328537d83a24ad455c8c5501221db462b8c2b03fe5864412887526664d8e958953ea6671e142cd92b2a56b074462a925501221db461583a7256a49cca9f52b586b24d8a957c50b0a224f64625528980ca29126f1c1df1bc537761ac8ddca5070d64a69525585820242901c13303ea1e143529396907316a490193ce901b037c03e95208faf463419646538e1e164c0c187d68ca31dfc3be82770132036c0f8810302a64cca1f6c59d25690b160ac86c904021a9423380f12b1d0746048956d0122540432881d12bee0acc1648653185a1e343b686652492520caaf95af0d42139ca7441d1812255b404882b3059230a41008c2d05960b1433281d118460fb440641d1aa02024415982c924aa2abc1048c2d1852080448182ad0ca21dd43b695f70ca649fc3aa94832b5a13aca4286a100fa56fc610887110da22ac4238e3b03a230921f6c09105660b246168c2904021e3416582c50cca194cade95ad09d656fcad5887110b2) (q (ReplayFast.packedGroup 6 0x9641278299051e461ca1d8c7d03ca063c1978c0498fb1dfc3ba877d03e20e248c78c05947245f47e4903b1f663f7481a9041054610cc61a4c018246461a564c79107a920e61f1953c83a72bb4664839f1a2d010e02181d103a6581a32ac0471f95074e6b480430c6e039c11d81d10eea1de426884fb09fe539435686770cb617ac2fe85ff24fe0cccb5c829b0522533ca8583892c320b748c692d305e615a400c95350afe530c0e8827d0eea1db43328ac91072074c0ec865518a659e4b55879316512b267e48feb1d0a3efc1518c8b1ae920e60e8827d0eea1db43328cdb0cab20e43a986a11592592c603865518fa2bb40d295f08cab0af4ac6865495931e34b4b85c310e221b44558847277e33cc95f82bd159256345fd48398f1a20e4b258c07180231f40998aec98035324acd48398f1a5a5c2e1887110da22ac4238863180233cc36393bf107231f41848feb1d0a30147df4c7d9cc23d3c7a48c0599160a8c6b5483998d231f456183c91071300695f82bd2b1a30145fd81851801336eb448c0b2abe336a6b4c76d24e635a2b4ccf072136560e245908a9ad35b0c08385012d86533c3ba81d100860a4414d8389042e041cb3484d12a1618dc3bf87790cea037c25e84b90b6e560cb0980a707ee07cc8b99699066635a2b4ccbff2cea5804b638fc92d315b1e3c995bf2cba21e40998827165254540ad8ce6ad8b27ccaef8a7aad87010c14e81d0ad8304cc7b756bf857a310ab5bd0a70cfa4292b58c04904964152b57c48b1f095aae6059679026656b2603cc0718fd5a7632793c2ad37193c96f568998a6302cb3c95ad026656562ce969a8cab1e5432a83d5257e2084603964b2b36200c099830aaaef4ce4b4e96aaaa9732bc6618ad72bbe32fa757ceaf0d0219f47584eaf9d5e19fc75f4cdbacf256b46668d091a1e33e40fa8cdb079216b40ad846309ae4daaaa1d6b12ada5abaa9ec3e50d5a4b8e06f84c89f9331c46408ccb07322bba7d5d2e303aa056c9258c9896071e3c3c88d128fc3135c58147a58f22552a32ac2bd03fe07e44f2446581ba018a021c65503a21de423283e300860184a6b8217049a1e9427d9485020e02dc9b447a580c2535c2fe83e30cee033494a8641236e470c093918d25724f9c00f8193014d010eabb84650bfa19540e887750ef2097c021810720a21944147829907120d94b4487e1231a53942b282f3002a108a021c1d12aee085c12f833308ca17f41f186550eda4924073823b0ef2134427d844329ca19dc06686411f56010ca67950b05420e341b283311f9254f43d28015024e159492747a5871a551c1f193e705e6029c1dc801f081e5b0a021c0e7088619047d584d106660f8c3b69249084a07443bf877d0ef202fc05b80f701fe0a64aca8365231e0cc40f8812325720bcc021840f1b9e14a43d24fab9d7243848a28fd51eb2531a3d2c6410f4a49bc35d85512a864a2ca6f8fab1aa51e96ad496bf2caa19f4108802521be4444802913700d60f6404981130f4955de23283e30caa07443bc8449020e4144b5b825500c2535c95c832d0fc2049cabb56b78caa11942249051088a1de412d832f2d0328e4b20d04f20d2125483d47e18bfa0f8c339840b2c81119632a877f0eea1df43b6968108ba13ec232926d049a03343f096b729c241ec83184911ded5af66fc83b725a55ade7e4969f9e7a444c24791409f9319f479d84912221232683d867d20f11f86232824d03a2085c32a968108b60f8422e842501ce08ec3bf877d0ef202fc05b80f701fe56543f08fa7231e5adc46447e19472535c83d905b1cf641e47b180430bde0094a848db088cb074432a968108ba13ec22d83e109a21db4924842501ce08ec3bc825f06660d9418994ad2d72533ca8596892d823f247338eb91d6e3a742f885df009e08ac3f084649f9353940e8827d19165af47e482a1071a54f4aa396c327c60ef4969968d00d61ec43fc82db2a1a1e44b4f56c3aa4654343c8964b1ab2359436389109f9319048d486770bd64e3c7e48fd509223b6ab60d5a919165afcb5e8d93045617cc87d56bd8fd246643da887f2d795afe7e9867d1fa95ae607b80ff2d715af6645806b00463cf478e8f3b2d7717bc6d8568d80460094766568181ce08ec0e8827d0ef25a04083905104b60944147832f147241a483d905b1cf63edc7f0867f009217cca1b566bacd65a32b4fd64b1ab258d458c554d8f225532b40c76d0efe1df43ba94ab0caa07443bc84fb089e1ab4066825b04a258c451c832f1f4e057cb4f5631a0c641ec8b7c489209d322e02480471f8d19560e88655020e02fc3b6923d2c6259a4a9c8c8b020e4bc41fb80bf0ca21dd4b538299051e45bc1c48d3398e25a02645cd3515f634b46998a6119161fce1a987f2aabb557469a83ab19d954e6a9c86810cfe4512b50c59d0b062c52b4bc20703f608044f6556fa1ba3ad421590f89eb33f5415190068cab0744b5096690ca92be680182a31fa11956268963103a21db43bc927315f202fc05e80f701fe140433a8673097a56548b9956f0caa2ffcb3a96451eb25a62acac77f0efa46aa57cc1d10efe1df43bc94cf2a162be410481c503923a6c2db83b729ca4b4cb0c88c895f3542c3b6927309a258c40e887792d2e19d433984bd0ace55bc8b98af92b2a2ffcb3a96450b3e543467856b9816e) (ReplayFast.packedGroup 6 0x17fc14d829106e20cac0f2815f07120bca44ec0432ae20a9431b86770bd601f403990c329ae039c11d81d104fa1dd41b2829b052230047e48fb31fba40dc1518839809e35d2358c39919890a5e595804303a21ac414b8209017e538441c889d2b1207940f68de319e60e340e4489d80ca1de46b18d190f2e301241cc0430d62074414b94e1017e0a94032877f0eea0a6c14893a910722c0c44e8c071a2632fc66e8159071e55ca44ec0bf041201943bf88fb113a1ab499a81c8913b082406f85b724ae4cd4268890f08ce245241cc20900ca358c4a08d1918f64cd43cb88fb0b6d0a5e44e804300fa1ac4152806503a21de458194e111ba291c5d28839052e3f2453d8d68852f01943bc83b9052e301647d8370907301943ba829b05223004272883898030e241c29545024653da5d2d53d1a25291eb3a8bff244a33b246ec0430d62538444e8b0300fa0194aa1935311ba54f4272951891bb5574b3a48398402580c9de887915ae32bca888ca4852f1dd405b80fd052e20e49f18c01070922763588043163e358c0328d190f2e53849128c0a8d63010c03e82a52cd2192c0e88775148e227435888dd180a2e94b004c058f1a074405f82a50c96010c03e80650cca1de410095bd2bda23ec1b88c1291bb02fc03e80651816314cad7879309e2237499283bd0256072a358c1d1113a02fc02186650ef21ac41b88a38913b0a94325804300fa039c332889d2cd630141a994d917fe57ac6034c058086227451c807d00ca1de4ad68c532d5656bc0fa879309e2170c43887c702e229ee0a98370948f096402148fb82a6378c268922291bb1e4c100820900ca5684278815b264a170c095813b10f25a144138c59125e347468493352712070c687838d27852276152804300fa01943328a470f1a192c46e9601180e54f4576860d09ce04cc34181750f96227246ed6972b7a2374b3a88fb17fd291e6058c532b5a5aac93f48dd89d6580a3bec77f0efa047cad142a583a23014021807d00e61dfc3be82a504122374a708a4711c25984b3c8a61266a32d49ae955f2cd2430ca72943b14f61aec35290f701f207c48bb83b7149632e40b395651e3e4314251910499730d94521951705be405a65ac04303a2301415288dd148e238499a8a5900fa2984b3c966129c229d465a954b14d2557ca9483a514f532d652c88e10eea07b46f18d6b071a0e3c15094ef1495291e1528a4718fb1db49584a47808623740e88c05054a5384104807d00ca1dfc3be8779148e552ca7286ad04b20dc499a81f101f231ecaaf86bb18fa537c6898ced19ee136c8384c7d960631f45ff8d3526b632d263ecb0318fa1aec65c8cc1197e4d6c6b24cc189b6330265cccb926b6351a660d3fb277a330a63ecc071922318c26d93bc98f7314c68c939f2bce3302523c04311ba074460294e100ca1dd40a981e503da378c2688a472766301c49e8d131ad60e341c782a129de3372523cc532b4a346246ec1d1180a0a94021807d00f201cc3ba876d0cca57c451c966b0666237499a958903da378c8c7815f02ce31ec27e84b90d62029cb2596612cf2597452a826b0b521e3c3068a4718fa386452e4c7d8d8e1a94a0188a727f131ee3bc94e5049e0cacabb82f3076e0a82358cde309a228e40b381532cd6066c03e806501ce55d43c6835329b22ffc6038c7b2bd6080470f85c310e21f1c41e88ab02e211049fc8c7d0c9a00b435855898ef20dc2abacc530f2608042e188710f8e054c0b8812b2939557e3ba876d1c31316615e93ad18b1552e06f9257097208243bf85b70312061c8c383e104b240aa841c26b014d3bee77d9082aa8b064caba54ef84d653ba152cb2b054954d63ba876d0ea94d7610680df09fa04226d9d0430cfa4102378c79507a90a96021807d00ca1de4aaf82a529c21bc4a9a8db32c9627cc2ce95449b672c0c6d98c811a2633b4af28aee9b672c0c3ba876d2cda2b2441087c702ea57eca9e951909a220e43a786b7290a36cc912935caa7b566c60355358ef2010caaf82a50de21dd43b6838d0ea94dc6b308a59074627ca47dc1332b1221c2378d4e12a864d4c37896c52c951bc69a980652ae6054c0ac954b06e30964a9a42a5aabe3014021807d00f201cc0e887790f1a57c419988dd147259ac378964b2cc2597450f89ed0b525a5c30684f1079a170c438886d10f222ac408937111f60e341dc8a4703020dc4152953d0fb50dc61bb83710ec20bec3735371ad2e27b452e96730d4a167c373876126e11bc602195f12cd628e446e833300fa557c3c68c0500f201cc03280e703a21de41a994d917fe301c56184f12d2e170c438883d115611041f4968911f60e341dc8c6903021bc463c824f06560cbc08f8df92d73390cb0548fb8eea1db43bc82a10ea2093c47d957706555a26b4b866518fa3212acdd2252b35094e1968253066157c6021949904b22322aafc04300ca314cb3c95ad18165aacb4b955f29c234643cb9224aabf302c021967918a601f403287790f2649fc1998a392cd633bc27885c310e21f1c0b8953d82a654d6127832ea4ff1e4c992922509e233ba6b5c4d119e6592ca868a589ad32c0cab98d1309ca488a679cb0300ca1dfc3be84d1020207c40a992232ae6344a66dc67f229531f632795bc980b010c07e883901ea03ec0e880b7017e01f403c87792932))))) (q (q (q (ReplayFast.packedGroup 6 0x569c53949d18eea0ccc6608bc7077a08048b4878f0eda49341c78ac92a32479c4108cb511560af43a986a109aa160c9df89d113b229cca209484a49b0ef43ba924d1b8226d2926c3bd0eea45946e0c28f27512f1e100878f178e270c4e386a52666193c2cd8dc110de1d8487bc88d0e692f1e5e38ca499730ccc72c804304ea1e3c0548cb921ee0d946838d471fc64656276813303b21ab4100878f2bea2ca41c6815b24de4416ad389da9a8f0b4c15d8c13157126ae4d582d31a8d43de02180a91cb20ccc13a82010f1e330480bcc53202e41c4862c4eb138541c615e8c0712c6209409993c507461f54a875017998208043c7960310f2209c6038d6b12b61674ae94cb9866609d4100878f1972341c7af82d305762ae4b178c569ebf1e3c7f1962f1e4d32e6199827504021e3c6608c531972256cb1789c69e3f1e5cae34e59808625124d7d1950b8111360218945135e341c2268a7b86a609d209cc78f027111360e8829d08991df616982bb15720e8c0998f5a889b0744021825b2cd225144d78a7b22d21de47af8fa7089a030405c820b26d2463c00f9485065a03943be444d84ea07f468389450c1207446f690171fc604cc78f89db295a11342248e58a02f0b4c15d8ab9074604cc14c8f5a9ebf1db495882751a0e2514054877519863f8c0998ded1ec53c7e3ba876d0d8e056c0b987c911621bbc376878d0d421d3ca6f4cc383fa0b4c15d8791182e2ae436481592a2a04ccac7964f104205ec0c18c4510ba3134957857a94f7182413a89d714f6276c683877919863c7c276846713553c7e16982bb182e13b423349af808627144d74d6baa2a2eee15e8956935f010cb3489450bea182413a89af1ad62eec31b867709f2196c99f89bd18b3101ca564bbb9ad626bc021827504b618243bc8f1f128a35a466086c702b631644e18bbb131931663638c589ad7010c0e889d7053a010c13a8945135e330412d86090cca1de47af8f1f138608046b486c70dde22c443a8d6b0cfe170a7afcd690c121de462c86c71e3f29cc661c2512b1531663ba876d1ebe55324d7c1d1053a010c0e88945198209d478f89d70c1226bc4e189ad131a1b240ac8bbb98fa2eea4d7c04303a2251430489af02b21b246b48cc112223294aaf8cc318b13c7e6b486090cca405c14e8f1ea02f08044e189ad08ce19fc6b54f1f84021dd43b689af0d923c7c7afc911071a1d5465248fb91f6293a293c1270a4d26ce1c789b2938b3d7c80b89c506a6252a80bc34b069a254a7afcc0b13420d644a349ab935632ba72ccf5f01e239627f1caef1f730afc5574f279a360afc6174f1f8d920d043d24e19805e0202684c9ad135f34244d749ab857e30424b2c965074a0eac4ac496592ca0e8c4d54d6b89d656aa661cbbb198535a63c8878d1385351e15d8c169a130af44c44cc19982261a20ac41500c5341ea1a82d319e70afc5fe4cc392c62e944e14cc193520af44d041b3857a256c4d089bb2912271c0fa85a5076252e40d941d98f1e01a427992f903b2561265ccca5057a577c4b14cb589d62662652c99d057a278252ac42b21fd1ab652a86ac98f7193c6174ba583f22e9262cc98d12ae26244c381f90d922e92629c98d1332255c4c38795182704cc9e28c0583aa563a4dec9cb137a1b1c0ad8bbb1386258c4d4879127892eee15e878d12b626845dd86ee939726344cc8957130e264c3ca9634931f26dc4c789ca9803276c539c9bd1325275e53989d693b7276c15f82bb1a0d29ee3c78201235e1b1c07894fc94e729cc1698c0493b730941698c4a93af29ec4ed49bd937a0af44eb4a739a260aec628498f857a263a4a2c94514e6346415d8c5494e7455c935494594e6277a13acc0104ea252c15e8944980f270c4d4951512c5301615f8c28980329644a882bb144d2e961d187a494f7265c15e89c094e7455c4e24a5585a60afc60f4a4b823a152a523d18d2726153250ec40b00c5245676d82a31dc923ee1a98c7491bb3c742188f3a913b3aacb5290689137002ca2348959af60bca356cc35057633b225cd0711ebe0c2481d42a593da0d044f44297a0b641e4214904e8087010c0e882a50c6e227410480bf0d5a010c14b81d1113a02fc03e82a52cd2192c032866501be4d7492b84d109722374a7096792c961e3cb2e860d0d06225444d883d10ea11042dd848709423c9a46ec043052e074444e9679017e4d74b25878f0b52037c92b84b909a2237410480790efe1dd433288fb144e238452c950d079a4cd4103838d0b6e170c0a98167231e21c44368a71014e2174363855729de1f7c2858a4b0afe1c4c53948fb83a2227406f925709a2010c14b80bf26ba592c46e967904120a94325807d0efe1994b2e860d2b9a493446f86c7266a29540b385b691bb074444e80bf04120a9431b80430d5a010c14b81d1113a02fc03e82a50c961dd433280df26ba495cb2584d11472598447d8a5905360a44a8693a928e5227602182a503a2245446e8915054a074414e935d113a074402182a500fa28e403994d7052e59a43ba96792cba0d94b30860d1f720a6c148904118023f8c151958d143d245614b804300fa0a9432586652c9659e4b4b891514c2538452c84e526e2543248ad5bd2cb923eeb25965d2cf257f450e46ad8d5a4cd432d83bd0391237612c86370eea1de49fb94e50cee) (q (ReplayFast.packedGroup 6 0x74483883b91a1122be0218275128a12d406882a70ca6341c169878d057e3f8c09988af010e26f60568ecc915f341c0218275026625141a9916903a241c41c683b91a12306460088a98b5a57e2329c04304ea12d40fe8945054e03446838353115249acaa187850d4a22bc7f181330ca651a468689db26c2021c3608ed519fd22be3c2835303fa0aec55c81332c6a4a0c32989db188a4d8462648a984ea2514683835303fa0b4c3c682bf1e4e3f8c35283b1026651a432989db184e4d8404386c11daa519225ac04304ea25141538d69039e12d44e28cc11152301c4e1896310420e8c40188af2a662752457c043128a09d46b489c51982270cb1a8a7303a2342409983b9255d22a602182a704ea073c25a89c51776330409988a91396377c4c68ca5115e06041e489450eda342460089bd0b5a056c3068173131e1f0c3d585c501b213e44dc4ddfab2a275a4e5c043054e12d44548ca504ea271415e89cb1a13059c3bc91b7231a58648e14ca5977609d46608133138a073c4a281d107724abc47948a9977609d46608133138a073c4a28d690ef20e341d1839913624abc4dd86a724a629cc0b38d091bbe212445486ed0d02183465291d9131d377e4dd85a310ae14fc28591b69a131dd43b681970ea64e541c3477d8eea373c0cb92e10a2e52148d444b5808609d40e789451ad20a9c4e889c519821a9425a89c312c6550c941813313aa194ca3489d926c229ca25ac6a5039e35a45dd813307621df425a94b9035a07540b9960524b21f125ddcbbb12b522be8b289b08a1b193c9fe42a7854e0e3402181d1128a09d44d5850d1a0e22bc1dc81fd02b20d1c6848fe3026605cc3e188072b9e0b7ca0348af8a1a341c0218275128a26ac153838d03fa377c6848f268a1b010c13a89ab128a0a9c1c681d1198214341dc81cf02b20d1c684895b270a26c2286c9ab1ad2330428689d08efb193c15e96110b4e255a286c6c9068e2444901895a854f0344021894504ea26ac1b282a7115e341c13a83470eea1db43a986a10a1a59347f1450d83fa0d1c3be87910a1922be0688043128a09d44d58365054e341c457926b1bbf1e1436483471222480c7f148af83fa056436483470eea1db4169878d1fc604cc4578f272d0e1d4a6b5c1df0b9122be1a383b1015a3bb2153c043135605644a2834707961dd46608d69039e35ac60389c312c62664410881d074620244578ddf2b9e54ec15387ab05ba05ec1c34d6b808625144d58cc1039e0d1c6b487750eda115c4108d6b12b604cc901939713a21a843a94d098d920d1c3d2860902b20d1cab988af00ca460a4d5c9ab1a113d967a482a31e9d351e1cc839b15e5314e81a9043091240e23e8c3b10ca51f3609995d4896b169c4ad41d989b23502068c04303b203444eb876d25cd11361fd8d86853f58b4a9641b3a562275a068c0d10086076463e89d681a3010c13a81d1128a06cc6298d0706a607f405486650ef20a7c1558fe3185604cc0689333071a0ee466581812b86492c0d489ab02ce1f443e687c7108e05d403486ad295a47641fd84b519ed0aae1a987911a8d0a7e0e88043089a25140d98d7b23a209d46298d0706a645a41698fe302663d9414f81330f1a0d4c0fe877920e2519492989db02ce595431b915505561ab493b91d90ced41c60fe87750eda1d543a986a10d6e51a4898924d13b5314e0e88043089a25146bd91d104ea27146b48cc10152314c83889c312b604cc999829f853e5952999c1d103660a74a9a52bf87323dba957cd6922d21dd43b687550ea61a8435b927fa8d244c4539924d8bfa52b27b2c44d03a20d9414e8f649f575194661d24d19fd073e0ff81f512b506ce0218945036635ec8e88cc31a0e02a413a81cf24d61a943c295431af647441a981fd1a8e3f8c09985a70ca63eac68693610d823e920e7c35305a63c9c7f181330b4e073a935cf270576315a661c04304ea07444a28d0706a602a43ba836519863c9c7f1829902660ec47ad524d857631124c8c991137506ce0218945015227144e88cc10d4a09d46b48c5320e2270c4ad81b303ea04cc1d8865328d226fc5399361240634220e7c3b1039d41c6a479070a32b41a4a7d91269323275415e8990a20b19f47ac4e598c6e196a6e0c2052c0536262c28aea996b30bc5fe839b183132964c689b925e626fa4fec18b076e0e1a4e8cca5138d076672c804303a21de413a9169040207644e88d0706a632d406080b909da580c4fe887110de26ac455888d1f4e4da48c7801f065e0cb411782e51ebe370427685b91e4e3624a9190178736332a7afc2d305764afc1c78c1c996b0d4c100878f0152351c7f18f5f026646543ba876d13564e5c14e829926c52746021827513a2271465a4dc1a262557a65cd2bf071e45944da4cb583a2010c72c8cc1178e0a74aaf49d1808609d41008e590f1e02a466089c5202d07660e88cb91cb2010c13a820113a213b4b018871115621bc446836501520ccc0ec86ad1a0e32d46e083bd0f1e1dd43b6924d0c6e1d4c35093bf22094936aaf81d09b83341c27683330b721dd47938d892a460e341cd8dc1199532d6199877505a60aec95f838d071e370460e49d183a232e4199804304ea080472c878f0eea1db4332836519822f1c1de89d113864314b018871115654d432586372b7a263c3a986a1277e) (ReplayFast.packedGroup 6 0xe3c66a5245ab821cda8c0d245098d31b62fc8626978346046368bb1071e2f02636c3a1072231b28c0cbcd230231e2922c42100b6132a90fc03f07e9380e1d2878b1c064eb2901c64308e947ce31c865ca3db1ae43ab51dbace2470a8c1c7690ee61c028a8c79d0b9544c62e88639243e18a282cc0490cfa177c12485ef0862235266fc1d7096529f653e8a93057a2a120e9ccdf03a535963c987891a352cfe6ae8d650b262c62478cb3f11e12b6682c8ad920a6109c82e4b4396860af45b64db58c8236d20e7c1fd039d23de36a88f696071e3458151178daa58ea866c66f25d142963ce9248a0eb1c6496b50718dba562a836c6052aa9413631f94bca09305849ff503987764e6a80bc5af26d524a6494924e9e4f47cc7938495093a120c7874f61890641227afd0dd1e72122c8874f5d84024ab277ac4a109263bd2793cf27090a125c8664f279e3211fc7944cfb8bea19da61accfd15d2161c67d4b37966e3c9c61a82b519d93c9e15c82cf183d350627384e509a63502790c1e50af53b562438f20964716442ce8d4a8aeb028c2ba819895eb2c8c57a4ea39836308c1c98ab296f755a42758b7a9d130ad41678c44987b0ad461e4af595ea135c57d4e7989fe041a59fcb3f056a0b3c62848f191e22da271dca0b13fe0af44fc4ddf8f26539c2e0490b92162daa6dac5ff0ced35a624e84831e45355e2fe951c9a574a646cf4d21809e47b25f1cbeb17d2137c5f14d1f8546330a686cb3b16ca0af45bf4d099eba3da42988f6099d73a8c23f84951d5133862ff82349987090ca634cb9997214f429990749973415c29a904c98cf003c6334b5f8572287a59fcd13057230a2485cb5f07262a4a478cb8b057a2cfa476c8ed11df23bc49682b9120523be16782b5121523b647888ed057a23ba59bcb3716c20af45bb4ca58ce647c49714c7da09639e421b906c980f13546904bc7978e3a2474084331d052f1e5e38439086e42225e3d08f086a4292260c4c101992f0e87091490a6244e25dfc02d0a7a476a5ddc16d2b71149e34e8526963705b47a849f196362b9c5e4839d198927be4f889ee93b3276427584e719d52c8e27384d316092c6e58d83a707262efa58dcaa107222b72571c4d725e52b6682c8433085a411a452c347272d0a9615288a494e713acb5049efad2e34aa4e5c9cb154a0e4457042a586b20a92499cd1f1a59137626e8ceb13de33b226ed55309e21372257c4af126527be26f8ce293b704d4a4649d999da139468949cb874e0e4c5e149bda56a44fa495d0b30dca42ba082c1df03da0412494c3e307c2116a47ac3e307c21162457c1270aa122a638881812c461cea452cad9067e27d242ccb1b24ea355a41cc5f310711df63be839507562b8a3becb2307263382153c3a5054e54523afc78f29e638ea362c5732ada0ec47f14685a95207541ba4573a4d60b4c793453f8dd61b244d544b59776258a187c205061d11a679f849122290fb69229117114a129425090cc84571a9411593ac861f02b41f642c5a9123d8a155c3a31edd0a9e2d3915084571a1437641b38d0a54b20c2cef501da39e20abc9c707622682033c20100cd05568c68d8681a3013c115406791ea53d2021c0d100860744153894504ea06cc15584b5077a07f411d87790f1e13b4b01887110da216445588631a0e0d4c162830f1ebe0614495892919fe1a9c09d8db50b2a1bb49f48b29264a1d8436285410a7e07540aa815700ce178c28586170b6621fc68687a108d215ca0c2c35303fa13b47af960310da218c43888590f1e0afca328c190d4e04ec929859527d22ca44ed853f0d5a054c28585b30ad2309c203818518410c3e1de878f03fa13b4b01887111560d4c16288030eea062c1c382dd0ebe330c1a9830e8ebf0d4c0fe960310e2200c1879464858b1dd43b687790ea6072c8bb86a10a8e4efc2b289da85570a9c63e8043054e09d40d9894513ae0aac9358d0729c21a94162960d0ca70e9480b42c58086074415382750366341c4eb8945055649aca7082c513561dd41db818b070e0b9c35291690d7652142768505224d0aae3c781fd0eea0b4c15f84f71e4e580c438886f1156223468383530d4a54b492f93bf0dda1d84a3289db0cfa1cd49c489ee83670a9c02181b3055612d699b89d68557074415381b3077a010c3b68cc1138a09d4068877504020aac4e184b5136a32e41c791e70936124c0e5875323423bfa25ac1d104020ef43b689451ad245a43ba818b070e12d417381cb0ea61d5409586a124fd12d61008cc11ad226ac8eb84570b6621c44ec858325650aae021876d03a20a9c0688945138a06cc25a827519820aac4d583bd0eea1de40e5875322ee4e4cb0c832c896b1db41de87752752072c9688754855713ac23341b38eda010c1538945138a06cc6608bc704e90a9e068804304ea12d468382ab054e021c7f1813313790a9e25a81d101a20a9c02191690ca6341c13a82ab1fc604cc457894506a622a43af89cb0efa332c68480eb02b630023bec3b90efa343405685911e11272e3ba876d071a29cc3a9926f1a1a1adc2c89485015a33dc23a95ba9153341c0218275026625141a9916903a241c44e5838d077230044548cca94e70e343be8fc8855722bc0218275128a12d468383530f220aec55c922501da0aaa4e5c04304ea2514683835322d2))) (q (ReplayFast.packedGroup 6 0xc241c68279028608643bb877103c607a49e18c730ea237bc14e8dc51b320a8c0d081c3155531ce5fd8daf06120864639942f1b6e38dc6b38dc498e72fec6d7838d079e078c0f494251b312fee1e783d126ea375c5fd8e3d05fe0e343bb877103c607a471587530e6231cc642836f072637145688db703912fee13c91a1028509e65fd8daf1c5202a47048e3707d2078c0f494271bf6070c13c81a11bae1aaca1f8e3d0aa24a1c1848ac684f3382471b8e2901522feca138dfb1bde37141b78bfb1b5e38a405483cf03c607a46fd81c304f12fee71480a91c1238dc6f78dc504320f3c0f181e91be235bc6fd8dd706de0a8c5fd8c1903925632714ce091c6e50bc6cc4e1185464f32707c2a3050938361e783c29c13127c71545b58b6a4c62703c59b25bd38160c885190af1157e2af84229beb08240e347fd809208fc2f9806b0ffa4e3a3edc3cb02b21f6a533c4eb2d39035e06b8a7509ae299a06bc4d501ad37861b5832e86eb1d841ba430f89da0c3a286c7870a19374602385e3086e092a6dec5d30d7d1a161cd86849b5709cc04e94e89a131b4c3844cb9997234226d3cda71e8a3c6c24a8f3485c304541704da79b4e125c25191329b4f43b424e90d89b23364424b84a3225d3646874849d21a9362e31d847a9ae718842ee4d69ab6a07c2607c5e70bc617a48a74b998bc617a48a34b97a09e41cc2998f62972b483424e84951e2512162428d69220e12447964485a24a3cf424291129667176432d4aad8ba2189a4bcc3d102be568c3f8c6d3065905463c8815b02a258f22b5cd8b045109e617e81a11581050e10c83cf07a209e45ca8dbd2ada15ac6c881431ba225e43f88d73047e0a646fa836f181e2ccc18a825b1bc125e62b581431ba22e54ab68aad1c1e0f3c1e88e0d0cfa307460b82df18111fc63f8856b028637446c88b952ada36f413c83cf053209746fa836f16651fc610c8241172d15ae10c8b99172a36f45568e0f2ada0a143f687e30fe21ed4054821903de078c6d48e051b56381c24e8e09096e25e46b981030ad6011c076806b084a140a4bccb951b7a2ab4707956d050a1fb43f182191b5238146d58e07093a382425b87f704f209f46d38e0d0cfa25e416c4dab955a12447074b95955a383c1e788811c0e2e542488d90973308fc1208d73172f52647064b95851e09e65568e0f172a50846c883cf04f212447034b95955a383c6de956d050636ac6fa83d1172e0f3c5cc8e111ba20b7c5ca4e118eee0f3c3b886ab0e9e0f026d5c3cf17322e6c3bb8771071a0e541b78ba91ba21aac3a84aad879e38a455693011b7a55b413f8b9b17320e3c5ca4aad9c520e340f181e905220a746de956d1b222ab46e886ab1ade38446d581c3061206845554aad9b220e3410c83cf03c607a41e8836f27ee303c3f683150fc63784abb921d1b56070c0d08aacaaef086412c825b1ae64f3470655758be2185a714cdf5053637d41e781e303d237c471483be92f3039c07789791c1155b610c82a31b7922d61f488b5092e124c7a0556980660974041494f83fe080c4a75565a55a1d42aafc04107ed557619c89aa9a430844690555581da41625f2c4eb17c9554e27593b2914f1e2c1a683c71042585c40f4535822614d4343850e900f282c549813316a91a1619d82df0d921c4434288a72a591a1640388110d09552e0c6953d8416071aa9dc6d10ac154ce09d820102e554a635a85dcaa47082405f81c8a9ef17e420d4f218a223c843ec4195832a53daa8ec5d70d7d545ea6c94470af9544639c92fb1591543ea6c85dd08de15f2a7ec1970e4a0e1aa7dc68f0d22528a3e6c34b0f99511e1f29446a5071db43b59282a9ef064400f541f801a507a8d6c34723594bf697e83d4a6874d0c1ea54ef881219d426654e7841a171aa6fd43b020d4b960cb92e4a9b31c7439085dca9af037c26654c7acd2189c2fc84cca97b028c23d525781be495aa18c00d286152e62fb86d50bb951cea3984991c5900ee01d809b018952a601c821ea91b10941fb54739c7251cca3c54818f3a1712a3cd42f1b3551ce24d8e2ca8cb18e431d8576a88f18ec2ee46358cbe18ec70e446d8b5e16ac049863508d951062e8865ea86b00cca3c54078f3617129ffc79d25314fee1228000812b025404d84ca87ff16bc2d683fe85c31a2c17053f985224e829fbc28706de0a8c92853c5804601aa9e1c04104414d16adf93450ab14ece3c985c0a73713dc2718c8ea72f081cae4522fa8d648ba9c2c6b329094dc61e886d30f01365e0528d96a6a701849a9536b8da21c0a9b1c0df0eda13328add15b04714d6e7898f1d08523cea9a9c605083d4cce36c85669a531a5c1774d279a524c9464386a51a4d4c96351961ea5cf1a6434a8780a5c3096c10d52d18d1e1a343c052b58e360e2a8e7d1f10e46191c1c44557a39e155a957c6cf0d9a1772956c6590bb94a663688700a507101c8ec81ed099949fe203845ca4eb187c8fe526f8d724d9a935c7990e9d489610481c480e31acc9b3406f8da2159a000c071000201ba7d5c34b244925a64b48b4112e60aec5b549919f56264292fc41b2d2649663008780a49752ac3134d0784b248ca52ac6cb2495263e8718a551d751ab6356898e9983341c6604969a4b20b4c15e8968a4b32cd415f896aa49f1e742e4524d8aa652042a6524b99e2) (q (ReplayFast.packedGroup 6 0x53c1f59592835f0f8c8b480df07ca133c02188ec82ff15a40d789310e26245c1dc916907c6129c493850d11d207ec26d84d10b3a16f44368847120615c449292f3123e037c1f284cf125a1e4c3ba86650ef21dbc439888f0d721d44325817f0d051c4e25389270a1a23a40fd84db09a216742de8571124a24340c1886f23fe0e649c588de8ae306bc6c389308ad323e448182b312591436481892d0a1a240c1e683e322d2225c48f892d0cda129c493879307ca06bc4989075124a136c2c184d10b7621b42d480df099e219c48b87130fbe244c4978775077a21a40d78931077a45a405f8897123e037c1f183e5099e219c48b9075124a129c49384db0b06134449687930b7621b44318779003a00441f389210ae2248c2b481e5029a530a44bc4db094e213421284ad0a01219e00d85d926520eec0c5952304ed136e253892722d206bc49883e307ca4b8c48f84db11d241d49ee892489b7129c493884d07c645a41f292e3123e136c48181af126207ec2ce85bd10da211c9798866909b45a448e884d11230f8c1f284fb25c521360d78931109a219e6c38924909b129ca33891f124e240c2c192f3108e21b4a75892c894f45a40d789310f3623640d7893122d208349a58b33035e24c46c3892522d2240c1f183e509a213f4496891f0cda036423192f31092211c421889110ce2134474859125aa225c325875b094e1a0c21490f0909b2ccc0d789311b0e2494481801b0bb2360496a827b122e197cb1383bd1099219e0d789310f364ac44334b33a2d2240c0548867017e14344964867835e24c46c3892511d2164443348d9a4922472433c1af126245a4106934b035e24c46c3892522d21e6c48184d109fa247c97984631092210c254864b1d4d213648b85db003a0f841f2848f09423fcc843836f05e640820d7c92d035e23a4393890322d22ccc96a80bf0a1b0acc47c41af8e4e2ccc28681af109a24b20d7c92703f61e242d3890307ca0f9c48f94670b8221b4437884723fe22349799315124a4b9448b81af09224ff2426c50d124e07ec2d3890307c20f8c1f2866d057e193c27588d91bbe4b8c27d891d220210a4873450d92060f8c1f283e70a1a0e7c48b92e5109a247c49682bf21962362426c9250b4e240c23191d510ce213497984d712591436496890307c60f9415f88d90a1a247c865c4fd25c5143648182bf11b2193c33687870b4e0f841f283e70b5e4b3426b892525ca245c28688c3117223044279403111e43344898683125e429448e842921c13a9e1f083e307ca4b5491e90cb21e203f427f8ea70856247296ac3e107ca0fb249fd2d5127e1e4c4a052d58f1a1e3c49e4d8787ca0f9c6d24897a5aa4cac44b491387c60f9c36486c71226361c49153fd873e4ff2addc1e503be071aadad13521ba14c48a155af8a663e7aad6c25d24394dbe0c6936eab4f390c8c681230295569634c8520ab474bd490f81c4a85b166c8f353a3875631ca572cc7315ca50b2981c35b06ae297241fd303274655fa21fc83f087d56861a6950cab370edc952558b865e180436e9442a107064c8415589a1a2449c29e8f94971f07ec2c3928096872d0c5c74b098b0616742ca8b08ab0b1804368944296c72cd48668b62965f2cbc5a55577841a45424bac975172155b61a5833916ad2cbe5aa82bd165d2d165a28b91057a2dbaaaec6370c721e02aaac159068e4f02a81c0d90cde586aa76c40d0dba5922a74c6910d7d26ee16789baa87f57ec4f9813d146d509e3a08552a84b1d1c2a953ed8da64fb2a11c6d328431e6438453f785762ae296cce09024e46da830c48920c143d63ce92d89487290c87a833f067232029c7d1b728b54d9628a932f82c2388a98cc7090f321afa79ac0e11e694c0635985dca5bf327427689a8a46b540c8a2520d80fa498a87aca37066a2962667c1331ec90b364ea8b7f059a33fa168c2d105a62d92657c3b1199d318e8b096b686cf1b4436e83669487318c521834b195d3cc614682209e2f3cdc2988f3e84cf18043688422800b0a0c151863321ea00141334d919b223d0c6c88f171e614726aae82749e2f364424a8f169d133a2461182b919fd33d626c8cf491330f8c2069638856f22648e482b7056a270a8e4c999059a30aa8a7c63b20c5436606f80db08f143568e48fb68a3b0f8c20681610aca14742ee4f45851e518279ac471099538f63ce86d10e1138de15c8bfc9c5700cc0404e298f263202711c6d10ac9384e0fd85870b81383e33595dc9c131b74aff4dfb880e13eca6b47f784da1e9e391838a8c2b12dca4f4227848219f414585f10bbe383c15187ed0fc61e9c3fb82270c2a0d0416b4def804655526ebc4b726a537162e9862690ab12dc1fb800b001a215420f4db7854615aa6d7c4a52059366685c853d211935be1a394ec835f06041cf81ae9acf164c9b2415582aa470a4e3c33f265d25d64e3897505a62dba5fdd13f0cfa45024e3c2cf05a2271a142c487091a438213cd2350d75070e5fd8e37038637ec13c8143043248dc9e19233051a366411d8dc505460a143f687e31b52384c24e955f0886388a5fdc1c31bf609e40a1829b27851aae2a480868387078c0f4838d17f636bc0e381c3034a38aa0e1c1c3079e2aac56182bd1f91070e0e18bfb1b5e0bf43558dd698e7508c5728d4715b5070e5fd8daf1c7a) (ReplayFast.packedGroup 6 0x1d660048758966700249104b298012485a0e6c00903992c8e00491fc961f00248d24ae58012463a466c00911992b1e0049190943b00248c3401f8012007a2eec0090bb926ee1d5957f25f61cf240ec58f0cd6193c3c3870f07ca230c39a4319904220744048811063126be27d921892d30edc0a4494f82960f0a00ec1e900391c4e0fd871285c7163c17149418e321d3a490c7911241157e300855e927f081c4a740718d9a01c249ec7971ac924ee3398f3490ab110c42a4939a8e6389249bc3cb23d524d63c295f291530e7c45442a78f160a9a499c1fb250124c62e994b288af0cec22b492f83f64c22496c2012ba5249e1f48cea924b35044994923994a535a490c3592c691f360ff87cc923f0d64aa6491d869a2e9248cc6d726d124463c58910922f0d4c977491386965322487c3b1232524360fa94f4920b0d64ab949038b36483a463c6d7118d24062d18b2291f30e3c6a348f581c62872233c35308cd23be06f84ca91db1e6c8fb48eb81663b822c9c593271523a695a83be86eb1da495841ad8b2606b218cc37506312386106931c91bf14ac1fc8b9691b7082c0e2473f8da60d8a39ec73f0eb61cf246cc0090d721dcc93a936691a30e1c1c1864528c10a0e1419436917b1b3c3034897a3420fb22ccc5f31a4116362c685a50b323582448c39f1909219e0fd859d09da02b44d74863856e25a2168c2d1074a0e8c58742d1992e0eac56342cd859a0b444dd896c909b17a41f747e78f26137a3efc431208d1dbe73b84291cf91ce6215843720b91c4e2cc92288ddf189412f46658eea1d4a326d19d2471176e3ce96428bb31b4c19745d58f124aca2ddd0651df115c63b987528ad3446c79590cf09223c6a299c78d0c1a46b2298cf9b0a623df226fc201165112c602184c6895f0e941a68828884f056ca4a43e7869e0d6c60543e5909e206c26b846319be4b3a1f1c3592afd0f8687b886e87af32ac40a41158d1604521b7c5010a12037c267435f89be19ac6ef42e388c647520f5c6d30e0906b60fc8183035905fe387878b0e7100760f5878080373c5c78940118da60caa004c17f07c20024476824f1f8a0964827825d21be006c008801d238e0884870828d044e3fd200ec3e102fe00244768259003a413a0bfc35f07ca05fc1eb909a82ff0d7c00483e5071a4a8c299817e822b04541b782e3232e48e21afc48b0035031e2f485e521c100ae0c583828037004410f800900360f84008825d04b20d7c78990df209e0f8c063829900550f8e1f083e521920f8c860800900fa03f486892e3085a12ba1afc35f002208841f283d721363c1c14e96b287af004411083e107ca48dc14d83ec86bf0d7c00482591dee002412c83e520c650bc244907a850b424c21490ae846f43cc213843321f503ce276820501e505ae9d18ae4802f3d7c00b90c9091e3c4a015c3e1003b0d7c845400982fe00ac0b583e307c200748b985d50c56002411b856929e108de015816b0baa0f8c1f0801d22e618ac00483e5219212447898237209e0d7c14c908a846f0f8c1f0825b22e500ae1f183e1003a00241f290c90bb2197c142956e803b05ac4828935057a05fa004c00902fd005e24384a11e450026004816b120a0af449a4009801210ac1f1816b07c245cc2ea862b04b6416c1af909307c60f94877923709163c72004c01707c60f848b9816b1d3a00240158e5111da08ec12d82511cf6399c06887e70fca203c3f794a1003a48dc11b8e7105ee3a121afc3d302fd00261f183e122e605ac2ea8009047618aa004c3e307c245cc00482512521002600b83e31d3a399c06887e50fde1f9c40787e9009e08441f28ea507ce3acc1f0917302d60f5c2ea80110c56528412d8e7b044208dc00e8e71022a0bdc0048e8501260a34736401d8022088413e83e51d4a176c00e82f105e61b4c1b6832f2472077c0f68e6d051e05fc08188d0846f2404370835f057a243a00bc5db0626007417883e307c245cc008821f002e096c1f182370856409482d83151f8d08de7388e7b062a399a00bc0170baa094411b416b91de05fc0b5842507c60f8422d88ed05a618941f284b10ae219342dd90c9091a43722ddc5db07c60f941f384891d4a44348778049049614ac29886bd222915c60b5842507c60f8422d88ed057a0b4c75c90fd21c20124013806b0f5a46646d482511fa912c61f183e108b623b42ec865f096215a612d829b209e0f4c84544b187c60f8422d88ed0bb2197c1f2825b05360a742588533a0c60f4c84d44b1891612c41e98ef68963560c783416b87c60f8422d88ed0c4a182447a84d1084a0f941f389410ad214cc46d889109fe24dc49f893d02d624ec2c184630b763a94864910d21de21c402488ab09621b9a0b5c3e507ce4b9448c816b26de23aa0b5c3e307c2116c47688f50c12189429988db09fe24f449f8891126e25042b484d1084a0f941f381fb0b8621c443788ab23fe1bbc373816b1d4a432488690ef009212c62f48531049505ae0c0859d07920f841f1857121823a4c25888bd02d623822b8c48b253a05fa2b4c6c30d8e24e2299c17f01ce2342286c7730ed21c12068c5f301a1136e94390e31f4a14cc89d44a78e0606be3b9875082ff129c493850d11d207ec26d84d1109a240c00e83e1002216742de886d108e15c449292f3123e24340d7817f1242)))) (q (q (ReplayFast.packedGroup 6 0x5b47d148ff92960b2c52c409984fa23fc04c4ec59dda0a2c8214099855a09f49e18098989f0a047834099989e026413e8ec511fa461c7fdd4cb05163c0a762c24d00fa313c04c822304fa197c31e9207262256e47fd828124ea05b476252079dda0a047ee4c4f84fa313c27d803901ee03fc90393c326e5481e04d847901961744903922ca6e70264a1796b49ff739ac0b68f4c9b574a5422d4d1ba8b6116a627c27d26e609f49e1960e97770d4c1a594da963705b47b7409984fa026447fc2510435026604c88ff05120a1c13e9461055a3954126931105120a1c77e8bbb1da523fe04c828704fe09f4331865f0c7a518415694cf049a497476f83d311a24c44a6148d19a360acca89409984fa482c04c80ff01fa03dc27d828904fe088c10c827d049a50bc62780b511a207940da818b1b5623fcadc48d180720a2413f8223043209f40f88059158e2b9446895b91ad223fe7378b1b11fd313e01c828904fe09f49d880cb11a2025c04d88ff1ff60f4c68d82b318422abca8984630766373c92e8c4e9a37346c577551398320e74557522d844608640f88ae522b53fa63cc8750813351d4a89828904fe09f4328845f245a093404c8fe9201a23fc34083d31a362bbc104880d275e556a04cc27d020e00e432890510446086404c88d11d36032a68dc3b3073a346c92e8ccaaa2709f49b9807d2a1f50bc08355098f2e1f32a7ac1e703c2071aa75c7730ed21c0a30bd4eb0c2e2b9aa75c3a9074e2bfaa74c02520b1537e21895b6a9b31b4c9b354c985620b2c66154b982d207c2a5ac5f11f7952ce17585dca95f39dc59954ab8e8e4b42a50c4cf0a095186160807d0559185e1d98cf08563011c2f88249004e178caa886170562542246ac0470be22352468d461013217444688272a92f510431348fb91f633ba4d2d11b0471234600f8239031e0b94468495d8236007a4acc54329d104d64ae8135128e04f44a14135826a04ec4ac495d929a2694099895ca25344a433e912aa923390c177815f27555236591874ea90b544c5d9427185ca09c400f5473814607c2a33c1950af5512e0f481e3038950de00a8528a7fb029c00f53e784da19222bbcf170aed4f762e8827aa757176419793a58bee189a899c7330e6244ca9d1d3ef11014b3e7af92cea73f1a5c17853878c8611f29c2cf170af94dc68c692c91bed38363c0874f1c194dbe0c9936d831e007a9b4ce850856424a9abd1b129bd4d2e37093250b2e450a97fc4f125fd4d0ea5a8384a673038406d850687fb04ec1a5879707460ff202ec4b72529016602e805903e14aa6020948c97cb135c5f24e2f8bd24aa23eec2490be21f7243bc3011c5d1f0629e88770f82213299ac56502c20532998c03123554cae56381472939028605081f0a62711e423b86430af542fe0f88eb3235536766ce90be9f3736747cd4d299b3a34a2984cd9d2ab935a66ce8d689b5736746d549799b3a25e2982cd9d292d492e6ce924aa6033674a8f52e79b3a4b9a968cd9d25a1497e6ce925ea2b736748ad51319b3a44c2979cd9d26e14bbe6ce94ae9d37367474d52ed9b3a52aa34bcd9d0d2d4b966ce93a4a5c736749d54cab9b3a32aa090cd9d024132966ce8ca4a5ab367498951f59b3a47d23accd9d0eb12cce6ce8b32a36736748d94b0f9b3a2c3a8d5cd9d235545666ce91588f0336743c041f19b3a07c2942c1f907264d0c94252cf9cee1c1243ecd9d036a46aa357cd9d217e107a30cc5e10d5e21f430c52759db2093c725425780aa095c96e4d43a73e350a5c7c183171d36de2f4927487bb044c049c3dd0422024c6db52cd851e482a960c25b24654ae612084370fba2282959c0ed09694abe01c828f04414ab637e825b06d54a7e12f9232a53b09d409d8990a523002c9b6494992920cd44a5528784a217ec10f800b04694a060189414a4eb0c0494f526d8bf2108a656c3391959496692c834f0692293a92cca0106962d82914c5fb0c552a563068611152946b60ff91aca44f1bf436044df82b6137a910c20106a61d7a90cc5d70cbd485e15e958ca41f11748d845b1879e16c43cd871b1f3508ae1a9822a9b9b160caa949eb9b9a27ac1ca89eca3fb0804099859f271a4e2a153c64f054d47ae3c585a7015a1f32867d0cf02c2158a8f2c6fd28fd47563688704a35b056ca2745938306164a8d2c6c706a654b285fc05f217d465e30f85dca3271e4c96051918b36554a8c7c1972609461e052864704ed45a6a25847b0c861d520f5c79903d5446e6ce926ca21b038c00f510189d63c7a87dc34b23cd43de06080b9158d20d628888350fb143c612d921ca1cf151ca1450cf8ac252b436a82f0a197044c28750759d72438421a9124a0bb00dc08c81b502910f962c7866b07c940863c3864f270d3fd63bc876d0e053fce2e481df0fb118761de81ca8c3700fc08e85450299173630e85cd0c353e6e2fe925883670d340d99404801300249804f7d80124ab26b9c0091ae53d7e00495289e6b0024a8b4f2b8012559278dc0092a1d3c5e00494d89dc30024a5c419580120652759c00926613a9e00492749cef00249574e6d80124bb2712c0092709361e00493389b030024aa24d6580124cd26a3c0092d153486004948480eb002403a4ceb8012524266fc00927cd32ae00491e4994b00249ab4c9780124ae25d2c009244d) (q (ReplayFast.packedGroup 6 0x9f4126836103a232b41df94bb1d3612fc28092030f36398a656c3d10e3632b495a83210f020fb43cd84b70a0132b6a07837927c238242104bbba40e0b04a67802104fa0f1498892248e8b0ab490382c104ee008413e8bbb044200349d0874484ef0334aaf82c1240e533c08380cd2ab2008413e8277195a45cc76b9205297607bc25f95010a02480c3cd8f9aa40b0efc95a9205248f12dc1f652058442002c0079205083d3b5e13e80210582533c656918707d932b66f88221244a00341df93a12a3e4ad213bc0cd2ab2481c16094cf020e008413e917307820f141e794bb041212fc06d86af0ba2174c1108277001e0bc41c58769256214025ddd4cf1be248941e242b1a8b645ca066d5b9195a0ab4158825f045e008490382c1020e13ec9a1827d29924f0c3a29203177638c406683ec97770ac490394c91dca2eec76b42b184fa008415682c12992481c65693430e8a4f0c08384fb299e0ac4a5d8209248d0ac613e82ad195a0d840e894c9240e4d0c12680210582041c27d93c30e8a480c1e894cf084a0efc95a8df906420ac43c095170e92154a901c71924060fb23a2c3d1299e1d143a58df12bee48943c083bf256a4e26193832104bd4d0e65683d105820ab4903810709f613fca67950b2992008413e866307820f14a5d93c301b654ac12f93f9045e4d0c1c583270bba54b4a97870708b6192435f9295271211daa96c1d10f3e1e02a95c3d1004209f41b0824d03a21e7c68d838b06421e0268dc77306fa0cc2656c2c1240e041c27d94cf004209f468d94bb04124f0c65692469db3290c19c834b1db1491e0e280db007a337c08e95289a3709f415693c3248e346aa94d31307d9491e15694c9240e0b04010827d078a0efca6792b5049a547c92393c323ae10946fc82b10aa2545aa8fd21900f9346e68d825e855f547c1578aeeaa3f0b241598aaeaa2f56e4a4482c92bf5544e07f80f703e13b96a9582c91dc9536e70493e12c7d535627f94e6a993532413e9187240e4f0c1f654c984fa3682a30cec50f014fe63b9837d06594d0e1e082e726854df69588504a6e7367420e5369884245ca867ceb921c210dc8a24e318f324bca703cc6723a134de1008e06996f475c8674cad83c2079c7184a6598fe32b452b499f8c721c7c2ee48679a62267c69b45b58b6a1b642ee41d783ae219a4cfcc8d14ca119c65b49479342251c19f899ea5cb10343035275860e302a46ec8dd1ca134be3428d2e9da308044a542b19da20a2c1585247a47e01f27c4c7230bb93b0e6d48ea085633b0c7c48e6505623e12768cec31da239141588ec6a12f49d475c4ffba48e39427f7ced11c8a10dc7634f899da20a2c7d64f5d807253527a7c13b1e331aa47d24ec39d860a2c7a54f0b82424992782cef7051641ea780d6af1f213b2e7638ed309123b2a77fc53d0a764372140cf4f05023b3276bcfe105023bda731cf9b083d397e72f8f831cc610ac7c44e5f9dae10dc2148e5e9daf39742188f789d8b1b6c36b85dc939713ac4e54dff9ebe53fa627c6430f01272e276954e934f3d74a9248fd8dea1bec3c048eb9b7e45ca163c63d0bb905a600c816884ff13ac4d34273a5ca06f40db94b8843b1d143a58780804309f4010827304fe272c10e920b001a23f413b82898ba218aa143d369211509ce010827d2786481c13f88fd1396462c128825b04423b14005800d001e09dc2e88645050e37fc4758c4f08563b5c210907104e6533c1634287a40e09fc14482871e79272e4e58ee7806609f41104ee585662ff24e5cc4f04fe481c13e93c31dca272c4754ee585120a1c78c8e55086e3d0a627c0212ab109fe903827d044200349fc8c4f240e09f4110800d27f209fc1438ee49dc7329c19c8a4e9db30acc6084b1b96363a1276bd09705163c026ffd09105163bfa157c2af157136ee6b88dbb1a3e37fa741cd810711272e4e5828b1e1610dc77f49cba17610dc84842cb9cee1c0a04ccf3b26fa3c4a010c27d043609f401092070132462ca83931119050266165809928c2097a495c92b20790b2e04c842504fa096c12c93c3240e0b2c110800d27f2272a735c6071645391e12c825b08bd320ea6794c284e709cc13b83870bae0bc24e5ce471cd6272c74182811fde0ac47f342cb813210949b988eb1db23a0c14590bb0562424203ecc830441008613e950704fa0084312825b231602649e192310442542ca67800f00fa23f416592190cc628e492e82f3065101f613e91871b420fb2010d46100fa09f49e1823b0132109401080c91ff523ae745828b1c95008613e93c301321094a178221001a00849fc8e47139639ac47580af1d073c2c1588efe91d7011c03587ad23323a0c15782a311d6256a741c957279a02cc7854e4784fe0a1c76b8ee71c8e0ac477148d19d063c1203ec27d27860264212807d11a2481c7fdc8fd230e3fec9b9c289050e39547a18edd1e320ac6a6482b30561481e13e923091a301f413e942f0442533c00792190cbe18f431c838905e6234431e942f189d3b6676c828b1f853ec60518d9e989f313c7f54e6b9f620a0476c49cb9cd60a0472548d184fa0e0c46882c913953b7e8d483ec813302641604e8381de03b47414ec59d8a0a241438efc91ff52bc32e42cba40e09fc1438ede858f290c16382c9059626b419c89a0858f23fc16482c6a4eb) (ReplayFast.packedGroup 6 0x29f2af9c0a505413a2606b955b06aa2dea686ce891a1955ce6cb94fd110155be7ca8f2d034242826c2cd8515dd44ee2e98628966314b489d49f9857a2cc419f89f8aaa31e64ab954eda0ce197a214d13f21ba10a487c4a95952a2c7c3098a92a1cb348426646118c2218345b64d8594fa0ad455c42b994fa0ae4557453ba1d614ec87240cd8e8e0332560cec51cd92aa62958ac0953b1bd49848f5e89031e146c242d780420b5a1d7c4d109010e461c88a9c87430ebc554439187420e423e0c02d0f8140862c7902082a30d640a849318bae24c216ac02105a90b6e01082da85b3008416c53cb8d3655ba7aec28f1eb946d60fd91b499430a449e544e389c632822afc05f0abd01ee03d8077003d446e111911a8ad708442b54d85868e36129ebc78d27ad513e0ff944e9aeb00846ba5131a9da52b2833c637226141861219550812300840484afd95fa168458e4b95a76a2bf458548b5972a22d48704caf995e12548304cafa0ce11fc837418f831e32baaf8d0dd21c614ec7bf4b3b9b9e37da4b6cb6512da0aec59d55838d26560a3e8c1f50fa1345e0c0938a993f327c68b83a507562b32af6c355145d434e572832c9e5f51841e14ee589024424797848b21a512062408ee4abcf293c0998ae6a2cf00f48b34b4da4b22d3268bcc7f07622bb264fcb1d1a2e0e8c64f55e59a060ec457455dfa0123aec8a390e31a3e3f5a234c469229154463c29510abbb3b1419755d587725a42ae9c3531a01573e1a6834b14dd298e1a58a62aa7f4b9c2b24c61851a54fa532c26b071529065328c61146a0cd45204c61867e0d2c6304a3da82e0cd41a58a3cab9b070c59955c9a08640ec24a9034995f32bc1c455c7824607c2a59d5650c912d4e3e68b529cfb39f4827548783864b42a2fc6930d7d39fe00c819328bd354682082491ce5332602385f1050531be73a84a31cfd2b7e56f8c6f18fe0e646644c6fa90e0e8c6374adf95da521c56f4ad595aa2b1257ec5a30b4e354256acad515f94bf60fc878b25f938fe3c58e3f078d34c63c286a50dd132ce6598d30960f2aec8668b06995f09b4a5983869123224463448f991f232ba175c26b070e0bac50e55c3958e159257fc209039110b60e1842c95ab2b7457f868515a946162a6812124993c565628c75075632321f0c78907c21702772cf15230a3b9250cc6d12841284e5098a1890730a8c41c55c186b258aaadcc10101f207c22dac5b50f012ed69a9917295372ed454d8bae95532aa4b2b8bd8ab6f07fc453c3a5114d564e0e19572ab1b39dc93755838d2204a2ab9ce771e4a1d043c0556f86fa0bbaab2c0a308ed557602c8234924f249c74955598b362f62aabc3ab2a1955362048f1a95370eac54d54b9838646ca5f0c3fb27e12a865f083ab15412aa61d283a31551212e3b9884a91d323a41e2511b8432446a97dc78b0e6e4bec9d64f15a1a6461478a4ad183ca029c57243a9875e2b0c1d48ad0951f160c2ce8a8e873b0e7456143578b360d5a560c52509b50e461c883a715814b961c4818f273e0e12879c3d115ca007c0f8812306613c3e0ca94bc89271cfc3804481893612042498f0e885b47d4a5c43e78b3a165454543578b4e2a4211bd0f3046e430421690de86a30f9c1ab834906a2296a1abc35718153bd636c860686b71b64972435786b60d5c5164e7d9dea41ac24b8ef88a3f147c0a5490582b6241258bc3cf03e116062c08b1698fb31f473e8439086a414a73ece75086639f2aa2c5d1084554b601188d584862352a8bcac715ca481a80cc40f003d3ef602480471f7916661ed85989e074064781536ba9d64dac92f501989224062a52d0911d1610dc85d53c99c124d4ca5652e193f627fc1a68a0ca40f17dc36f49f793d627da1d7c3a1075a0ebc57948d391a60002900ccdf29753e2607d8f88a3f33b14196480b82b2202c9e45049aa2e3272160cec50661008601082c08a3b529428e9048855b4bb48fc402180420ab28c5c1c30f013e2607a915914393b9eb1289e5027a286a76cc74324951c7e1c5871f1f11368e9048648855f48040d840219dce008213bc63d2796368c73b874b0e090336984865e804356e413b9207004209f4a6780cd25c237c491282af01663fea13bd207019a09f4970918b04a2542c13b85d91db109de066827d2316542c08392e12a5a13ec22783ed2ca246a413b552d819a09f497093ab1db13c1624391129db309f406692e11db23c12a95c7790eda1c12a8fc71f0e4635ca999c5f92665212e3248ee085171c7c1c542818ee6547a13bc27d019a4b841459311050209dc4258a2885173d6414589149e4b39dc3804d898b3e3622772c47f1e493b66adc8ed91dc94a6e94d87030da608e2a8fc6491d89545e53a8133163153265728364819b3b9c06654618e4a555aa1ac073286950fe0e194608cbb515c32e53f9a602032a9c4c18f03e2047c1c54169802605a23e8c1330fa14d0e94b82389a5f470c6df4cd199e231d43528cee996733446598d2f191148169c4939e83df078c0f78102a40757eca1f8a6c9daf476c94a4bbba5a21aea59fd3b9167d1d166ce8420847b091411e8e6683a3544c9808198819b0334aaf81d084ef3fec0b6828b1d71074613b82c1240e041c0669559055a1d148b98bbb03a2097c656cdd707d907461e882c1299e542c08382ad0042))) (q (ReplayFast.packedGroup 6 0x2b761c78adcaabb13ac7e446658eda1992a9fcb3b231953ce3b686068ae31dac2b84debad2a140a695cd2b1bd53bd62098ef4967319b43358b38a9cb446c7be54bd8ef61592a5ace09296715d48db542b801a50aaa4fc0a7158d4ff620584bf096e4ff2a0bd2ed0c514b7e5918752a5ab4dd48c4869b27510e060f8838119e939ae57283309a6b1d4c3ba8e6a987333c461c82bd1a693fbe0d281a71fdd2e4e5c98b909663168c2d08a968a5f56d459885370a5d2cc659890e292032c2448046999b9e149c1c283830d3256426cccd991ee146fe2c485a31625162e58e858b1625426667e96bf1a9d422622f845b081214122bac5750a4d421e0e5925b25a5316662c85048aeb373c8c64125824a15d221cc43920cf0bbca728d2888730e2497281e729ca10e2825c6b70e823e6c7be4d01a0ce196a3bdc7730ef21dec2da4cbd8c7652f258bcb1705e12bde6928d2319ca440457b452f8a5e436a63bcf9b0bb909fe13f92de9693190c8fd4a31981628c41ac8c768d172ff46168353143d16665a48a7f07262d2a2bfcf170afd0d06345859886770cec1a0834d066a32f219dc34119520cec680501f892a120c8434d8fa09640fa6b8cd7101da363a7bbc78f29e61e3c3734341981631e41a08c5e9eab3ddc18382fb1ea93dde7bb82f9203d32be96a8caf0c894216267872523e141fe591875091a336740f886af01c2007a050c8d101de03c4725409d813a0282322d2d50c8929be5378a53069a28ca4a4c949128d2a8605991728fbf46fc77b476f84be2c9230bc61715411ce63ef87390edd256e73d895b209d3b8e0108a12965b0054072956c947b505c51e8ee2964f2cb45934f158bde52d273ad597210a1cc483f4e49989e47c220ac1650829298e84490990912429a47dc8fb2c2a298c60549659cd20a8c737495b8856416a20ac0e30829055e4b2815712b531beb228f14868f31bc72442a5854a2b4c4f6834715e11f7e82987df1ce9404618090109a2b0cac1948ec503da18ec5684a7783da2b4252bc09f03e128d651a8d1514ee295a68ac353069634527a9d25d1b9e559263fc2ff06123d4a51acc0b18fe0d6451a4a77869a29da999c145036a367400f52fd8072558a476c8ed24994b4635b85dca367030405c8e6ca23b004419b51078bb20cda770d3330bba3b84a9f504ba06a127c8214f6185260e1a657c26d0bb93196aaf904e869f01847364337866e0d3a526d125220e123489049f7a24a3cb4252912093d732bc82a8f6120951df64f589f714ba0e4c526439f8efa0e7a02cc01500b1316e288855b2c312d1e27c8266869f0d3c5a34a2da2365572059d353016510e6ab682f0886b091c75b418598ca0612059d0710836527c300832e815f02cc057895488675a9c21a8eb708663a4a21ac439086a437a515c489221d191698685dc8c83003c1fb44a98f023e6c36f40598026066402c43559d8a0caa1a1c6410c8a46ca19ec46109510cde19b8343145a0cf4515434386aa0d0c62d4f9d89f623ba788c547236d3b9637c86f316664b4435f4ed58bf218aa69cc123071133d6ab682f2999b542c2ec4c8d85e2475c9974a55a7de475ca7e427f89de09fa2c0c58d0b2e16021cfd4b3199a0e7c68e42d185a2579463c452d9efe3e742968f9e86934fbc1a4460f99de183c67649c187564bf2365c6cb14aa32320ecc4ef03b126e64e084ed09aa26e24e0ccf513810ebe1d78ee51daa3c42585d4831cd524064808b0a9a1f135c69c4d0ba106007a67cccf9185a343cb138ccc991f13ac26b8c8e99b31644685839319b1442688e8fff22120454813561b8032586c0f8560f9b0a17f4aa854b38efa2bc244cc40729662262ae3c7470e8250fa76ac4a11da915be0c1856ea60b139464e41bf89d6074a0cac1950afd06e60df81b903e138ee1e8956d26fd0a063bc8280859f0bcca729304856b38ec1678a27056a29625f3c4d517cd55b608f95c6a0cb03343314f7ba2b20532779c74122362ca2777c79d0f361b02684c79d1a112d7e1b583630f3a1b4c38042cf859e2d7a748c3630e0d0b563fc82d4869f0d3c71d47038ef61dc43814c09831a4892597cc09165d16eeb078f5e890f41942dd8eef090e3bca308c6111d210d3e1a7956c9d973b2c780cf010922128c7bd561b8662064c7215619989e11d2b0bc14d2bdb070c8ac55c186f60bcc1bf82a0ab3745e43498b178246047c58b82ee9f274f5ca934a3b989e11ea1a4d4a307850cde1a78349066e28ea71bd5fb14d9302660482cf1c6d14c62988f929f5f1e643814bc989d6290a29dcfaf179214ea5a7cc7914660d545a7549b8d7e4e6ea7292d0989f18fc6274dff8c7e19d46ff5387a70e526c9794175826605d2863d4570cb53c46788848f218d1386270939b04fd4f3e104959a9813320415a8c08a4b3327426a8c90969b2d3492c95ed18e937966f294430cea23ba970d51d0cb52db61a892e12b824f3c5b656118e86460a1d9c6b90e0d0e9e1d983a7190922be08d88aeac1f191432088fcac070d241a78a52a29b0f443699308953b1bec54e4eefa0ca3bba309c2890cb5184630986111a313a463088b6a97933ebc748853922990b2e3cc82ca95432a845e455ff9a4a30c4afec2bd19c957e63cc8752abeb006493249f993f2559a6c2c0711ef929f679c81a11f3d0ae66c282b9059e) (q (ReplayFast.packedGroup 6 0x34ce0a1885b0cb600fc1fc863d0c36519472c943d07ee04ac19991a7276e5024699953b053a096422e84d126664f94362909ba15a426c2478f069a6700fc09584431a6652049de8e2326ca45dc92153bd93ae15cc13a8c01266648540ec93b922ea132a9dbc573198209d41998365128a48bc8db878518021b1ca348911216607f41cd89b090b7050c01f83f90cb25634332861b02560ccc1b291b7277a4edca0a811b266e275c13a894518021e3c100815b09be05cc26881d90f86443442d8be109994ede1e8857106624edc0f281df03da34cc0e491aaa77b0d948b8822f0d3f15c434f53b78cca15c4303869e901709d44d58945039e202a142c28521154e3e3cf95b49443288415e8a60a6e731e460182bd19294c8e13a89451802073c99192daa667275c49e8d708aaf26ac4eb8c0104ea25140ac86c90aae55521bec32106fa1e02982d10d0999412e4eb894504ea4ef44d55025879e0bb27c9c76b297939c60e18a9c9a6737b405c8c8898d733044c882752a8225123bec77d159d050e951814293b7015c70c49d18e8e412a309c5b726e5050e4e881432c0d0ab6273930483a7396c0b541438536074c0a184250c260a740e98c6b0dfe27440f794cf04b6548c93982b911e243c415a82ad13b63432635c143084a074c554c25b0c590e7e7389023085640920e9c29b053a27440a1842503a60e7c0e9829113a2050ca6784250cb6140498680df29763c2a0e9c9d103de074c0a191730cb2583a3becaab057a2b0a1cfc20d09fa040ca36950122e5074e14d829d06d62aa4021814322e6050cb5689d1299e07bc2128333052251b40e9820d09fa1aba0e9c79f299e1344212864b28da140432280df29760e7c699877d03a618347c94aa9955245cc0a14aa985360dac14886591aae050cb56829d0cb227441b295c71d8a542ca67925d2a4609349008fed1f920cc4a5a8aa918d548be4a28cc10d4a15ca4e8c9d110c5457e0e19308a037152c525852893a3096c0a1901b086515ce2b989d0a037050c80d9172a2774e3c0e5501b82860a74212961f0a053d5e32c8ec52b8e34d2785c16b2d59358696c83648c27096c3094d0195ce16446744c8983764cca4afc5911ac118a68ba917700c5050e0a1895f0c5231761b183d11a01258637e922e8cef03dc9db4629853a257c59b8961020e07bc4af8659028613ec31486f70c3e19dc5994629820e13eca67950b03de18a489d927721e20ab462e8d9f2bea34aa62ed2a118b90ab62a99425284e0ab262ec5211a1a1af426d4b5f8e821d1c9254a4b9496154a517c1c31e15272676282e72ba2499a4b0c86312bf096c0a1421d8386087247cc8f91911253644890b31f4a0bf4819494392be250c70f896091f328bc60595c518b922868af84ef09d62722448c89106120c0480d48919eae0bfc7b747dd86024072375c78f0dd5050e14d81428aeb29b44a682d314a5050e14e87dd112215d4a35865b153a18f435d93e502851f7614e8b5f112215d4a3587dd04164f9447c92b08fbb2244a1e85750fba041c27f8c6f2d311f764488b5f0d8a51748598fbf1d0a422c8578f070bc2008c3ee88a0a87f047492146c599821b140ab4b5fa87e15d41268b5ea8bb14ac04393549e4b1e74792543f844608644488a9ca5874b0c2e5538f829a04640e451bf8f2a244a448c29b0aea22447a64f738086571a7a6c79b24e61ab2448d3370f361964924845f08b6355c44882911e9a56341b292012b8e154a7a6c79b1e9a0d94aa88f6b83c617227a6d4b5287e571c38c95a50a5e2642448c45b08be1e6c448945d292616d2641d58d06d5301ea678c83298515d61488574924b24942758c069e8f02e4751c0c1003d15d614e85749cb700dc8e8941502320e0a54ed46b28da2a749704cc7a3a237b408b81192a2531ae75182bd198d2b163a3939b0d790e4e6358c7507262b12584d38f1b7d240658491bf12010e3e601838f18352a0e1c78a829a3f3d347b58f731cb6347c7a34cc798f2331c1cc8ae8a42f485c7e440e38992131c0718ce0992731e4a868c92939700f49a741d9939607626ddcdbb05a11a7e7be8b230d3d4806762908d9bf2490c08b83308aeb15d4a1e80169b77136c34c816a9ae3275c13a8c7389be30020a1cc730432050c6b88dbaa113515c16083649fdb154c01e8a4b0291361622f84bf08b5321ea868ce4990705140a3920095ef564422f4ad19f823a1c8468fed1a3e42d24e7d183071515d632c857506ca1e646c28f25139e07bc083960f2aa2116c7128500939f42243564575853619641998ec52b2e09341b08217139e52d4b0a8ad11906542c0838331272a15d4554962315ee321ab11c4fb1a56005a568cad10a12141422d961f896e005ab0ad42b029a2b9408d8330939f196476289cf299e542c92e8331231a1534af2d18d2726152a4e7cec507a2273ca1294272b6b010c3c049cf939e2b4622f86ac939f0f44284850508b612dc25f840b15a242fc4e7820eab2f19641e8836b2c1e116c59b5591aaca116a843c31f06420e0400e81f0953b2a7435d4c73879e05aa47cd177210e1dac713489189f236aa0b5c89118e605ac47c489182d62244639554fa2f6475c2a649cf828e051475993fc899f443426741d983b2273c26b954e837f06fc699510d81c24432ab2d3091aae1e02ab1d2910845) (ReplayFast.packedGroup 6 0x34e62a6850b2645155e3508557114b04ac13a89451356275c1008b031149155e2a6850b00860d6c2ab4b8d9a8a076257bc7470e82196412f8223222a08640e68af6963b218c09681e90cb2050c93882c78d723dcc1b241e9825a0b1c8d0812d25c204b458e86b5058e00f414e829110c607a4a36943d0cb62e343698fa7197a34e46fc4b8d8c4a4904a328b8d234e01dc69c816b215a374e2b985a7096934e68ba90c4971b4d0c12f42c7853a04b41638863042e072c14881e912b250f4a35946d0cb6431c2bb86390c4a2e34369914d1f4e342465e895f12862c4a5c6d4651ba50b1e09692e1053a072c4318217053a04b4863865b0c7251aca3682c703d22e3469c86d3229a3e9c4a19690971b431ca36943d28d60b1c5c6865b1ba7469c0b58cc104ea12d44d5813306723d6a5c6c6d319792c76863812c953b1daca7941e9825a050c9708959287a1524a36865b218e2a742bb86f50df607a40f183cf1ed6071c58e47358f0a1cd22f1c5e31ba52c760b5895f1bf92c4e0b590ac86af0d5c5c68a9692bf257c9dc8b1d0b1e2c4a17ac2f5045e591a85cc3831aee4db257ecb95276a2bf23eecf710fba42e2acbc7810c0e3c5aac9d20106c92e362ce8b8caaab05143ac52dfa5be302a5ccd0dd1d6a44fc8a18f9f1fa22e6429e8dd2825b04d40969554ab2349b422c5555a6d6218aa72c659295d3c3eb508b188b072bb42c18aea8a3334ac7878d21260a43940f68518a92341dc77b848f20c5250e1728942a86341dc77b84a1209d362ea1892ab0296362a9e7ca770bb14dae3128706a22b1adc3a0874729c93fe60438dba811b022c0468ff8999308fc664487d83d221f26e9c0271ba500161208004924b3504492495f8b3a257a7a9d1a91ea52bfe0c695228ea71e6c3a9451f831a2bfa0c8c1910a3d1b6636c91149deb19d477a52fb817e4f3a95cc7992b2548163b59204a3fb1a4ca4842eb85d60e220e8c0ff03a145a61d891fc90971de44254cc98cfa3322381c70326d53b663a48ed890fb077443e4dd38be24ae241cc09b22d119a601088388b170e9497d45819ba616042c546678cce19a42e74dab9b56097aaa0c6230bb954062248062a9c729dcaee499f933e4ea2a4fc40b260948be0f281ed293d0eb6093801e872f0eb41c8839715b543160c49081828e051400f4d3985e234e41774cbd94ee0cb2634c4ed21892ebe17882ef024649721cec39118d20e745d74a57997a295c6c54983930613ac27689849307260c2778bf2826b04d4a8345558ed64ac209ac12d0aaa04d4148865b0c724ea414e9081039651ac969917725621dac1968a39245e41f2a3ec653073632d499fc2bf136142062aa8cc114f6275c2b9922f0b3642023acc22304321d6250dca1b181515560968135053a1554268933f1ae23bdc24d90768ef71dac3bd4d71946a13b44e24555826a4cdc2aa4c59807a05322aaccc1053a04d430e812b243a275c4a28a7b04ea2c0c6b88555135631648344135826a218a8eecdcf197a4f8a539cec50bba3484311822f0812181a09accc1025a04d453d9426826b085c148812d026a4a44a0a924326fe006408c8251045e231c1c18f7d23b9115e4cf8388826b04d409689ef14720a7466089d7128a26ac13a947d1606155422b88710b7e29cc24d84eb231e3f247764f93ab862b1c7c942ffa07a41f417f9014a98702b455754b39256302c7aacf552cfd528619583291ad71dac6b54135825a04d49de947da45e1b14822546585e2063c17753b782d640f2977c45b08be13e421151dd82d634d6495894490171e3434142cd807a4bba09ad3bd101647740968291246604d4166480b99824ef4096879b28ca501c9db87530c461dcc7f684431a6a088c1178275101604cc25a5465810e509e83e903d0d330c247b14135810e136c34c8087207a3d8c7e4948905a604d29dec9c514f64ef29fbd4b3238529ee53d8944a77b302c8b582bf14371a2c1ac8a1aa5bf2b0c1ac89e6a2d7538c6405131aada0bb24afc5a712bd4456206856095e74dc42a747cb8f964ef45794f6b9ed64c227dcc65313c13d5e8ef861c9a8b102433a84c6831306240534acb87a20c8498448918b061674565412d853604b242dd11b2c6d04b60a18d450cb618f4096885b053a072c919927106c2153c8eb91a702d622446604d45825a050c3cc92df10d6557a699c4c703b134463128862896b12d468893f715dd34461698fb893a734cc2844519803204a428c847a81c741b4071412d825a0daa26cc9d309de13646a249d393be135c4e9412d84b604b2448c89121651f2e2c885a71a2104b61b5814310b64cd411d824d06ca0a74148829b04b20ccc020955f0f96196ca35943d07a233042b9894504ea48bc3c2812d08ba0fec4308c0125b2382436e840f05e64c244a1d16b003d2186363815b28fa1562096c4431d7640247eb8fa5222a451cb468c8b0be204b404947cb8cb244c430e8cc10086251413a8c01039e056c2a7850b27b221843e5817302663d5ca038e9f13ae250c27589629eaf13442218e1f1eae1e6c4eb5425a31a153a9dec58f15d54ede3cd92de914313a44505335a4e2050a999c4432959216e42d8862899f110c267850490b743c442d46d58daa4cd208ac2ff022934ce22194a090b70a6c0a1885b0cb618f431c946b007e34cca0a93a925a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c27d84432352119430b875702d6153c13583ad139d185e083844309fe301ca8594cf01ce185c2a78a11230615f44af8f71216a425474390b710b23c22508c4ff06ca4ccc9b893e1270a257c8564617820e110c21280e727720d941898f071ede3a1485780290c2d273e1c387732306389a4a7c02114211e9e00d87a705364f0c2a947a7a99e48943d34859805241623d3d4cf00360b443d383612786153c8c191d70f5f49ac63043db87b601243d747a785a21e9caaf4093808e024a3d3c365049a0b449e181072a16533c27f87a707861e7c68d8c6100860df23d3c2d106ca4f0c00d950b049a0ee43d3876b284a0cc23d3c10705a2110c12686a78e9e2f145854617991601ac3d691991b263f1c82c8fd48c2731841e243a989f658fa168c5530037533c912801a80e3273c1b2401ba4e20b440a18221001e002c00d8663020e4d9c03886d10d9e49943d3842109b645cc5e1401ba4e20b440a18221001e0034005801b049a0ccc1b286632a16533c08393a124ba52d41d487a7041a13f43cd8613059e45cc30b43a9820e1344a6780e724ba52d4aef87a707522a9c1ce86a717811e9e27d845b2882108a168c01b24e20b448c18fe90f4e460c7f4810724e2533c1508859041a13fc27e8f250ba209b4357816b22e65174aff4859a3063fa457e915285a3006c93882d10eae1e9e1d0945d0e97008487542d18036041c93882a105a214ee27e8ede85a30ccc126810724e21d5c15084d10e960ea45cc8c6f05a2327c7f788590a76165c3068b208e9713ec76f43a9ad5a51745c6401ba4e2533c00d836129fe0ea40a183c5077e0884aa88799001e18f47b987a68753460c1d4926b07890ea608383a909fe13f43ce8dea8753460c93894cf075231848eb84db172a454a1d4d18324d5006e938801b299e050c1b283c5077e1d2ca2083a88037006c106894f263a0f124a7c01b041a040c938824d042e0a3466f8d610a4f083408384ff2a16039c30991732bbe4c74693401b849a006c1c6810724e21344a8594cf0666039c1b283c5077e2f141988379129e577c2928527295a4a8425b80211546409c77f96548037006c1269271299e0d948768e0c929f0e344a784db192655245fd9685154a568461a4e0d86ca542c19881070666140487983b91a360b9c3cf8d211c1943ce1c6810709a2533c8c6894f09b624045fd95488dbf156c30086950dbd006e11d824d24e20a34212950b299e0ccc1b290ed0662006c1dc8d1b271d006e1c6810709a2463400d50ed8ee60c845e28c60a04f285c5f98bf52a322f527e6c76d0eea1d42789c6a52d093a3e01094848dd31d843744dd19a7613546a74bdba6321c1a56ecf9b0841185e5e1861726a91ac670493e108450e4e1c986b107462b725e1c02117b515fe6e286bc818f53f49ee857e8037039caef80c701ce55ec7478bc3094619f400d954897873ae47ea8bc31ba13a3e7898e931f8a3a04a964e53a9a23a3a6a1ccc91f99348e813906b05ee4422643cd4327392f8e72984a31d7d2ec638d8fe8974f0fcc0a14b8d990e348a552d5492d7e33f2376c60d0dd92a8e010948517c62a8c5d38bcc95332a645524aa3971a2f3455183a317612e9e1a68ba717e943aeb318bea89531d043a384a8a1d3018400f50df88ca43ca847cb232bf11f863f08b18981f303c84790eb0bca43a2847c5df211d0e9e1d390909fd73fac8588e851f7e3324857508f8bc243b2740d65321bd1ac63588ae6874f423c7408fbb19923f9a1d0c3a1074d27c6219941d085d185e4f892670c2d3c1624f8f04953755dc49243a7874e2a6aa47c16b1e05502e5de8399153d4ee646c8fe8a73f004caa25259a64249ba781cf0329951ea62f487a88c2707bca6786129d2f4e7c0834397872e0e724a7d3ef129d323e6479258959b51b4a1e8e969123224456653b5894a123c88953918cbe57dca2083f70c76002c9c8539faa42040a307c6110c1d326e64b950a97cf2ddc3278b7897cb2f945f38bf2959b2b342c88c9a9abb16446ae536d8b7216742c14ed1992e040a49fc93f1da14c8e0f68129221947763c485c29b133624b2d51a7892a39528a6ceb9047e3f5274bc57712bd391673284a31c893a3e74b8e8f09223932862c6610d7d145600c85152b8532dea568cb698ef070c63b504b8c4a117a1d4cda10cbe2b2c38f43a7874e0ea2812caf72a0d1cd63b087349da308147684f73a04a4e7a7b5d3130af1390ea0594ec9bfb2bdc1614c77a61231da69ec1b7029134e690c86bc97d32bdc3314b8d979a54345f44b1d802a527a57bc29b02592b16a4789ec83d307a49a1496f8b5216b42d78d3c83af075c18748df8b4e22a22abd337010d14664b78b8705a62d9a0f4d63707f104b609681e90e8e19641488863042e2c742ab91a124e21ae496891150d6e150c311825f1a72019403b844708a22ebc28c85c5171a412a2abc1e9163a218c32c85570c4a229673b94208aaf07a458e8863042e0a7409687470cb21a842ab954104a21adc348869306aa28e473e88a511be17222abc1e9163a218c10b829d025a1d1c32c86a115ee51d469c85570d7a1a4445285c90b8a237e0f184f91589229651c88a511be264269cc217053a0a4432c8ec506e20caca71815f23ba390a2abd2d100ca28e42ab9407263a4cdc27c81df24ee34e42a38d2b2921) (ReplayFast.packedGroup 6 0x379e0ec8dd5928a275c660827524423002691d1b328c90c561288df483c7348c85141c7a53a3302096c01d1bea0ef409687990c422c8c3aa412d877a381431385fb155a37d41de9337025a18748bb857f0a92096caee8a390a1239f2096cdf504b6007499b85092362189c2fd85f723665a0200ecdf5077a4cdc32c8e010e8e1d04702812d0a1222846c981431c0e189cb34924b0bee571c00e81e3079e08646f381c72726375418a89aa9c0f1acc6b94e01877a3804702c0bf293245d4b094e019bea085c1de8df51c0218848474e01877a04b41fb8143266e228428486590c4e37142fd82912652330480982f3023e577417741af8ed606ba6facd9f017e218a6cfd21d0c39364e8d88f569b1b03041fc477fa85609ea333c3651a8e0daa259c74f09661c5c38a8d728ccb284cb2841ef83de006a259d4eb0e9d03363bc877f0cca0334a9a446b822600942f787a310a6199c2e78d95219611ac06a84b29ac34f6c28344939ac2006c249836a9ac30f44a0483649abb533c694cd6524c5349e23a84869a3f421c58b4c61839629f41ce4c35986a318268dd6711c1111061f5844089c7118c2714cdb82b20ce4a994c938da6176a630c4f9080e4a0c99e84cc986b13e4203876d258530169b58b2497db01cc9314bdda5d62f66931810690fb564422f43ad81ee21f4a894071875a01c25e1d21302852f0619586930bb909a63198268973344745b64b95a41a249216ace6d1471013e2f9804f05a92b364e791528687070c1a14a4ba2fe41da4e7c9cf2c5243824e7c4a1093e3cf24bed4af0c4d1e068e48cc08dff14447f985c90ee657a2293c781064234a2133c301297d032e5ef897d09ee2f7205ac1e7264501c65f9950d17a9006e00d8107285e01c200dc0710036099ca1780b52622301c99a40b5803602d403880cb04ce50bca0f9291049a00f49888291248637e4a6781432172477c08e84ff09f6110cb2f8f6b117a53943d74267803637c403840cb8dee1bfca2493090286197a038c01b21e201c2063c1c1198d01c60638107003601c405f931080e3031c00d8071020e021c52591d080e3031c08380b5018e006cabb918324d6186c01f8149023215ec4af9415283e0d840658071070e2c4a038c29300e1031e00d80c7262101ae03592611b19031e06380bf299e006ca858b9524e2584c06f80db007a5064a9440c780364c4400d80b5010e331ca0f94cf2a16149c133824d0542490c6fc811d2ae6031c92c89ce8f5f257c5894267816a006c66394cf2522021c56684fb23061ebc22d826724de37e463047afa306533c01f94150f5d2b3600d8b0b010d149e05a81158f3a49ca05ac01b21e202d408381152622006a08ac0b5003609f4a6785270286186c01f83f709fe13ec14d9523283e50546cf824d0522045432c9592822b2b34856910f226a450c81681152005149e05a801b0a4e0934150803d173249c49a78ba9aae60fb25cccc07248637e45cc8ba926422e325d4c2a1180e55cca8594cf1c0a273e4af90ad139e05aa5ccc2a11bf255cca8584ff06ca477c9f09201155609b4a474527816a542ca67801b1732021ca15945304120edc2db83650a4e3a5c126927122ce536a293c01b1732021c1b283b728a650ac05a84ff243e093414691671c12149a5ccc0b52a16533c00d8b95049a0d94876908c972b3a6cb0980db21012e3684683649617557c7f64a998f020c8c4d247a797d618345f640b5816a43c400d40b5a85e006c05a8037044102d600d80bf016a2c2c126828f1cb61e9a05ac01b006e03dc07f8cc710fa07c405a94c890b3216454c47318e624502585c01b03820a647034af3873a04cc4a74a7d95e64f1c53e4af39ede3c1c0d190ac95571e6c83f4aa780422f4cacc8bf28037096c00d42d59c020a8c16a87e4954b083406f84fd02152a8e24690c8953f3014a274a5f94c213ac52f407180e20f0a54ccbdf09d62f72508d357028513062fe84c090b313942738bf28fcf479caad4645863a2c5a1d6c3ad0fce2f4a1d6c795289d0e5e5d48bd9057a2fda046cf0f2d42357200dc01b285e02321adc45f12490b463408cda811b006c91883970ca20b44046801b0072093405f828f10b2154c1fb83ad1b9e473c1c183890ed21dd4322835b15e52166126828f017e19449f187a781ce54e47e48fea872f006c01c83970441105657294cc873b008454c8a9e872f0e5c00d80ff01ee0b4401c824d017e0a3c1ce83f7088610541d6c16b075910562a78121192e5a3c232836523ae0794a7f88bd0e3d0eb600d828f011a09340738fea873b154c1684397811a1d5a1c8c391072e502c1ce43a7882a1402168c08d003600e412682d1044219446fa8757051e49c47fc80e718c6480c68f42d1811a006c01c82210eae49c412680e7017e0a3c6dd8ad115fa13fc0738d1f074e14e4aff919f1c6e5294396867d2179023691b801b849a08ec0738107299e006c3d38c07075a0b4402083f7084a13fc2218859194250f432d946d261a4e142a7895f231a023479c8f9f228606841848af9155502367b88e871f823c2480e909500520844046811107b5216608382d1075a01041fb844300361e9ca85824d0ae219942a7926f0c0e4f0c12686592801185e79c9141227e3ad46f790f8875b0b44020801b0f4e093411d93c32abe0a84603950b299e)) (q (ReplayFast.packedGroup 6 0x12447c74759882654ea329c1c3003514be0f381e103890bde0b18328856f013ca8341b58a2a1dcc3bc86490ef503ce17b8305206501be1269614809f01bc0798863049a0ccc08d8cc1051e0a7414c81c3006e04ac13a9243269e06d405c92d519120d8465b89451802013c9c993e328fd013e36382b70eae15cc3c286a512222184a3490091fae07f402740f380de046c660828f053a0a64921805d25aa1d64079947f14f61d5c73a857283774c84a9a8b3280df37b44318cc1053a0a6401b812b037602e432987bf0666093412d8275194a26ac1b2815927ca275c2979259127a01ba297d3e513ae09d41998cc1053a0a6401b92711322506409785950a5e2e942b986fb221e16cc41c406fa7ca275c0f681bb038600dc09593271912443403781d918e5329613a833310c639ac70483610d861dac9908c01128a17242b9815b0d4a2c0cb0289b1927e275a3dfc1ed017206d4660803700ba15cc6b6941b23421efcb18964109764c4a329c28f053200ac05c81bb036a330414e81c3006e45640f8801f194a058c02f81650f0230046dc805d0ae640f432983a5073626c432782d3057e32d48214db984ea514c431812b04b6199c9f2925913ae15cc2cd92149adb39d43dfd1c90fe229ea10cc219079e0f444d58cc11ada0a8c6e58db91b9219f416f8ccb05761efa6b6c3d11356086474d82df1ada376c6ec85df0cfa418274dc3cf183a458c60c4e7d8a92487a73ace75208a40fc3969042990b32141de8ac2866339ac19880bd2a150b361e781dd03ce062c1664e378bce092a69ec1191a7938be00d836a9c1b383490c865f0c764a849e1901a9c1b38342b8942f241a041ca85856708864c442a94e0d9be24f0c9654e05a41a543a68fc25124f51a5e34b8d1e9beb54bcaa84969823625a49ba4d0baada37d46858cf49beb55b41929473003d379e9b7925c8e274a4c3894d8d9b1a196a6eac1690139368e3b583211ee5367e3168eb69b2714f47174d23810e02fc02e92e1054131fe128922895b31d3432e4a6fa3e659dc47e865c86bb05b41e9835c94571b4c7d74a2984b6087a50dc44f2abd26de12c801a93473aec8718437228d231e126836a903316cc23d405d8102017403a904f0fff41ec345c49f20ed148e1de80810ead14867aa80c198fe5a0c7b4405d810200741de805d14721e6406084a6830f116c25b845e830b348428240c1877a017451c80c10e2e1e6404087548183020402e8a39077a47b400e81cd284101760408075077a01743ab93210d722db47d38185045e2c8c3aa8187018202e4aaa90d32af2007a1daca1b0d160d341a58a28830f0ef4040932100ea18748bb8147065a250caf24185a36645dc19740f38da646cc8bb85d880bb0074a1182e1266e28d45b683d1010201d400e81850a4246dc1da8523015202fc05c89c515ca16541f588fb00ba019403d80f3030e033c0f89135037656ba02ec25f08be116c02e877f94564502291c521236e0ed45b6808100ea007430e814d269e4dfc117824f28a6148c9b488fa8a47232c1f6452196da085c5b6808128321dfc3ff85210a46006448c47ffa3de53ec35e477f877a4fdc14781ca830b020403a801d077a422c1da818528323dfc1818c0b1d0245aa1dac21716d9061603a8081077a0b840cd818485c329bc17095cf2ba50b86605835918f1061684583130e4e0614a29942b269e231c86986bd035d061686d8f7f09b60c0c35e81850d26408a0c2c27d05c21ffc40c83d3076902061de93370efe06144d18081136e1422040cd230efe268c0c28075003a196410b91bd0286020402b805515821ab43c08ad89a47268c0c283bd136f3594a9149b389a2249492b88a09347498c0c2c29d0efe4cdc6918509114201d400e83bd05224ca46cf81430cb2097c6c68185277a31f20c2c8fb207606144db89b3134536363cc8ef30595348e3bf933711eb082405f8e968eff2bdc9068af7017e08241de9175020501d61de877f1b262bdc05f80752a46484ca67477f877a1dfc8f791b111ea04b4a7a8d8d0a8616ccadd93210aca1ae405f86a108860feca9a93371bce132c41c87831baa4e646b8827510c2300247ac3bd025a47bc3bf94f51b1a150c2d995bb2642159435c9535017e1a8469184cd24124cdc47a4d23a3de1dfc6c68543077a04b4add93210aca1ae405f86a1266e368a47ac4c71bcd1dfe30e812da34247ba00ec3bd003a04b43ab451d8f32188483f4315a932584a096c315077a45dc30e801d264237d4150812d0c4a094412d832f22f640e428e93490efd14761de801d264237d418a917704a2085c12e812d0c46187470282a10c4a1a8499b92d1028a09bc706801f11ea379a18ac3bd1bea04b4312801d018202e499083151a46147458ece6b06c9292eb3d95268a3b0c541de8df5025a007499080bf0c4a46cc51c851d1b1a1af43488a4b1321147699b86a11bea04b431280bf077a0074a9a851d1bce030471b8da3163938de05c83bd210256ec1de8df5025a147400e83150c4a4c848d98a391a4602e406080bf0d424cdc759801f210204a42a196411b4713446ea451d9bea4abc00e83bd2a6a4c8405c80c1025a188c591862521ee147496892bd23b2368a28ec6bd26921472706d0e72b85380647185152031348e18a801d077a4c846fa812d0c462c8c349825b1a45) (q (ReplayFast.packedGroup 6 0x11404787a081ab1b241e581590222085401683d9102a205c40988091156076c3b38b5b2b6203542f686790c620aa433848c181e226120d0c8c1034a06847a048c19e1a068c85b456b8be215aa45fcb9316f100a60148025005a3932459c7db116656c2426d5f11dfe14e48a147a98f522132035c431009201aa45cc6b9277122de01294de915340ac729816d1d9521969218df9022e1fc2424c181250a1294ac746e98eb61ba2414c5dd16464c243aa47cda222123489f477186da4632176c1e503be07b4ab6831f24ba0bb239ec16d27f51cee03a93c28e4b070c7c44713879e4e2228ac00f0a290e063bb83808d9748346f246ad838632aa2eac79b1281165e2cb85d48afb1de46d1456f889631ca0c9c19314c9147e2dc893e8a170ef457f44dda8fe4222231c38d1b75074e1c681d287a30f44b0d44158ef248121edc3cf25c90a5609195c084ef0a5413b43cd8016527a1c0c69b07010dc60e18cc685cf198c27f8af683df0d849f640ab8ee21ab459b8021142a33b405882e719c631d40f78ce9041a02ac60f8ae3109247fc1b883cd15ce2bec0e443cd8d5a008450a877103de2cdc60f8ced19d202c41738ce315c62124432885108c6135c06c85ab0cda0f3452781f50306164480b87db0ade056c653850b236e339a1b8cce9149e02a405f8ae72bce34040fa818303550b9e1068aa501be13f49ae949900e60964127942f192e38ec51e917c83df1ab43b88ced0042285405580b111c233c43c38c75149e557c32781ef05ce02fc1478ae72bce373c0fa85a711523312173d35d26a20a848d48c6f1e0507be676864f0f0e293c6b6829d1b9e4d446628ae72bce07d446f40b181561ab43b88a4f19da008450a8b372c021e4c0588cf110522b9c0f7871905ce331463a83932bce1c4c672886911f65652173c0210d5a28540f780ab1b9e53f43b88b37016233c48c7826b05ca2874173826d042e0a3c7628d8715ca337c1b8953085d7085c1368d8705ce3b141b841ef8ee21ab459b8021142a02c4678882915ce33a40c196010b0e33b43c981ef18ea0e4caf389d9126507be3568b37004228543b880b119e220a463a95e715ce33a40c196010b0e293c1008ced0f2602ac60f89d92aa622dc43680a9108e4fd4aaf8ce301be07bc0ee93e324ce35b46cb8df91e0107be10b871b079e3a5c0848d811d060bacadc926704d61052058c6ad01561dc40108a1503de33140588375841202fc92d40b18ee231d43568a4f2c022b9c3f98cef0b3e579c3939645040233b43c98c1f0cda2cdc4ec864f2322240c48689331bbe21c435080b083df1ab43b88a4f2c02080467687930042285463a81ef09a219fc26e925715ce579c2cf88a883df1c9c1b686cb0ee231d43568a4f040202ac6768021142a1f3c57380bf0a3e299c67440ab8ee200843568a1501560ef467883b7198a1c44676878718ea2cdc05f8afb071a307c336864f03de4d7467185af09ae0dd42c785a119d233949f28cef19a21a1439b8ca711724d84a0186c719cd0dd6388873b2c4e230c674884f262a11841ba857c83df1dc46768021142a02ac1de8cf10c9e0edc6628711071a293cb0089d91a6d02ae1c68771149e33b40108a1515ce07d40558cf1077231d4662818103de4e2c8ff886f2aa63d34b0041ef8ee22b9c0558cf11e9a1674b00417d8d7249aa055c77115ce169c356877119da1e1c3938a4f15ce07d41c68c1f0cda2cdc3278c750786579c055873d0d42334408a960113b2464448689331bbe21c4058c1d50c121f1c054870706662e740f740ab8ee231d43568a4f03ea33b460f866d12362cdc11d80e7117e230c46087c710ea1f54427888f2aa602ac9c5817d036258040ea8183015202c49ae8ce919c61c9426b90cd0d060f6c304816f066623ec51e952f0f3a4bca3b8cbff12ce30e451087cd186e0d640108a15074a1dc4b0087f32a1a26cc558477192ce30e43e68c371a0a1dc42d095d68ee31ab43e68c3712ce30e4682820d14424eb441087c706b207fc0108a15166e49cc3b885a7156202fc57d922526f604ac0a38cdf160a584a682ca21275a207c446882111560e941ac829e92cf259c3568b37004228544148ab10f9a5784510891317fd259e3568b37004228544148ab10b3a3412414d33710511f3635689670f9a34164708d048f9b259c3568021142a2cdc2dc8829156216743e64829841202fc02e82591d2d1f363568a2117fe1e5c2dc81ff07460d2c09987cd10524e5c0548821104a13443e387d5020e4c2c032938c960b01940f8815302dd2bee6b294ce92cf1ab44b3960118721e2c5108021142a166c5ff92bb06964eb426884eb136620844128afb0f8e1f543e6928922d1259e08a86ac86e30dc42ee84171a8d175610085d4807f00fc2a292aa815f02bc1ce80ad12cd1f866e884eb1a1d13563f084eb09aa2c126a2d2190cc635149a68be4929707d40fb81f9129536e600d83629adb0a446d04c83a2da177411782f0858f0b1c32c8c82858f0a7457b920d0cb20b1c0f74d45a3d223be69088ee9a5b15942b18601083d20a637888291a5932968d881428ceb19d447788630cea131c209841711de35146b68259194935b66a2867511de131c30285f9082e38ac12f4ca5aabe27c43564c89a48254bc3244c73896e53025d2c5171e352cce11d821e8f7f) (ReplayFast.packedGroup 6 0x46c0f38299038223a20cfc1c3136e097a0c2c3f908bd055e8b980aa8263252c0e78ac48253150c094412da5da1c22086ccb72a7d022e9198143043500fe025803f0d6e49c201fc04b0d1a1a4c9519471278600fc93886b5011602dc1988364811749c435a92a328e2542c26e404d817e2bec912403f809600fc35a9270807f013401f8157026251c4a4e84dc809b49c49e1828f056e0a640258691007e48cc11d92a328e2043435a804d02d600ec7458fc3217642ac7ba8ff107b2427a026d3c3053251c4add84dc809700fc91992a327860434045804b0d760d84a19812d009a061414c828f2362109410c88fd216234840b593e50a090616026812d00961aec35f8549011600fc0ab93e52896061447e415782d60f0c858404d80961aec37d803f24660d84a1986bf0a92256404592a3278649cc0ab94cf244a15ec309816b0099055e14c819e825b012c35d86fb12b2022c01f92a32786055c08386510af604b20abc04b0d765204045912503b23484049c1c311f9012e0d39271280e15242a1810d03424f0c0458075007e48cc11d92a328e206b4a9a804b02ae0a3c01d86490bba17ac33a81d91f32447c7e7910b200200940898092835b069c938854903424f0c03a92a3246e06b48a0849b1e7906b67cc8eb1225606b479941a7a4e213440d0808b0d424a8c19985430a921ae49e18075034e1e6c3aa923722823ae47d18f3d035b068c95941a793ae2514b4b878f0b861d7c4388c01115646dc29f41a181ce4f0c03a803f254651c402083f724e2468421286b911c20d941898fa30342110c75c8fd521fa00943fe41a1820e0a640d0408b807e51c402093c3021a1dcc3ba808b00ea1d0c591860707ee110ca0381a1a162449405ad55d15bd022e045955e809b01347ba408b807e48cc35d836128661afc2a48959021a1ddc3ba87690ee61a84951947100824f0c04584430c0e565c2dd8f5f0c86068415083c327ca02d4a679224816b274c05a850483431da43868299025a15cc66082750b1651f4858412d853202fc939816b12be42da045c6bf007e48cc35d8361286615243b4870d0d424f0c2e2808b053204b40cfc0bf02d642c2096c9d70ae6330413a858b18d23e6485382fd2051022e3b485c50d7e152438686a125460ccc083808b071a26c44eb85731c7e31a4892408b820e072c045404b9d163abc7e4403fa78600fc146819f025a012c0d0408b9e7a3ae404590b083434f0c14692710a9242c48a487310ae504b602093c3025a1d5c2a49477059a499a0cfc04b278600fc14682132546055e0ab8eb8833b150ca14415782ae072c9598f3c82af06847ba8ed3034e3ea2045c0ed02ad012e0869471254648cc9e1803f051a084c0839271079e26dc136804b264254d4968860710aa5a7a025d471254648cc9e1803f051a084c93883cf136e15242a193ef299e548ca8584dd0df649cc79e804d1eea3ea464f81a700961df2026c1a10efa5aa4858914100972cfc55e8d88807f084c1e7923304764a8c9e19471021a0a841db83b9007e006ca85895909ba49c437d854924e64fbc0258f3d0046257c7d48fd9227a402c8a5804707be044c151808b0ad5012e4af8ebc807f4f0c10982a107720edc1c6947106da48cc11d92a304fa0ccc025812b007e3af47378e6912ca39540269251091e03bc3f68ea91d621f8c42a8ec2807f4f0c10982a100960ee41db838d28e20434199803e82631524360403f807e4fbc09593c302623f6476e80ed009a1f2c15e85730b4e258a098c03f27de0db413e81311e863ba470882a30fca1fbc91c826304ca3ca4044862f08f504c609580ed1eb201364ab898d130e2674abf8821104a200c3ea830b05ba51840d6899480974f0c10982a1076e51c41b692a304fa0434098804b1cca3d447a58ed3054638448ce925080974f0c10982a107720edca38836d246608ec951827d066608446c18d7f1cde39a44b28e550be249443f687e3045236a4025804d1d4206740778e411d6106764ab898d133a067c0ce88a32afd0846803821328e20db49e1827d1faa0a8c70887e50fde494479e41319f5a3afc7ed900d1e86009402380ed04220a8c0458957130e233c928813126bd084ea3893c3021a0a6414782151cb6084c0869144842704349e1947125460854147829900820ddc9e1947125460a641478dcf079e0db4919823b04fa26dcaaf92710a860f2c13382131d723f54803911322720f6601280470be20f72109ce651ea23d2c1098f90879748248e781dd10190dde01d836d04fa099c362889b1bcd099e7458ff11f86427c3268e10842b010414782990056062c9d480bf261a1dcc3b487750d360fdc2ee92b10c0e102422181d92249076ea5482a0821b096c91990e12932096ca54810d24563af2086c267042a096c919949903b64ab48189149021a1f020edd0f104b6085410d94a903b645248f2861d0571076e1bb82a904b6526413392330bd214f40768fd5229a011c0ed437784b652a479e42a99452002c12d92dc84cf43c47d14215a1e23e8c12d94a91e7a068c8a041db84960436212862b0bf253c206acda7288a15a2022c5e50d1200943d48d93177e1cac394882b008a20b2047c039051e4f42022c7c11b6e07d40868267030221dc3448111042a14f401683d901aa0ddc31985cf008a22cc2f68936808b)))) (q (q (ReplayFast.packedGroup 6 0x6160e08c230e96288c0ff8c4518060d2c378882510ea13ac78f91911b9a2acc0c2919e83830e34611874b18060e3c1d183a51566467c10480bf254a272c81c41858a163102067c1c1030a033c62141859446308c6238359188a13aca86838d0e96300c1c783df06ea2aca067d20d019e13fc3a592f10309070612a8c47188a30c430681c1019e448c6228c310c1a288c61183590a021d2c067907905922e9c8a242c9988a193c470919e84ab311c6228c310c1a288c61181c106b2033c89184fd1886292c83c86a111bd070661884e71889033e6118c450f2a288c601834b019e070412a8c43079e1d2c00e8ab284ab308c5118c03069652643048c450f2a2a9499b8c3b1566021c33583a3026654547ad82c909ae208c5cf888f07721a0c4248c1a8383308c5118c03069652644838909188a08ec07382550ca61bf49a4857f272a311c1b282c1084a38248288c3f09a213fc09c8c42819f526406792270ca5033e5118c03184631249d68825109e21d4a4c8c450f2a07043128c3125fe310c552835b187630fc0ad928d00423d9c0678b9f2c262aca0e0ca231806308c62493ad103e223441088ab074a0d2c3048c450f2a311cb0e864f038123163c388c48063585c018803702051e3664a94391aa5182ea4c86530c5911ae1cc8d16827308040ad86c70f1a56fc9a2922310e221b402488ab108e056c3638201268a387c3c693bf0272137c91186870c1600942359536916708bc1168b23116520a699086071051070e0e18db885db070c176412d838604b2414c1c3105124de0e195e29267070c6ea491b8386342a47fc1c31be923f60e18e2e8377070c0dd48e983862d7a04ec1c30139237e0e189b691a3070c53743ad83860eb2063c1c3018d233e0e1897c8a4f070c29348c383862b7234bc1c30d2d22ce0e18a988953070c25445bb838616ea451c1c322610df60e1837c90ef070c833482d83865392415c1c314ad205e0e19416902b070c4e84439838610e2409c1c32ac920360e18ee08fdf070c72447ed838623423f2c1c314591f8e0e18c5a8f97070c77247c1838633d202cc1c300b11ea60e18a3a8f43070cab642cf83860b3a0dcc1c303711dde0e18c4e8ecf070cb0c474583864e6a398c1c320c91cae0e191848e53070cadc45b5838616d2392c1c31db11c360e1874483a3070c0e846ef83862eea20ac1c308291ba60e193f884e7070c13946c98386544a357c1c31cc51a260e194aa8cf3070c47f4675838642fa338c1c3266119a60e186ae8c9b070c6ce464383863e6a318c1c31ad118460e1924a8c1f070c980460383864b9a2f6c1c324bd17ae0e1915a8b6f070c2db45e983864cea2f2c1c325d904860e181208b9f070c8fa45cb83862c3a2c6c1c3235507c60e181f08b032bdc8d8442b88fa42b486e8eb521f210ac637447d8b024c5c2c68d4d0b3e352a132c53904c9064600c93490d7a064423e458b83860b3c00c8b2c8ad704f47b7453f83fe271a072c1c328a603947bd453d8c1e18445b045378e4a498a24dc3591591123e32d82a087bf1e441e743dd841649e49938ea303950f6630982a0855f1b443ec40678266167c1d88067236a03bc15743cf82660e8c7b38fab2a1a075403284d1148a563a1e5c60d14950dde0ad87971ecd006e3cc86b903861b4494c87052932006a1b6c00f05ca434a1adc1c30f3a526c8ea433186c24faa120c1c325da446c12f423f8476498c1208249047e3f4a120ceb70482399a185c01f04d6088216ed45b236e4a52166cd87045a06b2133c87f000b1fac8cc800484cb14dc7d242638bf211143154229a932041a10cc0cb2b0e261210ad3370a01084eaaf91728423303415e959c83c73bbc2e541c18dd21cda0d6c26d04d62b020d0c4552a01046e37e96688097012c0d08039016228a491b803919be07b40f3958301ea037c07b81e102361af41fc915106b5046e91880bf0072037c07b81e1119a171c9048c8f01ae556c26a83a302663db2025c1e1034248c401c80b119be07b40f39583017e51ec9578a2901ea037c07b80db01ce046c938804b0a86171c46693130f9a06b47568d431ffd06b633e808c823728a408d81a7886602aa08dce47043d02c60d38021016200e466f811d0236037c07b80db03c2079c9889237017e0a3c2e393131ed6224464781e2834f02c401c8cdf023a046c01080f501be03dc06d81e103ce039c51492af034251ec9889237017e171c9898f6b23422244647910915a106860e1803901ea069a058c1c3007203d40d080b1034f006c10f40b18072068451480f501ee078490e85c72342391c21980b083434abc01c8cdf023a037407a80df01ee036c0f081e703424c4491b8d230a924c4c0da85c710fa27c405841a1a55e00e466f811b01ba03d406f80f701b607b40f381a10706404c91880bf034e0ca40d6821f04be08440e081af0dde05ac51c8fb3201e3f7482182a30cfe307416f8c16842303dc07a81a1255e00e466f811b03ce0e0c91880bf03da036c06f80dd2026069c19481ad023a039ca54823b03821bbcae18a3924da0844aad92171f663f7481b90430cfe19a2108caab276d070654d8626835b174490e90d904be188c310955f147227aa0d3d31b034e434ca2d845d23be3a3405541a783861dac3b98603247a269449291c324a90686957803919be) (q (ReplayFast.packedGroup 6 0x337c8d4836505ca0de684d8fc90cfa1f32176c07b0d262ebc1768321063a48cc9e192a32582085c150955f0c6a02dca6290de8587348406f869683231e6c3aa407b86f616cc1bd861d06f61ae43a4874305860ee403d80430a4d01ee349837b05861d34357858b0e920ee4179801900f60644ad386b90e8609049689237020e13ec146847700861922161d2372786013c1df837b0d721d243a682c301220df2161c0210cc901ee1bd81910e9a4834027858b2a9e1abc523837905ca11cc76286dd05020b0c03d928107fd11ce3a68191241a0dec2c586af0ac50ffe239924c86f71a4c35e821b84361d243a1869306f64bcc03e437b8436024211ac6bd0da60d842918bda84371a4c1dc82f3001e0fe434983b905de1d243a1821b25e61af210dc69307720bcc00c95a705de1d3435e8d2107fe0fb434982f3023e0054177918d236e06441bd84b30d92483443e41918d2608d43a487430c824bcc690874d02fa173c91b83f304360ee40c8421b8da648dc10d934706c22f6c63f8ccc8b9f08d43a487430c824bcc2e7874d0b1612cc34982350e921d0c32092f31a4205f40c8c19107d91906349943305e20ee40078220846b1a4c35e82350b6750cc1dc93c32a9d08d6349823527860ee432082f2846b1d2411a87430d261af403a86db064216cc1bd86af148e0b9439d92730e4a08849889347001649344618ba51bd624948b988fb20d11cee3a684b315991bc6a5883ec8d5f0ee49c995d48c3b086c90e92332ba908d63a486930e86010c2e7877905e6005408f82351bc116ce8db918d07721a4c3a48743295a1b7403a8d21281e1aba0c8c7490d260bccad381908b171a4c2d982f3001e1d2439d858b0b8a13e41fb458b8d2616cc17786f10e921d0c97985270966162c268861c8b171a4c2d982ef0de201d419387490e86149c2c5929f0d2616cc17786f100ea0c9c3a487430a4e162c179800f096608841469213044f448c8348fcb1ffa44941138f2c8e771a4c2d982ef05e61bc403a801906f6013c8c683bf26260a3414046f18d2616cc179800f07f21a4c2d982f30d720bbc00a811f0de2010c1b546f18ef20cbc0218ce08c8f27d44f6834d13cd162e34985b305e6003c3a48743009e191c690858b0de2113c1fa86b90c211bc63a485c5041d191e34985b305de1d0c3a484b325e6149c392844f280e18764fb8d7120ee126483d45cf877202422d9c3b92a0d158e048807489c313844ee834d1371148e31286bc8967013c25983b9019112ce349804f112908d688d823487ff1d243a192f31c4a4e1a0c8c019270e0642138c6670c0e09c42ee43bb897a106a1c7c7410e8e205a022c3ff008906ee1ff87da81d70ffc07541b787fe1eaa05cc3ff10f501d63a487432315013e0db804f00b901c68b9845b0155013e027824d1abe52a430e404f877a01d40a180b9071e01c41dd82a1009e12cc3cc86b9037647dc0e385d108f659f2259c071071e0ef403a8143264202e443182170a460d9425986bc8a471a4c3598b1c877701c403a8143077a218c10b838f077602e605c95f307d912ce1c7807502860ef403893211cd60eec1509329009e5a421ddc3bd00ea0a3c1f681cb0c8e506c40c438f8a4606da10cc95d21a508563cc84b28197086406584f309ea2fca0e4c021130506de0389506821309943a54071817608240389175039234a4a5d40718ac604ac08484d104124cdc1c683bd036e085427d89371d2e054c0328021154e253ca428071134e0d2c3c98bd4842b0ef42b181b707760e34010810909a24cdc10a920d2976037406d8aa7129e521484082010e96165487d85bd177a2e6c5e5886d2c4e211c5e8931508c24a8210ac2150213082405d94b7038a082405d810901b62f640838079296e173c39d8de3210250642d9838e817702fc05d82208c6b03d4025825e84cb57c442682651f3d142e378850a8a733a4c75a85391cc116bea4385dc8b5b34bca2d444b8896276a112c5f90449100667584010ba217dca3685ab0e82462a200cceb0c4e10042ee45639aba4892250c6ff0ed612822b0c5611ad6158a2d5c7470cb512863b48f2088db063446d44018c7252e21ffc4011b3624e423683ff094238e4716848d1c3a16ac9098d788b5724e423688551c2a17bc1ff8e390b5e365421887a310fe36c22d4c4432361128649c846d234638ca236ce0b08da127c7164401927211b42518e0b2abe0ffc2008e3888db0ffc71c440188da110c22784511c2a1004719446d8946382a200cdef1af10ffea178d9b094247a41ff89091c150ffe49c85ab094218d42278443084a385490985af0b5a11b41ff8401009235f2236c837108211b46d08dc6894350bc25089390b5218ec42a955f24262bdc27d84ff2a1625bc3bd85668b531284a1789390b5216aeaaf84a08b53484c2d785ab0b522bdc27d84ff2a16533c69f896f24ee4e1249fcbdd15ed1286a3c84a11c1524262458e1c8943128471649078f3a4752415c5df047e47121c0c77307020cb23bfc4fb15ed1bc67828aa321c1142e3bf90dc89af0cdc3f88b6c883b115428443df8f9a44621d7c7cd225d0e3e45a882b075d0dd6326841c86b7033c4c840d3abb2034a164c6a502663e92067c0cf1a1909560b08c96830b061451f8335146506161a5833f18bd033e0678185022a310a0e0c5a71225) (ReplayFast.packedGroup 6 0xb9c2bb8f5d00720adc0da801f012e183c38f81670aba0d942928a3902d6314a2bbc5610ae20b9c1f645718886171a2b0c5612a76445c29186ba8ac352b42508c3505ce150c92785768a4b4ebc2b084430a99148e29285710a9a4c740ef92770a460b9c35c879b094230d42bb94ad0fc6142a2bbca3906ca594490496308ae34c740ef92770a46501c22185430ac11496a039337094230d41738371283e11dc44b85248ac70a349884525a63a077c93b85238f360b9ca464521abf623ca28dc2010f1e170c438885d27e21f1c36392db0862546a20cc79912810a962bd85790eea026ca6b931282130a941e986630212106432f863b002d1066224920d164a13ec07f804f0ede36aca2d803902ce1ba2084c2a5241a198c20c874d02123834a1794ce82130a943318109009e021a084c3d3054a198c20c874d02111066152920d164a0f4c22d86250cbe18ec90c8d6d0832347c98892310d7a542c2a6810d065228e42434419854a198c9068b2507a6116c312865f0c76013c9888fed04ca0b8420c43d3a7860a9657b82a528da35b490682e7053a0a6ca67943d08ae4e14a9187ae85ff110c21192910a990b0605f8c06854b19641528143089e0b0417f92b907a653fa17fc2a515ee483447e83d305830a940a184430cb22bdc90682ff0096445435c836505821456b47833b82be326a17fc2a502862bdc17ad20d0a290a9614d877f05fe0a9417a844f0676099428d86231a19146e132908f05c21064a069430883350bc243433b85ea113c32c8af70efe16ac19d42f5854a0bd41e9c65915ee16ac3bf92710677148c3a28f7c85eb0a74152927105ea2bdc2b8865911fe0a9417f920d0efe099422d840d1efa542c2b284190a360cec69342f595ee0a9417f8081241a1dfc53e92711b560ae2152c2ff0cb22bdc0408d6d241a0f4c22788ff0a4a50bc2a794cf2a1629f492e82b9033e0bd48fc82a50a421df2292d115253d0f4e2a9852325a10bfe57b80811ada48343bf84d105ce0a746fc94cf256a149422791a10c36052c695909b0ac60f4c83b82ff1121158e2b1936d19b2160a2b1c70720ee26f467c452595ee483414e8659299e14947be8523007a0a740408fed1b16005a291d20d0b561d0429145258cb235b42e9852525a2348a292c5d3010237e4a1f869e8a471794321845a8a2b194c91944b3809e198a173c2e70e164092173cbe905ce539a16ed2950ab60b720dfc1bf216e120c84e447d85020caa239c72d214510e6010867f118110ae0598d468833591c8fc43ff89e256fa16ac333042e093c16a43d18bc222ea1d3d12b0e5e44b21bfd303141e0d645b742f7845a0bda1bcc7990d722364a17874e869f145c1a7861f1e350d3eaa6845c864307d41a995ee863f547c920431d95ee1002175c52520e2475a0a7c03d0d7e013c0a7411b82360baa176d489030a0af4773411b9656046c163c6730a01046e3b696690bea1de47af82c7023600c6043820900610b1e06f85ca823717d4a4c966902360b1c59582ed01ee0c74b098090863b17d4a4c96690bba1a4459582c702360bb4826857700123d7c957847d063a48ec589431dacd252642fa8b2b058e046c91b82ed8bba1a4434980091ebe1db43ba94cf2a1648942bd94bd077610ac1e283c3032648fc13b86f0858f2cac175811b0a0219cc16342eb8eda1de4a4c957d2cd2194c3824255aa16059412a42c78bea1db4b3492cf07e50b0e009834e83e31ddc238879d0a01014e82681f080a3226c0298050852b152c301901a84e3180420c8515003d07c68c58f170f5106e68f8850a80a301440dc41978b32065c542839916b9065e1d18a8283231ca407c81011b021f02025c07b0d26012c0ee81df0322065c38d939305e6006498781f10d920a8463041f1832e1a4c38d82f3001e4e4c38c87690322012c106807b009e0ccc9518a29020e20e4477829518c63dbc04690490fce428a0cbc191009608340ee807b009e065c0f8879906d64a8c12d8107255e0e24ad38270852b2b7c7e4955d22522b7c448921726d909c6a9c8fc9011a42b20f8c19100f61d520f0c45f034d065e0c8807b032e07c43aa807b0f321db43b58783009607740ef87290d92134410681e103e6013c138819100822b32138c36b04b637e41b282e522e20ccc34986a1061609c411083fb04da0bac2ee841914fa5aa42e1887110da22ac4238b070ebe1bac5808ab50eca4ba20f8c197009607740ef86c9032201ec027869305e6003c4408a2907da0de401f4197809607740ef86c9032201ec027838905420e749c98a7c8323012c0ee807b0d261d1c3a08d6d175e0e2429383ff0115012e03d869300961d1c3a08d6d058610e41908acb18ee462c67d819107120bcc0078091028649c416383f683230c746b681e702461f0417694cf2d1e325c32f404b8d2601ec02782950096566c3d087c10c8a0c8418f871b03e20f441bf819705da533c08591d1246200e4a548c9721be0d8435e819107fe1cac44c83a687ff0d8402142ed9d06498a025c04b05da037414a869300f60a8495183ff0e3609b42ee84730f321bf40498643196e24a40ab447386ca0dac10b8d8687ff01ec17682a1052a0df644083ec85db0a549188acc855704cc155429585da013c03d8693255e48cc9e192a32582085c01f950b052a49c408185b70d72))) (q (ReplayFast.packedGroup 6 0x182421b95a8895b1094553802106960e9442c950c819700844bd834b074a032ca86449181ce541a061c021073a04cc1d880c30e4e2a9c1e2890f1ede0ccc19c834b10ca2eda061c021073a04cc1d887270f3a0f147b78087018649cc09983b112f60d2cabf878b104a1f542c989810dfe46b44bf40c3a83e4a4439383c5073a1094073806901864e040568e4a820757b43568a1d0205122e0108bcf17de0af45d0448994720152241d43524c5114e32787870d4a120c42f86830ec2114a241c6a50eca1d8c9228d3088a7224c39b444b8d4a1bb221cca4919aa1fcc669441d8b721f3c43343cb83024dda129c4f1079507266e286ba806b341c909803481c342bc85890ad0cfa2cfa01ac03501c252048508b9503b10386aaf803528260724906845101c224ac850926318c60764a0385c70b8a51fc0ef876b04a60b56ab8805481c31144906803509b2428201ad4112abe114c2288447087200d4266841d008500d6a08955f08a6483422380351a0e10e4225824f03ce07b40708707248210042ec93c30a861ad4a32932281c300d488694112abe114c9068d07089603842a1812729650386683843901c2079ca0881c92abe114c906803508964c8c69a947f04424c8416a8054889715243838d34887300d410f441d899237fc26641c9839250ea202c1cb2ade0e720e4d2132142483457b82e703911006a9788bc86f71a4c1bd86be829f4834a1d411d823a1a440a742c58c4a28aa13ec0870589099e33186d30e6228aa0c2c8fd00a903d650e80f50f4103be36093251f49020e18283031f4901fe0c281b526e60ce46544055800609f49a38e7a800701fc200907920d209f473d868100aa10949068af720f6177c0418fb7047e000caba828f10fe00147f0408384fa51d473d405584fa39ec01980ef00aa093c04140ef80fe100483c8fb70be203bc001829d051e41ec7f082671055000e8348ef7000610e2077c07f04fa39ec077943b209d01fe13e8e7b293209f473d840500fe484c07e9650880b09f473d80330aba0a741fb943088070a5c055407f84fa39ec03f84252876413c077850308060a5c25b90630916112c77b440384fa39ec12e886281df41a420091c080ff01fc13e8e7b01de413c9099413287641a49d7855d20f612742418ef70076418a077c68b20f62bdc055407f84fa39ec03f841d24261424827855d0ffd01fe834840109d222840ec855d2c8212b413e8e7b088e416c01a84010aba41ec83c906900fe01dc931407f84fa39ec03f823b11ae21fc12787a308063eda001c40104fa39ec01a80ef00060fda077cef720d203bc20090790d02008413e8e7b006a26141fb906908021574289440184fa526473d427d84fa158c1218404850710046e286b328d5090e12190792abe111413e91a320d20084141907b053a47a41738d4505fb02446994283848641e4aaf844520b648cc1288fb70be6012413e91a320d203c411d867f05064abc7f0427d9dee0bf4834827d0873125c827427d85fa09f483d93c3127e557a17ec24320f2286ca18427d9dee090c83c850f2395090e1218491091241ec13e84430809090e244907b20d2090c24e8ef684870194248860908be01041218fb708ba0184302848920f641a433d800308720a6415b903d1ec603c44a889a905fa04cca13901512c61a4c759804f0bba4d647dc449189221224aaf9640892302ac21b904f091241ec8d88ef7092214948314439887212243048561086e31922b0c8c900422f7a21cc609000610e42b090630c12000c244907b04fa215482784a325fa3bda2b0c48920f6158413e844322dd09f6244907b0c12019482d845b1bde09f477b45618c12000c21cd069091210e483d44898912158414e94308ac312248278561285e3bda2b0c48b229e197a244c6092abe01042ae82208487090c244856d20f5090e2b084d10be2011c12182230c12019412f876f01e21a046ba90d5051e041c4b94561a0c617c402382430446182403290690ac21dbc2b6907b1192177c6d89061110e43543da828f1dee1f7c9e2456d84461824032876f04be1574aaf82911962413c86a87df19851586218843720b6215482744898c12124477b8483091241a4827827da0f246c42d484250006416c7ae8fe10c664f0c2ef827d053240f433e96bb1106222c32b873320ed15760018af68a4b21546f7905a8a27127483d450f943612748344003a41a39ec21280e720f2149411d855d0212144c83d8003080b1a2c82740038cfa177c2688de90b52455482d852b0bde4164b5d88d30006009443f88891ec61e8c42987fb0a9215146ca840505b20b6c83b907d20e619bc0ad80d903fe1234343850f0ada405a2aec55d1dee15842b1d42f20f515769068a448a273bdc084907b0a26128c82745138a2641e2292c5250aba1584658907a8ac341a424c90768abb483459280bf20f239ec08484ff20f619f41248a931716167483b4525a41a3bdc292845f209e04248e645259dee41e45ee8513a41a39ec01180e70212110c83d905920b5103ea7587210e3a465a206cc97020906d60da8a6d057a294a0dac0cf0ae9025e04b84ff0b8d025e04b924f246e148c2508c3528fe1aeca2b88f70a261a3c23a81e503da184c292932b0ac6029a04bd24f0a46128461a809728ae11d204bc52328fe15842b8840d081e) (q (ReplayFast.packedGroup 6 0xd2c02a41f5831a2fcc0fa81f78f3649cca8341f597662f545fb81f5031a2fcc1b28a1703ee26149f291eb073907de50b81f5031a2fcc0618365214a2f7a0facbd51772285c19f8054831b285c5d98bd5069606340fa859d073907d6027859b17ed066e0cd839c831b2ecc8f3818d29b9066e0278bf6831b479c027861c818303047aa415183ee02b42b841399dce0d6a057ca63203e427c23f9090810b021402780af0272166c0a883ff16d10546042815127ca0d9a0a8d3e516d904e64ba80af968a02bc2cd88f0815f02140578139033606340a888be83370214104924e827302141048139249e2d0a09cc0af027206362d08d0c827302bc0428b8106fe16245c4818d02722de40a8c4ff275d04e63708209084a0fac31695a306d6414a057cb45010a4f945a194d50336163c09c85750a7a0d6405784a1031a054424d88210f8e217445581f517ce2dc45bb95b702b61b1c48293d92336525401291b90f7614d20fac49b104221743068b83120a10c49f840af815e2dca09cd3e5168604e45038b6704562d4209cd3e516865354250818d02a207d409c8a0116da282c273857682731e1424d8359027220844118b71170622ac44784e70c9e4f520fac15116c22dac2738b4316da114c5a54151871a548c59341398d8e07fc1ac81510f4a04ac1c6954a810b02141ab813903ea169c54989e3150a045432781ff1686229c53f41f5810a0d5c1f3813929aa2a5c5c88a0f16de16443ca81f50cde04545a186c706fe22fc3d281a51fc90f9e0428b311516169c5c0413987ce02142d38974810b04e404288f087ff25c41698b8a810b238404240af8c1a2e1a042c3ff0b4625b41ff8591087614640429407094228144ff8503015e2d0c2ba86c7123a27ea042c3ff0876164428c9407010a140c22680af8e32106498e88690d1207743678ba4810b021438c896b16c201a424f8419015e21a224fcb6112d601a4042853d1b3d11365a1835906cd10ee3cd85910b4610ec924851888771c2c38c896d0c1e2db41b343ff82722a443cd927307cf2a4c54282d312a902be6e186890ef21b3c728882d015d0d9e1b5805482731674547859507ce1c644f1820107fe05f45a1878f152613acadf8871107a22ac28b868102722a54341851b2b62127c5468a810876144422641399686278c47288e702722a3441a836700a9145e54982d315090ffe32589e304021c6454984eb0cf6145c21283ff0d0621a435c86890d9e1b4c3158e908d130874abe926e8d072a4c5a18a9527ae1a061ac8a848a2f1c645438517151a144441a857b1b4a1de46fd8fb08a2f2a1c0738a930c96239447385171512383c59286090cb256345428b4306b204e228bd20d01be13eca778b251efa145ca178dac8cf72a4c275867b1bfa2a1a33dc95513c616e421280690a120214755466f971212845c24569a6ca007a1efc5691d9640aca3183de81c305ac0704665a20e2db232bd3a31b2d191637e81c8817702ec15b464188ba249231ad3bf24fa16fa319d23500a918761d1839c8c1f0b9c0be460b8e4a07220b2c16524150f2e1cc83ca85270a4c8c346038e464f9a2c9c3b10b250b161b082c48bfb10c4b5d412d8d9e04b2060c083018117ce2eb89c8896702fc25940f581ea498a241d20d0905132639184c88be3082c9bd44198d7210622c0c581019101465f68050877717f41dd421b8d72086a2e7c07b28fd0b0e00582c286db00641b640b181620ada24dc1ff09350f3600a83cc823b151c08e45cba752062c34d83828b87246c58b44cf899e14221d4d20d07510d76181835c89531a2425445b386662e621d6c42513e100de01b83ac8b5741b411f43698ca60da22ccd487288d162e0ef81ed0f81160e27c93ae83ab13e4a03418383060c3a0d5c59b2d3505ce438886f0f8e47fc0b981d5035515d62ba8a0a8aef114c4fd4575941a1834500410581be483420392c7258a116495b810482cb0a649668dce82c3483406f92c502c2059420643c18782013c1df45718c9e231207ac0fb01e90a4e14995728adb4834055456393ea0d2c57845619a5e00422aec28327d514966df80708a2b2db402a450f96da000a21cc48b10c5107656a8cb311f2107421c44d9a8b601c2266c6d32b990e5e0108396899309b41c244ad8a1a124492044ab8ba61b3c5ed44918c421f2a245c5150bb10e863698e6c86031ad469094b884a711d49cf84768197404482b404586020112061c0cb084a0084061825317e62164a938879104e4eb45ea425381960d4c352802101861834115825317a5030e06586a50f0a030c0108a1300aa0d94393849109560e741e283a103ea04cc85994691ede3c4424544ab884a030c06580210e4e082c9d784ab0cba4a9c31384ad17aa18343279144895b030c24880cb0d4a008450981ff074a2fe411587610d8e1834a888bef0942163c5f844ab81961a940618021142601541b28b250e4e12ac0ff83a517f208ac85986c70c1a0f045f7816725c6541c07c8652895710945ea860d228e526430584ab1d75124606180cb0d4a008439386c1228612442d08bcc895701a44bd4491818600841d293ad0456208441787a68197030c010950517e9030e06193e50e4e030c55382010042109424880cb095a2f541ff886f10862e6c33684f104124d1c3318e972ab2193c05495eb0956) (ReplayFast.packedGroup 6 0x3cac14d8214846717ec31341eb84a208cc15481eb24f50eae28283c48577002431341c187724c7a0b0c08b00a904160828cff13aa0aec1ad4105856604140e0920d017e39e40e08105041202fc1e78cff14da32546a787e125760efa082ca6d07ae33fc5368b0d020a35240b08d4f06ee32520b0c1c1241a29b427f90a50e16354c6aa86c72afe0eac48f88210c1221745f0845c820b2c341ea8d4f038204143f08f1f1929041627d816102090f56a6a81c187aa35545368cff192a4eb4412874b0f16109c0e08b0c884f21d421383d51aaa4f946a789b32c65109e5368d5319fe109c1ea8d55019e1d2c64a878d275a2444adb83a52c1a20943b08d4f109e380c2d38499091a2c3498a80bf26ba34ea213ca6d07af32541a58cfe87ab29b467f83d5069632521eacd2519fe013c5868c950746021c9018f6f07aa022c5368d0d0e960ee466b831919760d846a9879110923e8a1eacc9507964cdc02e8d4f031a1394ae543cb810e480c7b143bf809e355218cc181069607e41d1815905be0c641ea875b0eba0f5c1e5408b811610a21c8d2c925ae0efa145c16b0069050e8b6828a811703340a18431011610b40668391084e140406f866323d21cc4afb874700961bd41b288b31c124e4400b4431819a3294918442d8722022c3298bc3268d0e46045842d0ca603240668431236232946b684b30ca223443a6925d07222f1c0554431820e10b60668a11268d109e21386630f3649cc214d507084f0dfc0a1d55f028510162a98265019d03be39380ee87ff0ec4b6043e78e2e1c546b994ea87c71e6428e84a687a70ee493343cfa41a26ba1e2c1d92d450326064828285fb1e044ad40c9819a2bdc04882fd0c4a033457b865d078a013c3a386230b320324771848685fb18940668af70cba286ca0391a10cba013c2c082f7143647a456c82fd08090f1616e86fd11d219121bfc0cd15ed0dd68eb918d20e22cea171c33325ed0b0626d82e0853f212c140920683ff218c5b581ff11c20a7c5498a0b17161e5c1ba41ff853e2a4c5058b910f1607fc5c5859f058107fe931829f15260dfc5bf8a0b03fe53545528b4316ee2df41f18ddd104a2e0c40d84a105c50a7e14f81ff16850a7e1e78a0b06b22d541d293ad1042207c455888d010a0a7a1bfca0b07ce2e2c0ff8b4306fe4cdc5c8891716a90dfe50581ff16861e445498375810a0b064898b5483ff07fc852837f164907fe1e2805517160f140ff83d316fd07fe59283c50f2e282c0ff82c106fe2e0c0668375010a4e5c2e0838d10f222e44138b91275a2d521f3c3c507a7282c5aa83fd17562a4c1e7c04f17210f16ab58a0a86ff04545aa8b6b14162e2c3cb834b24c60f3c47a8a9286eb16e4268816116f50b060428a0b022a2e2c592926306664a3c8f38871071a1f1c21382c1100d0b8e1718b8686d3459460e82bb13690d9e176920286af53842758a3485ff13bc4e242f7888a31b216ec0cd20490b0e79f84a321c50ae61818140856b19f4159c0210319084e6c08713085906ee15a82b902662cba0bdcb1b2079020626880cd1daa0fec1098a0b16d62d040ff82b309fa08340598b7d16b203648668851104e06ec0bd83750cd238f4a368b43010216c4485849a8567084c5b58a0b09a241b45c587972a4a21c442e82b32ace0152159ca0b019a3b541fd90711706056c2ac93f10d862d0c161942128da1082109c0cd24c6134483683fb0c960ad41598b350cda084c5b487932a4a576c436853d108e2d8c06f81090bb215840ef805f05b9084e15a80cd09fa084c0598b5685670fec06682b503fe498c268906d057a0acc059907101be13f459e88f102b64d14361832f05860cac0ef82dd823e3b42159c9f900a9084e26880cd1daa192c27e8b391ade2d0c71e879d08361c0c2f6874128d9042619b8054819b03340848e04819b0acc16e8213019a483432994d906d50b7690680cd03850ace331920d02860f4ca8740cd8426483473880cd02860f4c938881508b903366b68e7100961d343a08385009e084c90682b309f60f4ca20873123d2116c2af80cd27620b74211855b1b490336906921928820334a678f34819b0acc27d8731241a0f4c109845b0abe39c43a0874d019a024c90c804b06ca0bdc19186dd286e1ac217bd20d05660f4c109845b1ce21d043a680cd012613eca20804f1a720d948db82fe85bb319c0e842b38426483422f91e908ba39c43a680cd1f3a1d34398855f019a0b743a080930096013c8d083650d624ec4630421384260acc17b874d12c10bde17b942f07a608a217bc213241a194c0a18e428567084c17b86fd04b60aca17bc213241a194c62e8213241a194c159861f211d0ace1b58213821250bc11441f794b22bbc0998c8083eb07d451c94e10db61b5c1da82b314263df45e241f583ea28e447d8b6d29c20ed40fb82b3142507de36d876b0ee6184435b8f7d2642173c17b88c3042601e41fb8237085203f44e741f58dba28e20d9c6dd06d212220cdce4d234e393a0c6c18d17e607dc5d981f517aa06cc30e839d03362fbc50b835717ea2fdc1e287d10a424d845f841b383362fbc0fa8bd5142e2ecc1ab8bf5009e2fdc9d683a50d4a207c446891717d64d845f8817f8b1e05fa0cdcbd5142e07fc5d9835717ea1b1c49081b303350d5e59281f5142e0d845ea8bb30457))))) (q (q (q (ReplayFast.packedGroup 6 0x28ca8e926300f203e408096171b7a03940a7949904b251d435f8e7717821a445cb83eb1d02290a0b4c0a3241a033c08295fd014604b46de816901ca053c93180fd2932096414b856f205505a6051812d2a3a36f419994751cee2f0403f40a3a4c64834a4c816926ca1b4450e8193014607c43948f5f02ce06249f2947503df3bd42804189a4c6039409680fd2932062435a83c31cfe0964920419381ca053c07e83ec82d303940a780fd03260fb49318d650e5201cc07e80f902024834a4c861503de3d7c109863102d2302423d421386c208bc20041efa4c63594394920d03de05a436981f083df498c039807901fa04049bd801e83271ad4931812d00e601e407e80f902024834a4c81ef06c225e4369952f2482287410983c328de36040c990830e52170c30a860703e21772109c0e501fa06220f7d26304b2498c072812d01fa03e408094992482084c1e1818985424d1a072c12d029e498c03980f902024834a4c8d6d287a086c0f7959b0cb651b43318e590c7202ac14d838501ca10841b7828527ca05aa072c12d0cb618e407c8101043607bcacd8d6d0cc6022c931807305360e14970943d00f203f49b2922f143a19d40c4816b01c9086e09690c683df04b4a1e9263011635b403c80fd0da629dc65e8693032104b60f786b304361d040458799268e04b47be421ba4c601e490681ef0d720fd407c8101009e19c407e949904b251d417b821b00220c4c2e8834307da02ac2b78297148601fc176852c86871acc35c8a19145d0c4e0f7926304b2526445242f781fa03e4080926300f248340f786b907ea4d1c152807305420bdc185826b1b0209b417ec7a12b650bde07e81ef268e0a849318079241a1ae41fa80f90202013c33888811d9604e6a449203057a04e2152c71b0e860fb444082a083df498c12c82a503de1adc906926301f20404039807901fa4d1c17b947500aa28e40fa832a85ef173c3e087a106160a82152c1ef0d6e03e4080874d24c601e40398d6d1bce1f0404580fd268e015488a8d15147107be9319349272a0964a3a81ef00a90a2e1e1828a81cb40f453e810c80df14ac01e8087029a4d3ca15804f022e15cc17b806f054a30040ad82fd025e275c10580e52c1202ac27c90f485fb0ccc3f88780854b0bdc295803d029a045c1528e2280df14ac043803d285601ba17bc52b010e50ac01e82f700df07cc4d8806f01c90bde2958087009e15cc4a28785054a04ec2409253135646dc60041e383c615cc02784b50b4604ec7cf41e3827616847cf40ef8fde3b3a037c04f0ae604ec295806f27ca03ba037c2b70a5600f41059617009e15cc354806f2a3a36f436081e31652468425d83ec80df541c01e820b22760edc14f934f10c640cc16f89ab0aaa50aca29806f04310a9601e9418853f0da460c933f06d2332a131cb4f2c06280c1a58b6482534f8c1c940d190ee037c45140b3913a09d2029c0d10192014c956805504c652648288651278649c4aaf85490a8611140948625054a1a4c17180b3053d098e9568055246e0adc131803b05fa0efc11282f70962501c27082a885fb189431092f51ebe0d0c3c04263a55a013c8d88625077d0346956805504c6504c59280d116d9014e91891a301da1bcc37c802d255a015417e83370192188418980b700a6142a189d2ad06031e0402a42fda55a00442ec90710d2647f408f81e503be07b40b1941d192e4f8c35f8d61060234843919084821b043456189e7067e2afa086c10d13da0cd44f4410d86960ce456940ed81da00b495680550392013c392810d047b29f4112d2df0c8e0d4c2b1410d805a2ab40e492ad0e4a15fc31385fb044a03b402a91a30a9a0a3c08681ee81db00b407686270bf64ab402a83d7147103b690e80c90de61be401680ed1cfa08f43bb83ec847b4874310811d263656b437986f9005a00f495680551ae62f042d78f5f0daa046c1dd8e7d05fa28f2076c2b7017e0dc2016c455089200b49568625250e2c9402a80d188720cda016d2ad00aa347c5b680c9255a10942248455089e28e42138313047a0f5c076802d01a2399c7ea944d0f66128c4078edb06ba48dc7df402d805a43f474e8c8b02da01b43d984a3101e3c741ae92372125034601680d10fd21ed4418944d1d72179c29c83ee81db4ab451c83d7084a112422a844f084e0c4c11e8f491cc23e8c7c380d1004e179c3f487fd106203b41f78ecd0a560f54a544427862608f474990c11f8a03443f487b5289a3dfc1ebc3d728fe013c6fc43d7a6fe0efc027924287ab28e411a93490d2607ba1e7c5f9080e189a1e2ca7514f229c43638f76877f51fca2b81ee86cf3fec44e849d212d0d0e1a192ad275600440f2930d23f90aee556871729710aa68508f95034a4482094c44f088a4144328846522aa04a464b4289807a1632141c9d7128a1d7c60041ef86aa28e2059c9232411007602a801d077e0a2405986b9055102ce00e83bf05120aa40f7801d010e52641df828901561e641418e07092219cc31f811b247a10bc49280b306ce3e32144c0ab29321e6419b828903761b4c9f68705010e0aec2fc9658877f0074312837f066e06ec9f6808729524fca0f7cd1110c60efc0f78780877f02ac4318621003a12d46608991027a1e0404384cd0da654ac7d38e25218655a4b2c42a98f321c1436686210a1a) (q (ReplayFast.packedGroup 6 0x150c09f80e700f2286caaf80cd0886468408a8041007e13ec252808d1e7603dc0319208811b039c03c8a1b2abe03342218041007e468408a84a509f6017c15a867d009a02340c48e5101ee018e04d8b492626519c0f2947b00c5062603c91a101ce286caaf80cd0886010401f82b5009a045402f867d011a4fbc27d91a9049202140c48ff7199209347e34189849219f415a80e70bfa416444480252d1a1fec14c82db18e23dba09fc0e700f2286caaf80cd0886468408a87cd091a3e3c75294e921dd01361049613017e079c0e24041a7864684aaf8443019a286c02f807901ce49c4020852b0a8648cc026825f00aa04540cc81892b521094b2a816d004a1cf43d987bd034a44e40898141027e0c0c0d190b1246e3cf20d2c4a50cfa3cec89b9237022642bc0d2813e83130b54046822d045e06220ccc0e700f2045402a804d00be1ae4920895f0692519c9f788cd1a8e05ac9dd8a42822b3ad47cf913f228253a487c40e5846a07a202fc20d249e017c03c84ff09fa039450d9531155a43641f688e10cb5039627e807909fe039408a828b04be557c5da40e589fe0394106924f0c59039627f955f03320a2c08a84ff09fa01e40728aa106890396145811509fe13f403c879d1c7a03948b9419980aa045627f80790332017c27e811505090a2e27f80aa850b194c956820d249e238495394570836022ca9890d9015623749da93d2822b045427f80790332194c27e83652792012ca3f4199841a493c1b5405f80be2c9405e821e81cb49042f6405fa462083403c80b7017a017c32980e5249e08341b28ae5263a1372072c4fd09fe4d4c02f80790ca646c404ed2ad00e1017e05f80f7041a13fc27e80792abe017c12f828f053a0a649a9828922e60394684879d248254bc51e83db07260272072c25f26a645cc047409da16205ec0729040811f23ec02a405f89fe31fc59584ff00f2557c05e80b7017e03dc27e9237011e0a7404e80150856017c6e792090c060664a7b846503ca0e0c1c487691ee506667c98ac7101a0dd43b4838480bf01e427e84ff01ee557c91b80bf011e02742158015041a0a2405b88e102d63dbc113903d0c9a017ca7b8a4314720bb41578198847b0b8402a409d817a02dc05f820d192e027493687a12172089c98e816a844f0a1c055421d879609f415e80ce843725e464b4135a1a206440f781350ead07c69068652826b4684066837f0116301409a4193a1a206440f7821b03e246840c984732151086e3938213819a2fa20f8d0a72342064a0f7d55f21a1064e89983a6832337c491b89f683133c5ca334169a3421c1a002c67d0bbe001443f92a92ae9059ea2c90d082bf17dc2fa821d1c2d053e01e895c829b0b5c00287f481fb194c956845e806b4f0ca3a92a300aa504c07e8707006a557c906837f029a448c893822728c60adc7ca414daabe4834a0992a300aa03f4383810385fe538201ac0fd27864a8ca098291051a00d40a781030082504c95180fd0e0e51d49a7814d26fe1222081d413254603f49e1828d006a0a44081814f80aa1c1c0418c0b232a18cc33f94e082074f0c148828f0a8a195c24240fda4e203f4951943b241a04069de805481fb51d493181010a8615249e192a328260104a9792410d6a1ae4081943b088e483403b837f0802519c7af864902be4394982893b029e35ec1d0895f02ce03f41688a4282cf1e04835415f83b24824113414f8a5e48dca7a4103a5460104147828d03960a2c0d68a7d021a0152080d4810b8a171c9d794070ed20774a3f828b0c260e1a07ec5131dfa126477c40f981fa03e477140fda9a6154c016940681f32db4a708aad1472094476282e3076a3e9c0ef81ed02be0afc76889c481cb19f4530409d817a2a941068ed1158e04846964079a4c6027446f8079013a526438340c38156253c061839680f34d1c072926300f203f407c81010206022ca3a829b029e51ac24786391d0612243e08d14829f0404045829b24c601e407e80f9009e163411e80548207040c04e926301fa4834a4c82592abe0154abd86330dca0b0a081c0e501fa040ca3a9263241a557c12c949900aa55eca7091050769040e6059347013a498c03c80f90202022c0218103009e19642c680550106158ca708a39076a3b1415e821d2d82296a081d26301ca01e407e80f9020251ac0818b17032250f453b4103a4c6022c072807901fa058451c94751a29039604e92632932039446f870681cb484c6b6926300e603f407c810101ca040c05283ec81cb35b407e80e507d904b69b9878d1e26467a072c09d24c601cc03c80fd01f204042688065235202946cb855326ba007c07285e9213206d408282e102a6567a072c01f0206048426d409d825a0274931947504b24d1c1df8002814728f402a409da4c603e40808169025a36f40518073241a5264072836112f254bc6848a1d014a02740b3842106dd039607c81012b36028c072814f01fa4d1c1468ba882d3028c072814f01fa14ec35a80a329324a8ca97816924d23d7c931807300f248349a3836f04de15a4a214169a9324a8c92086b50146498c072807300f203f407c8101241a17440b4934723a651d4200828d031224cc13587c10ac1062617e801e82d35264951952f0146498c9069365143a02940b4860506dd05a6a4c920d03dd028e2b68169025a) (ReplayFast.packedGroup 6 0x1922046c01b00f20952035c01b00f2159c03588e28007000c6df917311f500a600380790ed61dcc1208029012228e436e808d0c4e23ec475825e811b007401684fb0052024451c86dd00f201260038daa80531dac03c87730482007434680070d721b4c37986d104be03946df91730145007600d8017009e007408881150ed606bc4a0828d00520a04a0f84768053006c00b8115035e0ee4077876b1282007436e804901b25384268805f146a013c112859d232621b442381110a02109419983b500f2030c1a8852b000e039c14c828d050211841298477262a006451882cf065207ac607808d00522944a7c8a6a822b044402f850101b2012403c801b16da0ccc00e80c301de013c00b80071f4e0cbc1968df9022a0ee47a9836d22da3f343018c972a820f7a08ac04f1bf2582a088c0790036012406c8333003a030c077800709f604440fa832f04661492088c0d9009213ec03c801b16da0ccc00e80c3009e005c8e190711bf208bc11682331646085c08883b912861d42088d1c301be005c0038155231a12dc0ca83df01fe1e840e8401d80360124199801d147103be00b87570092013c04383330036005c00380790772036451c82e101862f143eb84da81b30124199801b003b001c00e87068093005c003805f00f213440248111009e021c08a838d01b2070c47e86d30f3249ac38c8901272e52247d48f812cfa128c0774115802e1d5a088c01b002e47bc0038fec81b3543413e40c382c60cea048c00300350126024805481030ee45d8404980f2194c02f88f08037012400b800700be01e42688021164a0244747818d129e013c5538201073a2bcc3c9859d0b8221bc8ff846b01022ef438d80c300362edc7188bd7125a59bc054838d299e497493391872056012c329401b80423a3c0c6894f00be2a9c024804f073a02042688af30f2602442ce82010b8221bc8ff846b177a1c6c06184df179e21c43e38b2508ce336c5eb801b0e95030e50983391c622eda040c34b22010126747800700be01e42688021072e2a9c0c6894f127a166c100864f01864aec27d8b9b179619b406c94a706be0fec304807080530124014816d1f0a3e0c7bc8def1d8d00a677d8f630102411c01494de8093092c024811102da3bc4251905e82233e2c2518ec8811b0d1c04681111c8a518c5f141119d82128c72b408d9d323a54a318e5c81033bec1a3867d2d62417a035c0b72a1500c676b945a80474ab432940178116020403580230062032400b80cd000e154c2a59497243251048f4801b07ce22141c8908e8103198c035c0cd0046046c018808b00f250bc943950b275601ac32c88cf0c421222035d46d287a01e4a178081299e0a6c6b6800708ae05aca1796988063008c066808b00f218b476a9229164a00c42458336806303340118ed5000e01e4045895b019a02aa011d42f0116001c03c950b004600c403584d70cca02046fc906d0376397a035c0cd169900c6035802300620334045823f243a0204ab08f6280d7008c01880cd0116017c268808100d607fc5008b752ac21e4c7b184df007a4a44a0a8b71238608c2035c023006201e4a67806b1ada03340458df31aa204a4637403180d6022c00380790e7216ac018402382c201e40668d6d00d6022c14d825f299e542c02f8023147a23ec1178d8d0fe2115c31b863b231a2c241b74023819a017c280806b00f20204a678d6d000e023401184b722e5008e045829b04be08bc22b8217004624647be8f0a811b01e4045825f000e0ac2035c06b02c10206066806280d70084509894f1d1e022c1a5833904ce2eda018c08b000e01e40408738802f022c0358079011a044425680170e0e097c2558031105a4b82018d0c504421e64718885a802f022c035808d022212b40188621022219e431d80c9000e198cafc9237002d00c6035808d0c420324304811100f20334325800700be134414e882d2a16533c2808e9701be24dc0f9803115fa101413281050cda377c84c4111819a022c08d952e811b022c066805f00f22c9428080df0062584c04680c783763d8a046c05f0a02037c018800704c62d341f581bb1efd01ae035808b019a017c02a864b000e01e426888fb29c20b8451a83b5011a031c100820714ba4d2c52d40c78cda56f4ad582bd1816182468e86a9134502360358007009e021c132406b8116033402a800700f21b042bf87410e8e4d240e688fb102645ca031c20900be01e474b4041aae63c0a011d339014d001eaaf804105ea0154938844309f603342128a1b00f2039c0118633000e151403187cd227e129479d9209013641747b54063819a18cc02a870700c5001e06380070cfa177c3728ebb1f4a22dc87f4007804249c42958eb71f42451c3e680250e7a05b418391a90f5a1ecc80287eb0f7a05040038111022609a48178771226d008e03c8a1b2abe010417a8055019a110c011808d00d5031e1228434811b015438380631f4249d48a3406b9f46451475c914921fa425c012824707a1008eaaf804105ea0154938852b088603342128a1b00f2039c2a29233047602348a28eb9229244e487e85e10d0e17bc035861900460c1479e80c72161023693885451436557c02082f500aa1c1c27d8063227e1f342528f3b01ee03fc9048b492bda528c92140638cfa5382020d2712abe0334020803f07e2))) (q (ReplayFast.packedGroup 6 0x154426d821c802f000c024801b005a09443b5877300f21de400e86ef11fa0104014800708ca005c07b80ff053200dc64b87a10aa2136c0609372802f01243bc8079003a1dac37788fd00aa000c0248779005a094403c801d0ed61bbc47e8a39076a1b5c1948003009217dc31384fb0ef200b41288031003a1dac37780290036005c0038edf1eb20a8416196bd25161544096404188921842018c07900921de400e876b0dde06ca016c07900921de400e876b0dde23f428a4003800600c490e802c8063018c00180490ef21dac00e868d0dde028c018402d805a000c1b58b6d018d00b600180490ef21dcc3b5801b00f20824b0980db01ba0104016814f25f6034429386d30a1d010602487790ed6007437786cf008100b6001804900f200b439f88fc808301e400d961301ba02fc10480490ef21dac00e800700be1bbc36883a91d2d00b61048003003601e4024876b0ee602fca6787e50b6600a4003821f007a32e42a88d0c800701243b9876b0036001c03c802d0ca6067c1208041041202fcb0994cf01ba037c2f5929b0dba36ac001404180d601e402487730ed600b43298241033e007400b800700be1344020804d00b23d8c02290530196415433e9547042207da035c07900921dcc3b5802d0ca609040cf832722ba1052022c07900921dcc3b5802d0ca6090400d8779003a01141c6816b195e13241c28f45299d0116024801b005a01e40cf87730ed6194c1208041009a01647b18007005232e400b806b053241148218e73201e410421b804480d701243b9801d002e01e4a6786132086128c77640598092006c10b802d00f2067c3b9876b0ca60904020804d003a005c0038df90292046408b86c90c26063c0b58eed2086128c81a404d80f2194c00d800714721b7411683a90005010603c802d0ca61c1a016c0490ef21dac00e800700f21a3437780a30da6136412f402980b200a400d8041017e012434a87790ee61dac00e8299051e1aec026802d07b605941c286dd1bed013602487790036010414786950532016402680f701fe048405b80bf017a1dcc3b5801700f2090420a825f070a48b42ee81250c910166014804101ee03fc090801b016e02f4024869500f217dca5482511da2545c0d08626809b00a402487790ed6007403c86ef11f900a6024876b00f200a437a86f7092500a602487790036010407b80ff009a1b4434a8a2f0da602fc1448773000e01e414c8e77011a00a412f404d8092010407f80f70da6006c05f828906c60162016c01d02d60f0c00b807911fa2db40164041812601045b6806a8083013403c809311fa010400d94cf00921a543b9876b000e097c12085dd01b21b7400184fb1b550366111801d0036001c02f807909a21b7c8eb8a390bd608e43fb873904124a5c20e409380820134031c07900921b4c0e187068083012404986d30dee042402480930da6475c00b801b00f2533c34a801d000e18946b987f700c60f0c0b580410541024e026807911fa1454024801b299e542c34a800700d628e412883292bba0bac8c693592d7a154a035c04d00f20612026c079003a012434a86bf0a8e006c026806b299e005c00380a30126036419b86d316d903663bc87730ed6090437786d324d2553c1ec40a38dea1aea049c017000e5942048c5d30bf6386a046d4b90aa501ee5fe8a1f02662aba016cd51005901ae00b800707d90126024805d802e001c5664059866e031a024c01b0532005c003804900ba01640dc405d8092005c00380792d6a47ec25b84fb044d016600d80bf003a05ac7a28dce8093006c07b80bf01fe0a2400e800700be01e42eb804915fa1afc02e8d9900b2194c686405d8bae1afc231826d02d5016600380791ede3a1c6cc903f02da06d2024d4a9003a0164a2b85d701ee006c05f80ff002e001c02486fb06c21ddc58b84c900b9012600e805928ae01242eb801b01ee02fc07f80b7017a005c00380791cda097c58b86f909921ddc02ec16b2d69016607b801b017e03fc14480070aa5012602e85d1003603dc05f80ff016e02f400e801700be01e4a548653245a0794024879f00861ddc2e8918b0c061c841c080590471012600d80f7295201e4329825101fe3fd4024802880bb006c05e80ff01ee0074003805f00f2515ca54825128f60124a2d802908b60b1a024c22d043500a62eb85d1003602fc07f80f7000e017c03c945b162e08e422d84c900b214042378676803b00a400e92ad000e01e40388017009213041f68049002e48dca9a4049803600a400e8049000e1bd43cc801701261c6415287ef0a150126014836b06ca0074025801b00f2012406196648093005c0039321246e2b32016c1ff032e36ca014c02d00521452016c0290036017400e86b9010e031c00e802d0052006c00b8079066e012403d8e250186076c6da866480930cdc3bc932d0bfe16ca016c029005a00c63698108805b006c00e87990052005c00380752316076c38b871b1c420df2014c01d005200b43cc86b90e121244312811a805b00a400e8049011a00b4ac086bc805b012400d8079005201ac0168217003a097c27d81771c0200c406d80b707723d4c841404980f201ac01684fb009100b6016801c80d7006c00e80ed0052006c03c801d002e001c12f8217000602340358dd726a612f420994930aca1a442ee83ed051e) (q (ReplayFast.packedGroup 6 0x2140208009006e194c350800701520ccc2ce85bf0c6a05cc09980a7003602c600480410046000c93f40a7800213ac64c408580f2000406b84d5000e02a4aad8c8f010a5422039c78f10c1014e0048041006e008c0039155008900de0048007006e02c4039823f00f2000c83680a726c6014a058c00700e600240208003255a08fc022906d241d029e00480410925028e2178459015501fe0008041000601fa042c0790002167426a4073810a00040ff84eb00f2001c0ff80a916d22824548879516a50116020800303c1002600d800900f201cc02a40098082011400180092786412a046c77711dd01fe8288651004216dc5f24045964a002602280ab0012001c05e80bf016e0a3c02a8079000201fc5e48a4080ff01e4051807300060104328905107421fc403f808c81470004049cc8f01ae0d2caad408d809a000c0668923250e43a417280e080ff01e4026807f019a000402080031b9e06fc8c691bb262615ec174834f0d7e103a03fc0410006257c57e8dcf069e46347b5407386ae0002004c0ab00aa01e400083570082000c004862520960ecc93840098f3201e40008003066e3a24369807301be53bc07187050eee002203cc00329cd01ce020800306560cbc0b1811f081901ae63d8c2a80c701048818033237a51d403183a10601018e02091030201017e25a8991053e04f495f4035a42600d202bc05700bb01049c0405980061422029c0010082000c320404d8082000c91b81068093479c0fb40478082000c9188106800301040018107000248c2022c4250035001e0038041a41a006a01bc039145100c63a0874701921794004838e805f02b4112402d9a2a18f41aa4029802a4d94210402797d2228200ec33f0635006e00e80ab0002139c001801b1bc6041c2419475015608a401a82372b16290c02a401d8006006c9a38106803748c400d80010156139c0ff84e5017a02dc05f80a9000600740139051154a5aa44ec8a75055a41241a58029005a0d842ec86d31ec608b410c402d874629d41a58d6316062a7a014c001003a009c55289d90156139c2728a75055a0d2c05f90492d52037c00d81ff000632fc18c8cdd005a557c63e8029298d00b60018023236210ca014c0030ca202fc055955f18fa3d8c310951f1bf23d8438f4027800202ac273801b03fe007406f80fb016e03d403980010156139c05e80bf0006120c14c942f28ea557c1478a1d1c7642e45218fc92b91007600080ab09ce134c05b80bf15ea33dc53480270a6e0a6400e4027815600046a0820d09ce134c5348cf7017e2bd4001810b053250bc058801d8556324200dc0ab04762c94931800109ca134c27388f1154a30f467b4017aa4e21bc446887111560d4c1cd86a5126a19f452540018006005c0328107002e000c000955f003a0a74032921120e9005e00b800321a20004aaf4017802e498c12783e90036009c05b80f505260a7400180bf17da0004931802f29320a6412c801f21724dfc0558237005245f47e4903a80530964a4c80031472290cac28c63284205aa013c29d016e03d400180bf17da498c017949928ea0a6414782590a6e02bc85c847d13d63f247cb816b14720bb435c83e2803b0004055401ba9320fa4000800328ea52dc6f1848300aa006c06d80ab07d608dcac58a3900fe00747938d6d014d00761f48237116a50f431d88150595006e00083e924c6287424180031bc651d4a4c801b01560fac11b958b147201fcac29365284250f4365401b87d2000c45a4001a41a000400bc0031d5500060018001241a006c22f4001802e0a3c14c8003241a4144000801b21a202dc05f80bd019a109407386091452007410f82510c4a009c1128a39076a2464194866d057a37e41ba802905c203e44f78a350caa38dcad54029800614aca4586bd0a61009e00180e720de3f7c7da85e70546011c125852b1dce227a00ec017017a2cca000c017017a087c00d8017017e03342128001003a009c312823b00064344073808729c214ac83785e704a2092c0238fb4804f4834001845e8003006c000801da41a000c07e4001802e006c05f800304764344013920d019a1094073904b113a29e44f980010f621edc3fc883305b60b640fc8791003a435cac483ee803b4834001845f0c1211641fd86a129aa29d41e2859d079e540c534401ba466007400d80290006005ca7380bd07f200749069051017e0a640168333049a00dc0188ca3193a3204aab8ace8063000c01882a92d522bbc95d8b20806f03341bc93210096389a018c9f314ea3c7c52c402d8006539c00b80bf241a22744f98a75146e29642ce83a3214500a6919801d0036000c1f48167002e483421280e703e24dac44e8a7900021ec43fc8a3705b60d3414c84b8803b000c1f48017017e46840c8813521420a3c0e9401ba466006c0f8801726d6000c0668299003a318c7cb919522fa0c0c605401d802e49c4295923303e20a6421280e700060fa40b3920d113a00043d987bd20a211141288465192e043c7ca82432142009415c401ba466000c0669539002e0a3c1288052802f4834003c1070007007400d800700be134402480290006005c379805d015202fc1b8855109b6041406782bd19fa2ba45298d03121a31e200bc07900921de400e876b00061bbc47e80290036001c00b81df03da030c18a82891472) (ReplayFast.packedGroup 6 0xe3406487270baa057c6428adb15d6058c569810d029e4e9a0b1c0ef01921e64369843c82bf03bc1698acf162a2b840af8ad70da60cc20afc53f029f4e0c9bc4139809e2bb41698b18826b048c1c680c90b7213cc01380ef027204d4a864139809e3f8c091838d027238a403481d6827303bc2798069009e039409c81750f8e21c42ce85bc827316e401380c9026b0ccc10a41238192048c04581af01de14749b3412381de032400083e28193032435c804f010e03e6070816301b1032635c80e281830d84649403f811600fa059c08b21c1010e02180ee80bb4ab48fe404989d606aa023c61f248101067628bc0805b364486884370309003e07081070d4a033a005c1391edd000607080410116002ca17804706fe31fc007829b018200f40168000808f0104007800b01164c44060802702be0b9c31383c104ee493c0ee871e80830b740058047011601040774047aabe00c60318070801f0b7407a955f001e1964045803111fe009ca03801b00161d1c2e481df23f2011c51c8402808f1d043a384bd0b6a12a2007c66328d604d4109808b01de063c007821328b6198ca35813528ea0056aaf8070801f022c013946b0cc6431c09a8d088017009c04582e7002a0124684800b28fe003caaf8047231a0bcc96984db00b9011e0058663053651b417380150092022c684947f1942267c6fc816c801f51ac005c08b05ce00540248d09266e37e400586930d3a557c498804680171e6c04582e700c600540248d0901662c94110800b001e172417981df082a022c8af8c83065d02ce0458f7d05360a4436d807d05e61c6c92e8241223607946f0407d8db6003c00c821f045e39b200ac07d01660bc4177800f002a08848e382911bcd02ce2eb865f0d261a6c03e829b0ea501f6a35807d05360bc4177812326b2196a03ec66100f90176457823c80a7038408480548093022c02486d30ab901260458627274a2ab42fd832f03be4c7432d4047810e0b0402a4027804e03d2020c5ad031d009e1bf805901160104023829d00aa3a7c0134047a9320106077837f0082085c0c683f7034d01061bf8062804f182406b837f0c960644013804900a60104af5866d0095009e01380f902ce0d2c19c8046804f03bc369837f011603243108fa72a56133402e8561084241c412b8195029e009c02c80b280bb022c064952b0c4213343698fa706fe01740cb892501860364a4c889c832f022ca958059287a131a02ec37f011600f402e82190032065c02c9304832f249406181ef07d2028a0cac37f26a62c24b2380591275064637080de831f018c12f418d86fe01620c4c409153906160cd84971c9d05de977864d08b505cea9a882880bf017c07040d180b2041405590d1075e10dc493405180a203420b6c0d9024a041c07082c9019d0006000830080bf000402f40278002009a081c0010205059e000894880df0004037416580020a7a0b1c00103c5058600082828167000405941558002374a0a0c0011ac104fe00087b8827b0004635413580020c72098c001026104b6000937c825300040e34125800212d2090c001056d046e0008780822b00044d841118002147a087c00118d1042e00084ce8213000453d4107800215ca082c00111410406000827e81ff000436240fd800237b207dc00103b103e6000894681ef000494e40f58002541a01dc001007503be000886281cf00044d540e58002073a071c001132103860008cc081bf00044e240dd8002226a06dc00118010366000827481af00044eb40d180023862067c0011289033600084e8819700046bd40c580020312063c00122ad030e0008506817f000410740bd8002262a05bc001134102d600089b4816300044ca40a98002255a053c00112ed02360008988810b00044ce407f8002263203cc001132d01ce00089c280a700044e6404d8002264a025c001133501260008952808f00044d640458002258a020c00113bd00de00089e0804700044cc401b8002140a004c0010a09001e00089be80070eac000c079000601040838001041202fc03f40018012010401b8023000e00048d880448003014c026803700120104011865300f2022c00080030162011c32880490036012c1e980b50179006e01b804d01620124004801b0082008c03c808b0006327c05e4049809201cc00d80791ab2358c58c8d1312423272024c04d0012010401b80230ca6001c00180452362483c2048048809b01e4000955b001200dc00384d500e602a4199804d06c2321c6478b031825013603c80012ab6135449280730012010401b8653000601341b28c8f20964684155407380f2006cb2540498012000c046401b8082002401b86530d42008c03c83330002000c0298085003613ac2728a5f13e6117420480b103f6167452c8a710f2e18d40468a78803701cc0428009008200dc01180030036117420480a70b3a00dc042801b016202dc039800109d601246ad40b7816e006a05ec04d18c502de03980850012010401b80230006117420480a70002167427580491a320ddc6054049806e014c02080090ca60ccc001904b0d72550c8d080491f3d029e04280530082002401b86530002000c2758b1f011b3d7c37a86fb0d6a0232039c0850082002401b86530d42008c19980010006029c27584e50156117405883fb00e62c42053c78f0402)))) (q (q (ReplayFast.packedGroup 6 0x3bac1a08eda8037019402a805f00de03d400081c1148e1e6c2e481df00ca1adca03801b1a42032499b8a39005e23eca5091c323f20cb46df82bb264245cc028935a80df019402f80c9280e4cdc8d8943b011e000450d801b00de12dc02a802f02b501be46e802f00a90196aaf805f254603d4002808b255a501c00d83ed096e055a02fc001266e501c02f84f91615017e3cd874f0e2a2504a0393370036148c46c901b1436110c1f886a7291a017c919824d00fa122202fc5290292153a019d2a300aa00cc3708035a9c201bc06f403380ea033c02f92a3268e498c12e807728ea1a4c002803500660b740a7945f00ca0a8408d85d91b0e047c96996b880cb017c951926304ba053ca2f94750d264d1c01a80332d7a0194a1996b900320e82032d347051a0edc08d805f24c651d412e92a32a5e49040a793470d26001401a803300ca4f3c1d090711a124bcc043818901260384092810701ae24bc06c4075806601d410f40878bba11c4004813680eb033c12792a30022046a037c2bf0769017e02f92a324c64dac067405f8dc24a8c029405b8772003a023c353233500e623692372a9500ae02781068007048495192ad0072000c0158086807300f49518003255a022c35592910292045c01c80bf0cea04fc6c284c301a100e6001811d007a052408c941f0d56022ca9480030072011c95394810d56022c9234047823a00e40018087007a052408b805f25221aac95192ad00b6011c33a405f91ee4cbc35d4047808e108a02dc003010e00f49488149022e1aac01c921d28f64a8c26e93650052412c21184f9017d00e6988803d28f6000c04580c900721adc02d805f1a424a44a0f8df90292163408c83d300de2c8c05f83650f36075496c88c280df1744300827b00ea0a8202fc003252200e42a492a3007a000c956805f00de107c22f8523001101bea0f827080bf032401e947b0006108c3008b8c80b700e42a480c9007a51ec9518003255a07b402d8df902920d9496c93e10d62011e25f8d85098a130c8c040398006021a015c54900e1000e01581470a8e152402792ad254651ec00193e504164a9c1b284dd236e07940bb870d00e1000e90e802b028e51ec95181450a9202ec02792ad011600e4023800301a2102c72384091d664ff479885bb22ee1372023c0392622487401585470a9202ec04580470df61bd435a83610eee177402f90810822105c06188b480bf004c052809f054206f413986d90eb2050445a4047809e13043cf86ee807300ac9518549013900ae07180e1001701bc06c4005800a013c14780390532048406e8de701b20384092816502664afa002c00501de002c295803905320a74090802b1ede017c2688095008e040cae4404789a228a41268259215e45847428bc7008e05d401280f10bbe235204ac039053a0014015829900be1344057809b01de4f94059810504b2412a02fc299024200ac7b7800501de08ec005852b051e00e414e809501c2041c0598a29049a09648578e8501b2011c099864f024a4f9406b92bb00be3efa059c2990056001414e80d90166046c6c740b381de0a6407086d302423dbc09981252366093c0bd4095800a002c09094d280bf178c0a68fe6808f02cc2f18fc2805700ac01dc0e100be041a015c0ff000a03bc005828f05320a740908dcf0056172c9d4818b261a473c2ee953d00760254951804700c5025631080d12096116c204800880770484a3f8552800b00ec04a80ef051e0a6401a823b00720484070810701b2035c1ff81250b3600140bd839b02ca48ec9d4831f0d750016514947b007e400c89f80051fa1025614c800b006a0484070810701b20ffc09293af29ea0f749f285a90212199c02a403b806a002c14c81210076038408380d907fe04949d794f507ba4f942d4800f0212199c83e403b81de002c14782990242153c01d80e1020e035c06c83ff024a46c42cd936b0c4a0d848c191d727521f7402fc39b02c900ee021800b0242153c01d84d101f6025401c8299024246c408080c5079a25340938f46807703bc01d824d00a500ee021800b0242153c077828f00720a6414e805f0076032c0858a4c80bf56ec02f83750652058a02fc23b0666035c00780cf01b205c4525400b851e0a64090813d0016013ca2f802b020e059409480e107363dba005c13d051e00e414c8121018a002c0b5818500bd05aea2f8d7702d5002e14c8121001506160919340827b0a64090818d01c606140908299024604f20c6c04f0242038c09481071e3203820c2c0e101fe15ac0924181817e16320bec3bd024505d624a8fba82e33f5c8a480052011059e76687bf1f45058e1b2848882bf0a347974139819204e2017c02f01bd026e04d80c482b73cf4791848d1e71053e064870682730b74091926b1d4e584209ac62501dd043646c817c816f02dc6798c8081d7060418740e9a552048c086923701d2022c2128059116903a6086808b01d203243cc85d5026a501c98e948303be2f143a787010e2e03ac50d8294826b10941f9804f010e032413281b4821b03243cc80010a1a1d3a075c799101903a607a810d026a01a402780e502460e3406483b901c2059406b813307920604075890701b6056c0b887c30f8a06dc8ff80e9035103ae077833306c203ac0ac80e6821b0004027839d026a04e409183b900d2) (q (ReplayFast.packedGroup 6 0x842c78c26807f0ccc00e807f03fa30ac00b8019185e1e1c30680690a6613d48d78c11184a52b407083fb087e112a015c023076a0152011c01d002e4f9403d4021a27e01cc0768552802f00740108017071a01fc61580430f2600ac02583bd004500ae00e802b185e008403f8043002e01241db8aaf01c2019c50f402b8042007403f8c2b0f26010c00b838d02fa008e1dc8aaf01d6059200bc02100461c9c0248017004e0074077802b0da60d847d3836d00a2010a015c0210046044400e8a1f0056309c00e80e100fe30ac27b93df10de47fc2c98aaf10da211c3878585002e1e2460888ad183e0ce40ac812f06b603bc31280430e4e0124035921b07c2138c18486a1184248548c18c2513fa101c88b8c8c80571c9c52a80488047008400e8c2f0246011a010cc29003b008406c802301ae006408380e1003a031c9d688211156469440f888d05a6023c48b9021009a0d6a011c0470095008600e8063040e008c278802100564ecc43c8827010100ae010859b00c5008601580630b72009c032802100de023401f80850b3e02a2046c0630b72009c032802100de007401184f1040e4ecc43c8827007e0214040c0e1275a036203cc0590759008600e802105a6029a037c0c90101019600e8063004613c42dc80270f2a059402481230f320324074838d015203844a080b1171e384c2c3886d272e204417c91e28047008c05540638046018c01f807927ca02a40aa80e101b246fc00e404d809a12840584063803201e40748c3280470074169806300f2081c0118123010a007406c80e1275a209443a919080c7008c091808501de18943ce80c1011a038403186a127fe1c0402680d90d9a4f9407280a902ba0ffc03780bd231253f4058406381de030404680e1066a008c091808500c64f940544063854e0072011c03f00c601e407780c1011a008c1ad8093010a019401080a7003a038419a8095076e02a42d2864f1375025601f8063012601e49f283c281270b7401080ef003203245d182c502fa020460a8a25156e038418c816480c70074169802306b600840538093010a05f403140938042029c011835b0e4e01241db8063815203841fe80d8804700fc1c680230042018c024801d01de0214053859b076e13ac054939712060ccc350936a80c7008c00e80ef01ae4f9401f80850152169c031406f8b4e0074327870f13820cfc06c40638c4a0b745fd403f85a60072011c2dd0219007601182b3003a315c00c802718a21e5c070803f06b6018c0be812308322ae41c681831899018e00e8c570032011c628403f944e007462b801918a20acc1fe804702fa2ae200ec2b3144e026c55c801d007e03849d6882111561c9c07083b7144e03bc9f28c5500de469462591db049a346a01fc09b15720074513872700c64f9462a80e101264eb43528821103e22ac44691a51896128401f40638e4e018c1ad8c550d46038436080932165018e00e809b27ca2ae201fc17f189900765138c51003a0d6c2cb8879104e027200ec063002e289c077801d182e0d8411580e0803b005c37082b301362ae43938049076e289c3c58023040602540778159067e0f1c97c8821104a02ac3e3880910ea189485785cd10fe466400e8c4b09da4f7c01f8c4c803b0cfc0ac801d279a4f0204dca27004647ac0704049809230bc62b82d3010901260b287110136008c03f8111072a012204dc205013630ac27691dd10f2209c513809da75a038204dc20505a605943888cb50091004e00c80270a921d5a006c00d002609ac6f34047876a038404e809b008e027c3c78a1f2a4e119c438886d18221f1c423804f155e01ec19084df27d2054c6128c1f0dba30ac8ec80d31841027e616809d813a013c55d809f18a9027602780470136027451389e5013f03841da9100813b1e5ca93835905a621e4027882715725454070409b89da011a025c017020d011e02580e1004601fc1a68047220202a2023c017009e021200bc111002e012c0708023232221e441384af00fd005e00b80ce808700845cd4017802e1c9c61584ed01c2024cad0401789ee0b4c04f887110de22ac446809d0cfa036439385b90f3e010c070800f002e026c02381650b0a1b0c8f08c26813f13dc10291dc813b0b4c27b87890e4e3704439888f001e1c9c373876500d6202a04dc6a50e6a011a04ac23b01dd01ce070955f01de189408492c100a900de02280b5006e20fc03940918bee162c048409398ae0e94615408f810a0e9403f40898c524a42016c0ab004e0164066802c810f000c045804f178a231c5c6400b8016038a03ed4c300fd01de09d80e080eb32247af406f98aa315c60e8685182d019635480e080c70e94070405f8066097a028c02f042e0c2a01fc6d10fb21444790803f22ee599c5a4403f8a220abc0f28578806700cc031402f800a0a8200cc0190aae006e07c80e28033017c06480190036042405b401b80be0324b35801980364c740ee805f0002148c0ea9337003200bca2a803f019648dc476403f80022b32017c54d01fa507ca94401980be032400d805506d61e6c1b292ad263a077400081d50d6e501c22185430296006491b9535116605ca00cc543088611442a492ad000200fc00c84a50c2d006679d8f391ca23cdc7668f1d0bbe1234b4681131e464c4c3b38475011200642be83230c5e) (ReplayFast.packedGroup 6 0x94400480071b8a189c556809106aa1224003c0ef001202ac005825b0012006c004955f0016001c00480570006022c00881230072041a008c00b000e002402b80050132022c8678003230600f40708361051a34f44b4838b01ce059416f8dae800f002c12d80070012557a003c00d001603841b08033000a093400880c9000e5ab40e580fe800f0324350833300120e3400b80d901ce041c0ac8013000e0edc0b2871105be0c5c400830c800f041c06c838d026204940af81330622201440187d50f9220842c9816f280a01a400340138df645e41bd93cb0c8600a2008c5530049002e02a801f0016094410b801302360024000802f0da600440d6805d27d5007e005862100260a3414c8251042e046c3ce86d3279e1ddc02093ea8027002c01982510236002436990711f4e01cc03c400b8012557c0058009042e048c019801305621b4c11696ad22e61c242b089430075002e0098009001638f46df801baabe0036019917280170024aaf800b076e00cc00980090562476c475400b8012557c05f821705320a3401980130562002ca1183c280170024369836d045e08b400f936f0e3e050c19285c30fda4ce411b40098012002c09a80528017002412d80ee8013003401180090e0e053c00d8dbd0026002c94b803d269e316408b87f10471006e006802300121c1c0058013252e00f41bf8033043e116c3028f5f00364d0c840826f005500260118121001a03bc011800300160dfc0198e4700e200243ce93e527fe13e44359562801300240c383ec80470014011800b001a00cc22f8013252e03bc22d804d06fe00240c388a901b1008e005800d004603bc01980370df60324a8e86bf1c8e01c46ab9486806f0034077824d00460384012c051051a048c02240238016008c019845e80470034005837f0066001422d80230df60324012802f0b7610240178047025a03fa012c00d0046032437a86fb006603bc002836109a20ccc00b80e70016003422d80e106fe01241f683c30982061c8f087668047154c005c00d004605a401180e10016003407783610046000ca7f91830666038430d83e906fe048409c8025290200cc025802f006e528c8ba81071b2e132c07d8192806f00bc130803d1bf2052407f81190142318c1c38036809704e401e8d3d12d2005c309804f01cd009600680230272038409080ef06c2000ca7f91830666186c01e837f09a211442218d5f004a00bc04494671b2e012c9f281450215012e07f81552159009601e8d3d12d2005c309804901cd008e0068023004a03840a780d9020e0ffc09280050395008e00680250e0e008c920814f06fe0d240198005051a012c02a836701b1012e077814f0026110c025810701ae166c30b404baa5e49042ed8d0909f239dca288648808b038c06c8f4f020d00961bf80e100660014025800d024600940e580ff1ede028463180d902660112012c033000a012ca3880ef0476110c0e5800d024603841bf842501fe3dbc01281330249014600b80f71ec9012e0069471002e0384077836101ce0ccc025804f871a013c9f28049020e035ca16810e80970a3400b80d900b20382024c0d902b20e3402783b727ca041c0b2811501ae166c16f871106e64c1a00dc45f08b64a4402680490301003601a800c8027017c077400d80aa0384006800b001a000c07088c7000a00cc1b5836506fe006c01780131c8e01c4268804b009e003c06a404b81b200cc098943f211a4a448db86db25de0142009c61b0026195c00784688037231c002837f051a005c7ac8915094a2be2006c01b06fe012c01780e106d6231c0028365001a072c092400d81b20dfc09983ff1ede041c1cc8165001a17cc136816714e611e2028c0cf1606035c06d816109be003c099804f0249012e070836b118e0d941468017071a00140288e4709a2018c092804f00960edc00781151a360582031cccf01b1014606780d900c6013c028800f020e583406b406381b20166667812480a30fc446d93af03ce3acc22884430ccd011e0238f02804b3a148578f6f1f7a009478a806d0f6e22246d890b0809b2d1c2ed404b8be2082c2a9846d012e4932024cd850011011e038944503c1010e2128059086500fe02c80a280735ab44d1872f219d00ae38380750a8e46dc4654023833a03244ac4021a726361c8bd401d80b204140f74017802e006400e807f185630bc01084ef005630b4011835b2c42168401c803f183e183403483eb0882150442b883a807f0074011802b002e0064b10806b00860dfc5d64023803a00ac6168017003200846158c2f0f0e01fc07086a50046307c3068a1f00d20d4c0bc4023803a00ac6168017003230bc07086a5004230ac3c3807f143e0ed40fe9469184a128461a80228057007403f8c2b09de005c00c806b004230bc3c38a1f03fa038401f8aaf00fa05442d383b1005605946b387d3184e211419e92c8807f4f9400b4039803a287a015c0ad0b4e0ec40d84021803a00841ad8077143d008e613881d1841008600e8c2b002e00646178787143e008c616802b011600fc60f8021007230942508c35184e3084387866b00d60f9440e86e31c6a02e201cc01d0256287c0118c2d005600fc60f8017003230bc615807f01c201ec8d28583007222c46108c27109e138a010c01d0256008c00b8019185e010c03d93af0072))) (q (ReplayFast.packedGroup 4 0x8e2005c009001602aa006c0090156000400c80270eae002e00480010032002c00683e90039002e0008005000e021c00083b90012063c6df91db28b500060038009002200cc070800b00e631b455481c9000202ac4ad80f3050d000600380090016189c5548dc5002200040178005007a02441669188801700240198005001e39f4001811d031e002c038400f801202ac004955f0066268c003800e802300240088013006631fc00a40138022001400380090066038400980ab002e01cc6e28aa912b6263c02d82fb25a60e7a00bc0090066004400a4013800a001c00480030c16063a008c00700220024055803318da557c00789a28023001400380090006182c360818f0a8e2c22002c0092abe0012005c009161100160058009000a00cc00992ad0022002c003827880270024055801301c200cc003801718da256cb2c8303050d005e0048001000a00cc12f81e1195a01c2009c00b001200cc003860b0156010c00c827880170024aaf801300120384005955f001202ac0198007002e31b44ad8083050d005e01980090156001c4d196ad006a1a62005c0092abe002c009c25b000a00cc00480ab1346001c008800e80170024aaf800b001202ac019800704be01c44d18dbf28b6016c8ed4011803200b2005c00700160ee41db816c8017) (q (ReplayFast.packedGroup 1 0x3bc0018073000200640038009006631b401f4003800a00240068e7d0062000400c8027001600bc0048005001a000c0c7803d1b7e018430280212386) (ReplayFast.packedGroup 0 0x1ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38489 : (runProg 6 (evenMask 217) (s38489,get4 s38489 0) p38489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h110 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7472,(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4927 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1787,(R (R Z5423 u87 87) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z6526,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3794,(R Z7684 u110 110),(R Z189 u76 76)⟩,⟨(R u24 Z1079 24),Z5060,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z1926 38),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u24 Z2878 24),Z6829,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z397,(R (R Z4316 u87 87) u90 90),(R Z7792 u110 110),Z397⟩,⟨Z1298,Z5166,Z1298,Z1298⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5736 u96 96),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z3118 u108 108),Z6983,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4794,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z5297,Z1492,Z1492⟩,⟨Z2349,Z6022,Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R Z7133 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7589,Z35⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R Z4956 u76 76) u87 87),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1815,(R (R Z5456 u87 87) u96 96),Z1815,Z1815⟩,⟨Z2682,Z6622,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R (R Z7713 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),Z5078,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u38 Z1942 38),(R (R Z5584 u90 90) u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,Z6854,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4528 u96 96),(R (R (R Z7823 u44 44) u108 108) u110 110),(R u65 Z447 65)⟩,⟨Z1371,(R Z5191 u120 120),Z1371,Z1371⟩,⟨Z2130,(R Z5765 u120 120),Z2130,Z2130⟩,⟨(R u127 Z3164 127),Z7009,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,(R (R Z4815 u90 90) u96 96),Z688,Z688⟩,⟨Z1511,(R Z5321 u87 87),Z1511,Z1511⟩,⟨(R u38 Z2365 38),Z6094,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3317,(R (R Z7164 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3665,Z7640,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z977 24),(R Z4987 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1844 u44 44),(R Z5489 u87 87),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2739 113),Z6706,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z290,Z3877,(R (R Z7736 u44 44) u108 108),Z290⟩,⟨(R u24 Z1193 24),(R Z5103 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2015,(R Z5650 u120 120),Z2015,Z2015⟩,⟨(R (R Z3017 u90 90) u114 114),Z6883,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z483,(R Z4724 u120 120),(R (R (R Z7844 u44 44) u108 108) u110 110),Z483⟩,⟨Z1401,(R (R Z5219 u87 87) u120 120),Z1401,Z1401⟩,⟨(R Z2162 u44 44),(R Z5832 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3208,(R Z7032 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z714,(R Z4855 u96 96),Z714,Z714⟩,⟨(R (R Z1548 u90 90) u96 96),Z5356,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2478,Z6318,Z2478,Z2478⟩,⟨Z3420,(R Z7349 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7660,(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5018 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1871,(R Z5517 u90 90),Z1871,Z1871⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z6743 u44 44) u108 108),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4112 u76 76) u120 120),(R (R Z7761 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1259,(R Z5135 u120 120),Z1259,Z1259⟩,⟨Z2039,Z5707,Z2039,Z2039⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4764,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,(R Z5258 u96 96),Z1429,Z1429⟩,⟨(R Z2236 u108 108),Z5865,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3237 63),Z7112,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4902 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5381,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6454,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R Z7429 u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7482 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4933 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1797,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1797,Z1797⟩,⟨Z2647,Z6542,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3800,Z7690,Z194⟩,⟨(R u24 Z1091 24),Z5065,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z1930 38),(R Z5547 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),Z6836,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4343 u87 87),(R Z7799 u110 110),(R Z403 u88 88)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5741 u96 96),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3122 u108 108),(R Z6988 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4800 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5306,Z1497,Z1497⟩,⟨(R u38 Z2353 38),Z6042,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3267 63),Z7142,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7616,(R u1 Z40 1)⟩,⟨Z940,(R (R Z4964 u76 76) u87 87),Z940,Z940⟩,⟨Z1821,(R (R Z5460 u87 87) u96 96),Z1821,Z1821⟩,⟨(R (R Z2695 u114 114) u120 120),Z6670,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨Z247,Z3859,Z7717,Z247⟩,⟨Z1148,Z5087,Z1148,Z1148⟩,⟨(R u38 Z1948 38),(R Z5601 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2984,Z6861,Z2984,Z2984⟩⟩,⟨⟨Z455,(R (R Z4541 u96 96) u120 120),(R Z7827 u110 110),Z455⟩,⟨Z1388,(R Z5197 u96 96),Z1388,Z1388⟩,⟨Z2135,Z5773,Z2135,Z2135⟩,⟨Z3182,Z7014,Z3182,Z3182⟩⟩,⟨⟨Z692,(R (R Z4823 u90 90) u120 120),Z692,Z692⟩,⟨Z1515,(R Z5326 u87 87),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6126,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R Z7168 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z7644,(R u1 Z92 1)⟩,⟨(R u24 Z989 24),(R Z4992 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1850,(R Z5493 u87 87),Z1850,Z1850⟩,⟨Z2750,Z6719,Z2750,Z2750⟩⟩,⟨⟨(R Z297 u102 102),Z3881,(R (R Z7743 u44 44) u108 108),(R Z297 u102 102)⟩,⟨(R u24 Z1197 24),(R Z5109 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2025,(R Z5659 u96 96),Z2025,Z2025⟩,⟨(R u63 Z3025 63),Z6892,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4738 u76 76),(R (R Z7848 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1405,(R Z5223 u90 90),Z1405,Z1405⟩,⟨Z2182,(R Z5840 u120 120),Z2182,Z2182⟩,⟨Z3216,(R (R Z7063 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z721 u110 110),Z4864,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5363 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6338,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3437,(R (R Z7372 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R (R Z7668 u44 44) u108 108),Z159⟩,⟨Z1048,(R (R Z5033 u76 76) u120 120),Z1048,Z1048⟩,⟨(R u38 Z1880 38),(R (R Z5521 u90 90) u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2811 63),Z6777,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4148 u96 96),Z7766,(R u24 Z356 24)⟩,⟨Z1277,(R Z5141 u96 96),Z1277,Z1277⟩,⟨(R u38 Z2043 38),(R Z5712 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3093,Z6944,Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),(R Z4769 u87 87),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5264 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z7117,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4908 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5399,Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,Z7437,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7568,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4937 u76 76) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1801,(R (R Z5432 u87 87) u96 96),Z1801,Z1801⟩,⟨Z2666,Z6566,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z212 1),Z3826,Z7695,(R u1 Z212 1)⟩,⟨(R u82 Z1109 82),Z5069,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u38 Z1934 38),(R (R Z5563 u90 90) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),Z6841,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4419 u90 90),(R (R Z7809 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R Z1314 u18 18),(R Z5180 u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2110,(R Z5746 u96 96),Z2110,Z2110⟩,⟨(R u63 Z3128 63),Z6994,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4806 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,(R Z5311 u120 120),Z1502,Z1502⟩,⟨(R u38 Z2357 38),Z6062,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3271 63),Z7150,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R Z7625 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z4971 u76 76) u90 90),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1828,(R Z5466 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2701 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3863,(R (R Z7725 u44 44) u108 108),(R u38 Z265 38)⟩,⟨(R u24 Z1185 24),(R Z5092 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z1990,(R Z5606 u96 96),Z1990,Z1990⟩,⟨Z2990,Z6867,Z2990,Z2990⟩⟩,⟨⟨Z465,(R Z4552 u96 96),Z7831,Z465⟩,⟨Z1393,(R Z5209 u87 87),Z1393,Z1393⟩,⟨Z2144,Z5785,Z2144,Z2144⟩,⟨Z3196,Z7019,Z3196,Z3196⟩⟩,⟨⟨Z696,(R Z4838 u96 96),Z696,Z696⟩,⟨Z1519,(R Z5333 u90 90),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6158,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,Z7296,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R Z7648 u110 110),(R u65 Z115 65)⟩,⟨(R u82 Z1000 82),(R (R Z5004 u76 76) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1857,(R (R Z5503 u87 87) u120 120),Z1857,Z1857⟩,⟨Z2768,(R (R Z6726 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),(R Z3992 u87 87),(R (R Z7749 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R u24 Z1201 24),(R Z5114 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2030,Z5668,Z2030,Z2030⟩,⟨(R u127 Z3050 127),Z6898,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4748 u76 76) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1409,(R Z5230 u90 90),Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z5849,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3225,Z7080,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z727 15),(R Z4880 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5368 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6410,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R (R (R Z7388 u44 44) u108 108) u110 110),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z167,Z3760,Z7672,Z167⟩,⟨Z1069,(R (R Z5044 u76 76) u120 120),Z1069,Z1069⟩,⟨Z1913,(R (R Z5529 u90 90) u120 120),Z1913,Z1913⟩,⟨Z2829,(R (R Z6813 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u24 Z372 24),(R Z4244 u120 120),(R Z7772 u110 110),(R u24 Z372 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5146 u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2047,(R Z5716 u96 96),Z2047,Z2047⟩,⟨(R Z3097 u44 44),Z6973,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4780,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1468,Z5271,Z1468,Z1468⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z7124 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4917 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1753,(R Z5409 u120 120),Z1753,Z1753⟩,⟨(R u49 Z2598 49),Z6486,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,Z7442,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3601,Z7581,(R u65 Z28 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4950 u76 76),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1811,(R (R Z5443 u87 87) u96 96),Z1811,Z1811⟩,⟨Z2671,Z6594,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7705,(R u65 Z226 65)⟩,⟨(R u82 Z1119 82),(R Z5073 u87 87),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u38 Z1938 38),(R (R Z5574 u90 90) u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2955 113),Z6847,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4504 u120 120),Z7815,(R u65 Z437 65)⟩,⟨Z1364,(R Z5187 u120 120),Z1364,Z1364⟩,⟨Z2116,(R (R Z5750 u96 96) u120 120),Z2116,Z2116⟩,⟨(R u127 Z3153 127),Z6999,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R (R Z4810 u87 87) u120 120),Z669,Z669⟩,⟨Z1506,(R Z5315 u87 87),Z1506,Z1506⟩,⟨Z2361,(R (R Z6082 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u127 Z3291 127),Z7156,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3651,Z7635,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z969 u81 81) u87 87),(R (R Z4977 u76 76) u90 90),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z1837,(R Z5472 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2731 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z281,Z3873,(R Z7729 u110 110),Z281⟩,⟨(R u24 Z1189 24),(R (R Z5099 u87 87) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2006,(R Z5629 u120 120),Z2006,Z2006⟩,⟨Z3003,(R (R Z6876 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z474,(R Z4684 u120 120),(R (R Z7835 u44 44) u108 108),Z474⟩,⟨Z1397,(R Z5214 u87 87),Z1397,Z1397⟩,⟨Z2154,Z5819,Z2154,Z2154⟩,⟨Z3200,(R (R (R Z7027 u44 44) u108 108) u110 110),Z3200,Z3200⟩⟩,⟨⟨Z705,(R Z4851 u96 96),Z705,Z705⟩,⟨Z1535,(R Z5349 u120 120),Z1535,Z1535⟩,⟨Z2454,Z6298,Z2454,Z2454⟩,⟨Z3395,Z7340,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7653,(R u65 Z126 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1866 u108 108),(R Z5508 u87 87),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2788,Z6736,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z320 15),(R Z4008 u96 96),Z7753,(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),Z5125,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u38 Z2034 38),Z5698,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3061 127),Z6921,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4754 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z5244 u120 120),Z1413,Z1413⟩,⟨(R Z2214 u44 44),(R Z5857 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3229 u110 110),Z7106,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4895 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6438,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7393 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3764,(R (R Z7679 u44 44) u108 108),Z179⟩,⟨(R Z1074 u81 81),(R (R Z5054 u76 76) u120 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1920 u102 102),(R (R Z5535 u90 90) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,Z6822,Z2860,Z2860⟩⟩,⟨⟨Z386,(R Z4272 u96 96),(R (R (R Z7787 u44 44) u108 108) u110 110),Z386⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨Z2061,(R Z5730 u96 96),Z2061,Z2061⟩,⟨Z3108,(R Z6978 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R Z591 u44 44),(R Z4785 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1478,Z5276,Z1478,Z1478⟩,⟨(R Z2343 u110 110),(R (R Z6011 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4922 u76 76) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5418 u87 87) u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2623 113),Z6510,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3547,(R Z7464 u110 110),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R (R Z7479 u44 44) u108 108) u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4930 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,(R (R Z5424 u87 87) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6530,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3795,Z7685,(R Z191 u76 76)⟩,⟨(R u24 Z1080 24),Z5061,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z1927 38),(R (R Z5540 u90 90) u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2880,Z6832,Z2880,Z2880⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4328 u87 87) u96 96),Z7795,(R Z400 u88 88)⟩,⟨Z1300,Z5168,Z1300,Z1300⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5737 u96 96),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3119,Z6984,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),Z4795,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R Z5300 u120 120),Z1494,Z1494⟩,⟨(R u38 Z2350 38),Z6023,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3264,Z7134,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R (R Z7592 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z917,(R (R Z4959 u76 76) u87 87),Z917,Z917⟩,⟨Z1817,(R (R Z5457 u87 87) u96 96),Z1817,Z1817⟩,⟨Z2683,(R (R Z6634 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7714 u110 110),(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),Z5081,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z1943 38),(R (R Z5585 u90 90) u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2977,Z6856,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z4532 u96 96),(R (R Z7824 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1376,Z5192,Z1376,Z1376⟩,⟨Z2131,Z5770,Z2131,Z2131⟩,⟨(R u127 Z3165 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4816 u90 90),Z689,Z689⟩,⟨Z1512,(R Z5323 u87 87),Z1512,Z1512⟩,⟨(R u38 Z2366 38),Z6098,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3318,(R (R Z7165 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7641,Z88⟩,⟨Z980,(R (R Z4988 u76 76) u120 120),Z980,Z980⟩,⟨Z1845,(R Z5490 u87 87),Z1845,Z1845⟩,⟨(R u113 Z2743 113),Z6710,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z294,Z3878,Z7738,Z294⟩,⟨(R u24 Z1194 24),(R (R Z5104 u90 90) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2016,(R Z5651 u120 120),Z2016,Z2016⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4733 u76 76),(R (R (R Z7845 u44 44) u108 108) u110 110),Z484⟩,⟨Z1402,(R Z5220 u87 87),Z1402,Z1402⟩,⟨Z2170,Z5833,Z2170,Z2170⟩,⟨Z3210,Z7034,Z3210,Z3210⟩⟩,⟨⟨Z718,(R (R Z4856 u96 96) u120 120),Z718,Z718⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5360 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),Z6326,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3432,Z7351,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R (R Z7662 u44 44) u108 108),Z139⟩,⟨Z1044,(R Z5019 u76 76),Z1044,Z1044⟩,⟨(R u38 Z1873 38),(R (R Z5518 u90 90) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6745,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4116 u76 76),(R (R Z7762 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1260,Z5136,Z1260,Z1260⟩,⟨Z2040,(R Z5709 u96 96),Z2040,Z2040⟩,⟨Z3073,Z6936,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R Z4765 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5260 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2237 u108 108),(R Z5869 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4904 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5390,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6458,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7431,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7484 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R (R Z4934 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1798,(R (R Z5429 u87 87) u90 90),Z1798,Z1798⟩,⟨Z2658,(R (R Z6551 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R (R Z7692 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z1092 24),Z5066,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z1931 38),(R (R Z5548 u90 90) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),Z6837,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4360 u87 87) u120 120),Z7801,(R Z404 u88 88)⟩,⟨(R Z1309 u18 18),Z5174,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2083,(R Z5743 u96 96),Z2083,Z2083⟩,⟨(R Z3123 u108 108),Z6989,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4801 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R Z5307 u120 120),Z1499,Z1499⟩,⟨Z2354,Z6050,Z2354,Z2354⟩,⟨(R u63 Z3268 63),Z7143,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7617,(R u1 Z42 1)⟩,⟨Z941,(R (R Z4966 u76 76) u90 90),Z941,Z941⟩,⟨Z1822,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1822,Z1822⟩,⟨(R (R Z2696 u114 114) u120 120),(R (R (R Z6674 u44 44) u108 108) u110 110),(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨(R u38 Z256 38),Z3860,Z7721,(R u38 Z256 38)⟩,⟨Z1155,(R (R Z5088 u87 87) u90 90),Z1155,Z1155⟩,⟨(R u38 Z1950 38),(R Z5602 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2986,(R (R Z6864 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z459,(R (R Z4543 u96 96) u120 120),(R Z7828 u110 110),Z459⟩,⟨Z1389,(R Z5205 u120 120),Z1389,Z1389⟩,⟨Z2136,Z5775,Z2136,Z2136⟩,⟨Z3188,Z7015,Z3188,Z3188⟩⟩,⟨⟨Z693,(R Z4825 u90 90),Z693,Z693⟩,⟨Z1516,(R Z5327 u90 90),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z7169 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,Z7645,(R u1 Z100 1)⟩,⟨Z990,(R (R Z4999 u76 76) u120 120),Z990,Z990⟩,⟨Z1851,(R (R Z5496 u87 87) u120 120),Z1851,Z1851⟩,⟨Z2753,Z6720,Z2753,Z2753⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z7744 u110 110),(R Z298 u102 102)⟩,⟨(R u24 Z1198 24),(R Z5110 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2027,(R (R Z5660 u96 96) u120 120),Z2027,Z2027⟩,⟨(R u63 Z3037 63),Z6893,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4740 u76 76) u96 96),(R Z7849 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1406,(R (R Z5224 u90 90) u96 96),Z1406,Z1406⟩,⟨(R (R Z2183 u108 108) u110 110),Z5843,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3218,Z7066,Z3218,Z3218⟩⟩,⟨⟨(R Z722 u110 110),(R Z4865 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5365 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6342,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3439,(R (R Z7378 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3756,(R Z7669 u110 110),Z164⟩,⟨Z1057,(R Z5034 u76 76),Z1057,Z1057⟩,⟨Z1885,(R Z5522 u90 90),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6782,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4180 u120 120),Z7767,(R u24 Z359 24)⟩,⟨Z1280,(R Z5143 u96 96),Z1280,Z1280⟩,⟨(R u38 Z2044 38),(R Z5713 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3094 u44 44),(R (R Z6966 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z573,(R Z4773 u96 96),Z573,Z573⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5265 u96 96) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2300,Z5970,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7118,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4909 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),(R Z5400 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2594,(R (R Z6474 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3517,(R (R Z7439 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7571,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4938 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5433 u87 87),Z1808,Z1808⟩,⟨Z2667,(R (R Z6582 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R (R Z7700 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1110,(R Z5070 u120 120),Z1110,Z1110⟩,⟨(R u38 Z1935 38),(R Z5568 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2947 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4428 u96 96),(R (R Z7810 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1341,Z5183,Z1341,Z1341⟩,⟨Z2112,(R (R Z5747 u96 96) u120 120),Z2112,Z2112⟩,⟨(R u63 Z3140 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4807 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5312,Z1503,Z1503⟩,⟨Z2358,Z6066,Z2358,Z2358⟩,⟨(R u63 Z3272 63),Z7152,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3641,(R (R Z7626 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z965 u81 81) u87 87),(R (R Z4972 u76 76) u90 90),(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨Z1830,(R Z5469 u87 87),Z1830,Z1830⟩,⟨(R u49 Z2707 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3864,(R (R Z7726 u44 44) u108 108),(R u38 Z267 38)⟩,⟨(R u24 Z1186 24),(R Z5095 u87 87),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2001,Z5613,Z2001,Z2001⟩,⟨Z2992,(R (R Z6869 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z471,Z4560,Z7832,Z471⟩,⟨Z1394,(R Z5210 u87 87),Z1394,Z1394⟩,⟨Z2145,(R Z5786 u120 120),Z2145,Z2145⟩,⟨Z3197,Z7020,Z3197,Z3197⟩⟩,⟨⟨Z697,Z4839,Z697,Z697⟩,⟨Z1520,(R (R Z5337 u90 90) u120 120),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6162,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,Z7332,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7649,(R u65 Z116 65)⟩,⟨Z1004,(R (R Z5005 u76 76) u96 96),Z1004,Z1004⟩,⟨Z1860,(R Z5504 u87 87),Z1860,Z1860⟩,⟨(R u38 Z2769 38),Z6728,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3993 u90 90),(R Z7750 u110 110),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),(R Z5116 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u38 Z2031 38),Z5670,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3051 127),Z6899,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4749 u76 76),Z512,Z512⟩,⟨Z1410,(R Z5231 u90 90),Z1410,Z1410⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5850 u120 120),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R Z3226 u110 110),Z7095,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u24 Z1617 24),(R Z5369 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),Z6414,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R (R Z7389 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R (R Z7673 u44 44) u108 108),Z173⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z5048 u76 76) u120 120),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z1917,(R Z5531 u90 90),Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z6818,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,(R Z4256 u87 87),(R (R Z7777 u44 44) u108 108),Z375⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5147 u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2048,(R Z5726 u96 96),Z2048,Z2048⟩,⟨Z3099,Z6974,Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R Z4781 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1469,Z5272,Z1469,Z1469⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7125,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,(R (R Z4918 u76 76) u120 120),Z758,Z758⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5412 u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2610 49),Z6490,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z7445,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7583 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R Z4952 u76 76) u87 87) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1812,(R Z5447 u87 87),Z1812,Z1812⟩,⟨Z2672,(R (R Z6610 u44 44) u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R (R Z7707 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u82 Z1120 82),(R Z5074 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u38 Z1939 38),(R Z5577 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2956 113),Z6849,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4513 u96 96),Z7817,(R u65 Z440 65)⟩,⟨Z1366,Z5188,Z1366,Z1366⟩,⟨Z2121,(R (R Z5751 u96 96) u120 120),Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z7000,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4811 u87 87),Z671,Z671⟩,⟨Z1507,(R (R Z5316 u87 87) u96 96),Z1507,Z1507⟩,⟨(R u38 Z2362 38),(R (R Z6083 u44 44) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3293 127),Z7157,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z7636,(R u65 Z68 65)⟩,⟨Z970,(R (R Z4980 u76 76) u96 96),Z970,Z970⟩,⟨(R Z1839 u44 44),(R Z5481 u87 87),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2732 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3874,Z7730,Z284⟩,⟨(R u24 Z1190 24),(R Z5100 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2007,(R Z5635 u120 120),Z2007,Z2007⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z6877 u44 44) u108 108),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z475,(R Z4700 u120 120),(R (R Z7836 u44 44) u108 108),Z475⟩,⟨Z1398,(R Z5215 u87 87),Z1398,Z1398⟩,⟨Z2155,(R Z5820 u120 120),Z2155,Z2155⟩,⟨Z3201,(R (R Z7028 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z708,(R Z4852 u96 96),Z708,Z708⟩,⟨Z1536,Z5350,Z1536,Z1536⟩,⟨(R Z2475 u44 44),Z6306,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3412,Z7343,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7655 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u82 Z1011 82),(R (R Z5010 u76 76) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1868 u108 108),(R (R Z5510 u90 90) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6737,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4040 u120 120),(R (R Z7754 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u24 Z1208 24),(R Z5127 u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2035,Z5700,Z2035,Z2035⟩,⟨(R u127 Z3062 127),(R (R Z6927 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4757 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨Z2229,(R Z5860 u120 120),Z2229,Z2229⟩,⟨(R u63 Z3232 63),Z7107,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4898 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5375,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6442,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,Z7395,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z183,Z3765,(R (R Z7680 u44 44) u108 108),Z183⟩,⟨(R (R Z1075 u81 81) u87 87),(R (R Z5055 u76 76) u120 120),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R Z1922 u102 102),(R (R Z5536 u90 90) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R (R Z6824 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z390,(R Z4301 u120 120),(R (R Z7788 u44 44) u108 108),Z390⟩,⟨Z1292,(R Z5154 u120 120),Z1292,Z1292⟩,⟨Z2063,(R Z5733 u96 96),Z2063,Z2063⟩,⟨Z3110,Z6979,Z3110,Z3110⟩⟩,⟨⟨Z618,(R Z4788 u96 96),Z618,Z618⟩,⟨Z1479,Z5288,Z1479,Z1479⟩,⟨(R Z2344 u110 110),Z6018,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),Z7129,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4923 u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5419 u87 87) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3551,Z7466,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R (R Z7480 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4931 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,(R (R Z5426 u87 87) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6534,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3797,Z7687,(R Z192 u76 76)⟩,⟨Z1086,(R Z5062 u96 96),Z1086,Z1086⟩,⟨(R u38 Z1928 38),(R (R Z5541 u90 90) u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R (R Z6834 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z401,(R Z4332 u87 87),Z7796,Z401⟩,⟨Z1301,(R Z5169 u120 120),Z1301,Z1301⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5738 u96 96),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3120 u108 108),Z6985,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4796 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z5302,Z1495,Z1495⟩,⟨Z2351,Z6026,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7135,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R (R Z7600 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z935,(R (R Z4962 u76 76) u87 87),Z935,Z935⟩,⟨Z1818,(R (R Z5458 u87 87) u96 96),Z1818,Z1818⟩,⟨Z2693,(R (R Z6635 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7715,(R u65 Z239 65)⟩,⟨(R u24 Z1132 24),(R Z5085 u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u38 Z1944 38),(R Z5595 u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2978,(R (R Z6858 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),(R Z4536 u96 96),(R (R Z7825 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1381,(R Z5193 u87 87),Z1381,Z1381⟩,⟨Z2133,(R Z5771 u120 120),Z2133,Z2133⟩,⟨(R u127 Z3166 127),(R Z7012 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R Z4819 u90 90),Z690,Z690⟩,⟨Z1513,(R (R Z5324 u87 87) u120 120),Z1513,Z1513⟩,⟨Z2367,Z6110,Z2367,Z2367⟩,⟨Z3319,(R (R Z7166 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,Z7642,(R u1 Z89 1)⟩,⟨(R u24 Z987 24),(R Z4989 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1847,(R (R Z5491 u87 87) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2744 113),Z6713,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3879,Z7740,(R Z295 u102 102)⟩,⟨(R u24 Z1195 24),(R Z5105 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2022,(R Z5653 u96 96),Z2022,Z2022⟩,⟨(R u63 Z3023 63),Z6890,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z492,(R (R Z4736 u76 76) u87 87),(R (R Z7846 u44 44) u108 108),Z492⟩,⟨Z1403,(R Z5221 u87 87),Z1403,Z1403⟩,⟨Z2171,(R Z5835 u120 120),Z2171,Z2171⟩,⟨Z3212,Z7036,Z3212,Z3212⟩⟩,⟨⟨(R Z719 u110 110),(R Z4857 u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5361,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6330 u44 44) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3433,(R (R Z7357 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R Z7663 u110 110),Z141⟩,⟨Z1045,(R Z5020 u76 76),Z1045,Z1045⟩,⟨(R u38 Z1874 38),(R Z5519 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,Z6746,Z2806,Z2806⟩⟩,⟨⟨(R Z349 u87 87),Z4121,(R Z7763 u110 110),(R Z349 u87 87)⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨(R u38 Z2041 38),(R Z5710 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3086,(R (R Z6941 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4767,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5261 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2238 u108 108),(R Z5870 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),Z7115,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4906 u76 76) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5393,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6462,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,Z7432,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7486,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4935 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1799,(R (R Z5430 u87 87) u90 90),Z1799,Z1799⟩,⟨Z2664,Z6558,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R Z7693 u110 110),(R u1 Z201 1)⟩,⟨(R u82 Z1107 82),Z5067,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u38 Z1932 38),(R Z5550 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),Z6839,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4380 u90 90) u96 96),(R (R Z7803 u44 44) u108 108),(R Z405 u88 88)⟩,⟨(R Z1310 u18 18),(R Z5175 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2084,(R (R Z5744 u96 96) u120 120),Z2084,Z2084⟩,⟨Z3124,Z6990,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4802 u87 87) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨Z2355,Z6054,Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z7145,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R (R Z7623 u44 44) u108 108) u110 110),(R u1 Z44 1)⟩,⟨Z951,(R (R (R Z4968 u76 76) u90 90) u96 96),Z951,Z951⟩,⟨Z1824,(R (R Z5462 u87 87) u96 96),Z1824,Z1824⟩,⟨(R (R Z2699 u114 114) u120 120),(R (R (R Z6675 u44 44) u108 108) u110 110),(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3861,(R (R (R Z7723 u44 44) u108 108) u110 110),(R u38 Z262 38)⟩,⟨(R u24 Z1183 24),(R Z5090 u87 87),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z1977,(R Z5604 u96 96),Z1977,Z1977⟩,⟨Z2987,(R Z6865 u110 110),Z2987,Z2987⟩⟩,⟨⟨Z462,(R (R Z4544 u96 96) u120 120),(R Z7829 u110 110),Z462⟩,⟨Z1390,Z5207,Z1390,Z1390⟩,⟨Z2141,(R Z5783 u120 120),Z2141,Z2141⟩,⟨Z3194,(R (R Z7017 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z694,(R Z4827 u96 96),Z694,Z694⟩,⟨Z1517,(R Z5328 u90 90),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6134,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z7170,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,Z7646,(R u1 Z102 1)⟩,⟨(R u82 Z998 82),(R Z5001 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1854,(R (R Z5500 u87 87) u120 120),Z1854,Z1854⟩,⟨(R u38 Z2765 38),Z6721,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3885,Z7746,(R Z299 u102 102)⟩,⟨(R u24 Z1199 24),(R Z5111 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2028,(R Z5661 u96 96),Z2028,Z2028⟩,⟨(R u127 Z3045 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4744 u76 76),(R Z7850 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1407,(R Z5225 u90 90),Z1407,Z1407⟩,⟨(R (R Z2184 u108 108) u110 110),Z5846,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3221,Z7071,Z3221,Z3221⟩⟩,⟨⟨(R Z723 u110 110),Z4866,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5366 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6346,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7379 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z165,Z3758,Z7670,Z165⟩,⟨Z1058,(R (R Z5039 u76 76) u120 120),Z1058,Z1058⟩,⟨Z1897,(R Z5525 u90 90),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z6788 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4196 u87 87),Z7768,(R u24 Z365 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5144 u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u38 Z2045 38),(R (R Z5714 u96 96) u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3095 u44 44),Z6971,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,Z4777,Z579,Z579⟩,⟨Z1447,(R Z5266 u96 96),Z1447,Z1447⟩,⟨Z2302,Z5978,Z2302,Z2302⟩,⟨(R u127 Z3250 127),Z7120,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4910 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1730 38),Z5401,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2595 49),(R Z6478 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R Z7440 u110 110),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7573 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z5439 u87 87),Z1809,Z1809⟩,⟨Z2669,(R (R Z6583 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R Z7701 u110 110),(R u65 Z221 65)⟩,⟨Z1111,Z5071,Z1111,Z1111⟩,⟨(R u38 Z1936 38),(R (R Z5569 u90 90) u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2952 113),Z6845,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4460 u120 120),(R (R Z7811 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1343,(R Z5184 u120 120),Z1343,Z1343⟩,⟨Z2113,(R Z5748 u96 96),Z2113,Z2113⟩,⟨(R u127 Z3151 127),(R Z6997 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4808 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R (R Z5313 u87 87) u90 90),Z1504,Z1504⟩,⟨(R u38 Z2359 38),Z6070,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3273 63),(R (R Z7153 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7633,(R u65 Z65 65)⟩,⟨(R (R Z966 u81 81) u87 87),(R (R Z4975 u76 76) u90 90),(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨Z1831,(R (R Z5470 u87 87) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R (R Z6681 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3866,(R Z7727 u110 110),Z275⟩,⟨(R u24 Z1187 24),(R Z5096 u87 87),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2002,(R Z5614 u120 120),Z2002,Z2002⟩,⟨Z2994,(R (R (R Z6874 u44 44) u108 108) u110 110),Z2994,Z2994⟩⟩,⟨⟨Z472,(R Z4580 u120 120),(R (R (R Z7833 u44 44) u108 108) u110 110),Z472⟩,⟨Z1395,(R (R Z5211 u87 87) u96 96),Z1395,Z1395⟩,⟨Z2146,(R Z5787 u120 120),Z2146,Z2146⟩,⟨Z3198,Z7021,Z3198,Z3198⟩⟩,⟨⟨Z702,(R Z4846 u120 120),Z702,Z702⟩,⟨Z1526,(R Z5339 u90 90),Z1526,Z1526⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6166,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7650,(R u65 Z117 65)⟩,⟨Z1005,(R (R Z5006 u76 76) u96 96),Z1005,Z1005⟩,⟨Z1863,(R (R Z5506 u87 87) u120 120),Z1863,Z1863⟩,⟨(R u38 Z2773 38),Z6729,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3997,Z7751,(R u15 Z315 15)⟩,⟨(R u24 Z1203 24),Z5117,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u38 Z2032 38),Z5671,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3056 127),Z6900,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4751,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,(R (R Z5232 u90 90) u120 120),Z1411,Z1411⟩,⟨(R Z2211 u44 44),(R Z5851 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3227 u110 110),Z7096,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4886 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R (R Z5370 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6422,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z7390 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z174,Z3762,Z7677,Z174⟩,⟨(R (R Z1071 u81 81) u87 87),(R (R Z5051 u76 76) u120 120),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨(R Z1918 u102 102),(R (R Z5532 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6819,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,(R Z4269 u96 96),Z7779,Z380⟩,⟨(R Z1287 u81 81),Z5149,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2049,(R Z5728 u96 96),Z2049,Z2049⟩,⟨Z3101,Z6975,Z3101,Z3101⟩⟩,⟨⟨(R Z589 u44 44),Z4783,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,Z5273,Z1470,Z1470⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7126,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4919 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1760 u102 102),(R Z5415 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2621 113),Z6494,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3545,(R (R Z7448 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7584 u110 110),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z4953 u76 76) u87 87),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1813,(R (R Z5451 u87 87) u120 120),Z1813,Z1813⟩,⟨Z2673,(R (R Z6611 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7708 u110 110),(R u65 Z232 65)⟩,⟨(R u82 Z1121 82),Z5076,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u38 Z1940 38),(R (R Z5581 u90 90) u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4516 u96 96),(R Z7819 u110 110),(R u65 Z441 65)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2125,(R Z5752 u96 96),Z2125,Z2125⟩,⟨(R u127 Z3162 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4812 u87 87),Z676,Z676⟩,⟨Z1508,(R Z5317 u87 87),Z1508,Z1508⟩,⟨(R u38 Z2363 38),(R (R Z6084 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3296 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3654,(R (R Z7638 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z975 24),(R Z4981 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1840 u44 44),(R (R Z5485 u87 87) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2733 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z285,Z3875,Z7731,Z285⟩,⟨(R u24 Z1191 24),(R Z5101 u87 87),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2009,Z5636,Z2009,Z2009⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6879 u110 110),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z478,(R Z4712 u120 120),(R Z7838 u110 110),Z478⟩,⟨Z1399,(R Z5216 u87 87),Z1399,Z1399⟩,⟨Z2156,Z5824,Z2156,Z2156⟩,⟨Z3202,(R (R Z7029 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z709,(R Z4853 u96 96),Z709,Z709⟩,⟨Z1546,(R Z5352 u96 96),Z1546,Z1546⟩,⟨(R Z2476 u44 44),Z6310,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7657,(R u65 Z128 65)⟩,⟨(R u82 Z1012 82),(R (R Z5011 u76 76) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1869 u108 108),(R Z5511 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2801 u114 114) u120 120),Z6738,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4068 u76 76) u90 90),(R (R (R Z7759 u44 44) u108 108) u110 110),(R u79 Z331 79)⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨Z2036,(R Z5702 u120 120),Z2036,Z2036⟩,⟨(R u127 Z3063 127),Z6930,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4761,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1415,(R Z5247 u96 96),Z1415,Z1415⟩,⟨Z2230,(R Z5863 u120 120),Z2230,Z2230⟩,⟨(R u63 Z3233 63),Z7108,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4899,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5378,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6450,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3465,Z7423,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z186,Z3773,(R (R Z7681 u44 44) u108 108),Z186⟩,⟨Z1076,(R Z5058 u87 87),Z1076,Z1076⟩,⟨Z1923,(R (R Z5537 u90 90) u96 96),Z1923,Z1923⟩,⟨(R u24 Z2872 24),Z6826,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z392,(R Z4303 u120 120),(R (R Z7789 u44 44) u108 108),Z392⟩,⟨Z1294,Z5155,Z1294,Z1294⟩,⟨Z2065,(R Z5734 u96 96),Z2065,Z2065⟩,⟨Z3112,Z6980,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z619 15),Z4789,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,(R Z5289 u120 120),Z1480,Z1480⟩,⟨(R Z2345 u110 110),Z6019,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),Z7130,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4924 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R Z6518 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,(R (R Z7469 u44 44) u108 108),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z7481 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4932 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1796,(R (R Z5427 u87 87) u90 90),Z1796,Z1796⟩,⟨Z2645,Z6538,Z2645,Z2645⟩⟩,⟨⟨(R Z193 u76 76),Z3799,Z7689,(R Z193 u76 76)⟩,⟨(R u24 Z1090 24),Z5063,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z1929 38),(R Z5544 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R Z6835 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4341 u87 87),(R (R Z7798 u44 44) u108 108),(R Z402 u88 88)⟩,⟨Z1304,Z5170,Z1304,Z1304⟩,⟨(R Z2081 u120 120),(R (R Z5740 u96 96) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),(R (R Z6987 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4799 u87 87) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R Z5304 u120 120),Z1496,Z1496⟩,⟨Z2352,Z6030,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7614 u110 110),(R u1 Z39 1)⟩,⟨Z939,(R (R (R Z4963 u76 76) u87 87) u120 120),Z939,Z939⟩,⟨Z1819,(R (R Z5459 u87 87) u96 96),Z1819,Z1819⟩,⟨(R (R Z2694 u114 114) u120 120),(R (R Z6654 u44 44) u108 108),(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨Z244,Z3858,Z7716,Z244⟩,⟨(R u24 Z1135 24),Z5086,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u38 Z1945 38),(R Z5598 u96 96),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2981,(R Z6859 u110 110),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),(R Z4540 u96 96),(R (R Z7826 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1382,(R Z5194 u90 90),Z1382,Z1382⟩,⟨Z2134,Z5772,Z2134,Z2134⟩,⟨Z3177,Z7013,Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4822 u90 90),Z691,Z691⟩,⟨Z1514,(R Z5325 u87 87),Z1514,Z1514⟩,⟨(R u38 Z2368 38),Z6122,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3320,(R Z7167 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7643,(R u1 Z91 1)⟩,⟨(R u24 Z988 24),(R (R Z4991 u76 76) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1848,(R Z5492 u87 87),Z1848,Z1848⟩,⟨(R u113 Z2745 113),Z6716,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,Z7741,(R Z296 u102 102)⟩,⟨(R u24 Z1196 24),(R Z5108 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2024,(R Z5656 u96 96),Z2024,Z2024⟩,⟨(R u63 Z3024 63),Z6891,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z503,(R (R Z4737 u76 76) u90 90),(R (R Z7847 u44 44) u108 108),Z503⟩,⟨Z1404,(R Z5222 u90 90),Z1404,Z1404⟩,⟨Z2172,(R Z5836 u120 120),Z2172,Z2172⟩,⟨Z3214,Z7057,Z3214,Z3214⟩⟩,⟨⟨(R Z720 u110 110),(R Z4858 u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5362,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6331 u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3434,(R (R Z7365 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z152,Z3738,Z7665,Z152⟩,⟨Z1046,(R Z5032 u76 76),Z1046,Z1046⟩,⟨(R u38 Z1875 38),(R Z5520 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2808 63),(R (R Z6774 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z4123,(R Z7764 u110 110),Z353⟩,⟨Z1274,(R Z5138 u96 96),Z1274,Z1274⟩,⟨(R u38 Z2042 38),(R Z5711 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z3092 u44 44),Z6943,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4768,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5263 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2240 u108 108),Z5954,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4907 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5394 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6466,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3503,Z7434,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7567,(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4936 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1800,(R Z5431 u87 87),Z1800,Z1800⟩,⟨Z2665,Z6562,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7694,(R u1 Z206 1)⟩,⟨(R u82 Z1108 82),Z5068,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u38 Z1933 38),(R Z5562 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),Z6840,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R (R Z4412 u90 90) u120 120),(R (R (R Z7808 u44 44) u108 108) u110 110),Z406⟩,⟨(R Z1312 u18 18),Z5177,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2108,(R Z5745 u96 96),Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z6993,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4803 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R Z5310 u120 120),Z1501,Z1501⟩,⟨(R u38 Z2356 38),Z6058,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3270 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z7624 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z952,(R (R Z4969 u76 76) u90 90),Z952,Z952⟩,⟨Z1825,(R (R Z5463 u87 87) u96 96),Z1825,Z1825⟩,⟨Z2700,(R (R (R Z6676 u44 44) u108 108) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u38 Z263 38),Z3862,(R (R Z7724 u44 44) u108 108),(R u38 Z263 38)⟩,⟨(R u24 Z1184 24),(R (R Z5091 u87 87) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z1978,(R (R Z5605 u96 96) u120 120),Z1978,Z1978⟩,⟨Z2989,Z6866,Z2989,Z2989⟩⟩,⟨⟨Z463,(R Z4548 u96 96),Z7830,Z463⟩,⟨Z1392,(R (R Z5208 u87 87) u90 90),Z1392,Z1392⟩,⟨Z2142,Z5784,Z2142,Z2142⟩,⟨Z3195,(R Z7018 u110 110),Z3195,Z3195⟩⟩,⟨⟨Z695,(R Z4835 u120 120),Z695,Z695⟩,⟨Z1518,(R (R Z5329 u90 90) u96 96),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6150 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7171,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R (R Z7647 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u82 Z999 82),(R (R Z5002 u76 76) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1856,(R Z5502 u87 87),Z1856,Z1856⟩,⟨(R u38 Z2767 38),Z6724,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z300,(R Z3991 u87 87),Z7747,Z300⟩,⟨(R u24 Z1200 24),(R (R Z5112 u90 90) u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2029,(R Z5662 u96 96),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6897 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4747 u76 76),Z7852,(R Z510 u90 90)⟩,⟨Z1408,(R Z5228 u90 90),Z1408,Z1408⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5847 u120 120),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z7077 u44 44) u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z726 15),Z4879,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5367 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z6406,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7381,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z166,Z3759,Z7671,Z166⟩,⟨Z1059,(R Z5040 u76 76),Z1059,Z1059⟩,⟨Z1911,(R Z5528 u90 90),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6791,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4212 u96 96),(R (R Z7771 u44 44) u108 108),(R u24 Z369 24)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5145 u96 96) u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2046 38),(R Z5715 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3096 u44 44),Z6972,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z586,Z4779,Z586,Z586⟩,⟨Z1452,(R Z5267 u96 96),Z1452,Z1452⟩,⟨Z2317,Z5982,Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4911 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,(R Z5405 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6482,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z7441,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7577,(R u65 Z27 65)⟩,⟨(R u82 Z902 82),(R (R Z4949 u76 76) u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1810,(R (R Z5440 u87 87) u120 120),Z1810,Z1810⟩,⟨Z2670,Z6590,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7703,(R u65 Z225 65)⟩,⟨Z1112,Z5072,Z1112,Z1112⟩,⟨(R u38 Z1937 38),(R Z5571 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),Z6846,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4472 u96 96),(R Z7813 u110 110),(R u65 Z434 65)⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2115,(R Z5749 u96 96),Z2115,Z2115⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4809 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z5314 u87 87),Z1505,Z1505⟩,⟨Z2360,Z6078,Z2360,Z2360⟩,⟨(R u63 Z3274 63),Z7155,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7634,(R u65 Z66 65)⟩,⟨(R Z967 u81 81),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1834,(R Z5471 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z276,Z3868,(R Z7728 u110 110),Z276⟩,⟨(R u24 Z1188 24),(R Z5098 u87 87),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2004,Z5616,Z2004,Z2004⟩,⟨Z2997,(R (R Z6875 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z473,(R Z4640 u120 120),(R (R Z7834 u44 44) u108 108),Z473⟩,⟨Z1396,(R Z5212 u87 87),Z1396,Z1396⟩,⟨Z2153,Z5788,Z2153,Z2153⟩,⟨Z3199,(R (R Z7022 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z703,(R Z4849 u96 96),Z703,Z703⟩,⟨Z1534,(R Z5341 u96 96),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6274 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R (R Z7338 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7651,(R u65 Z118 65)⟩,⟨Z1006,(R (R Z5008 u76 76) u96 96),Z1006,Z1006⟩,⟨(R Z1865 u108 108),(R (R Z5507 u87 87) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2775,Z6730,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z318 15),(R Z4005 u96 96),Z7752,(R u15 Z318 15)⟩,⟨(R u24 Z1204 24),(R Z5124 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u38 Z2033 38),(R Z5690 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3057 127),Z6917,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4753 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1412,(R Z5236 u96 96),Z1412,Z1412⟩,⟨(R Z2212 u44 44),Z5852,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3228 u110 110),(R (R Z7102 u44 44) u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4891 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,(R Z5371 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7391 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z177,Z3763,(R (R (R Z7678 u44 44) u108 108) u110 110),Z177⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z5052 u76 76),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R Z1919 u102 102),(R (R Z5534 u90 90) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6820,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z383,(R Z4271 u96 96),Z7781,Z383⟩,⟨Z1289,Z5150,Z1289,Z1289⟩,⟨Z2050,(R (R Z5729 u96 96) u120 120),Z2050,Z2050⟩,⟨Z3106,(R (R Z6977 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z590 u44 44),(R Z4784 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1471,(R Z5274 u120 120),Z1471,Z1471⟩,⟨(R Z2342 u110 110),(R (R Z6010 u44 44) u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3256 127),Z7127,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4920 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5416 u120 120),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2622 113),Z6498,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,(R (R Z7456 u44 44) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,Z7587,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R Z4955 u76 76) u87 87) u96 96),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1814,(R (R Z5454 u87 87) u96 96),Z1814,Z1814⟩,⟨Z2681,(R (R Z6612 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7710,(R u65 Z233 65)⟩,⟨Z1122,(R Z5077 u96 96),Z1122,Z1122⟩,⟨(R u38 Z1941 38),(R Z5583 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,Z6853,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4524 u96 96),Z7821,(R u65 Z446 65)⟩,⟨Z1370,(R Z5190 u120 120),Z1370,Z1370⟩,⟨Z2128,Z5764,Z2128,Z2128⟩,⟨(R u127 Z3163 127),Z7008,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,(R Z4813 u90 90),Z682,Z682⟩,⟨Z1510,(R Z5320 u87 87),Z1510,Z1510⟩,⟨Z2364,Z6090,Z2364,Z2364⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7163 u44 44) u108 108) u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7639 u110 110),(R u65 Z70 65)⟩,⟨(R u24 Z976 24),(R Z4984 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1843 u44 44),(R Z5488 u87 87),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2738 113),Z6702,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z287,Z3876,Z7734,Z287⟩,⟨(R u24 Z1192 24),(R Z5102 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2010,(R Z5647 u120 120),Z2010,Z2010⟩,⟨(R (R Z3016 u90 90) u114 114),Z6881,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z481,Z4716,(R (R (R Z7843 u44 44) u108 108) u110 110),Z481⟩,⟨Z1400,(R Z5218 u87 87),Z1400,Z1400⟩,⟨(R Z2159 u44 44),Z5828,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3203,(R (R Z7030 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z711,(R Z4854 u96 96),Z711,Z711⟩,⟨(R (R Z1547 u90 90) u96 96),Z5353,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6314,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3418,(R (R Z7348 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7658,(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),(R Z5017 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5514 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),Z6739,(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4080 u76 76) u96 96),(R (R Z7760 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1236,Z5134,Z1236,Z1236⟩,⟨Z2038,Z5704,Z2038,Z2038⟩,⟨Z3068,Z6934,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4762,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1416,(R Z5255 u120 120),Z1416,Z1416⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R u63 Z3235 63),Z7111,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4901 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6451,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7427,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3793,(R Z7683 u110 110),(R Z188 u76 76)⟩,⟨(R u24 Z1078 24),(R Z5059 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z1925 38),(R (R Z5538 u90 90) u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u24 Z2875 24),Z6827,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z394,(R Z4304 u120 120),(R (R Z7790 u44 44) u108 108),Z394⟩,⟨Z1295,Z5156,Z1295,Z1295⟩,⟨Z2074,(R (R Z5735 u96 96) u120 120),Z2074,Z2074⟩,⟨Z3115,Z6982,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z620 15),Z4793,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R Z5295 u120 120),Z1490,Z1490⟩,⟨Z2347,Z6021,Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4926 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1786,(R (R Z5421 u87 87) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z6522,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,(R Z7470 u110 110),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38489 ok38489)
