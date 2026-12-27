import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s30691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 1062957271447437380) (lf 57349)) (node (lf 92487031319405306755432466) (lf 963886874261880848) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056162730178) (lf 9150539933640156676168) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 1062926485121859596) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 9150666010240467468316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 122608163454996) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 1062977062656868372) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1116992774085738550) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926090784102505085681668) (lf 900814488306352172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 14967079004) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 115459861659686) (lf 8658034801) (lf 8658034801))) (node (node (lf 162734700568614) (lf 774704900767711248) (lf 162734700568614) (lf 162734700568614)) (node (lf 5167996941) (lf 1080969471201902644) (lf 5167996941) (lf 5167996941)) (node (lf 16040960235) (lf 134153237332056) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 127557442535506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 94568939094032) (lf 1044950569250914386) (lf 1597575)) (node (lf 33538661720085) (lf 9150341751067296202780) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 1135024762163740748) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187076642734132) (lf 91265370996756) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94568470126724) (lf 1135014319756378152) (lf 94568470126724) (lf 94568470126724)) (node (lf 68723839311917) (lf 8855220874082240544808) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605853) (lf 122606955348004) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 13556596772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 1135014320964337722) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 7600959372857044434988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 105015306551346) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 103365502009386) (lf 3285391) (lf 3285391))) (node (node (lf 129204361732267) (lf 1080956277062172688) (lf 129204361732267) (lf 129204361732267)) (node (lf 59929625468941) (lf 1080977167783411764) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016382146554406048989228) (lf 76971719819276) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227975) (lf 7305793456577180106802) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 116561319460880) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220161190) (lf 1080949679992504348) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134155184283858) (lf 9298276037806919712880) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121147447) (lf 846774590507466772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1135001675037114412) (lf 14161240211) (lf 14161240211)) (node (lf 864795044787617948) (lf 7896071247040891846696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1135028616763703452) (lf 1004410480183771174) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527037) (lf 990895278289027108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 4899528773) (lf 8043735273822407524396) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 1004411581708681284) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845))) (node (node (lf 59926403964941) (lf 116553870114832) (lf 59926403964941) (lf 59926403964941)) (node (lf 647241) (lf 7379562422871689527354) (lf 647241) (lf 647241)) (node (lf 7584210991) (lf 107761535320076) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 882808886963765308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490266245) (lf 819744752848519196) (lf 13490266245) (lf 13490266245)) (node (lf 94905178124558541550665754) (lf 900805692481929244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1004418175020449804) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259515480) (lf 990899676335603732) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 6107389979) (lf 119857706909748) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320508) (lf 8855364989270316662824) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892581) (lf 1099000916034355242) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 115454627168292) (lf 2056439) (lf 2056439))) (node (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 9150485876150976970798) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789388489) (lf 122609103208522) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326251) (lf 127556503011396) (lf 3326251) (lf 3326251))) (node (node (lf 61026049810471) (lf 981894675969933328) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 981890277923455040) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 7453367388276404027404) (lf 141303419347177) (lf 141303419347177)) (node (lf 3244397) (lf 1062952873400926268) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 9003002007648207601732) (lf 155655)) (node (lf 133603213598867) (lf 981902372551442448) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 981897974504865868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 97859890610196) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217805837) (lf 878301994170105896) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738222026781) (lf 6715389554328785485864) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675210) (lf 111063492804628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 846767993437601828) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 864793393975787578) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 963864884029063212) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 15839256684) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 129753513033766) (lf 8657969217) (lf 8657969217))) (node (node (lf 15637749927) (lf 85767007469584) (lf 15637749927) (lf 15637749927)) (node (lf 59929625469003) (lf 963880277192015924) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 15570108504) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 100066497314832) (lf 1044956066809086040) (lf 1335443)) (node (lf 11363716799950764785700) (lf 7084324429206577840156) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48933972254741) (lf 1117024657037197388) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028069) (lf 882798990016725012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 837764099630121004) (lf 11745222795) (lf 11745222795)) (node (lf 68723570810909) (lf 92364077432872) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369933) (lf 122608163455012) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 15570108452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 927848738507571264) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 9150485875051465343020) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 1062954527366152242) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 127554758180906) (lf 3260685) (lf 3260685))) (node (node (lf 129205167022219) (lf 900814488306286608) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197556295) (lf 1135023662652096564) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162443) (lf 891810588660383794) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 131952334995472) (lf 4765048839) (lf 4765048839)) (node (lf 16711606441) (lf 7084387479601361141788) (lf 16711606441) (lf 16711606441)) (node (lf 1761367) (lf 122604942032908) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 97862440861716) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 100066497314868) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1135011022429847708) (lf 9298023796645367906344) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 1099000915765919782) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 891820483057057828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1466531) (lf 117658683621452) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 9150666019036560490540) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 1004418178778546244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 108864268189756) (lf 3178789) (lf 3178789))) (node (node (lf 59927477723149) (lf 100060658843664) (lf 59927477723149) (lf 59927477723149)) (node (lf 647185) (lf 9150449853951027707962) (lf 647185) (lf 647185)) (node (lf 16175194319) (lf 9395961868) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 7453376421863937851452) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 864780749122306076) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393267) (lf 954848888547278876) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882121) (lf 1062954524816015372) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130793) (lf 108857557303316) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698127515) (lf 138551552344116) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 9298113868637915480104) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 14966816828) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 129749620555812) (lf 2023663) (lf 2023663))) (node (node (lf 88859811120685952352403462) (lf 1080980471888609364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 864791188308672564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803241) (lf 1098989372571549770) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 120959567364166) (lf 3309875) (lf 3309875))) (node (node (lf 131403384971431) (lf 113254932774928) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 9298113881832055013440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 8707745985290935238668) (lf 140753663541484) (lf 140753663541484)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 8707773038774536716358) (lf 1106053)) (node (lf 1089973376418857106) (lf 1135026961187029008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610195) (lf 963886874261880908) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 115454224138260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017453136398098436) (lf 92369916100648) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 68723570860085) (lf 7822194198753371848744) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 12818513940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 882798990016725028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120956816408716) (lf 927848738104918074) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026930679425286276) (lf 7084387488397454164012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 1004406082942500914) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 7231970444888118886438) (lf 17249050817) (lf 17249050817))) (node (node (lf 32438613270539) (lf 92362466721808) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315497029) (lf 113254932774964) (lf 7315497029) (lf 7315497029)) (node (lf 15772246187) (lf 909804095509004300) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 129757136912476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 105564055535632) (lf 9003074085033454960744) (lf 1409392645)) (node (lf 65424633258023) (lf 783712100559470620) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 8855392031758801862734) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 13288128532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 94568939356204) (lf 13892968591) (lf 13892968591)) (node (lf 139101174472891) (lf 1080956277062271016) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766869) (lf 122609640030244) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 882803388063301668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830097) (lf 1135012670153392192) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 963864884029259820) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 1004410481660166204) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 8707746001783609655338) (lf 3178773) (lf 3178773))) (node (node (lf 8633913990596238000266) (lf 1080958476085461008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 9298023804341949300790) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 6936741460621285212172) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162451) (lf 8117477217419641045042) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 11208351879) (lf 11208351879)) (node (lf 2040001) (lf 9150422815860589019164) (lf 2040001) (lf 2040001)) (node (lf 12618104419557713788950) (lf 860285394758287372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 891816085010481172) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 105564055535668) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516151) (lf 927833887450169384) (lf 516151) (lf 516151)) (node (lf 1056857) (lf 882810541734133802) (lf 1056857) (lf 1056857)) (node (lf 9445872510601273245884) (lf 1062957271447273508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528894341157) (lf 131952334995532) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 954858784151732270) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 1098986074036666436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 120958896275516) (lf 3309861) (lf 3309861))) (node (node (lf 130304812884109) (lf 1135009369000722448) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167980561) (lf 981886979388571706) (lf 5167980561) (lf 5167980561)) (node (lf 16040911055) (lf 134149814779916) (lf 16040911055) (lf 16040911055)) (node (lf 3195235) (lf 9002902924058358759484) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10403029131) (lf 927848736091652124) (lf 10403029131) (lf 10403029131)) (node (lf 102816351084699) (lf 1116978477548535836) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 14965571604) (lf 8120901705) (lf 8120901705)) (node (lf 17249018089) (lf 1062960569982205972) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111115) (lf 900827140072210486) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 8855419032465845207080) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 14966898758) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 1099005860212703268) (lf 1958079) (lf 1958079))) (node (node (lf 6715398561535624495238) (lf 1080981571400237142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398212802) (lf 900822184887795764) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855486620552901755048) (lf 1004423677276291154) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473719) (lf 115462277578826) (lf 3473719) (lf 3473719))) (node (node (lf 1071961176664260774) (lf 131948912148496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 963880277192048712) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 7748542315054057996300) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 8117477227315245695044) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597573) (lf 89620666875920) (lf 990902974870650954) (lf 1597573)) (node (lf 64325524299827) (lf 7084306414808068325404) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995624981) (lf 1135023662652096588) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 134148203511828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771370446980) (lf 1080956280485314600) (lf 85771370446980) (lf 85771370446980)) (node (lf 35738221977645) (lf 9297933724652820332584) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369947) (lf 129755190755348) (lf 8389369947) (lf 8389369947)) (node (lf 68727329235005) (lf 11945787428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270363) (lf 1080966176089964602) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 864785691555921964) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 909832140035276850) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281792) (lf 9002857875967457067046) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 90068884478223274941366282) (lf 92364077334544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315496973) (lf 136347495530548) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930605) (lf 882782497342259212) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 134156257230956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 10939367440) (lf 4630683653) (lf 4630683653)) (node (lf 12282388647) (lf 900805692213329948) (lf 12282388647) (lf 12282388647)) (node (lf 134704470319301) (lf 9298239990318203011150) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 14764703764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422724115) (lf 1080958479508570156) (lf 3422724115) (lf 3422724115)) (node (lf 106115557073053) (lf 7084387486198430908456) (lf 106115557073053) (lf 106115557073053)) (node (lf 138553297944788) (lf 12819152934) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304224653533) (lf 1044932977064558628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270353) (lf 954873085252239432) (lf 270353) (lf 270353)) (node (lf 8486430125394151096454) (lf 1135001672419475500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 122608163684412) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 103366038880306) (lf 3326229) (lf 3326229))) (node (node (lf 24741897609229) (lf 95662612267024) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 954863182198439990) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135039063399415980) (lf 765688908372852748) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424599) (lf 9003056040948131495986) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 774708756574732316) (lf 1646727) (lf 1646727)) (node (lf 33539064487979) (lf 7822284264148849655836) (lf 33539064487979) (lf 33539064487979)) (node (lf 122060220809414) (lf 1004410478438940684) (lf 122060220809414) (lf 122060220809414)) (node (lf 2039929) (lf 1098981670956531732) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 113262784528436) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1080956277062467624) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 122606955724842) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 1062958370958917668) (lf 2105591) (lf 2105591))) (node (node (lf 1368103) (lf 138551552344140) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 7822257252446690033710) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 1062972120894373958) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424553) (lf 108864805060676) (lf 3424553) (lf 3424553))) (node (node (lf 1062952877763674252) (lf 1135012667535654928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 925769) (lf 900825483691229248) (lf 925769) (lf 925769)) (node (lf 1974385) (lf 7748479264659274694668) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 945859281747066940) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624270987) (lf 981891931620196380) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 9150539909450900865052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12765696388745191309338) (lf 1826836) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615707) (lf 120952453791764) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537319477269) (lf 981884785264377910) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 783720896652492844) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 14966997074) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 103365233573926) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1135009369000722484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 122610311200856) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 129755928952906) (lf 3391803) (lf 3391803))) (node (node (lf 1466419) (lf 963883575726948368) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1135017065582264392) (lf 133605361377491) (lf 133605361377491)) (node (lf 111830139851395719213236274) (lf 8117513225325939146764) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3424633) (lf 8707809066472044118084) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 1098986069003272260) (lf 90117)) (node (lf 102816619585683) (lf 1080980466318344208) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 9150548940839411433544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 8707854071681992327180) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 1135014318951071772) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548349) (lf 9298239962830412316700) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 107764957872148) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1099005860212703252) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1116999922186387510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 94563100688428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 15570108479) (lf 7315726437) (lf 7315726437)) (node (lf 1056889) (lf 11140792358) (lf 1056889) (lf 1056889))) (node (node (lf 162734700568612) (lf 85765396856848) (lf 162734700568612) (lf 162734700568612)) (node (lf 51132458688581) (lf 1135012667535654964) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 134155384815704) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 129756465823826) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 95668450738192) (lf 1098993765584666706) (lf 1204363)) (node (lf 64325524299813) (lf 9297915703657241051164) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672078421) (lf 1080983764853276748) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028083) (lf 990883183660941332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 94568939159596) (lf 1171471) (lf 1171471)) (node (lf 68723839311901) (lf 837761893560385576) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241820749) (lf 1564708) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 14093533220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551816850932691550222) (lf 900827140743299136) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 7822320301741961707564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008067021611204) (lf 122607492595762) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))) (node (node (lf 102815948431499) (lf 1116985074618007568) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 963886874261880884) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 1044912086343516172) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260743) (lf 7748515314347014651954) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 117658683621392) (lf 1105927) (lf 1105927)) (node (lf 1581239) (lf 1134992876326256668) (lf 1581239) (lf 1581239)) (node (lf 134154714497220) (lf 14965792804) (lf 134154714497220) (lf 134154714497220)) (node (lf 7986667575) (lf 882803388063301652) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 95668450983982) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730668) (lf 8043645199630836695080) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 138553297895580) (lf 1004411579695415334) (lf 138553297895580) (lf 138553297895580)) (node (lf 139104664395965) (lf 1044938474622779428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 113260637044812) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 8855392013067104190508) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 909834889686761540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 129754318340146) (lf 3359007) (lf 3359007))) (node (node (lf 33538124849165) (lf 131948911951888) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583948873) (lf 864793388137316410) (lf 7583948873) (lf 7583948873)) (node (lf 7449927759) (lf 108861046964236) (lf 7449927759) (lf 7449927759)) (node (lf 3318163) (lf 8117450201319434911804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646761) (lf 878301993364799516) (lf 1646761) (lf 1646761)) (node (lf 94905178124558541550600218) (lf 7822320292945868685340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 105012756414476) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259417176) (lf 1044942872669356052) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10537361555) (lf 131952334995508) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 7896161319033439420456) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1098993765584617508) (lf 2056431) (lf 2056431))) (node (node (lf 56628540153895) (lf 1135020368882270286) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 927837185985052718) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 1004423676739420234) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023))) (node (node (lf 11142328850567594852366) (lf 1080973869248479248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 1080969471202000960) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 7748515293456293724172) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3260781) (lf 1098981670956761148) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 8707908145663846449220) (lf 155659)) (node (lf 837769598262853778) (lf 1080981565829988368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1080977167783411788) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 103358119837716) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017446539126980612) (lf 837761900606865448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 68723839311931) (lf 6862963506918730334248) (lf 68723839311931) (lf 68723839311931)) (node (lf 8191345281055680184474) (lf 122609103093780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1098969576328445988) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 900827140340645946) (lf 121508719730843) (lf 121508719730843)) (node (lf 117111478853765) (lf 981879282806980652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (node (lf 1056833) (lf 134151559610406) (lf 1056833) (lf 1056833))) (node (node (lf 1908905) (lf 954848888546885648) (lf 1908905) (lf 1908905)) (node (lf 51132458688525) (lf 981894675969933364) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 9395404812) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 15838576728) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 107214597963792) (lf 1062970465587003480) (lf 1597587)) (node (lf 11363716799950764785684) (lf 7379472334386467536924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610133) (lf 1135039055815114828) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028053) (lf 11945787412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 864785697394393132) (lf 13892706443) (lf 13892706443)) (node (lf 68723570745373) (lf 954855485616848936) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241755165) (lf 122608700391460) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 15838576676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 1080969474624847936) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 9298059827641410191404) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927751) (lf 1062972119552196658) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 129753781469226) (lf 3293453) (lf 3293453))) (node (node (lf 6862972516324592599178) (lf 94563100622864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 7822257256844736544822) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091621) (lf 6936723446222775697420) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195211) (lf 8117459203021131530290) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1171591) (lf 131954482479120) (lf 1171591) (lf 1171591)) (node (lf 2039991) (lf 7379535384781250838556) (lf 2039991) (lf 2039991)) (node (lf 48934106587207) (lf 860280996711710732) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 1044932977064558612) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 107214597963828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1135012671898615964) (lf 900812289551695912) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 761945) (lf 12819185706) (lf 761945) (lf 761945)) (node (lf 9445872513900345000124) (lf 909834881834975268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 117660831105100) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 9298276000423524368428) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 122608700555332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 111063291478076) (lf 3195173) (lf 3195173))) (node (node (lf 103915460059277) (lf 1135007169977434128) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583948817) (lf 9298023806540972556346) (lf 7583948817) (lf 7583948817)) (node (lf 16175194287) (lf 120955675049996) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 7748524327043827548220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 900827138327379996) (lf 5033271307) (lf 5033271307)) (node (lf 103916399583387) (lf 963856087936237596) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 1062972117002059788) (lf 5973385289) (lf 5973385289)) (node (lf 141303956283625) (lf 1044943972181000212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922748) (lf 8855401018067335692328) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 13154902084) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 134148203937828) (lf 2023647) (lf 2023647))) (node (node (lf 127005338443943) (lf 1117009268907638868) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 954863182198259764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 1099000918181838922) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375413) (lf 127556637229126) (lf 3375413) (lf 3375413))) (node (node (lf 131403384971407) (lf 116553870311440) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 9298276011418640646208) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 7453376395475658784780) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391859) (lf 8707755023276515573828) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 945864779305205830) (lf 1138821)) (node (lf 8929061901273685835922) (lf 1117024657037197328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 981901273039798348) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 5905874964) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293049483) (lf 927848736896958504) (lf 95118293049483) (lf 95118293049483)) (node (lf 33539064438813) (lf 8043555127638289121320) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 14965997588) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 891806189405683748) (lf 2072701) (lf 2072701))) (node (node (lf 120958896808090) (lf 954870335869190202) (lf 120958896808090) (lf 120958896808090)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 882810542271004722) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 7453331373773036159014) (lf 17249018097) (lf 17249018097))) (node (node (lf 58827831877675) (lf 837761893560287248) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167947789) (lf 116553870311476) (lf 5167947789) (lf 5167947789)) (node (lf 1941613) (lf 945832893064839180) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 134155183489116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 107215269134352) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 819740897712701468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327135043605) (lf 9150539936938691559502) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 13556596756) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 927837190347636870) (lf 107213927055404) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399599773) (lf 7084369471799921393704) (lf 103916399599773) (lf 103916399599773)) (node (lf 121510733455517) (lf 14965997604) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 891810587452260388) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 109962102145096) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 981879282807177260) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577798375) (lf 1004411581171810364) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 8707755008982864412714) (lf 3227925) (lf 3227925))) (node (node (lf 8633913991695749628042) (lf 1116987273641295888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 900819986133090358) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399416036) (lf 7231889365801174908940) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195219) (lf 9002956961756329164850) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 138551552344080) (lf 13355835527) (lf 13355835527)) (node (lf 2039977) (lf 9297996768450533867548) (lf 2039977) (lf 2039977)) (node (lf 12618104419557713690646) (lf 1004400582834143244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 945859281344233492) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645553156100) (lf 109964249595956) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516143) (lf 954855485617045544) (lf 516143) (lf 516143)) (node (lf 1585337443753328672) (lf 1004410480452206634) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1007735) (lf 1098986069003108388) (lf 1007735) (lf 1007735))) (node (node (lf 88255274378863047984037892) (lf 131954482479180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1135002771930906670) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 1099000917779185732) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326245) (lf 127555966140476) (lf 3326245) (lf 3326245))) (node (node (lf 103365704237196) (lf 105558217064464) (lf 103365704237196) (lf 103365704237196)) (node (lf 925773) (lf 1135009369000869946) (lf 925773) (lf 925773)) (node (lf 16040911023) (lf 7305712370893166362636) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 7748542341442337062972) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476770955) (lf 954870333855924252) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109995) (lf 1134992876326453276) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691900403601495457864) (lf 122606686879764) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410315284712) (lf 115454627168276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 100066497495094) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 9150666016837537234984) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 13557555274) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 1099008059235991588) (lf 1827007) (lf 1827007))) (node (node (lf 8486322024707362447522) (lf 1117010368419266646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981897982089117834) (lf 102259682132020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150634525732254580904) (lf 1062972121699680338) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506487) (lf 13556711498) (lf 3506487) (lf 3506487))) (node (node (lf 1071961176664260750) (lf 136347495530512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 981894675969966152) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 909804096448970764) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 8707773037675025088580) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138823) (lf 107212852920336) (lf 1044946171204403274) (lf 1138823)) (node (lf 29140480991253) (lf 756690504405811228) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 981902372551442508) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582258228) (lf 11140382740) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 94567463469188) (lf 1080971124227833896) (lf 94567463469188) (lf 94567463469188)) (node (lf 35738221977629) (lf 783718697629237288) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869853) (lf 134153237331988) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 12616957988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 1080971125435793466) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 7822284272944942678060) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 1004413779524010034) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 882796792335859750) (lf 3162371) (lf 3162371))) (node (node (lf 90068884532266470469812234) (lf 927833887449874448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468997) (lf 138546787221556) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 891789696731217932) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 846774592386596914) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 13086851088) (lf 4630814725) (lf 4630814725)) (node (lf 16577388723) (lf 85767007666204) (lf 16577388723) (lf 16577388723)) (node (lf 134705007206597) (lf 8855401042256591503444) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748884) (lf 15570108436) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570207763) (lf 1080971124496269356) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472877) (lf 837761894768394280) (lf 139101174472877) (lf 139101174472877)) (node (lf 121510666338460) (lf 14966636582) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304224653501) (lf 1098976173398310948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 532513) (lf 963880284506996808) (lf 532513) (lf 532513)) (node (lf 8486466154191170060422) (lf 7822347323339725979692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 990896933999181884) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 107764085456946) (lf 3375389) (lf 3375389))) (node (node (lf 59926403964965) (lf 109955995041808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 981884780365316150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598572) (lf 8560054939110678544396) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178841) (lf 7305793462074738245692) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13490266247) (lf 878296495806578716) (lf 13490266247) (lf 13490266247)) (node (lf 32439015923739) (lf 8855301932278463594524) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830145746) (lf 1004411577950584844) (lf 135254830145746) (lf 135254830145746)) (node (lf 66528306077785) (lf 891820483057057812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 116559171977268) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1116985074618302504) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 990896932791222314) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 1098987168514752548) (lf 2105583) (lf 2105583))) (node (node (lf 30239724216359) (lf 963883583041880142) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 9298023799943902789678) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1099000917913403462) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457321) (lf 111063828348996) (lf 3457321) (lf 3457321))) (node (node (lf 129754989961356) (lf 109956263641104) (lf 129754989961356) (lf 129754989961356)) (node (lf 598033) (lf 9298059838636526469184) (lf 598033) (lf 598033)) (node (lf 62129856946281) (lf 846753701665669132) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342697) (lf 9002956967253887303740) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11476885643) (lf 1080971123422527516) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 9298113862040845713436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 105015306240020) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389615675) (lf 127550328864788) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 981891933365026870) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 819749693805723692) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1564760) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 107763280150566) (lf 8658067569) (lf 8658067569))) (node (node (lf 1384489) (lf 1135039058432458864) (lf 1384489) (lf 1384489)) (node (lf 5167996997) (lf 900825483422728244) (lf 5167996997) (lf 5167996997)) (node (lf 7315742795) (lf 127550328864831) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 134153975529546) (lf 3440955) (lf 3440955))) (node (node (lf 32439284441139) (lf 1080977167783411728) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 7822347338732888768584) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 8707809035685718540300) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 9002956971651933814852) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 8560280149878373056580) (lf 155653)) (node (lf 133603213631667) (lf 1117009263874179088) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 954876376337989708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 8707908114877520871436) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143965709) (lf 774711505823563816) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733373595) (lf 122608700391444) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 11140382756) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1135007172595253302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 927836086473228332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 15570821224) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 120957419880486) (lf 8658034753) (lf 8658034753))) (node (node (lf 1384615) (lf 837755296490422288) (lf 1384615) (lf 1384615)) (node (lf 59928551710789) (lf 109956263641140) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1099000919389798492) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 134154512400466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 10939170832) (lf 8560280157574954451026) (lf 1335435)) (node (lf 64325524299797) (lf 774704901304713244) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076821) (lf 1117012562409111628) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320661) (lf 1062940778772611092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3154255887) (lf 819749701120606252) (lf 3154255887) (lf 3154255887)) (node (lf 33538661785629) (lf 864783491727261736) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369941) (lf 1826852) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 720932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269903) (lf 105564055633984) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 7896107278036934131756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 990896933328093234) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 11409227818) (lf 3318163) (lf 3318163))) (node (node (lf 129205167038635) (lf 1134999473395925008) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 981901273039798324) (lf 5302214727) (lf 5302214727)) (node (lf 139104396091627) (lf 1062926485121433612) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293511) (lf 9002893911361545863218) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 117660831105040) (lf 4764852231) (lf 4764852231)) (node (lf 16711688375) (lf 7084369465202851627036) (lf 16711688375) (lf 16711688375)) (node (lf 1098999269653364932) (lf 122608700391487) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 891810587452260372) (lf 16712130803) (lf 16712130803))) (node (node (lf 115460667555987) (lf 107214061273134) (lf 115460667555987) (lf 115460667555987)) (node (lf 1135012671898730652) (lf 8855301938875533361192) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827035) (lf 1004418176765280294) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 1062952873400696868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368227) (lf 113262784528460) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9150539918246993887276) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1004413780731969604) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 134152364916786) (lf 3490079) (lf 3490079))) (node (node (lf 59927477723173) (lf 136347495333904) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302198289) (lf 7822284280641524072506) (lf 5302198289) (lf 5302198289)) (node (lf 16175194347) (lf 111060070252556) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 8560172059089269456956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109962438164612) (lf 837759151358033948) (lf 109962438164612) (lf 109962438164612)) (node (lf 103916399648939) (lf 9298059818845317169180) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401673) (lf 122604942458892) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554793) (lf 1062957271447273492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 131954482479156) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8855392010868080934952) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 14966734898) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 120952453791780) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 963886881576763476) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 1080959575597350958) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899593) (lf 1062960575552520266) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408175) (lf 134153572876356) (lf 3408175) (lf 3408175))) (node (node (lf 11142328850567594819598) (lf 1117002666804314128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1135012667535753280) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 882782498684698636) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309933) (lf 9003002003250161090620) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 9003056050843736145988) (lf 286739)) (node (lf 1089973376620322978) (lf 1117010363385823248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076883) (lf 1117005965339246668) (lf 51133264076883) (lf 51133264076883)) (node (lf 9224480056519836713138) (lf 107756703219732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017453136398098442) (lf 878304193193394216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33539064504365) (lf 7379472340983537303592) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 115461539381268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 11408850980) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 102265520750650) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276696404162) (lf 1135001672419278892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693637) (lf 16376389748) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 6936777503711955402790) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400875) (lf 1080949679992307728) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1080973869248479284) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 882782497342128140) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 16375513176) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 102265520603152) (lf 1098999263142838360) (lf 7158066364012550996100)) (node (lf 1499191) (lf 774704902915325980) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 1135043453861691468) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 12616957972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 106115557187757) (lf 963862685005807656) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369885) (lf 122608834625572) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180253) (lf 16375513124) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826959) (lf 1080971125838446656) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 927836086473424940) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1098983324385181746) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 134151828045866) (lf 3326221) (lf 3326221))) (node (node (lf 8633913991695816810658) (lf 927836086473162768) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 7379562420672666271798) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 8117315066942334484492) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244363) (lf 9002902918560800620594) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 136350381572112) (lf 1368199) (lf 1368199)) (node (lf 1581225) (lf 837755297698627612) (lf 1581225) (lf 1581225)) (node (lf 65426915254343) (lf 1004396184787566604) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1098976173398310932) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645553156114) (lf 102265520603188) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 532543) (lf 7896107275837910876200) (lf 532543) (lf 532543)) (node (lf 1056861) (lf 860285396771553322) (lf 1056861) (lf 1056861)) (node (lf 9445872513899808129212) (lf 107758045659172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894308389) (lf 119857706909772) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 837765192095268910) (lf 5973286981) (lf 5973286981)) (node (lf 62129453998121) (lf 1062957277017636932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 115461338054716) (lf 3227941) (lf 3227941))) (node (node (lf 130304812884139) (lf 864793387331960848) (lf 130304812884139) (lf 130304812884139)) (node (lf 630857) (lf 900822185156345914) (lf 630857) (lf 630857)) (node (lf 16040943823) (lf 127552744914956) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 891816086218522684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033517067) (lf 89620667269148) (lf 5033517067) (lf 5033517067)) (node (lf 138001394393259) (lf 981870486714155036) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 1098983321835044876) (lf 8120901717) (lf 8120901717)) (node (lf 17249018101) (lf 1098987168514752532) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 878304194132918326) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 9150548923247225389096) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 14966882372) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 1098999263142838308) (lf 2023615) (lf 2023615))) (node (node (lf 100617059360903) (lf 1135023667417153620) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 1135007169977434164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579048063176) (lf 115461539430482) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 129755660517446) (lf 3359031) (lf 3359031))) (node (node (lf 131403384938639) (lf 117653516156944) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 927851479636213832) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525096) (lf 891789697939456012) (lf 140753663525096) (lf 140753663525096)) (node (lf 3178869) (lf 7748542345840383574084) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1044943972181147718) (lf 1204357)) (node (lf 33538661834789) (lf 1135039055815114768) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 1080980466318344268) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 127550328438804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049477) (lf 963862690173468712) (lf 95118293049477) (lf 95118293049477)) (node (lf 68723570860077) (lf 8855211866882985787432) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869909) (lf 120959097602068) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366109) (lf 93464394285092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282651873420) (lf 963877535123947578) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 9297996777246626889772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 1004410480989077554) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 846767995316830246) (lf 17249018049) (lf 17249018049))) (node (node (lf 32438747488267) (lf 864783491727163408) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315628109) (lf 119852807847988) (lf 7315628109) (lf 7315628109)) (node (lf 68727060930667) (lf 9395535884) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 129757942218856) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 109962102112272) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 837755296490618908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330785989) (lf 8855401038958056620110) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863572) (lf 14093533204) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1224996691971784716) (lf 927848737165393964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 139100906021037) (lf 819747496258879528) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766813) (lf 129757338239012) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 945853783786012708) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270365) (lf 109964249628744) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 1080958476085723180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1004413780195098684) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 1062942977796276266) (lf 3277077) (lf 3277077))) (node (node (lf 1417261) (lf 1135001672419213328) (lf 1417261) (lf 1417261)) (node (lf 999912930287337614) (lf 7896107283534492270646) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167084) (lf 7305676342096147333132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227987) (lf 1098976173398622258) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 13356032135) (lf 13356032135)) (node (lf 136352328237224) (lf 7379562406379015110684) (lf 136352328237224) (lf 136352328237224)) (node (lf 135804116164807) (lf 860290892316508172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 103359999082516) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 10939367476) (lf 3691175955) (lf 3691175955)) (node (lf 1581247) (lf 963862685006004264) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 945860936517435434) (lf 843877) (lf 843877)) (node (lf 14093889000144529899582) (lf 108857557303332) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 88255274414891845003001860) (lf 136352529055820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 7822239238048180518958) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 1004418178912763974) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162407) (lf 129754989428796) (lf 3162407) (lf 3162407))) (node (node (lf 129754989961386) (lf 927847081589604368) (lf 129754989961386) (lf 129754989961386)) (node (lf 630801) (lf 9298113878533520130106) (lf 630801) (lf 630801)) (node (lf 16040714415) (lf 7748434228663000907788) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 909830484728037436) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624254603) (lf 963859940924637212) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109979) (lf 7896161312436369653788) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 105014769303572) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 990907372917112852) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 107214598144054) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 9298239969427482083368) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 14966931530) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 93469628776486) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 954865381221548084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579047833768) (lf 1098993770618060882) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522871) (lf 120959835799626) (lf 3522871) (lf 3522871))) (node (node (lf 1071961176664227982) (lf 138546787221520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 1080973869248512072) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 8117477196528920117260) (lf 8255332403) (lf 8255332403)) (node (lf 3252619) (lf 945863679793578052) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 92369915805712) (lf 8707854105766852788298) (lf 1204359)) (node (lf 64324987412517) (lf 7822176177757792567324) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1080981565829988428) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 846767993437601812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 94568470126730) (lf 1116985077504344104) (lf 94568470126730) (lf 94568470126730)) (node (lf 68723839311925) (lf 7084333443002902364200) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294557) (lf 134155384815636) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 13153894436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 1116999922454822970) (lf 221207) (lf 221207)) (node (lf 56630151012359) (lf 9298023798844391161900) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443613413) (lf 945860937054306354) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 9003001991155533185062) (lf 3187075) (lf 3187075))) (node (node (lf 102816082665643) (lf 954855485616750608) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458639373) (lf 954876376337989684) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 909804095509135372) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 8117414167024857743410) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 113260637044752) (lf 1155205) (lf 1155205)) (node (lf 16577388711) (lf 954848888547082268) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653364932) (lf 9150548947436481200212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 15838576660) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1116987276527599660) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472861) (lf 7896044225443127574568) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763703452) (lf 1004400584578973734) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224522429) (lf 882808885621522468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 303139) (lf 981894683016511560) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 8855364991469339918380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1098983325056270396) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 11946098738) (lf 3391773) (lf 3391773))) (node (node (lf 33538124898317) (lf 5100699664) (lf 33538124898317) (lf 33538124898317)) (node (lf 647245) (lf 1080963973643862070) (lf 647245) (lf 647245)) (node (lf 1135039063399366828) (lf 97865930522636) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277145) (lf 7453367414664683094076) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 89620667072540) (lf 1384581) (lf 1384581)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 135254830145734) (lf 909832137485139980) (lf 135254830145734) (lf 135254830145734)) (node (lf 113643749955258445950943320) (lf 945863679390810132) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 116561319460916) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 1134999473396219944) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1062972119015325738) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 111056580591652) (lf 2105567) (lf 2105567))) (node (node (lf 25841275035655) (lf 1080977171206242382) (lf 25841275035655) (lf 25841275035655)) (node (lf 127556839325892) (lf 900815588086579246) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 1004418179181199434) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522857) (lf 13154058308) (lf 3522857) (lf 3522857))) (node (node (lf 1433647) (lf 927851479636181008) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 927847081589702720) (lf 7583899665) (lf 7583899665)) (node (lf 7584194665) (lf 8707709956493916209164) (lf 7584194665) (lf 7584194665)) (node (lf 3178861) (lf 990895278289256508) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13624369291) (lf 1116982328255512604) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 8043744272225569259548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 122607492284436) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 129749620555796) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1080963977066709046) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 837764092583641132) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1826904) (lf 1597603) (lf 1597603)) (node (lf 1056893) (lf 108862791794726) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241189) (lf 1135043456478969976) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755211) (lf 105558217064500) (lf 6241755211) (lf 6241755211)) (node (lf 7315742763) (lf 129755190755416) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 14093582418) (lf 3506491) (lf 3506491))) (node (node (lf 63225878470707) (lf 1117005965339246608) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605092909203) (lf 7896161336625625464904) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 990868890010189836) (lf 16846332147) (lf 16846332147)) (node (lf 3539321) (lf 990899676335767620) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 8707854102468317904964) (lf 90119)) (node (lf 133602945163411) (lf 1135023662652096528) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206032956583854226) (lf 963883575726948428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 294932) (lf 16846315731) (lf 16846315731))) (node (node (lf 42334217707533) (lf 92369915904040) (lf 42334217707533) (lf 42334217707533)) (node (lf 35738222026797) (lf 774711498374479912) (lf 35738222026797) (lf 35738222026797)) (node (lf 120410684874907) (lf 122608834625556) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 801731996492808228) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 1135014320695902262) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115943859833552900) (lf 954857684640104492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 15571083368) (lf 7047258181) (lf 7047258181)) (node (lf 1056881) (lf 127554489745446) (lf 1056881) (lf 1056881))) (node (node (lf 15637749927) (lf 864776894657298448) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 927851479636181044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1099008064269221996) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 14764703832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 13086654480) (lf 9003002015344788996178) (lf 1597579)) (node (lf 64324987297813) (lf 6862963500321660567580) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 1135026961187029068) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 11408850964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 878301994438541356) (lf 5301739535) (lf 5301739535)) (node (lf 68723570810925) (lf 900812289283096616) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241820701) (lf 122607492284452) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245805) (lf 14764703780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564827) (lf 107215269232704) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 8855337969871575646252) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 1044940128856637490) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 120957688315946) (lf 3178765) (lf 3178765))) (node (node (lf 129205167055019) (lf 94561490010128) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 1080980466318344244) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873069) (lf 1098955282677268492) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342663) (lf 7453376416366379712562) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 119859854393360) (lf 4764917767) (lf 4764917767)) (node (lf 1499305) (lf 9297978754052024352796) (lf 1499305) (lf 1499305)) (node (lf 134155184283844) (lf 105012755857420) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712130791) (lf 945853783786012692) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 1080971124630487086) (lf 46732801187861) (lf 46732801187861)) (node (lf 9298023808194401632412) (lf 9150449844055423057960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1827031) (lf 122606687289382) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 1098981670956531748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400995) (lf 116561319460940) (lf 1400995) (lf 1400995)) (node (lf 5973286983) (lf 9150548925446248644652) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 945863686705791044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522847) (lf 107764756545596) (lf 3522847) (lf 3522847))) (node (node (lf 59926403915789) (lf 138546787024912) (lf 59926403915789) (lf 59926403915789)) (node (lf 925775) (lf 8855301948771138011194) (lf 925775) (lf 925775)) (node (lf 16175194343) (lf 115458116829196) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 9002893916859104002108) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 878304192388087836) (lf 1138699) (lf 1138699)) (node (lf 103916399648923) (lf 927827290380402716) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 990896930777956364) (lf 8120901719) (lf 8120901719)) (node (lf 16712130805) (lf 1098986069003108372) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550643867) (lf 138549404860468) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253865320480) (lf 9150539916047970631720) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876163) (lf 12819333180) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 127550328864804) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 981901280086278228) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 837769590141796404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803273) (lf 1062972121162809418) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162419) (lf 13288276038) (lf 3162419) (lf 3162419))) (node (node (lf 96218744414351) (lf 1135017065582231568) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 8855365002464456196160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124990184) (lf 8117450174931155845132) (lf 132507124990184) (lf 132507124990184)) (node (lf 3285391) (lf 9003056046445689634876) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 9003074065242245660740) (lf 77978150488493595035746308)) (node (lf 1089971177395601554) (lf 1135024762163740688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972369477) (lf 1135020364117164108) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 108856349065236) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136196747268) (lf 864783498371137576) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33539064504349) (lf 774711499985092648) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 122609640030228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 846770192460890148) (lf 16846119099) (lf 16846119099))) (node (node (lf 103364630364300) (lf 107214866579514) (lf 103364630364300) (lf 103364630364300)) (node (lf 954873085387358340) (lf 7822239236948668891180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693605) (lf 860290894866645042) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 9002812839971183280166) (lf 17249050865) (lf 17249050865))) (node (node (lf 32438747504683) (lf 1134992876326060048) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755205) (lf 1135017065582231604) (lf 6241755205) (lf 6241755205)) (node (lf 16846250155) (lf 891789696731086860) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 127558113624156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 107214866432016) (lf 9003056064037875679324) (lf 1089541)) (node (lf 30239992635415) (lf 9297933718055750565916) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 7896161339924160348238) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 13153894420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 900827139401121836) (lf 13892706439) (lf 13892706439)) (node (lf 106115557187741) (lf 981877083783725096) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718491165) (lf 122609103093796) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180221) (lf 846774590507466788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122058542629006) (lf 1116998271643877440) (lf 122058542629006) (lf 122058542629006)) (node (lf 118210990497927) (lf 954857684640301100) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 8707709972986590625834) (lf 3490065) (lf 3490065))) (node (node (lf 8633859947400709554314) (lf 954857684640038928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532717199) (lf 7896071254737473241142) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 93467883945996) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293515) (lf 7748542335944778924082) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 136352529055760) (lf 1630343) (lf 1630343)) (node (lf 16711688361) (lf 8855274910680699322396) (lf 16711688361) (lf 16711688361)) (node (lf 12618104419557713788998) (lf 12818939916) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880247) (lf 882808885621522452) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645083369476) (lf 107214866432052) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516155) (lf 9150485872852442087464) (lf 516155) (lf 516155)) (node (lf 761889) (lf 1004400584847409194) (lf 761889) (lf 761889)) (node (lf 9335178535360133824700) (lf 1044942872669356068) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078338053) (lf 119859854393420) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028805) (lf 864786790262145070) (lf 7047028805) (lf 7047028805)) (node (lf 66527500509225) (lf 1062972120760156228) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 12617187388) (lf 3260709) (lf 3260709))) (node (node (lf 130303739125901) (lf 963872580610506768) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583932489) (lf 9298059835337991585850) (lf 7583932489) (lf 7583932489)) (node (lf 16040943791) (lf 129751768203276) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 8560181066288524214332) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 107212853313564) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393243) (lf 1080949679992700956) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526426865737) (lf 1099000914021089292) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114409) (lf 111056580591636) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 9298122875837170237480) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 13289119814) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 1062977062656868388) (lf 1958111) (lf 1958111))) (node (node (lf 127005875364007) (lf 981902379597906006) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 864793387331960884) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 122609640079442) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 134153707094086) (lf 3424567) (lf 3424567))) (node (node (lf 855780147877691534) (lf 119852807847952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 954873077803089992) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771)) (node (lf 3195253) (lf 909834882774548548) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8707809069770579001418) (lf 1335429)) (node (lf 33538661834773) (lf 1135043453861691408) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045651) (lf 1117009263874179148) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 129749620129812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 981877088682983464) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 68723570860061) (lf 9150359772062875484200) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869901) (lf 127556167467028) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366077) (lf 1044928579017981988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120958896808076) (lf 981891933633462330) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1004411580500721714) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 8117414160427787976742) (lf 17248952513) (lf 17248952513))) (node (node (lf 58827831894059) (lf 900812289282998288) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755149) (lf 131948912148532) (lf 6241755149) (lf 6241755149)) (node (lf 68727060930637) (lf 846753699786424332) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 134155988795496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 109964249595920) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503480342) (lf 864776894657495068) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134705007206611) (lf 9150666037728258162766) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 720916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 963864889196724268) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 7896026211044618059816) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 134155384815652) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 97862440861732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346513) (lf 927851487487967304) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 1116987273641558060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1004418178241675324) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8707908131370195288106) (lf 3293461) (lf 3293461))) (node (node (lf 33538124898341) (lf 864786790262095888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 9150485880549023481910) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080994218402152620) (lf 7748398199865981878284) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3277139) (lf 9003001997752602951730) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1384583) (lf 878294296783290396) (lf 1384583) (lf 1384583)) (node (lf 1531963) (lf 864776895462899740) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 882810539720867852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 990895278289027092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 13086851124) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 981877083783921704) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 105014769680426) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 1044943972181000228) (lf 2105595) (lf 2105595))) (node (node (lf 88255274414894044026257412) (lf 138549404860492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512069) (lf 7084387489496965791790) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 122608834773062) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 134153036005436) (lf 3375401) (lf 3375401))) (node (node (lf 129753983303820) (lf 1080969471201902608) (lf 129753983303820) (lf 129753983303820)) (node (lf 7583932433) (lf 9298276008120105762874) (lf 7583932433) (lf 7583932433)) (node (lf 8855513644349823500462) (lf 7305757406889440149516) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 8117477222917199183932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476787339) (lf 963877533110681628) (lf 11476787339) (lf 11476787339)) (node (lf 138001260044443) (lf 8043735265026314502172) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 1564692) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 1098993765584617492) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 954863187500105782) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 14094426194) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 97867675353126) (lf 2105473) (lf 2105473))) (node (node (lf 8486322021408760414342) (lf 1117012567442522202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 1080966172666970164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052578913616040) (lf 1099000918718709842) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359035) (lf 127556905664586) (lf 3359035) (lf 3359035))) (node (node (lf 8781505959233624260750) (lf 954876376337989648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133604958691475) (lf 1117002666804346952) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 8707773006888699510796) (lf 7718199347) (lf 7718199347)) (node (lf 3375481) (lf 8117513256112264724548) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 107213658325008) (lf 990907372917162066) (lf 1335431)) (node (lf 64324987412501) (lf 8855193845887406506012) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 1117010363385823308) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 882796790993436692) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 774704907278172292) (lf 1134999476013858856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35738221912093) (lf 8043564134837543878696) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605901) (lf 122606686879780) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 13288128548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 1135009371618508858) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 900814488574951468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 1004418177570586674) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 97867943788586) (lf 3219847) (lf 3219847))) (node (node (lf 96218878664843) (lf 963862685005709328) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551661581) (lf 963883575726948404) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 945832893064970252) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211591) (lf 9002857882564526833714) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 113262784528400) (lf 1613957) (lf 1613957)) (node (lf 135801968418983) (lf 963856087936040988) (lf 135801968418983) (lf 135801968418983)) (node (lf 120960574963908) (lf 9298140914424935563348) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147479) (lf 16375513108) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1116999921515298860) (lf 12013756563) (lf 12013756563)) (node (lf 139100905906333) (lf 8855274917277769089064) (lf 139100905906333) (lf 139100905906333)) (node (lf 138553297944732) (lf 1004406082137194534) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 103359999082532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1080973872671359048) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1099000917242314812) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 120958225186866) (lf 3490077) (lf 3490077))) (node (node (lf 59927477723179) (lf 113254932578320) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231057) (lf 1135007169977614390) (lf 5302231057) (lf 5302231057)) (node (lf 7584211023) (lf 103363488743436) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 7748515319844572790844) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646725) (lf 107212853116956) (lf 1646725) (lf 1646725)) (node (lf 94905178124558541550665770) (lf 9298023790048298139676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 945860934504169484) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710259515496) (lf 107758045659156) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644179) (lf 117660831105076) (lf 3959644179) (lf 3959644179)) (node (lf 1441187619047702560) (lf 7822347321140702724136) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 106994141370981130044981282) (lf 1098983323848310826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 1062960569982205988) (lf 2105535) (lf 2105535))) (node (node (lf 56628003282983) (lf 1080977173353726030) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 7896107279136445759534) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 111063492919370) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 120959433146436) (lf 3162411) (lf 3162411))) (node (node (lf 25841409253391) (lf 954873077803057168) (lf 25841409253391) (lf 25841409253391)) (node (lf 925713) (lf 954868679756578880) (lf 925713) (lf 925713)) (node (lf 132507192107241) (lf 7305793435686459179020) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195245) (lf 1044938474623008828) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13624500363) (lf 1116999920441557020) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 9298140883638609985564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 105015977410580) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 134148203937812) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 1080971125167358006) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 864785690750517292) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 14765514844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 111061815083046) (lf 8658067521) (lf 8658067521))) (node (node (lf 162730472685604) (lf 1135043458626453624) (lf 162730472685604) (lf 162730472685604)) (node (lf 7315497035) (lf 954868679756480564) (lf 7315497035) (lf 7315497035)) (node (lf 7181262891) (lf 129757338239064) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 120960372670546) (lf 3522875) (lf 3522875))) (node (node (lf 92487031301390908245950482) (lf 1135020364117164048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361344659) (lf 8043735289215570313288) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 1044912086343942156) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 1044942872669519940) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p30691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ee16b827a84f30b5c13c4177828a05da0b9c14502e505e60a281788363051c0d8420b8292082a107c149041d102617e840888070bf42014171828a05c219dc2f906751176263845c88b7131c22d505785ae415a109c149042508360a4820c8423052410841b3828e06ca19ec2f906790ce617c8338866b0be419a433785f20cda1bac2fb06e90dde17d8376880f0bf42034457898e115a22cc4c708b112462628490891b1314246448b898a122a247c4c5091d413617d904ca23f0be48a2511785fa445a883c147220d13f627e911ea0eb131c83a50a78292429a8b6c5190c6545ae2e585eaa2d301440ba41f382e205dc29d81f2a2cf124c21e516580720c128b1d0ef06091cde3e18737019d458628c856f22bf13b431947598ff61d623b7c7fb0edd418683081fea2bb172c2f2515b833a09e28acc0e7021d455e30e9155860a454e3cc87f2a2a302e4895514fa1e61fca8a6c51f0629452e2d285ab09fd45260789066a28f1bd40f6812ea28b01542a0833ca28702b4054802c860b0bbc18251418e16134a861c3d3218544fe71c8f5101f6372a89ed1330bc544ee89d84110856109c72e513ba276107c20d8e5ea27739cc2198ff4880b0bf420251398a2e15ca3a0c78f0e8144de342827aa26b14dc2b951338b8e171427f47c98f921fe63fd87f8a26314dc2b7512f9cce400c2098ffaa25b1b6437086c6a2570bbc01c80cf21de0c12202c60b080944a617e82f70885449e0728093021d449638785af0d91448e2638651065a1172890c4c720b24464328845c9c473d9471f841d1f09101606184049b5b388c6d680fb1e2d447e277802102ed09f616b827c8ec315f403484df03321f543c08760a23b445488c511b882632ca88cc04d02ed445e26284c70801445629f853b0de9444e0ce827a83ff050c0ff511183923652887c68504f942a638790a8a21b0bf4202510b828a14dc0b9427f85ae09fa884c2d70d0a09fa883c59100fe06c2882c6f90c261a820fac2db03e906fe6d78dbf037e373a881c5070aa937d60f88de78ba6173c27f4473889611ca180c2ef0601066e0a0806903351d7e0e0875e871337d41c48de7070a380a1c4cdf507120e0c6f44389871237d66fb8df507363782880c39707260e047f8500787160e1c80350ff806a43da87ec2d70bfa180413d50fb828201b40cd50f98c6a17fc21f50f78a1a0c1a3afc39f0a1a15f4177814100d200d40cd875f060d1e663e18798a1eb02ec01b8227083e19ac83b50f38f861cda878c51d0d8218ca877c79b0e731e0439c50ed89d613b434850598a824162875c0c7020543a628b85372181439e23684d2a1cb170416980a503c5438e15e90e18e220baa172c6fd059a04ec15082e485c71bfc17150df85de0e442868302a1bb142c34b85a2a1b717cc21580b9019e07fc86cc7670e61435e860870d0de9435617c84c9098e0cf2869c6690ce21bd2868c06d03311d9e3ff8766a19f433c289850f201d433e768850b1da543360618408846b0b4411a41e5859a0792865c2f900a602c419e50c984724162863c07506e5431607480e506e5430e1ef83c713d11d8e40787628e7b201439e50c18d0219fc27f40a189362cca04ec09d002602820bac14502e942fe03a8374a0b3051482c50bd8a3218ac2b750bb8a3219bc2b743b7899202c41db50b980ea0dda85bc68707e6123285ac4b5057e1b3a859c5170b0a16da3e5c78b0f9a1f2a858c2d103c942be15d86c883cb04ec173412185a2056c2e081e5024208da856c67d01c20982855c2d70d1a42a62e286f4a14f182c061820ea14b11dc1be8c1aa14717ec27f86470c6d428610f84330172034284fc50902a9427629780490649426e2e585e8a133088c0e28156a12f00f404c50958e1e1b1a849c7e10e99424638e8790a11f102c067508d827a00cc0e381568e6b15f40e085a08e431e5c39087350195422e135812ea1131e543f0c7f50fc1421e0838096a10b1a5c30f475f8ebe1ffc3c8508382f60192840c0bb019d1ea63d487ff0e9141fe288803908660c1a83ec5e10bbe1bd283dc6090d1e084283cc41f0176034283bc513044e055a83ac65508b51f1609a812309a61d0c40787c4a0e70344838c74f20df1f9c39a466b8e9e1c8439a80ce8ccb199433586f4a0db0104188506b8b9217a2834c5cb03e9419e341848ca0cb01cc04b45ed85f641922f3c5e70db617b2832c59100fe0dd2831c4d90aa541863b387ff0fd90ede2ea83b68da30b6c0f946cf8d9e1b5c368505f89920eda3d2c7c30f491e763ff87a88e3b1c743ce47d98ffe1d7a3d5c79f0f551ede39087b68e3f1c7c3ec479f8e3e1e7a3d7c65b1ba107be16d81ee8e4b1c943d747558ffe1d522dec5290aa916e62de84e30b710bae16a82eaa0bb1a0c074848ca0b717a428b85eaa0b301540bb5057855e0baa31dc2cd05c918d631d84e50c6941566d781c71e55414e6ca8eab03823a32828c1c71ba1413e1468bc4940b28142338a00a09b03940748376822b049408a4153827a054a825ce9b043a3ce2824c477129d411e7aa85dd1ea5410e82183d307b241161ef89daa087410c4f883db17e9410e1e6904187aa278a81fc051025d40f60208314a077103c2108e74a0730bbc2148300a06f07240df8daea06b06fc0e28e8ca06740cc700839d205540ce1cf839b1bf9) (ReplayFast.packedGroup 6 0xe244088ff1073e4072914c0c1025d2d2e2cd85971695489e25484ab092e29fa819d0331ff9489625484ab094629ea911c0110036027a4fec3d5077a27f2910c2d701ce04ba3c5c0af0b921e2a90fc0e704fd487636b86890d1a416c27f521b986e0f7c1e389fca433175405883b8a2a7454c30c52178372328a90ace9b1b7e06e479051ef81ae47ba908c263242218ea909c18f050e19f407082df04c648463bc8784a41f01cc90649e593ca284a906c587035d470e15b91c2a1cf04ec16f49e58e1e27944f983db07922fdc8738c0c93cb0ef41ea83cd13fa439c4f2520993e60f6c5fb49dd877a0f541e689dc986f30a41de8c369427482450983d313e5482e073910ea4130f541ef8c28a40f180431b50e58106365224ec0dd093a43aa2bbc67d21c915d62ba84e10aed471e07391c682db02b40b681f4a40b00f404b51fba3f603b4105520380ea473a900c51d0c6547962ea91e4a3f7429c8fd820ca3ff163c0d851fd8cf21a8a8fdc609091947e60718110a3ef07ec85651f58eee42b2269c4d30f8e1a828f9d14303e947c617e82fb0915479605881f4a1cb063c87291e504c547be3218234a3db0edc883915aa3d703b409751e9891e049482f51e7a31e04128f2c7790ec9464606d867b232204128f1c19f0da147861f69074a3970ab48e5515b8162456a8efc72d0f352e6638f8792938b27141ea8b98a3bb01048a651db9fc639542198fc0a3b300fc18751d78b5e17a28eac32b0769474e27184f30c6d47260d191c88f170cac1dc473f8c76041439f878aa3a301cc8e7c03d0135473623c8304a39746b417551938dc6464a8e4c2030059471e0ce9108831b06348d5c0db2355471607180e5005946ae14b91aaa387039c88451c18db21b8436651bf9b9637041c18dc4a37b063c79051bb8c9a1bd2302c6050de946e62aa91b78e3e1d2a8dad04d077546ce01a808ea3630a8c16651af8e2e0baa8d6c19d0dae1b6c13f8125232546ae33d8262a353161c0d651a7898e04ba8d1c6ff2345469638b85eaa34718ec35191a18fe21e128cfc3ed08b54676020830ea33707bc0fa85cf036111e63a9879a86c319f41b08478a3331a3c24851978b5a13fa229c64301ae114a8cac68901d608241405193833a1b428c8c6a3231f1d0440550e78ad6439a6dccdb9038e3cd28c6c04d02e9462e8488322a31314dc0ba51878a3e0c328c2c5410675202633c84788f031e0440451838d82111a8c0c50f038e423484985a2a2ff03cc347848ea2fb0c9c1dc917b8dd211728bcc7090c751cbe397878aa2ef03f471d51759ebe0e4c6e55173872237028b8d11300c945be2e586d0a2b717543685157867e0d441a58e9d1d3e451e01f9131809e0192711d13b1c4544be28d830ca2431edc3cb47c78fe21f1a88ec7990e89444e025812e801f003c3a247d582461f52888c5c9077143fe2889156a1ef145c89850f58b92178a874c32708b9439e2e485eaa1b73a742888eaca1a3172c0f850b18186182c10850a98fe21a92850c6a10a161a8a84fc2db228d1d860a0876083e705140f94df585b637d283bc145223940e60a190daa00f05148904817a27644ba40ac70321cd204e16b915a90230e34803480f873e43fa406c68121510c5617d8314900b0714888480385b6444a171c14521d10b3616682e28fff04f487a47fb85de43da3fac57f21a11fa638b85e88f9b00dc83b47c3827a427a3e0c70b21610dae01c90a085cf0b3417341e385a6078a0ccc14103310c7e178831e864b0bc4192423785a208da0b4c13f02d10bce179836a84670b44119425f859e097a0aac13d02a9055e09e81568403050c10042e1859a0b8216fc2cd05bd0c0e17783028f1f00e481c430785de0c1a1f4c2f507d10c86178832086470bc419143e785ea0f9a3a1c78f0e851e363c7878c8eff1e3c3bf47758f1e1dd23aec78f0eb9048e3e681228e7f1f3439f47818f9a1f02397c7cd0e5d1d4e3c087528e5b1e04396400f8f86003a395c7c30e551d6e3f4875a8f731fec3dc45f9900a17e23f8c80510051efe40287be8ef320143bc47d1901e1f42391c80f0e451dde40787768edb203c3b647e78fce1fc23dec7e70f791eb63fa87ac8f9f1ffc3e7471b8ffe1c6a3d8c7ff0f611b5640b86d48fd7204436a47d5902a1b523e9c8130da91f4640686d48bf31fac2fc44df8fa2137a3e7c7cf09bd1d1e3ea84de8e8b1f4c26f41238e8a048a3a1c74702451c8e3a18122801f1c8c007471b8e36003a84cc13d0a164262130c2cf04c1098e167826286d30bcc1b4436d85e60db21b3c2f306cd0fae17a83eaa07710a481d514d85ee45328a4c4c52291450609d9140a26f0b5c89b5067898a419a88cc145223140f617b903ca21f0b5c88750c98a8243220f2c70b03c943ee2bf90faa18b0bec86250c785f6431a866c60b219942e617d90b8a0ff0bbc83f508d8a1e423283dc14920f542b616790aca17f0bec85f509d85e24272836c2f720d942de26290b6a0d30b6c834505d896a41720f8c2db03e107de16d81f6877713241dd41ab828e06aa0d7c147035d06b60a381ac86270bdc189431185ee0c42244c4c509110c3e17b830ea28b0bdc18a430d85ee0c321bcc2fb06f10dce17d837286e30bec1b843b589920ed21d9c4c907650ee626483b884830b64120440185fa1002140c2d70501)) (q (ReplayFast.packedGroup 6 0xb12634c5f707d503e607c8ce698af1afc3a3c51d0c71065e65c813f05ae0b6416d8b6b16ea2d440fe819681f3328c641812701f2315c6288c47021e00ec28a82151abe055c3a487530e8d317612c8c5d189602e417782d905b60b5407f82970512319c6be8c690d7e2ec45ad81fd02cd35f61c2857b0b45059e65c813f05ae0b6c0b3474781720bbc9498d7d1b024a0412c874718954a061778cb9027e0b5c16d8b4d02ca1c6c03392fa8e8f32e409f82d705b60b540fe8289169e059e0b381650e8e1c6c2bc80670365360651e8c638852318a6bec2d705aa2bf457f82891449357e0da81b7038a312c94b8c6881f3328c64180f919d5335e28e8cd58b0a16ea668c157036a06dc94c8cca81f30b5c07c8cd118f608545ba82592511334628a803b05ae0b541108b7516fe0a1c14481570ea243cc06940f981f231ec2148d2081f3085407c9289083a10cc217842919aa145401d8cd71afa07140ab874d0fc2334266fc28b15fd33569818cdf19aa336c28e928099a315ec1c28cd099af335c96b8d5e99a3335c2d1869319a2138c27986391b014a2628a803b18ea4b5c94c930319a232240da8c990af2138c279838502ae1d343f090dd0b464a2464d40f9842a145401d81b702ae1d448798c7704b20b5c16c8b67197208c405c842908660b5c16c8b6719720b6c5a6815b15460b545b782530192271407c93178e0a198498ac2e726271e343fe53118e0a0b9a987c2a316294c362c981d4a60b1ce4067529385ae0b6416a8b6716d20a245194d698d8207441614c839906328a6a1c1d50135344e3cc907e990707e464185150a26344a641cceb1906313c63b8d05260a19646a192a1044e10cc01d8cb9027e4a4c0da8d690f994a4e04e8cf701ee17c49499078a61715f42d053098036026a983c30721121682982c2d905aa4b760c58254a24304341625085860a44841f44d878046082a6a1c2d705b2350a6b4cd6919ed35b605b912a9ad3107c05d866a9a8f107c2f89084832f059c0cb87ce99a30b5c16d92dc990731dc641803b197205f49508d470f861d44879879919a210cc1828351210235b2668c2d705b233449488c6c99a300ec65c817d0f861d448798cd11ad20b5c16c82db00e606cc6bac4f3041935a695082d705b2335466f80bb083a1804068821301ee353600a80230131334601d8cb902fa1f0c95082d705b233449488d7499a332e429482d705b202ec20e820d0bde18046684d4785ae0b641138d43841a18046854cd185de32e409f87490f621f3c1f5857d0afe11d46c392bb1ad1320e0fc8cd11a26089c6414cd1a542351c17a8c57197214a40be81f9027e0b5c16c82db0416083468980b70046320c2f784f3006e107c0d987c319a21d243d887cf07d615f42bf84751a9a4aec6a1530385ae0b6c2c392dca603071c0a952ff88ee0db2849d0930b414bf60dd8cca98bb312c96b8c5c8f571eac17952fb85ae0b6c97952f982aa11e418152f78bfe13fa97ac4f303654bce0ed81d30b0e06ca3d2c7a50e894bc627585baa57b0b5c16c82db035a4af40d54cb9a5b232e2977c4eb0b654bb627985b2a5d7161485f52e98a3a1afc31852e78f2e17cc3f3861ca2a310cc8a8474b80761d2c0aa52e589e618ca3a5c74b0e3e440a971c03d00ea4b860868098a5bf47340aa4d51841a082c276801d02f1344e16b82d91aa24a4468952dd80e606ca96dc10d03a94b660c2925aa5af0b5c16d92d58b2201fc0d952d386fe1682968c57d0f9d4b3e2bf82f2a59b018c18852cb802a4512964c71b0e920552963c47714d94b1616b82d925214b06282821f25814b0e3db87a2a37314248dc87c2a4ef02e410d9276a58317cc95452bf8ace19ca95ec4eb003605e295dc58521714ae61ab830ca56f006c04c52b58e921d443a6879d0e561f84179808b07961682959c47d21714ac6027833aa55f01b42bf836ca55b1b1408682c6a55719ac0ab52a98cb610ac30e52a38a424a8a953c5ff0c614a961ad912ea54710ec81e52a185ae0b6494fc0c30c16084a94ec5850b654a6e01f8310a5330b5c16d9278a52f0b5c16d91a8a52b033c949d14f0c394a46300820ca51f0a245bc528d80d2023a945c07501314a263498638a50f17fc942c5190c6d4a0e35f8634a50317fc35f8638a4ff147c930527d946e28d41458a42a4f7196c4e2527980e606aa93bc0cf20e21f0a93ac521061949be01b926ea2070d142939102a4e714d419d52718bee02f41f4526f8cd60552936c1570c3a1f9c3a7526b8d2649a607b82c4a4cf1b7c12a5265807e0d6c18852638a42498601f9144a4bf17cc30e525d8d820b0a36fc6df0dda19ca92dc2d905b649660268170a4af0a741664bc1859e19ec3e84b7197822dec1458b7097830a4414e8bc0a4ab0a2c06b864303f608d4166876d0f05494e51c8b8f052e2dc2928c47902a538a601d80371c51493e0a3814503e149361fe84568c0b1824302524b8cf61a8a8f1c02d2286478a924c52120d9491e313862f1bcd491636c92438dd21792920cbc307aa273291fc351220548f6079868f0919134e37e84d28e5f1cbc173523b81b619ec13052398ca6090291bc2b905d508de32180d7046d48d63bc87eaa46714541825191852e4642918c499184948be6e681c71d5148b67528f8b038e3722915c63f0cc14076071810e9fe3) (ReplayFast.packedGroup 6 0x14a42938cc1223e350299cc17d1955331e26384c9198e447c6ab4cc9898e1324664911f1ab531a623b8c68a66f1c7c2a853358a3a1b0464441918a2a06423e9c4c50992431a32ec65d0ff21f4a999c4c50d7e12fa866d2a30252131486653318d8612e2997c0490a5e0c8a996c5f707d11ede1c2857b0f6a1edc3d6879706da000c3fd532b809e4352994c6e50dba131425c84bb264f043436453258806445c965c4e525954c8e21c90d8866f131c2648336a5e3138497853219476126c5ca5101898a440219bc04f06ae0cda98fc387060d4c76183847903214c6e26384c509920dcc1b88023263313cc2045305a60a1e6a983c4c5099201fc2c88378a607180410852ff806202ec17a841d0e42203a97ec4c509920dcc1b8801309c6451297dc7f10d3d4b5e13282c2a5a7131c262908ea593099416052b58076494418352ad819e453c30f52a9898e131460d84991841497626384c924ba30d41e48a0a94030f2450052998a3e4a6a949c6ef0dba1792944c4c709924a244f683bd13f14a2626384c925030f241ea8c06a46b19f491a91f6a4bb131c26483c707be27e2921c70905c146fe09d870b0cf2126414e92572343468435051858bb216d2880c6bf097143662ff9116a19b043c25d508f85fa4332840c22702a935a626284c91acb16141b84d5f809e0cda352c6fd0d4934f653d849914ed34b634780f304fd34a62bd8d278a1a4c1a692d101237d17d62fa867b0401205602a91848f93129430888150f921982690c4390619347605c85f3043e033c86c82009a332e642a94d0f8a0a4aa266dc5371699335e035838b25fd334626e83ea999b01ac2bd92b4993714d419c4729a0de1ca264cc265220d325e38992430ce532463418488991b11dc6094c898b0e07342dd4c838b0e16da63fc4ed02ed31ee2c2837498eb18642cb855098db196c2a84c6389d605d262fc59106ed31768db815298ab0e642ee85a098a30afc0ed4c4b87461cfa623c4b901d2130a5d5c4b9098603a42484b678af61774969473f80d615ec39f4b598afa07040cd4b4d847205da39fc38d05e519ae11c820e898319ac84641978caa115a0cac04f0679064601d815682c302f410a820102c2055a0b1c023013d03e66518c8301f2102c675803b0a2a06440b1819518a2311c62a8d5f043602e40ab87490ea21d343a9876721e61f8406880ff18ba319c10084370bee317a0cac195032e085410d8c7e832f339c0ca85150076102c668875121e631dc05c80ce832b145401d8c7b1a1e0884668875121e6102c0ca80ff1a4a10dc8408d1c82c7145401d840b05ae049c16c82d509821cfc0cb8d0f1a5a058c6688d270ea21d3c87987990fce0c145a6929316ce2da408984b705162db25a6cb4d1a1e102c5ac82970c4211c46904b59832a31ea5a6ccb905ae0b6c5a6815b03162a8a0cbc5150076102c0cb8d3d19a21d443cc8307079a0c120cbcc7719ce02e42f985150076065c668473f8982145401d8c51188e31546af8c6d0172055c2f981978e921d443a7876721e61f9c100836b052e187a0cac40b01a506466278ca319d603e4641819103a2059c22381d105ae0b5495641918322145401d840b032e13040ca8c75193206ec39f8156832b065c260819108162d6468481910a2a00ec0ca92fd02ad2d6628a803b081632e409f8ccd1a5234b40dd87cd0e7f1d443cc8391060d13062608c7b044e34b20cbc19108164a0439f81971932086c69441978a2a00ec0cb83070f361d4c5ac8c750376325a5acc21b175633320cbcb59032e086c944473f8a2a00ec205873f0ea243cc3cc830716b2423c05c8ccd1a522eae0dd928896b332541cd8c988e7f0b5c16c82d502ae05540da817b058618ac12a419783760e6c66d416785ae0b5492e40f981f233aa0b2c023013505863b3874881f303e46518c8302c2311c6318c8318a2059462580b90436145401d82ef19720b5c16c82db16d62dd45a881fd02b605543a4875302cd059605c821b18c632e416b82d905b62dac5ba816516a105860b0873f085e065a39fc1610e7e2d562148cfa8e7f32549408c9b084e32420cbc4211921064e099873e82c30584665819183964a620b0c16119c5058e63d8d2d044e145401d8cb902fa05543a88799060a0d446904161832e31dc2608161032e342a0b0c0b90a2a00ec1778cb9027e0b5c16d85f3032a1f340aa81b516aa05840b1815b16b206440c9800e832b02e43354165832a0592260c21d0436326a0cbc51500760b5c16a819709824a0464a8383060e1e6c3a98c97036a06ec16186c1193113060368cb905b61304644821b0172335c5aa8b5102cb145401d82ef027e056c0b292c896ab0b5c16c82db17562d540c78b0e99130b5c16a8d691a51130628a803b03760e14183879b0ea6055c10d92812511065e260851500760bbc68c8c89043632346b281bb032d323616b82d51ad113062608c8d1a11335e28a803b05de06d40cb4c8d8d82074466b44c18a2a00ec0dd92d718f6325c3a487510f621e64183839b192a043436184c108ea11f46468c69817a31a264bc515007632e416c82d502a605ec0be82550cde325a96bc1bb0a2a00ec17792812512086c0cbc157032e1d22944c515007632e416c82d51a4a0e6c183879b0ea6054c0bd817d04aa19bc693528185ae0b540868d818d86))) (q (q (ReplayFast.packedGroup 6 0x48723b0c1c10ec10cbe326832ea5bf141c96f4d47844a351a3e4c6f90f9131562818c549a530e146945277806e49da3a5c5070e954e3e9178f94a0ef496c83b5039843e40e29b4c53126d13ee61ed8fb8a67702fc99d531d8a2a4c72980c03326014c7e01a931e83e7141c0f94cc3843e330a6bec50d1af92d9e2818b6686c303841b0538b8a2a4e2a0ccc1c10331358e2058d629a431484690524d8c9a493291dc2972475471e15a91c6a71b04cc8d8480f85de203a3e6c13d0f9904863208120a41f073c907505d898a41729c5c03b06054e269c4938b123e0a24440538b85160a8c4325389921224c414b8868a70f05240a3938585860b2c0738280a7070f24568419980d215f40cc538188fa0dda9bfd19b03550cbe27d84f9005a0cbc22e537d8caa11729bdc5310a661bd2932c51b24c94de628d906c8f9311b43e4537389664dca9bbc64104694dd6039806f0da14dce1f69370a053406c814847720414dc6074848ca6d71ba4371860d22654da62c0851709fd4d36029812e93d30f341ed83c113d14d161ed83d9079a27c27dcc3d507be2fd2741ce831c9208547094e838442085c75b4d1181723442736ce83043a086c7364e839c8a089c7d64e4b9d063ee41138e4a9d07087410d8e82a683445481f8176a67704a4093932d8c0a0842994c14505f215048604ce188ce3382115c1fb04554c962c8807f096a0dda991c5cd09fd121603e848506ed4c7601d931ca3d701cc0d851658db61b8c363511b8e1a19ca6bcc4c523d5358e209842b0852354c86c8d4899c31c0c9154c3586fe0e946054a7d898e13146bc843526491c9e6b5930719c10f96113821f194d07ce1a2916480cf14941788129098a13240f99323186a358c6328d6f18f200c486681111af203f453e8d711ac24c1c1b98d6919b2019c6bf814103820e840478a6d14ce0f943934d7188ee0e2c5364d6383e64c8c2658d63219a35c26b1c52508964a22663ca7d1837131c26284ab0936306a53ec4c7098a29ac24b8a7c986b07cc99185250a8a4a8c66384cb0fa635c46b1844b0dde1b7426384c9074a301c1e985eb1869331e0f98525254635e49918d6f0fa6358423b84c509920e946635117839e026a0f9c1f318f1335e225927083e733b4292935d03e6335c969873f0a0e00e418287970f7a32ec29293292235335e2928ced0e7e4d74283932d2256335c88b532d816e361483951178a4a0c5c2a281f306ba32ec0268ced0e7e4d742838039060a1e443d88ca70172445a0f9c73f19da141c292935d03e6348c05c912b0feb086c65941f399760134676873f0a4a4d742838039060a1e4c38f87910fb2131426492d30c0235bc65980bb027a44ac1108d39030a07cc11c8b4d0cb205c4107820d09d6440c0ee802304ca0de40a58cd90fea3582994c65903e5446e2398cf8a22f445c6c28185002a019288bc21b1962112c9965073817602e468f50618172086c8954ae388ce2b8a6c2c4c7098a35b62ff84089abb18043194d11806e41cc0aa4c4d8376313256fcadf078e2b92678d0ef01a1335e10d8ce499a3334465382211a21334610d8217195130c661883c91405332623b8cd119ad331e1be8c08998702e42f99061258107ce36e804d030a08e45a6825509da083417582390de604b40f94cbf84722d342768cc28e7f1cfc65f8cc71aa610ac6a54cc7886610a46c14cbf997e1cfc20590d91a9210a46b74cbf8e7e10742098d4a8e7f102c66484e50a42445c39f8cb7083e32c239fc5251992102c27291170a42331c28f932925fa1cfc2098cbe9993102c292803f229a40f497e8cc90e7e10ac2098cbf21b235ac6378d89038e4d3239fc5091ac2319439f8d7e997f14246308d5d1ae61cfe1d2873f197d3326205911b196632c421590d9196d331e6638d85083e35c2663c431083235da662c23904a914962928cf0998708340f9c26503e532fe0e38b66997b088465f45258992131c88f8cba89ab14949958c790a52149c26a852519864d1410d8cc5098e132465e44d58a4e14a426a8cc6998b06143b4c04d16991356294852709aa4da466444d5a6d6149c29484d5098e13143b48cc521b210e42ff9341267610241a88d6ca6db18ac1654769a6da4dac293852909b6149419b8cc326ce06140268b4d045a345c9a280bd03fe1da48798c7926df00dc067536da6760d449b58c7909aa02ec895536b8a4e14a49b6936b19914db62158c78a6d7102c293852921b233142098c78a5bf00ec1a892de997b345c88f8cbc998b131c2648cc5223e35529b4c60f0a4e14a436e86eb0a8a19cc93d8cc6a6cf061488c536589e613942dd536380764b7a9a2c4c709924d129b0c4c70992357a646c415070632329afc51f20d94d761a583451a954d6e38e909ca5a3050428192d0a6b3083c1405357a5a633e29aac43721b116562ca8550a47f095c3af4b9986a248fc5cc830299bb071c0dc8cdca6a70e94997535197320c1299bd3370f254d3e2258c02a69b140c6648b67074a1cfe3ee879d0e7d12f607b869309794d2e2848152a68f141c9a353498b0e06c29a3c34f06054d162948527193e447c656533182761c2c17387cb2281477e8ef8302a19b131421d933121994d0e3618638a683131c26485290a4e31cc88f8c86a67f126c538533d899635821f2c3e506361c6a99dc4c70992) (ReplayFast.packedGroup 6 0x540b1546f8be2187a298c5310a2e15c2567cf291ea606dc7544acd959e119c566542f88e250ba79bc1b91e6d36e60dd8db8a8db143c2818ee6a79f05249e750ff807210cc87f546b8a1a433aa34c5dd18693cbe7958f2ea8cf3aa479481bb1f2951961bf83911eb540d679181bb1d393f0e7e18f6106823daa795d0351e5606dc7555463837a40dc7954f2f9e423d540dd8e9a9d8b126c6094ddd9bba3cbc0dc8ec4813f005c012809ea8c31ba422d9436a78b14549e24fd79f0e3d747b98c8d1ef93f0e1a4834f1eb1113e31f844e9f7b3f0c1c7837d1f793f0e7eb837b1f85127e061844286c3127c1b04bd78102074a5c0d19f097d2a160768b8094a32a1414582a314a12a16542828917ad506e1f984c2a1530a74854941aa87f14746ae5403a7de500a4c2c983130a27627f8c6f10dde162c0d9943f00ee04ba167c2cf0c8207ec36a87750efe20469bb811d823a0982308c61108da1294269478188ce4eba1c4c3891fe220441d0839d1fe50d8637f828b06c21e04925545f907e0ef441d545d937e0f044dd50a9895e42a2a2dd313274d514e105802328a527360a381d2831b1ddc0c64985930a261c14b89cca8a7082c00e9452a8b30a3c1488a5e8fb71ce43ed498585160a8c4c254578c261be409b925724574c4c9154b5b8b0216ca5abcb5b169e0a445ab5455a8720752a25c5b109fd275ea2589d6a79f4f3c016545381664f3aa28c32726f9513e4ee89e913b52f8e1ef83d517c5260ea27829d0546260aa27c98f0536271aa26c019004e0262857c6e30db642baa24c1332891512e1e989d2a8930a6c9d753eb8dd24fac9915447a16210faa22c017004a0262525c29114954ade00892b6949f35341084937949e24dc1e68944a88714742d953cf8de21bbc9e75441830a0902a1fc07b287150f62a48e4aa877126c5f04bc78a720cf25c0d43b0921296e300820e948329045c08bc7051e296a9d7c705275d50ee24783f5098550e62c581b297ff126c2538bfea86f14e419a4a53850a0a6c14e8a52a84b075c0ed82b303652f9e300942496ef051c0eb4941928211c4233893a96bf11c42338b5e928325cc232894096a72f9c1e383d317b9293e1e083bd126928c651882a316a529065278a4105122dda527c29b050a293a541c29b053a2a0a491c58906e921ae491886b0536234aa1ac6f10dde4e0e038806f025d266e9c1943513354f4e37886ef03d207ac9e9508b8de21bbca1093e1211550d61de8998a86702fc133820aa863014c19c542f88ca2bb2a16c07b025d50ae29c9396a85308441205427887e111c2ff8632a84b4ff422141038cf2128406e8102a84712a424c8b948f8b126c06e87c4a843162c0d6519b803602b48cd54078966501a24ec29b093922be0ca835c915b22bc45684fea83f1b0431c541d8db61ba495f541b82660a6c31d54198d7e16eaa0bc3f90c194f7625293dca31f13b427985d68207040c8c79104a82b12c485b4a27944e28941448afc944f0a6c1428a26a82715ac2f34b05960a0ef4581541181b60a3c875540f8b0216d2a06c7bf0fd5502e298856ea81316042db53eb864e4faa991c5d1264511a61548a2888c711a45928b2908c62c8aa03c3f326e150162a4808ca80713fca00c2fd05f2115a9ffc24120ea4ff60a482fd0c1613fa45fc8bd117e13fa9fdc6db0dd219cc9fcc5ff08b54fde1128eea9d6f087c75b53f583d20902237c47108ca2d1a234c46f08d211845a2446f967e11bc5a353f38a92153c54a53f18bfe18da9f7c3ef08b54fb63618634a7d70fbc22b53e9848e05e29f3c0b3025d4f9609a898695d318543098ae8a7c70e846f253e180ee06ba9efc51d0ce519863fc87f10c2619829eec29d0f954f669ed83cd27b14f6e59083bd163d4f661e08b2c96c70f241ea8b62a777008c00e80b2a7070f549c1445181ae114291ac2d124693ae61ef83c713592bce3818af29c97392c9dd8eb91de1198634f86d30cc14f5e3f886a49d73087c1138eb8a7ab397c73483451cf54eee7258e149cdb39b49dd53d3a74204ba9e8c6f10dde1ba41208271025d4f3e05f812ea15342a43c253cd81e603ac20353cb807605525d0c9c3078a2e829e4c6e30db60adc36653c580764f129e3c10d22c94eae05f93aaa78b49449c551fd81ba479c8fe53c3844e10cc98e53c1a23e432c0f753bf867202b40f753bd97420f244e153b5821a0b2a570d3b515c14eee76d8e0f043e3aca9dcd0b1048136967688da5070e3b7a60ecc2908ce30725f3cbe3077a2f9a007c0b9001d4ede0798280a76b0ef456c53b380aa05d29d8c5990b362b724fdc9fb077a27c29d7c63b275b4c4c33153a1824a4e840f753ab84ce08429d4c1fb26ed4e9e37c86130cc14e9602682409d0f087c74353a3849a09442ba508780e2421a9d0c26b00f6466a9cfc26b03614e761588210a73712dc04e47cba2821f2c8734c9b821a0272048c6db0dd219ca046c6410cc5000e048800301192cf61ac804f19352a661e48b3c951f2a642cb8a8e962b4e6c14e828516294e6e5888291163936766ce8ecb071a36626cec39f070a36729ccc07301352bd654a8ad90b3a2bd28a8c21f22a14e5e0278338a72b1d9c1004d199a320c0a9c9c1e903594e4607180c49733141c5cc41618bee0582260c033098133361bf8ccca3c7493c8f1521d8dc6)) (q (ReplayFast.packedGroup 6 0x97c06f857d03760b3c2ed80cb0e661f8425485a081ab184c33d86f903f62044400869f0d4219043fb865f0a061dac11593a7045200dc3b7823326ee05f429480d5059e176c21284ad08e2032c3ed8552aa431c5c2f248118eda1ddc408551f895a04d4269551d8c5a189427f551b85b6174c37a5505a26617aa19ac535066903c60789504a9d700f4a755519857246baa8bc4f30c7154560748110a3cf479c350551381e61a3c13e55118c9243a2a87d26106b9543628e85190bc54c4e989865ea9e30bec28e94f0aa171b6487455098ace17aaa83c32721d21ba41d9550581da00b2a81d05309fd540638985690dea2e84a7d54ff8a6a4ac2a7ec125075a1242a5ad4b509fd42360928490999b3334846519981e64662a7dc6870d1613faa7cc5c920bd53de03e83768a6714cc32684fea9eb1c3c2f454f3886a00fc18a528b80824a2aa78c58509fd53be27585b6a8630eb4a1854ed807a4a2aa75c075005953a6039802c8f771ec43dd54e780de01d482f54e588164762a71c03f06b653860c58064a9bf192422d41ff8bee07faa6ec481080e100c326845ca5db147497690f0a89f513c4ee83c917d9536ea1092d520bd536631186292645192e16c864b0de9465e2d39196a9af161c2dd4c5f80fe317a02ac05529ad40fe2af855709fd059600a81649c87005c012809a82f340fc0bc4e0d9c1a089c10e8e429bff37946f683451bfd35c607e8d70a9af150419c4b2b96562c043098b28a3ff194422e4eb184da47fa706ce0d043e3ac2834c5cb20d2532ea6581f0a9ab13ac2718572a9a71814106526d8a2649b2a68c6070c061bd2a67c64d0dea181c22b4c9b83a2326aa66c435230d532e05481b0a55702e410d92aaa9934dd48e754c78bfa17ec37a54c586a23e32a61c66f27d948ae09b870524560b9aa60c713213552fe13e80c50d1e1a2420054bd8a2e15b2a5dc6470c8a13faa25c5a928951c2632a8708a9731574a5c53158c56446a670c703262a3382a5cc565218152de38686c6a96b00941bb54b38c46446aa58c439228952be324845c87ff0ffc2485437866a50dca53c53d0de92ba69bd856c8c2f2ba430b4b2196e2529a4d4cb2713520f2c59054ad8a96392aa55c13724a92bde927802d228601340fa4617938a2b9c30b8af6a953152455841f7828a07da5d0c017003e01921eecba107ba26ec1e189be87bb0f741e58b8697432e845c64d6d888e35b421f4bc585220a745e254a797b60a145e74155806e0554a39d0710191337e66f83b2a8e317fc200504fa09e51c45838285162551c614c828716e9413e58d904f16fd3a46748947328e15296a528b01162e0a7459554a5a94a2dec1508b8ea94b0a641538bdaa94713b4a18548fa91e3d7c7c984331c715286032804b009e0ee266fc33b00a6417a57ecafd19be2c329d6d3ad05cd4ee67af8f7f083a38e211ac5830b6904763c387830ede1ddc08e8234a42312dc3675179857643823bcc6e30dae17923b2c5590ac24302384d37d20ea3cdc9dc42638dae1b8433941e38dc21aa488d411f8dc61b5c2f4411b8abe155c8604119850e063c38485c10232078c08d811f242104663b287630ef21e0c131811922f1158e2ad85632181019e0338d06a93f15a4a4ec7130bd5034e28a841d017649ba066c03f00c900160698005019951f629a83590ae151ae28b84eb0b06434c2b7517781fa04047164de1a2ee3732564c2f91bc1286650c8ac9052e2ae2a17c1e92925501e21991cca7df37340dc8f28a7673d846e683871eed351e2858d46a42704ec90953938a2a51f299fc59328d54c062c59392a417143c98050558d0e501a829c64d27dd3cde2a093b298070adc905473781761cda600cc011e6e117c6014acda85e2b32298c5df0a61378629c84fe9b2f365c1c8839906fe37826fecffd1bfa0e1c80c4ddda67e30920e4c1c91bb940de1c7837d1eb53a3e8298e8f20aa06e46e74ff382fa3c2279bc46d180330042338bfc9d2351c46d9c427085238fa6cccd99038e07047484d999b6606ec6cc4eef830238163ac8786839340dc0e44df79dde3cdc7024d979b2e0e041c98ff29b2f37a41bd8df6839307246cb81bb1b6107260e381c89cef3f7c1a78fc0902f205c89d8429081e39da78acfdf1e2a05f475f549b9d4a3e240be8f02a933145c2db549786820d3c7e754958a720eac9cb5493809a51ea9add35b0f214be628a803b25f13c667f38f1902fa3b1a788cf111d7a05f47e24e1f9c1a387c0be8e629e3b40bc776817d1e39455628880390866455431054919b9a05f46d44ae19e6a3d4a568cae107a62b42a47d48f1c7e10b4717548f886210bc7b24f359d3605f477c4db99b723cd229dc53b02e53a3e82981bb20a907260e081c91d1d130605c84c09b7336e474a81c11b412b461e38ad09e6b3cd470081b91dd14b3e03692cea91b104c21290269ceb10ac21184111ce945268a48c7aa9171bc43779229221952266ca8e0701fa3a9aa43c51f281147360c8851500764732a42c5111de1520e05d841d225511e60c884792715520636492a30d9951fe2898f98a0631424818547d8a1a141c777500b8a12143c28a900aa8f714ec0ba54798a5251de0be91b8a1b7436c28985151ec951a67558ea91d4251a474f54759e4a06ec7c554739f1a10cc71b54719eca3d742158e2e82c7) (q (ReplayFast.packedGroup 6 0x190492590a10daa170c3b0474385a2472c098874301ae20ac40f482f8dd207c2415c2512b0a237c48a93a712e5207eac2897490370f0c40d9589079222d240dc3c32b12093407b80270032025c1e4889321ca052c46c471185f60bf44859199127919761df81030cba0f0c07b895f0e2213d440d958b2b361b14175481b8e22009c27a82fb05fa0bac15886b10362565c846916e8cbb45e41df43c3ab12517a1d4d51920ae41a2081c3bf2b2a090c415810304a2213c32083c30e06562441f84f900560be417d90e31922206c423849b235e0a0c9ce82b1104e20bc0fd92351f560ea47d8410387861c5c175885304a2213c1e1871709f200ac27382fb05fa0a0c32e919920ae211c43c881b104e083c31981350c26040c776821b1f6d1976141882b105e035441343c384a20f0c32e870180c637a232ec84f0786212c32e854b00c6207a32ec84f0cba210427c84e705ee0bf4ad09025200a106c31b902e8cbb212c3809589107e16fc17b82fd087a183c32e95851089197617d82fd08ce18fc8148d7b0cba566442355a1894e125440d91f1108d0f0e4259589107e0f0c41b559f8b76566a4afd58912bd56762cb85991165566e8ae818720d1257e1e483df12bd566633a8488ab2b0f54aca55978056008401384f509de41a40d880f502ee45bc096823d213d324617d82fd19215656ac4959387922512ac8c08302963652ac7c3cb12a556362e587e8ab171c4415882ea90f312b424c8878924f12b42528872877f20ccac48929077e249a925c297249556262ea82f905f602c41dd54018c925002ac3d01f1ffa106c816558585f20bf422c558385ee0bf480f8ffd083a39e2ac0c5c9076547c607491f0aaff25a41e989469b4b41648f24d9d9b3a3692abec03d22614a3e151927c94a749f4529928e9d7720548f28d5e9c330054009810b01e9382670482231c99382675d8e190432382275dc217044a3aeaabdc6b90d5a1bd25c0cb81098555e62f485eb0a6a44e2abbc2b322b155d638792f0a56314f432a92b0aae7088406953d78516492a53bc4970956128c53b52f78a7a19249584e0d8b1e09b40d947db9c1a1f6a8d8c4ad23620a8c9eb8784865b0be419692f729bd55c62c085830de94f9e9c193e6a5df1384977556f8a2a476aab6c32d27ff19549ff556b8b965502ab4d4592481559e28e95658bfe18e2724ce7f1c26087472455639bce13fc2c386d0aac316149c0851d29e2189c2dd4edf8dae1832768c6b30d72111a30cc3b70c312a6654c89b09d973b2c768837b1dbd3b2e1c8837f1d954b9627192e4aabf45e412a555d98c6030c83a555b9d9a3b8420e8e12aab317fc203500ba0164e4c76885031d9d555e311862909fd476e01d91daa4a30f544e151dba4a20c1272cd1db2aae393c2138e58aaaf10a42158fc68bdb47942f6555585522f2a576c46d08be2bb2aa9c1b5013555461c98035060553a60a3804f05f200f4a745065821a4192a0ec713283a17aaaa7c47d08852a1654284bea6c7161c9b1554d839a48323d1c4f30f45540e17c832d2a05552e9ba809aaa9300e4181554785f20cb422d83fd09fd551622483e8aa87141c2948d18aa831c3c2f5553d86f654f2a9fc1db00e60752a9ec3931be5536e36c86e90bd5518e2d781d48e6f104c39b5363a69206b403b81f4a32314549b1516b80720e742178cf10605458e38b916a9e8b17245e34e678b0e073c8f54c75a2c600120dfc28328c606fa402c8051d56070c6e74c638caa090262fcf45043638fa3edce671da51ece34682808f4706846fa46198fb6447a2b6c3770ada318a241c58d09060dda2cac55f297515b662f915b06e5137e27684e50ad90036225852705e2196c20885f10f66003400483250f461c743cf87e70fae137c2ca86188f6717c4293850b0896196c1f487b30f621c7c3f68c749f3f148431c4e41843a088c1138e409c9b393410d82211f3d393672c82151c9906362579191020a164c39d818d03a9041606d8297020947f625091fc835706ac05594daaa2f138ca8b50f9a1f218caa9dc43b27d954e608992a3021d54de07d927da4fa294ca2c8a48aa6b13b42728572a377131c8dd553389ca16caa98c51d0b6d4e06223938108854a562f880bb252954be07683f5091554b621d952b8a424512a94c3571a41549e21284231c7d549637f80dd0942064aa91c21f1d59521627084ed0c714e9e14880d4a6ef06ac03b942ca1771b8c37786db26f642ea200c47f08012d2e2878b4aa6773d941c98dd0a2ef249c492802c83ff02f40ff4fc58b0a0dda1a4cfc506923eea7d2c4f709d216ea166c39105992dde4088b769ccf38347d2821b1ccd3cc62839484999b145c70185b298830e641c88de4969700cc0e38ccc8b3b2d2c5a4859d1881380e27584e30add37a627784e70add366627884e90add204627b84e90b651fde27a84e70b6507de0a381f68fb741d482c477b8b961bd23b5c51b0a6a0d542b94733a38a043a330cd991e623b440dc8de88bb700c407d808e859f143c849920a859b0e4c1c78e0284eb0b6437a824104ea4cea130c57d0b45097e8bb8d8b01fe36fa119ca69095a3062115c6ff059a1e1c33087848453147c94e40df81da031206ac1fb0c8219ec37c861310221dac3fb8801045608a49d3865f0d421a7c01b84250a0603543bd923b04c2) (ReplayFast.packedGroup 6 0xbdc27782f91eba3d9c7c4874b03e6526c3c893670ece08b40ff414382860bf477085f705d9054675280d3036a139c27a8f4f038a50647c5414f81a613e427382f705f2170c0a782150296054410d821d1caa1be473f86c31cbe39a43be86330cde39ec1a2935122051be62e1821b0dab0bdc17d82fd1cbe10fc7378e731cf211dc20a86f88b8707e42e18e831d7d170e17e8ee10bee050c2e182ed1dd6087c70942ed8daa0be476a82fb1dba0bdc76680d3036a13e427384f505da1b0c70986330cde3b9c3fb85070a4e07cc3c887930f9e1c7c2bd8551230a3ba22e1c6d505fa3b8417d8edd19660bdc76680d3036a13e4273802709ea33ec77285c3070631a437c87b50f6e10f43d68ee9255e43c43608e950cce19b42da954d1d621dea38ac5152795065e073827881a7065c38a8773103e206c0bd87c5068a05ec01382f700320be417e818b0fee37fc8108e7b25c2034c1108fde8f8b0be417e90131daa1f147e695731cd1207e3b98197067e139c17b84ef05f20bec17e881f1dba1fdc1c3818b0ae619bcaad9129128d207e0cb8773103e0d1419f802100320bec41594e1203520ae0cb833f0042006484187730a2a00d40cb833f09f20084273801907861d443cc931f08160194129863701b9207e3b98197067e13e4015802100320be417e90131daa01940bd8247031639a41079015083a49dc7d4481b867e201e010801900c91fde76a83451dcd1f16013801905f24b846f647158e2a1dce17b8f5c8e2b3e1c17e8715082a10bc739471585f63dcc00c8197067e0084032817b1f0e0e0c38a87618a2a4ad238ac2f906823b5237cc967192247c4493896c832f009c17b82fb1d4a065c3b087730e2a1f143fb8ffd20320e1481591cf03a21be47ee47f7a3e20bdc17e8497094610fc4b34715832e1c543e2c3d5104d1c560cb8ea509f20bdc17d87c504421c8c72f8e6f0a2a0e1473e8c570d7e102c38a91da8f8b1dcc3b0810d032e3a9427c802b09ce0bdc17d8fc11faa39541c2822704363f847f18f9b0d7e0d8c319477d89f2139c205863901b91dce3a181968ec3065ca26874385ee0beca9e8fef07023792391c223044239fa2e0d28f14a5134e6fe85c11fde0e2c6f2419785ee0bf40cb84d30e461d0c21f860f10de0a0c17d82fd0d86256425f951f233219ec487474390de235c27c84e7128e18e406384a70d8639e2391c2f705fa110c06e894689a722cc15f89590566243c33d82b901ae0a0c09d87230c1e134c249849923e2253a391c8b30572035c15f895911ae0a0c17b82fd27ba1f2c8b38946832f3a940cb87228e7741ec244472385ee3f049c5879b0ea61e543f082f71f82064427c802b09ce1c8c7f1873b0c66395410d83631f351cee17e8fd905f63f5417b8fc10d2635f47f086bf1fba324482447238f9a395238ac17b0442008427384ef1d0644a46ae8b4d0cde38840be8e7a87c71bf43e243638496083a0cbcea505ee0bec1b181971fde4e2c3cd875303220884737436385ee0bf47fa938b0f361d4c0c882211ce5065e75288d7027a13e401582ed05ee0be417d82fd0442397c7418e690a2a4e2c108820f0f221e648cc819704721c744a7894b1c420f8c297932f06c61d1237cc2211cf11b5617b82fd2ab5197605381ae8b870bec17e8edd08ee3b822e0c383073a37ca27ec4430d8610fa1e1c51502a50efe2e085bf118a56244a243a99eba0e147b94105a1220c12081c4f50b6d037617b82fd2276400c73f841d2045036637086c881af20cc1ef83c9125a24a406ac2f905f65602053d589077e0f0c05380d501b2037406b88d90796239206bc3c30206035c8e590e3246e1c54082824d1141041608293a7049a2232082c3df12f1035e27380192b12009c27a85b70136035a081c22d09ce13e4015820f07865624081814b020a0ae491b871521c618cc0fece411c99041645a83cb1175040e081801902f6562401382f905f6026c91b90e30e2a1fdc6f494688207139c1e1958909ea0bdc17d81030b6e3674ac7894482070ae487187f703b503761e180d910f656241e5887081b308b406c80dd049a215a06ec71709ce13d4871951920ae41a4acf84fc81b31c5c01084f509de05ec0bb83a9078656241e4887081ab029c1df80d50205035e17b82fb1b2e430c4a940d58786139c01384f501b2035c082810d055e0ae40d880d501b9048e11e8176820b041406e824309f2139c48388cb054e0944126863312062224309814b1d8d0416a8c83df048623fa06ec243114d036687180d78486218a06ac5bb1d1d029e1df81030cba206c8e583c32b12035405389631222094406b88d9274e258206ac81b23960f0c24980d501af04c4249825101ae090c4818907119623b437c86130cf60a5c8f3808511e9035e06d824311d90356ac491cb004213bc17d82fd045a0b4406a80d901ba036c48b89211222124412886750dae1b8c467891d049a0bac15486f90c8244143098177100e20040f887f90fa2073432f85bf0a8a457448d40d5a39604c4ac4874304a2041406b8123103e094414b81fd01aa0f2446c41fd87922582091c2f905fa116448a410589f2139c31982d10e46048c39d87730efa041449088cf055243ac8948912820b041447493a912fd041640582d12b120774176867b052e04148d5923b03f607f446c89c50df2))))) (q (q (q (ReplayFast.packedGroup 6 0x196406e91ef0ee21db43ad87830302056c46387c1014d0efe015949a871b00ac00c856729350bb6403889b05da00621c2c713257d0db60e58eb086cb092c00c42fd894e504217bc0831bf105469eb87c72281035628381f30a4e447200cc01907b60f3441d40198056009c00c82f701a605440da80d501361d0cac9883a85ef20dc1ea893485a30abc0cb42458132075a10cc3650e3500aeac2821900560bdc17e845f08ce091421f896a848b00ac17b82fd087e0864232845f12720bb4abf421980560bdc17e8219087e259210cc21910ee129c01582f705fa0be210cc02b05ee0bf48f882d1043209144b78965092a0be681d8e6108263fda122c45f05a2119449c824505db0bdc17c87f6848b0b44abf421985a2086412242d180560bdc17e843e81af103472e402b8056035c06a893682a30bdc17c870081af0b44015c02b10960f544a9402bab0a170c233845f0056009c00c83d312aa251c17688d710de054425982512252253c06b860f237d0bb607b809885a30bdc17c87f705a256142e1846712a90b46ac285c305ee0be406a835d0ace119c4fe40bd88e6112c05e85f70f760fa210cc45f08ce25aa015c65d05a20e14224802b08be119410c894112720db41c686c505da0944435438d849623c425f84750e2207ec469436d849623c427384f5096e16ec469957703f6242a10cc65d08ce117c168838509ce13d41c685b30d8a0bb410c874b096e1f1210cc2d10cba0e1427384f5071a16cc36282ed0d7e1194233845f00560efc042836d042a08646d343bf8df21edc06b438d85ee0be41ae865d08ce0b442b380d513f90bee0ed81d7055a06ca168c65d00560bdc17e845f08ce11944a38955126a092c47a86430ef60bdc17c82d10fee254a168c9590dfa092c47a82d109260efc17d894f097e19e43e888d7225220040fd860f0d3a243cabb959c85f70bec17e9199121e07ec46b438585ee0be417e84f9070a0fac1c684bb1bc513e617c82fd09f21df41c38dfb089637ba25dc44b1bbd0fae17b82f905f60bf41f54385873e0e1425d44f985ee0be417e8ff908963faa25dc2f905f60bf46f5844b1be100aeac2802b0b8509164b2846d12e500ae12284bb09f200ac0a8c86f096e2562015c151048a12ec350846712aa00ac46b46a189f221bc24984b3129e44a408786fd0cf2183c07386a1121e47d440044f988be251a25dc45f102e05441768467097625b43da896a8977205c27c84e70daa205c0a8824505da1d2c01588e904a2043c06b80e70516233a015c4f900560d8c25d481788ce054412282ed0e9612dc22f87c585ee0be44b5846512721f143fbc56706b91f161e989688e97117c233887310fe09443a580d7110618ac42f8299050a216c4338685224a0f4c43d47b584a2035c14e88dc8efb0be417d82fd202e112c808474b84a2035c14e885e8e031c041ae4245848a119c32e42ed85da1ed41c387c48dab18cc894465dab0a170e4a583d5108912ee2e182210da90916ac2815105fa09143a584bb05da1ed43e28387128e19742078e52897703dc17d82fd08be25ac12880d7051212ec489474b92ca25cc235874b127512ee8cc84ba8e970bdc17c877d12b60f1c1ae856712e1197617b82fd082610a47df4245ab0a124c17d82fd0e9609144b79199096224544ba867b24761bf414b8777100244a430786a0848b1d2c205815105f20bf423282450f6a0db432e844b1b3608846c7465d9b3e08846c9436d804e13d417b82fd06da112c6cf8de3239a06d414f81b7014e06bc6db436d804e13d417b82f91bbe366c8e681b7036a0a7c32e8db4848b09141b643eb9fda112c7f4424581f6119420584f900560bdc17c82fb05fa0fac22585c31c1e091472d43eb88ca102c07d84f900560bdc17d82fd0b86397470882458386473414d820f0422035c8cc824512ed0db6232840b05f20bf4176806b0f8a00d41c383010f221e743d8836d06d213741f583a51f950fae205844b07d602ec72847c585ee0be417e8fbf08963eea3bec84507be03544b8474b8efa1d2a3dbc29b104d1ed617c82fd1bae112c6ec477d88ea03dc25f82f705fa1dee31584428e97213c1ea89548df3094442742ed85f20bec17e8fc908963f4a0a8d58502a20bb427c802b09ce1d2c4b2877b12d61df431c83630b861b5411386f88efb1b0c176874b0ef625ac4b284f900561df41b186f88efb1b14176874b0ef625ac4b28151128e13e401582f705f6367411383630b851dee176874b08ce25923a5c4f909ce44a4361863304961df4128828301ae1d2c4b7877b11f51df60a891290c1e1b0c27c84e70c66092c141825101ae1df48df89750ef71dec8f7477da37e241a3bdc76d0f06439a3b9c6790dfe1a823a5c2fb05fa466425982c48df30be417e8fb308963eb236ac2f905fa3ad42258eb28b870be417e8e47089639120a8c5c305da05422e1c4f90056139c361863306c613e427382f705f60bf4319940111be1b542258fa31baa170c7d746d585ee0be417d8fa71f42374c2e1c38711ad0bb617b82fd102e102c27c84e72685053e0a78ea483ff51d4752414f9e4a06e46e4414382521bd206ec14f01ba050c17b82fd087e23720a1c2f705fa1b54ac18419085e3fd206ec14301ba053c0a8d12911b9050e0a78e3705fa054436189c50efa19bc0a18f7d029e) (ReplayFast.packedGroup 6 0xb4c0a481450efa22f43bd815b03c2229463188b70c7e1f423bec885028a3be40fb815b04962292250c0f701a5064e16881d901ee4e24460891f0942036c1688931028e1c2c5eb8192894312ac4ab41d983b2227c40b89050292051c13c80e7110207dc0ad82d11262051477c829b11cd07660a4814704f2039c16881d9094221a414e885c895f00d494644a185a205240a3827901ce0764151877d1155076616881f703b212bc0ad881b110907660a4814704f2039c13d8675102e0bb447788a511f2218409984a103b112be0a28e8902923c34257821b1c39206e0a4814704f2039c176888f112e215437f81330f810766a9281d9234512be0a4814704f2039c42e8145028e052413c80e705da12bc25f8f16895f0bb425784a11299205e0a48145028e09ec3eac6e104811dc645188bd274e22a2168c24d05a107662c9808103b10b4640d87d509f613a412882431b3218cc40b889f113a221c30982d10ee1205e27484fb0c66052440f881712fa52b44bd481f903e209240bc1f7029205147048f190c26390440b8900903f0f7c471481b89d213dc0a391af0b6a3cbc41083df1171205e0ad8e88900f2194041882c85a305240a382910552222c16888548fab1c5c91b80d28f6f0a64466423184621edc45482a510c91ede146828f10b108c645188cd052621720fbc7b7100e07dc1e48817109107de0fb8145028e43444ae422f84ba08bc11887d4902f05140a390d0900f1edc0fb83df078e20f2400c80110b20a244544801850e0a7c43247f791a2239c14588cc83ef02c42ea81f68f8f13dc27485b7028e390c74747c5828e48523e0c14703aa074c2c9808123f91cf639e878505bd1eee2b390f48f6f208c1ea88c2832f05240a382b3032d1ed60a394628efb51140e9477b828a3be23b8c1491c9a3b1a176c0f305d91d2e12886348e87080c140408d8e060232390c9a308ce267a388c53703124462380c43b22991bf62368ae28df30adc08946d59d4a104c75146a18a5214240be85548d3b14542838ea888eb00e423a465d87be27022afc55f1c79170e71b95271c71157e7ca8f091d563d0c27cc17d24ed13d611387cd006e51ca277c3df07a626aa25dc039017611d6390830481bb00641288253015e02ac095812509921c4c2e480dd08ea13b427284fb0c8a5344a6386050c1a4304a7d80c50d1200b427784b900be12ea277c1250222044c04a82c289770334221447588ea12ea273c6ff23420b8225dc5c90e2617ac00c85c9015e04ac264866921a6159c2ab855f06760ecc2c69501296911d61299511174211d2245d0371eea0dec7af4475803252bc19883ad0496537c8538713099204ac2e486490dea544406e825104a602bc09285eb0cde157c1df903f29f6160ca7194a1007a365c08781110506124c22490e726621e0c3bb8475170a2f345d991f717e511d61ed834d0fb626f2224c48b17b1037606e84c90b921c4c09594df29a25444324844908ea20e41ed893288eb006438984c90256172437a85eb207e160c2f444498156037484b85c9099204aca578411075a19242248b811a4911266cb957b1a491046389840da4ca17aa1dfc0190d121a3481f438d843a49b21b2c42708223fda12fc423084210347fd413184be44fa06ec0dd0b9202bc055812b0992040c86985670aae0cec1d9858d06ed040e2e4949c81bb006406e810302620d94370868b0d0e40fc1c6824b0d1e083405880ab036619d42e48713015e094c0b88251024a19cc224849308fe130ca8e80c50a8600b4194803d0bc6164c1df927d08ea04ec8d184bb14e511d64c383d514ad0efe249860f058a04d423a83bf248255a4269c297170511d68d89331097611d42328c2089770f341ea89e6877f12ec1df8bad15662ebc2328f14897711d4245c3db13a50efe24584bb02b60efa25dc3d5136d122e78983811b55112616280ab0892425c0ec444980320494245860f0b9202c405781710156164c8cb95670a8654bc21c8329005a00f42248135058a12ec2698fbd095617046d68a1916ae056c5d68465175d12ee1628475097617045be9459178512ee1ed8e7708ca27b223acbd923622fe2224c2c524fa3ef41f5ca6107b626221dfc3d513290e362e487130bca4f7c2dd43658032037408181310b921c4c05780ab02560494264848f0dea2a14016805f25ee0eca098c0190b921c4c095812509921a0c24890d30dea5344323914b0bc5040e06e8125005213ec09882ed02061a0c247849109624432176c149028e1a3c140410384a2092c081881910d2219442e888110c252ac43a4131802e094ca889131295d040e1288131015e02ac0814131826604c44184103a88a09449c482c504960bb408180851b7d0bb64148831104a21444169255108503762e487130256132406e90d30bd5040e014801711aa45dc4a4890d12ae495447940dd86de094434386830d1e0b1400c85c90e2641ac82d85eb0b7640fc069d445139900ae015829d053629ea015cba9054628f2013c5170b650066015801901a500862888304803306d400c84e70042176408140198032196401580dd036a009c27a82ed03623a947c58f3d038a09947a742ed805607fa053c71322b9008600c825305da00841b284ef02ee201c1c688ff00420d94277817705da201c0158019071a0efc2a2958512e2)) (q (ReplayFast.packedGroup 6 0xc8a137c26f05890f3e288861d21fe1fcc1e78d12908b0afc08b48438a72529a420d45b24ad006600c9562907f0064aab483b8032512a41bc01923e5165600c85948f4700643d1483380325472416c01929d520ae00c94fa8a6700642994827803244f2078c01901e11cce00c873290470064a82482180322bda40fc0192389158e00c856290370064a5c411b8032046a40cc0192975205e00c94d88ecb00643b2480b803240fa403c019232d200600c93ce8fef00648e447d580324faa3e8c01926451f1e00c936a8f8b00649b447c18032491a3ddc01923c51ede00c8de68f6b006490e4789803244ca3a1c0191be90b8e00c82e28dff006486b467b8032428a2fac019218100b600c802c89ff006427f455f831e06340a28ead293610ac703418f831e0bb617681451c35063e0a2949b048a06340fb8149031e056c2af81491d523a646618eac8abf00dc0be8f4120723e5a0c7c1f7029205140a38e851e0e3bdc77a8f0b006e17cc05c92c10cb60e343f6818f272909160c681490e86392c0be81dfaa463a620c6c14502f6027c0fb814703be1adc36186c12936157c7538e8d1d0a381c0ad84250bea18ac0c6825505620aec475818f114906360a4814504821ba42f2818d036a1f1a0c6c09f004a051c00b818d057e09122fac4fb09d218dc12588f68abf0514a4d809f03be1b0c2af840b0cf617d4176455f828a027c0ef86c10292157c28786ff0f6a3bdc3c48e1a8f6b05240be82ed1e821e2601b92aa8dff05140a39467037605f477a45f5829205f47a085f51f1d19ee0a481451dee3a147828e1b0beb086c21288da85db381c0be8e3a83bf13a427d809f0c6605140ef949b0c72102c307828303ee092c12885f502b6232448288ef237e23e417688eb0cf6132c27345f5813e0a0c0a48145028e3bd477b8e851e0e386c05c80370a12086c06788d111ce1cc483786ff0ece1d3c17085f502ae1e140dd92fa8ef700dc1c6c5f307191d0e0a481450e863a2c10d8f0e8e8705240a282271d0d1a8e421813b0f0115de38987ba88471b8c2f54143824e050a17ec149028a09543ea857682a31bfc0a842d389ca0b4a09ac13505f90d9621183648b830b742e0469f85063822322c6f12175181e4f4944e85a34f4c1684577a70e027a27bc0eb0e850f0e01d83c28803181c20043ff8a2a3cc2076c0ed07fd128632294b286db01cc1b6449d803207740fb914285a713b45f342d18b16422a148c70528090a2e215948c84bb0a14a2c425b82661272118d15b2781077e27d84e90cde18ca0c6c149028a318c45b84fb09d213dc27884670515034e04f82bf01a6208404f82bf07aa22c2069c09f057e07dc0a48c0301a606340c7814b105a390c6ca80871219064e286859e831b07dc466818f1145034e07b817b0292007c0a28147002e3c7c7468ef502fa3ca4032835b067e3c947918e271c52145410d842918e9027e0fb814701a6064c8de809f11620f54410409f831a1ed404f818d21c6077a117c0e10aed077e0ef884903c30f4c41c41df827205140698ef9028e3c8440b81df0e0e1c2c49541df83ee077c0c9825d03c2096c06982d3045e0f7c495829111f9064e0a48147031a44dc0c988a901a6390c3e24193828e07540a48147031a44dc486882d0b5e0f5c48c40d381a60b441188287050a064c451423184620b44069819311560a3446842d185a205240a3818d226e034c48481930f6e22a20dbcdaf036e3652168d1af01a7027c0c690e301a508c60c690e3013d034e0a48147031a44dc069882d07be2462069c0d3050a207a069c83107be24aa04fc0d3013d064e3da818c813f064c0a48147031a44dc0fb8145013e22a411888171df209740f082d1114a0a4487088aa85a307ec45142318292051c0c6913704610a460fb82d30292051438590e70f061dec3e8409f8292051c0c691370462027c3e24193831a43840c941978f120b9a0c9c1930292051c0c6913701a622ac4008f208327064c0da8149028e063489b8025002e025c4038dae832706d40a48147031a44dc0128017012e064c40c8231028e36c4043886c83270a4c3e2418d831a06d40a38fa51e5d06360c9818d09f613a427b84f100c620841ed88ac831b0a440c986a305a206340cb84a1053a1fda250c18d0dfe051c0ea85930f82206c250867b0d3e202c3c682e08943065c250481b8292412a3e0c82504f70f5446a418d8dfe27340408823103604cc3e0827b11c20bb4466818d11a909ee0a381d50292412c9c687850fe21bfc2c990a904f61a7a40dc82304a6217427d84e90c66206c43e4823853a0a8c42e427b8292051c33a867b04f62432148c1930522094c16888d1126213ec274892f0c66206e3098f56902f052479c429185a222ac1688931102e0a444844817939a065ca22429185222342145c24b117d076607484b30221064e0ec82d1032622ac460888511521bfc14590e70f0607dc0a48145028e3be4790815b03c222945e0877b8c7a09020c9c1d903261dec351828b0941064e0c9877b85a224941ea88308327064c351c95707aa21420c9c19321ce1e143f886a30ef6124c24c84a9129a1df607481128ef712a443646a38dfe07640a3877b261a1a8a3bdc67b094324341ea882c8327064c16881d901ee4e2425088ab11521bfc9c6867b0f061ddc8d5888503ee) (ReplayFast.packedGroup 6 0x503423d41299a3e112c68b411d898a0bb4094816308061b9408e86dd09261b342d788348253047424981290225100e08e82ed092604a4262811308ed04760b182ed098a100c2fc82b305720afc43292a9109a04ec08e8c2717a249541258bba823b12640b185f9057e0bb414184c505722194954884d02761c2c1598bd30cfa04745df824b0805047632181fb023a18ea2fcc40302c60bb424986e50dba13143b888250fea18ac36385af1051100e141816305da13142fc87f50576100c6ee813b198e1fd43b8816305da1bbc36e84c508ce18fc9d78545105216bc2f145f982c60bb426284c905720afc43292a9109a219c09d84670c7e210460783c913e910362fc87ea880750ec52b43c193ea12644f7416385da124c37286dd098a0f04206885f10b221b441c816325fa21bc65786c721b232c441e8c7082c71314176840d0252124c1e0885902c6100c088483990721254599814b15ad20e6597814b15a5100e26284c9218e131c2628861043a100c847883890c30bb426290d910c220e410d866f250a180468f883d1a35100e17684c7098a087484788611092089c4384163898a0bb4206812909260f0442f885902c6131c2648111022631e486381650806218411392930d822124438c83d1ad521be09491dd022121b603184c90c0d103620683c090d700f49848064881b124c0948111098a058c37786dd098e05942068d6c90cf48c4616486597c212645f248638036019242ccb95092a2e4a1e0c3c10ee20bb4418c3c913110f060b182ed0dd6131407b88590936306c3b8882510622f844318c250c560e141e08bf290c71314233863f172a1bbc36e94490a8a17aa418c4c505da126c59980f7183609441268831184a2b5c233814b196521862628cb119563234657485f90be129424a8c2690bf306424c8c1282c70bb42498129098a058c088883590521dc23fac2ed098a11de42c8a73093229b20b1cc790926058c23b883525a6213426587f490b3126c2568c26909b0bb42629423173520d637286dd0d8e05946c247f58fea348a23bc477098a1324863933c88ef33e417684c5099211dc61183c7181120c617684c52641058e26284c9218e0bb4263816310620874847883523ba20e4424883d1ad6089c65748499aee089c658483d88ee10646094839898a322c6478c8d190908761f28c9d18e2087463e4831899220c21f2c3e51a5e086c65b48358926058c2204831972e0f1c5c84829878e29bc24d8c22904b0bb426287818f02129c762478194da125453446a389e613942db41638b72131424984c70252147436085b7022613ac27981632446102486a84930252044c26284c9218e0bb43518781190e34cc6aa80ff258d1e06249812902260e943b8c2ed098a1324604849b14cd1a8e094849302260bb42648c8b1a6a03fc53383c714dd0bb6176837d19e90bb66b482ec8abf147c2db445180224c221f4c5f10be60bf66a492d31a290bb626284c9218e0e541cb8c6a84f71c3c8eb41e18c8611420c7c2d50e2e53420c6cf3726f9057e05d841d07d1057628c866f1ab9034e8539198802f034c00b827a81a7209400bc2ed002e2e82012c14b1d59005e176818d10be005c2af83d503ee23cc0ad8860802f1dc42a281e1013e0a0c0a4814518c6090c120863d002e20c4351884c802f05140a482410c7a090c63187710a8a0784176809f0506005c447889d112a04dc3c04017848605240c6883d031e217c2e488290bd21dc419f83a303ee007c0af815d002e21aca71835921b61f6c736918b2aa1005e0f082ed013e009400b81d1012e034c17e482983c20bb40c78149028a207636c87170c291dc60f082ed107a063c2e48149028a17ac8d286d90c2b090412a41e1907a063c2e487132a1207822afc1f7103a056c41442ed80c60782122c3a11ec507860f08835079a20e20f0c3db07aa24ca0c7c18d031e21240f0884d048a20746cc8858848b063c42481e1109a06340a4818b00c650f441a41e1831e06340fb824b1052217c0ad82531039063e4338771031e2404123889d1b320914176418f90ce06340f082471b3221940a4818f0abe185462f4859829252b20f0c85910ce078242cc7710486218a3b8c86d031a07dc42f815b0ee20934448477190da08b4433818d013e21bc4358087010a1dc442c82bb16ed1dc604f82bd05720abc3b8486f813e009400b8e4305720262436c867045a078612a806303c121ae0a488699b2a36f410e8dd090cf094c0c6885f049607dc432815b10c70f7c47e485f8292051442f4861903a0f5444841e190c624fc1ed8848831b20f40c681e10b92527c43041e183c221241ea895083c30f7c0f0486387be0f6441a418d90c621940c6866f1b31219644c83df1039218e41e80170b92218438985eb0ace5282430c09f09f613a487894f50c65217e77b8e85043a3c2a41ec83d07aa0f244a1483d907a0ef441c485d9c7e38ac10e8e068ee323043b888a490b71474a0f48578a2e16d242ac3f5087d214e2b2855d09fd214640f8110909f01fc2c881ae8df3039c37c477d8efa2b52404cec7043e3aba3dfc0af00591df61ea899e8c2304e43084679850204bc0f391688a5712cc3be4325a79a443a039c073222d0c8633c8325064214ac1d287eb0f7e2022425c075108f010404d40018002002406747a58f4a))) (q (q (ReplayFast.packedGroup 6 0x15c2001c003020a131c00780e188ce2e2206dc46716be056c5da400f8086000c26484c71abe350400784271aa60fa46228105098a110c64283e105fa2e2c4e28b89170e09445bd8cab01b61c2c05c81050fda1d9c10080e10cfa058a06dc5130c39000e02184270dba1bac26480db0ce60e1459e812d1a82134408284c9000620d41ef89be81b7010c21384c904322cf40968d4109a2000c944846713fa3032001c0431aa60fa46228105023a131c26283c7077a0f241d28d45260e35a43e98cd31a9e31640a081c10a1615f42d087dd0fca1f8c3ec871d0f9e1cac3f38b590a5a0c7418c80030c3e036c1908a088433010c6a9810524f6341a007c043084e354c1f481050dba131c37584c9001e341c33985050cb6155430e8c330fde1c7c50283cb10e104f62328c3c801f132459e800e825314bc3e7400f8086354c6a0842702520e946a28d691a9e142c3e98c59260e334c034857d0282131c64280311402350409680431aa60fa422583190636003c17e4129820a13245ce4043823a34049aa887f1a9204146558d4b190a02ec6b1803726de41bc3a7812910fe352c6428d631956041408e8d0126aa352405d936f0e621ec401b813d08f631643e98d4505ea131c2648b3d0a3219bc6a0844b19ae0f9c68a9207173e010c10c447b823a34049aa887f1a9211ec64280bb0062102c37982f5020a033c398906f19561ec43a7813d0e36010c094cd0700ce05f43e1404380861da4205811d1a024d5443f8d4909922cf46a08cd7009204a223dc87f190a041443f8d4b1ac6131c08e8d0126aa3524264847b167a35042258ba288f721fc6a584c71a0e019c2aa87d71802018c99c847a8faf21fc6a58d070aaa135403381050cb20e9c65546f380d601a44144643820a520a31dc4671745154e272856e884f358c64e8d63084e3212177c467138908762889150825b0bbc1788d40825334544428cc0820b31e410e8129099221240968105167a499422185530896356c1138cac8aa704a410e88490826131c2648a01185d041608286ef0dba17ac1f2c0632085041636e86ef020a13242f58ad0825b04a46c182271965041609483e5020a1bcc096817b0c7632ec0268cbe8253041408e8d0126aa1b0c63c81290aa621fc321815d1a0e019c26a8cb1196632ac20e80390a0e0c143c887930e3a1c7c4268cad265613844324643910204a465345538252041408e8d010d8622042a9843b0a4218e43008ca68aa704a4082811d1a021b0c44085530aaa341c0ae8ca68aab0cfc1a888668aa704a4659450d838e0e7c9e241298a1a33b4082811d1a0204a4683850d0aa6019c0be850909aa1b0c9aa88812a7610ec29083370cb218e42aa86010fae347c691886d0e3a21322a9c11d1a020cfc433843b24e914360948d0705fe143419f935d06a2190a286ccfd05fe04a40338d0702fa142426a850d18f200dc082811d1a021b0c9aa8d63060a55bc3c8879b0f261c743a9871f0d42154c32c85d9104a50fc6ae84e12656217c0e38c61109a316a412c12900ce341c0be850d020a2204629920b037234ac66785378a3a20e2094cc79006e041408e8d010d864d5444084c90cde1464a61815d2a7618cc2058d1f1a4621cc83985ef0a2a062c59e953502520cfc842450d90fa04160828ce9044231e2082c537020a341c26a8067043a220408e8d01194e32c463c8cb30826143421d8cab00720d4428383050f221e4c38e871f109a32b499584e1104a32d435f88659aba196443248258a6e32cc082821d1962341c08e8d010a1a10ec65583510a0e31e401c8413060a1e543f08ca9104a17741c8859f054e1682286c537196622046538601020a31e410e80671a0e04746808c5710fe32ac1a88cb50a0632c4659841309aa32ac2868039060a4cac3c984e10e3e481c32c85dd0aa104160828889196504164478537023a34044468cd102ba1afc445843b0816132459e821d0a1a00dc1108d371a6634c41a1884d0a2a0412286ccb1195a32d46558343109a143401c8104911f22346688187197a327a446c537023a3404445843b0816132459e821d110231c46498c87191e31f464283430076145418287910e3a21340c38c72911714dc28c866f1102481c6688c7c911334e41108c928ed30474680843b1a9514de29b8cb71a7e088464e45378a6e32a41138c808a6f088c1128c70830f061c29b8768910f00d41824885830e336a10ec11d1a020f849aa821c9107008c0d8488198f2086c6524875869621d243fc11d219a340243ec11d1a021b0c262810d097d11ee2638aed08f521ee008817490f31e743d88cc890ef06ec130487588962134961927090e7345410d8c8490e31354636486f81fa45aa436cc870436345a433d35d098e13246af8d4090cb17e42aa4861807231d242fcd73109a356242cc03901a243bc180484d8896427241ecc9f196a32b46558c49196232cc407844b26b520e62c386c1039a16d241ac4c92779087626284c7043a423c4248c8e905335149838cd28ee317c42f98771196120962bd857d195e4c1c65047f5898e1314695908f1ae51fae30f84dd21b91dc69698ca68a9315242a68a208dcb141c01c83068c874d846ab463b9a0e17e60be8ca488f7131c37e8ae6880729d42338a78874f00dca3b42ed8276119c31f884082c7112c1d2844d074e) (ReplayFast.packedGroup 6 0x13fa38ace4b0fb60d4472487151d6e3baa455c4f3036122a64548ec906963b3a454c35106863b5a3e4c3d50da70f245ee46118272184436987c8914f4654140868d09fd22961e389f6914720aca0b48a18d7a0412329c6530c9e13fa44ec6ab020920fe078848e8ba7430c44e45cf83ba07dc2e985cf1066024223dc70d03ba07dc333847b107d227e2c68104913b0f544fd489b8cce19b40824899a14e11621a2cee71d9a0d1476a4897820a0a0418c8656912b01ec9a4489384d6019a448c6af0d760412447c0770165223681d8fdd085e39521a4d4970691222e5ff8a62911301f463d4885813e1c3c3b286c8824714fc09148818e1a1b2243fc01d104121f6092811290f32b1c2338ac090e704240334871816e032a32ec65d174d21b6214847490cf147c2dd4865841213fa42fc81902bd216635983ce9073027c41c484d80824e62424c1852319210e2838d18907b483426ac07709a920e63da827e906b0f9c04d48298a3a16ea412c81f00cd1dc634a869b1ead077e3b881de901b148421c9564901317d436347f587ce00b23f7c81f022506a610181a900591fb675690511f311f96078848c8fc720ac24447d78db21ba42f447d38f4613fa3e7c1d704d6076a3b8c22718bd1da6289803721011d9e07089c48e7f089c7f147298632083a37fc6ff0e5237bc0dc8f328e5306ec0e38db480d701ac07e8031011e1ca4002473d84ee06ca07ac68301e90efe16b83bf02091cd67528e3704363cf2395c0bb01fa00c443c873101a11c9e858917f211d038623880e08e3708841118e3e8e2b3924113821b1f691bfe6cd8ed903823a4a237c46f1652119c59246f585fa00b2379c0ef01d600b2377cdc107023d6a375d42b1f851b76a328f7906f63d8a33ec2d900cd07f60fe88091c15006628f80188cf30994858466580a2019a325c125218a41342e683b88c87030c305866a8c3f10dca38461d8a2a4182302c03f0a4252c21b5c43306d643bc01045f9816244422d0c227280d15560f494388a5b03bc0334001800219e20c7c001031d1496000934c89bb000442144d5800250b2268c00129a5132600093e6898f0004ab844c5800255ea25ec00126ed11ee000951a84eb000413a44778002533a213c00126590fa60008ae887cf00049c143e3800253421e7c001298d0da6000943682f300040bc435f800245c219bc00128d50c86000864a863b00049a0431b80024dea18cc0010c090c06000922085fb000491442f38002444a12dc001213d0866000880c83e7000488a4199800241da0c4c00121a5057e00086fe825f0004332412d800241f208ec0012155041600086f480cf0004097404795da2b9a022c13305361cf412d400988da4cc2003d22708ed000e2768603048251048c6400198f2000c0828045083a001c9838d690fa60bf4000931d19ba313463540018006011420e803903e6001c17e83010f221f643e98d69260e0f842648001167a0bfc650883d196a31240cc81dd0085001e00180090992000459e80471ad6356c1bd80071b05011e02280bb000610740f98039020a0474680804707220dec6b39333043203dc6789232808f04140018039008a02ec20e81f3260a0c02003c003008a107401c81f306021e443d8879d0e3a112c1d2800702bd01160048d0d023a34049aa8cf8800f137426d8006801300249ab804519c9001e17980070645011600181f304390026001851103e6190a000c189000600e46838319268e1e543f08001260e35a43e9800902fa000c2838ca11892011465a400980021f4c6b4835f000600e46838319268e1e543f0850700ce00246c48c6f0e4e01162ee87348013341c39f80670a4a00043e98d69260e000c01c8319268e1e543f08507031204b4004854b0cb635fc66c873518c900260008d69000600e46838319268e1e4c38f850709aa07cc0828551079e17742f987f4800333d40008d07031217e462180030072341c18c93470f2e1f9c3c8879d0e3a141c26a81f3020a1494033873f074a32dc1918771000e002402380451a1e187c1b483e310b1000600180391a0e0c649a3879b0e721e4438e84d5031207cc082817d0a4a1cfc1d2800106450c66001837b19ea0bf60018393072235a43e98c6a8433000c1bd8391098a132465a8d65195d06260c48ca483e7000c26384c903e5062600184c7099206240f9c33f06820d346af8d568313041400187150ea21e6428a803921be554497c818918d60dec3e98d6683131324262811d1a023594082800323224be4205843306f644046b5412d8006106c28381f30f361e5c39c87e7000610cc01c82ff020a047468084c507c241e4a3784430979010e02681892311000e67e86dd00861bac00192650ce6341c2649289025a196c0b1c9fd181a0f244f9412d823a3404001803f025a453421a83370086058c6ad4201807e147c966412d825a000c93286dd00861bac33986ef0bc6341c26482010bba362432d921a840304b400192650dba010c37586730dde178c6838337099230dc32d8d5b1b1230d46b5931b24ba058e2258d76825b000c9328d0709aa1bbc36e85e3066e010c08e84c5099229f46c18d571ade35fc17885f10bba30d46b093070fa60dc466c8c650af2070409640038006352a096d2d10fba3152001c4c70992000c19f8d5f068e3502007c4ed09ca)) (q (ReplayFast.packedGroup 6 0x3aa40e18f5297a300d46ca4bcd95b20f7c4cc4bc182da1eea5dfca6f0a9629c25ddca7b08f23d647ad8efb00da3c8a5dbcefb02fa3a725dac36b1d312ebe09881b714592eb627094ee82df05bc27f4ba389e654ca5d0cf370a8208c25cfcea51b92070c7a74b95990606da4a2c40b12892e2e71d8ea904363d021c3cf651ef60e1c6e84b898a0e4cdc1824b3b8cce131c4194a27935e0f2459d4019802e00621dfc713077d06a60a381a88977107425d400d869600324a1c09f0e65241e4a18a2688d3241c23449718db225c24a1c29912852dde0e5906482f3079c0bc436b80720daa001c60b000521de287887690ab12cc42a4837a49e20da3d1c4e30f450b4e27982d28e87005c3a149298c1224a25b0c03b24652d7e1ab91468d0f0d64a7f40ed8d0e03b25aec47d086a138c1bb802309ca101a5acc5ab0b4a005c27f41f382b207ca196c32d295d2d5e2c29380968f107c94a400d8a0a0032598c0eb297d2c96ab6937c859f071c1674b098182537257ec13b19c10cde2c083368fef05243fb4afb876e3cda57bce071c4e06e46c548439f123a947ae88431e051b4e36989d295db26ac1e48b2c874f14a41d34ae98b5a005c40387890a852b9e7b38f251ee601b47814ae39b920e047b9490992123d3a56bce9d1ec6071c6e04ad59c0e38f40e38d8a958f2cdc2338b3095833a9423c8f5c9567310480083931c0129fe016886581d6219253ecc05079227aa53dce9f1d423a140368e8c94ef38bc74e821b1e7529d67ae8e371d4a16847c64a6d8886111c25984088ef73d9474e82271c5d1d7e7c58f5d1e4a1d7c6e4475b9eca3cec74e877b1c5d065e3ad819690c7004c43149738c0225ca52fc82b0259294e2e08b7117b5237646e85729487075c51a81b2946f28dc8b98dce946f0e641c98f62946b075c13281da945f2fa41548a58944b13dc1624a21856a42c427e4a1987c6116a500c2b50365219604f886504fd27f605f806693f7008c077935893d312b45fc49cd88ba1bb423b49bf970a2fdc5e68bf9274e2eca306c82b0c1926de1a88f40933f18bc3c44865834a219413e44d389a62dba3e3c6f10f8d097612e9554930f03e469d8c9505ae54da06dc47101b525fe5b0815b176d25f603d81b292f700a4aa34233a44a08ca235c2d504a904f6600846b08e204f24bcca3916f60a8c5c749779fe2075a119c233094a129c53947db8fb604124abcb0d12ae2bfa4a7cb1515f911a64a78469163908ae14e822a92eb206498a46cd8e1e1b324b9c5ff018925c60a286e10ca606624b7c819119e1a9c082492984d208321a0c9291ece0d047ae496d8cca05d24b5ce0702fa386a4b4ce9b263a3d1a4b3c269084d25961fc84b892c711fc25c496182b62bea4afc5672839257614b8b1092b70f3c942494b929611ac2368b2892b30a249874957854628924aac6e30d99253e14e829b145d25364a6894f08be2d1a4a6c94d16890b1e40f82c692a705640b981f3997207ca4a8c2ef1611253e236894d88ce2cfa4a5cb2308e22d124a4c83324e9217e42f91388f573c847a38ef91e921eac7a5472b88321caa4a3c907146e0a845214293852628da4a2c4051c4518c628e863092870a1c14f8a3492830b640168067017e090249fc02d18f603b249ec70106b924ee07894f692733c147938f751ebe1eac7b448ff8a3a059c47f889a8f0329dc3c0491f9596247c5ae493797e2119c5fb447788ee47fc27f4935888612e2400c5cb29251f1e400802d05fa1f1a498cdd11d5a06e4796492fa9223652496c2d700cd24ae6e08e9d03723c8a494c34d068e3d62493c70f0bc61b8ca404925892a29fa421c03b0a52210a490c1bb038e36ea421c17d10850b1e37982c686f301f407883788f570dec036c57f00da0e943d59352923f056c5d941ad8b1e06b248ec5210621246e03d802c8383368c0e08e969233313c68481c7194507265fb861317f106fe0df81c8922f40d47b1491580f606c40d780eb0b962082489d4212a41244614f82ab05262f2a487c4b7088d243638786c8921738b41138f5692133e2c0e28ea4920f0a6415282a714bd06de90a81b7038606f474649059f120d3c7ae48fb836a4a5c47d49038b4a16ac2fa88ba9203201474d8dbf038e3d5247fc6af0b0616ea47ec70f0b56208a47dcccb242e313a377c6ef07260dec6e248f98a0e140c7b148f78072381a47ac3531ec123ce5f88bf9170a2f641768bf691e3143ca3f48ef8ab615ac2ef8517002e13fc303858520bd23b616d805f093a019a475c5170b7523a601e806491cf01ec9cf48e5834e0994471c653048123861f8845890a70cbcaa3924c8d1b506c25f46898d1a1a2442948df9162047411d828091bb44d491c48db8a22145499f8ef291b314641e7863291af01d41dd48d5879e0f8c22148d381f20bf2456c53523fd047616b8105023a22b2468c6890501224e44984bc919f206433948cd85fa102237ec58f0df9232e258906691931a3c9db48c78e1e1792462c8190709230e28e92e50b691bf613681ac88471b5c21140478dfa011a460c66502e122fe11d810491431ac44504179a57a4f842758178917b169438785ab0d5e22ee329810491730b6c0f886d100a222d243fc01b10fd22de0f38240916b07cc0bb48b3818a00b2458c583115b1a2427f487f802221fa3edd1bb0ca2) (q (ReplayFast.packedGroup 6 0x2cec9004a4ba4a62f3c5258a64979f0aa41478bce8b830b5416b825c89a73b0c75f865b1d8d0976269927d0b820972269c5c109a649f2609d0a7087d2f0e1e3861324351efe05587be96fb2df452b828f17852fa69a2904517e92f561dc80ab1f892f1668b8ffc911b0be44464b8da2923592076c0ed04150086010851122a50f5e5c689bb07ae2e121b2c3ff0a261424806425f84be0d92216cbc517d20a145ea425f84be304c2168d189827097c60990029887092c3868d2b188534bea6f907504a91f6e22d86d90fb50d96ac383652012103c8134d2b8dc61b9c34284d08fb71b8437487da910f0ffc4434d278a3a16a43e08cd8804f0cdc0134d238886429c34f4d1f8dc21ba437687da9a371614a7b4d19882e3fd268bd1cd1b420e747724d1389ba13fa5cbcd13172d34561ea8a049a270f4c928468b972e303434f90a71c4519ce1ae84c70ce61474196868b290a22ba0b9c109099103d60b981f30d0a056465c817302e223040f9801b003a03d2248c82b0921343600d93489a130f6c4cc4335866a0cec00d80af1f8a417a683c563212934063c485e899fb007405989fc837b06f44a74cf9a0be2334057833a99c309cc67046959eae3d5434a8f5091af01bc46b419383261fea4bccb2112f133d62be8d2699e701e41bb4cf180f2019a676c3f526e1064e844819299d31b148c14ce58c4e18bc27f4a1987ce0262299c8ad09fe14cc50c4a958a1e424c0ab4a05952a28124eac5cb17810ea61d48f8a8da727543694bfb919212fa5a4c9df07922fea54ac46d08be2832528c9c508da18ea14bca51052d15362a68b48951f2a3c54a4bc98a3e2f22044cce50112021c4c54ce594d2020c4f54ce18b1e1a42643c1f312d92f364fe820e88ef1f6c23b86e927f22b22556cc8717990bbe1778aac8c7718ec4e24beb863613fa5c0c6c10b75265e565862187aa265a08ec6530239186e221844708aa2e0226bc62109ae186a57dcafb223d2f6e05b8474979310ec1864815902a41d482c845884ff02fc13f4af593fa084252ed3b115e928be1d986e9048123363e883b2888b12fc4668444924b129c2528924852f29745e4829717d500ae0158a2f16fd2c865908bdb0552295217cd03b05f2035e21280d6911b22347e04ca7a47a329a61ccf1b1d9a05f47ff4b8f97f22f641518a6096e34cc45ec4b21853a0a6c53249ff96e22c845c749d587aa0ef44ea45e38bc643d449143c798720f1c1ef89fe99bb1c7499743a78cb60e9a345c68b0a7225ba34fc69f03f926761ea899c99b71edc2624a5d94a2297266cc6b30d4e22ea2eac5d5178d335e38c84c699a7042c0334481888e12042214cd19c4e381c0dd8e3c914f03ac4534ccf8bba3e42664c5dd1c790dae63b8d0b06d6338a0c8c2210321331e08380668c33186479b4cc388964292658ccb108813306270915e884f08448c78426987328541e48c3898fb31f470348a98b8e150a1a2c8a9068932fe979827103a532f6632883296532a34594854b164d32ee28e84c70d4e16d2573c1d715ce076a65bc2bb03b532d68bf90b0990b38c46428f6e9967110c223938108fa4c62658c2d91af2019c07184be925b296c30080bf125a0832657c2271d4932b64e28cad154e152c5c64cad8a9e52a2240c48108110e1e1c3865b276516262c48376994b08846524cab98be05a67428e9f009205a2166ce9f1d46335c74c41698a5205a2122c2cd1b8209147af4ca99d1e09944804ca7a6e20b12652c21b1e71328641e81b6993f3a6cab78f46920b10a42078e3491eb23d44824c9daa9e111a44fc62b288516262c4889e992b26441ef8ab0986f30dca474c9395ca0f7c4ce4c91840e0902647c03f2a5930de23e8e2297af30dc5eb4c8da5ca510a645d0c313e20f246054c8787aa0f4c4d04c85844e3a7a640cea1044e38ca63ec2251d5931e686193bc98bb1a842848c5c98ab31547544c75aa2e510a639c17d1e1531c6355826286430c8445a4ae7833a0b121c6c38d1ded2b8e5718ae682bf057c448809e91eb0d3447a490b92163a6a155c2ab053e2e0a637c3b324323fc2636c44718d71a342214c69946a0842632c58f0b16226a630ce0329312d0e5a189ae93070f7c1e3898313a9317e0be8e1b04363bda62dcea5278a3d7262cc22724f5315671d82271f2d2e5e5cb83df13792cee3368b3a8eb7436c3ad885d83be2172629c447181911de8bd8476989b314c6268dce98a70e641bf8dc4989b0e047bc4c33807630ca624c4ab14c9311661a802698871c3436548bb85b222ea345c4a110750dce491837506e61a2c44d4c419b4a486261ec923090604120d5c1ab1d1d084e13892f5042505be0d0816e986f00ec5e84c3589d6138c2b84c33806600dc6c64c2f81ce25f23adc75b263a0c1c75692e71d31303e1a98c0e9663027c03f8b31220d309e7f98eaa984b48b456a842b0fd9308e2778b3498431c4482c835c96870f7c5a14c1ba1224cba60acdc916963dca2a9c4ed0aa5304e20a9022981f0d1c7b54c0d93d60f7c60a4b31966200b24b7c70d12dd302636a8e06980b386c2098f009803549c2e1842b1f252ffe6658cef00da33ca5f3c8fb112206da5f2cf051f1e05f47534b998a522e625dbc33729312a065db8f608a931524540854f143d2f863e883b897bb1edc0fa4bd79b8200c47174bd39b9a) (ReplayFast.packedGroup 6 0x57c28f82290b662d6c2c381d30082026403788529a2b04e49f24b2593fa082a0c6c18d16491cfe39f872327ee384a640d1790be9310e3938440980304ac378905e97c3395c76082271fc92b8e19485d1076529fe16c823b098d1cfe72a873f1d7d0f5e1d583d68beb057c94c815f14fe147c1ab85f494ff057c00b838b0b521c3428f9265119d28be02680cc8e5736fc7168f4b1ea21cac7a645c39802170c7c684311f0d0e2e68a801702be147c1c581d1039a4a641ad8b5f00b20cfc12a8a7f04524bbc5d18be1119a05d45178ae294ff057c28f803f228a4a6468a8b5f0716005c2d48d5b056a1b1422090b1178e29fc90c85d2945f20bc90d4941804603141fa8376905f310c32d8c808b63049449d83b48717057c28f803f228a4a6402c8d1516be0d6c69c801704aa270c1c581d3105e28641f3852b103e00b495d84c9145e081c466438b9a2a057c94c835b0a3e00fc8a289c304aa016469c8017039e161c26a85b3178e194c4a0802d024a030c103838b0b61354e50c81d29a73345412a82391a6f1a7c5cb4d158402057a66dc3b71e6e34da66bd3ab02213336209842b1fb52f8628f85b30b0e2d6c16c81f1047a2f82657ce1b044e3a12640cf2d1e163dbc7bd8be91ba1314e858844098873ddc7838f291b9a3dac5f4c38100d92f8666b85b28717336c220406b871601aa5ddd27f02bd21b673c902d083e407a3d7c7af1b991a2e0f38170820304046e646459ea6196c7ab42758dde2eea0afc2750316057c16a9179004d057e00b82750a2e062c0af866f0c8a09547018cd922c1057e13a818b0a2e51f41a082750316145ca3e815f1d2217d40e886c5088e354a0afc2750316057c28b947d0beb005c5d1929d119a174a0afc275031621b4125866902be003c29883d70d3e083462182d70989057e00b851728fa157402c805f10362e5c2e9869f0ef6348c90c868b0bea0dec1c987f701f227f40af83af19023dea436c2750316333413a818b0a2e005c87b8e03178e0954329857500be01642a9940b28fa174c90c8be1119a049409580ab0f7e13142d880c31ab1023e5eb949b150224bc34e83030f361cb4946808f1c4e002c4364bc79a7209524e1c2d924cd19ae33584ed16990ffe5708c9e874f3a441b28a750b420e9c8e689c284eb09d4821436586ca0ffc76985051d9d2f0e5e18c788deb005c26a888f0de929fe0c294928b8321745cb4267839a099c162426f825617041378ce693872184703471987a60f5450a45398f7e0ee2248ce4f044e3f1a13ac27506b91116748849087570f641ed89c2865f0b5c105427597d209d419385d284eb017c13a80170a721604378804f065e17545e383ab0762019c40f80f1088912466298a74888b16043788ba3288612fc222948b01223a4438c8fd6891703c42484275865e09d41258a7f09151b7e65c8d0502fa328a245c6df04c63a445d18b970ba621748538bcd08860eb4a7e8c0d0972122a13ac27517d323d45f44275865e323419f832f036a3a4453a8c5304ea090c68c87198ba630341938d1484eb018c0da833f1d2229d462990c9065e095411d81b5067e018c7488a7518a6017c00b871914262e5c55685d304ea31542a583270cfa307468a849f0f7d314e42e8c53138a196c7b291cd1d59314e7b08e3b1f2e08747a04a7f8a3a005c532929d0256214e82f85d2874f3d847b28e9d074e38ba137c2c505ae09ba41dccaf1c6d0cbe9a2832e8fef1efc41683b48beb074c03f83b518de21943df432f97d20cbc1ae45b183a64bcc34287f704f90cbe1978be90942005c41d83290ba50cbe5f4832f03a21b043628d31291e314a197c5b10b52005c2fa8ac90a721bc4374804f00be0cbca1a809910a6207c6aa88ae865f16c42d485f500be074c00b8ac90a721bc4371804f09aa0cbc53f9438865f1ba42ea819f12f60cba2fac0170b5216c46ad85f505aa1bb496c8d0519f6284c2e9865b0652342c672920700c618526adc5a90b620aec35786bb117625c603182548beb005c02785a90b6206d44b8805f0bea073c1f381f10132207c08984c90d7e12dc1938a751d22345460645f580be16c42d48971009e005c2d885f50ba525c600b8185184225c4864932919b21314082948f1da21a7c32e4d59a57624ec83345f583a60ca48f285f500fe417c05587bf10ca4bca645ce07263a38ba137c06704de041202ad15b1916015427093be978b10dc95340d381a60832133c8b104ce081414045d7a5aa31ba029c07700a602ca1d5c3ab0bad01fe04f92d500fe29fa31dc63b178a2e4a6abc6a70d660fa2325c64b022535561d880668bdb17b496a4d539a6230320f7c49d03dd2fa65f483d32081168674291cd1df511e686581f4870f0e1c23c865b1c763aa42d08f609aa30be49dc8f7d082a3d723fbc7f704a9353e1db85d288f33ab423c8f649a97305c2338c109a93024c6a2c0950059350611c8d50842f085c6528e9894cb2e8c9778a6518e908c65d0823127d134fe70d80fb1b5134e632986149a6f0ed41d980af28f534d675693c51ec9322e8ad80550e86528c0f745d38ba6322a699c4b7108934c68ba8397071e37025e7c125021d20be4178bce84cf099c1204d2b9e7238b47a3821d1ead3466a1f90a70885345e24e86d09923116c37687da98f701e463d4bcf8e8607bc648849c94cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231412a85ad01ee07440e681b5067e017c0c691451d2211144ce8239125e2a041c9808e831b037c11482050572005c46282550b260a0c0e681d1056616b42d3805f00b2214424982d9103e019c19f84b30e6632044ea87bf031a266c0b18267047242c4a4d844316be20ba133c6d302c6099c1b0885d07920f545c842678f961b4a114c5af0b510816102815f0a3e08a400b8b5b191a299412886670cda09ba114c20501be17d4174824304a20b540af851f04522e8c97785b3098e195ca8385d2840b005c2d685a7040a01641338713065a208c2f586251e8a543a133c01701be07342d6820500be108ca6d90f119821834162825504ce13dc4008d171091183610280df21e217fc31a9053002e169c02f805908460b5438b8243234a22d42e48f45127a10b40038be513350e1e23389ec840b169c2d680df03a207340da833f002e2314a6d84230c1a0b1412a825709ee016402f802d13aa03bc0c682810cfa08e410287bf00f22ba41ab894514ea266c0b1892f15020e1c4438c550f22196c3ec8f7b21f63cb2306c24301be005c46291a50b9614ec2e385c90b5a1c5c41182ad05aa108ca6d805900be1834397887b000e03c433d883e90f7058c3f1c99b1e3a196c7c7472fa936266a306c4bf0c1a361c49f472b895a12ac4fa467b98f6019a329c66f22c1009e2fa82d5004d16a615d86c10be90ffe4c484a9131d074e2e5947a81bf018c00b83ff01be19ec0e991790d4e16a423d825483a71a9c2d4847b0b5e057c28e8cd90ca6349c90393f503a519ee06f85af07fe14740af867b0c56498233dc06301be16bc0af917907fe16a428e80172abe336433d92070c6e45145e384ed10f519ee06f83ff0b5216bc00b8ce50ba2174a0e9d1dd03a5037e06f83ff002e057c63a880d0452147421d92ef14ca1f8c16a812705ae54e412e80071a75037e03185a707fe147400b867301be18d43a394850e2617aca8785c927f6016419e40df802e0ffc2d3867301be147414b851d2402357402f805914a2250a339c51d0cde45b42f085df0bfa1cac46c40df87fe037c3a385fd0c6a1c4c2d380170a3a19ecab384c300be45142168007130e0f3c2e4867281bf0ffc28e801700be016406f82978e26189441140dfa35e169c28e8017240233046ae8bc704aa17fc2fe905302ea4b6440088bb235a1eec50c825d0046037c7e284bf000e0edc6118ec11cae3e7410d82968e5722ec23542978e56261414b846725010ffe5cd83ff0b5e26c21b0c467139e282450789f906c227b205ac1370e5e02d246acc6b098510b624687e5091201f43c58374878310b41e04853877a0f544fb43ff90a646bc1ff88531736018c46a805f00b2095416c8d5304aa0b642d6801709aa00b452f8b5f1752499400b85ad0b4e0954329842317422ba41038bc697430b6411c8ba0975304940608cb09743019c4a0827d18de310a52fd42708862d5c25f847f150925ee5e0897b02dd235603183ff10a62e6c00b868d039e02540498059103e00b412a811305b21ccc2ac92650bc2177c46a88068e67005c2d685a704aa194c3998b5f086a0314103823915d11cce1ae849f2a062e845e3468d802e017c02c87328c1b12fc346860c94a30254049881f005a25ee1fb80c4885b12a424b8a1087ff30c442991af00c6169c2d68b9b036a005c02f805914a202040e780f904aa194c1f38a19005a03dc40f8113097234b41ff855914bd0ffe19f835d12f62e8474883ff085a0e9a528c05900be250c261948f026234c4534415194a205425cdc017118a09442fa48c58b5a169c462415182a22ea45c984a517352ea625184a91751310e0f3888e883f3f8c7ec841f1ca9301e1e48467180d30c628f805f228926764ce8ad29847045c7ee8ddb1fb23f546b88e5497c710ec9744bdd903e03120a8cba916ea05445bf490385b2240a58acd1f2805084e03d821292cf005c5ee48a78dae259a014c029114d275e4eb8b14979702bc8ea468b80a21a2a48cc4b319d923ee47d891882f304940bc47a3802e1e8a2c5c58b19e1261e16a898690bf14c442f489785ae225a0a2c145104924fe27d893e80030b5c00047a585e21e92481c70f120523960a388e4907b4a5c41e46eb867e1baa54cc4292255035617880d492cf1b8c4b348fd91fa179a3f7c0590fdd24964928d3c914b30c41ef88a4916322c490f432b865614e2524ceb915310a361528907051a29224ebc299051a0a9c5e5427f841e09fc106452d8886127c950929f0f7e14b40164085810a26ba277c4ef1845270e5f189d693632e5c42985b921c2214c0318c61188626c404e89c304aa1a7c11c873f10a6174ca2891e5194225326b3cead1eae070c6e84d63a1c20952621cb9710a616e4351869f0ba6359c28f85b72812320c2c28d6305b208eca2884c51885359e34f8443088e348c24f84b128a21022657ccaf1e15358e107820d017e4422149c90716de0a4c57f4d1ba7a22bd2678c1eb27c1320668d8cf11f8926c64298c81010216e44d88d6181f2356e02f88349363211c8ee80e5096e044a277c4ef07aa26c2640c8530b721a8c08b8bcf021e407424984b706020394108934921c21a7c0db89c5160e002457f485390a632040af85f50486147c2d985870b06487c5d1820d1a6d356680e8d5580be34e602c802c9a3f1b6468f48539902) (ReplayFast.packedGroup 6 0x4b3a27cc951031d13de03389fd04250fde65c8ca319c631dc27c8d0487e73a9479e84f91c6d0fbe290929a84cf3d8c8c88eaa834b03143df416d834a0752001c26f02da504c001870f0886005c2f385e9213615642b085c500864ff45e385a907dd05b62b38c968007000c306825526fa09bc1ac85e68007000c13783f70c1a095422184470bb2005c2f387d7023e18642ac86db07e605b413382cb0586042c259908f00020902133c33f04ce13dc84790b127fa069c696426780be099c4a144f78d3e17d410f8d2a87e7110c20580430482127c169908f216232741f98a6d01390fce65484f71b2e2b1a001c60d04aa110c223826f002e179c3eb811f0ab2158430c86db07e6000c02f8bc1093e030430a897b000244840eb400384de1f5c2f382d90886005c02c805f0086000c1ac82412756127c8588a350a7213221f9c01704de110c30682550c321b6c2f385610fae111c31d91ad02da42c430a81db03aa05bc1f98a51097d18ee13785e705b2110c0ea835904de179c2b08559023e016402f86f500fe560230cc5e70ac209542f4909b00061e22306c26f002e18341f743f78ac2148a1f7c26f0e2e563416a844308160cfc00b85e712be17a483585590ac217149fe878910ba0fbc1fb861912a2016402f86f5005a50d474746199d4a38dc7ae861d1e79183622395190fd2179c2e285c70ac2235427f45a9a15e1fa227bcbd71ee63e2c6948f5c885b1f5c22e4361871e3d8a197c03d14310cb634e8e9d0a123d82155cf6b213a3c1a14bd3ef1d5109d69be889884df018c01042338e260542118c2151c55009642e8024843f0aac4a3420587260e3c63341df9c5a329474d41bd802e00b45ee8096832b0cbc39441679c723cfc10f8f92804b009474e8e2f1a223cea012d191040a3ab2010c0250042159c0138017067e0d642dc881b0a2e099c859940919061bbc0ca81888043009432c801700421474336866702ce1a9c250835d037a32e46758cfb01f2341463b86df072600c45cc41bd898e344a0b3c02500421474013801726ca18e40ef82d505ae4a5c0b38ccb19ce06f407c41dfa5e22cea010c025004e0cfc00b824b03be1a4c250911b0c8e19245ac9119115e008402c805f0a5a17020efc025004e0244a4e85b8831f4cc457f408f973a0f244e04025831e023c35f86c1004a0cb20c7c025004e3184012808f04620d7402f8059004e0cfc748818f03be0c9c45241df8d2600848c685d503bd0086748865d1686324c3bd8c5510ba526c0a584051c0e3ab475180390cb617c40104231852e111a0efd25b04622d340918afb112213545ab8b30831f009c5d6408f8452009600b80250a3a023c37485c90b8e177c3c485ff08b622ba047c025004e005c07786c1011d03be28e93650c650096013833f002e00942d285ab01de1ba42e485cb0b8e177c4008789107a436c1338e91115e414c51381631336116c9ff81b7029e24ac57b892f214e1b143f181df01fa2182077c027004a1694387833f002e17ac04785590eca0d64362805900be099c5ac890322322144223825505aa0ac40c79363085a32043c08938811f1c3c2f585591206358a014c70f02a100960148027002e017c0778059058e4bc41618255004a145c2f085df0b51009601480ef004e0b2c161830104aa536c012883d04ca22da012c017004e4bc4077802905861ed4165830101ee0954133805f00b20cfc9c284f7047200b43df823300f2058c4cd8c550dde526c047865b004908ce013833f21b63a4413783a706b223ac2c282748053009c16a8d5b01de090c01441519e8a17aa014cc2100be016438b82d5004e0cfc9b2802901ee0abc106823306b23a442f585c905a20542119c02726ca083419f835d0a2e177c4758c890b0a0ecc748815182a224ac57b90db10ba21820a8c85d160900a6013936525e2005c16487b50052429ca198d1904ca2f3426190d113f648f40598fc50b92541c44b4029a5e20b243da93650052158482d835d29b60b447a2845b0502186c9e64029991200a44fd802c81df009c8d7825505b2356c02f8059004e250c8d7825505b2164c00b92f126ca0d8411c8151005a084426a80ee82a3557424f8203128a130c015823317c205421b0d2f1002e1a7c2fa81b70b0e135448a8361269117d658183d5134d16ce4a68a7481df03bc41c45a99912237a1b0c7b504f90cb601386a30a3a009c00b8bad04ce320ca788d25022e2eba14bc6c5136109be57b88611255099e0408d608453009c2dc4205a3222ed4703419597fe32e20c6cbfb0589009e0318026823b456c2e9402781be08a40c680270572047432985f4823b037c01382b9031a145c11481d1002e169c2ac85670bc2177c339880704aa0b6445d83e31056005c1ad805900be24d44284027831a037c114811d0ca6009a08ec18d01be08a400b85a70ce6005c0c68559100e177c2f085a70a2e037c11481d10ace15640da833f002e0654261811d05aa063c18c87db06b6388c119885d0c750476162811d04a906561ad8c6c831b037c11481d1002e081415c818d02be17d463a843b14ca049c088418d831a169c2d680df0452081415c81d1002e536c13394850c6a559c389845b0bd6543c2e4819484cf0a5c8788d5d04aa41542ff8bc705b2016402f8c810c3224f4428418d81be08a410282b9002e)) (q (ReplayFast.packedGroup 6 0x2e5a2b4c0e7021e092c107816501ce54e4129824b041e23ac13780230602075416b8273033a226c46d83b106b9157e07382d7002e1c3415b8c030d0a470c250810f00ee083c01e807302ca1b248e3889b102e236a1f1c3e3154d156e75d92188aaf0ecc2c583b48a672d440ad8b6a88d716142af43fd806605f462e43e395520f444c841958db208ec0ca434da326200a144c70527590a165be8289149a0a1451d428985120a6c5b94335807a20d2171d3971f850b6e4ef83d517dd097e0c580da840b5604303411597aa359206dc0db06b609ba06dc0db0bc2177c28b8017040a169c09686e1022a14d4403882b07c6116c19a411584be036c10285a7025a16bc0da92650bc2177c28b8017022a0b6c0e8860707720ecc03c8c810a66120c4158d310aae330449b8a7485b71784175411584be036c10285a7025a16bc93285e10bbe145c00b82db022a181c1d994e72576120c299868f1056155c4ff8f4f1e8e3d441c78936822b499410280db0b4e04b412f82db0b5e181c06d85e10bbe145c00b83b9076601e4640853309061a3c4158d31022a294c2ab89371e9d0b6e2d385af036a036c2f085df0a2e005c0e8860707720ecc03c8c810a66120c4158d310aae2fe45ec8bf117ee24dc1768ac084bf036c10285a724ca17842ef8517002e0d042998686840b145c10285bb01b604b435682e30d0a177c9b1801710be14d433f86e10d06216493285e10b76005c475886310d627342c48d2517ce111c12f8b2e840b036c2f085df0a2e005c27584f30b0a131ca6a864919f2181a096c5e10a2e005c096831b0b2a15ca06dc0db0ace081416c846a81b7081467d86ed0bbe036c2ab83fd0d0e116c9cb8c0105b60d345af8cea85b7161465c82d905b6132c67f94cd19d64acc48f8393189d0ff609583b90c0d036e10285e119f632e416c82db0bbe44e4abc88ad19de2b341a380da840b33ec095856b0ad2081494b8ccb11de29741fe8ca3037203e21feccfb14ba4d7c47d42058b5e005c2ad88070ad215ac67d82d702560b6437685df0c0e0ee46008a5119d60d34343804f08b6414c1fe83f9105a12e410289be94bb11bc829894a94a314d428b8311230e0044829833a9187109407f8004846b147411a940f1136230a2d1c35922610e6e1cd85a2945b0134474492784ae49a2485c429032241c400247ef807a421c1af471b92161c6c63e456f8fde009c2b747ef857e027c493852118a2025495187ef20d9249e15f892703b528ae3f188c6924f0afc90880df124e1f8c8ce90b51456138c85c85d310af0d5c1d940df8316037a2b7ca2d230d037e51182bf0ade037c821456f90ae19bc15f8a2324ca297442b8a870a32027c7018575281615bc5288535057e192c57185d2950f020407c4857857e288c52e80950d9e042442b8575216a380c85c87e306b229961d985d281b31b6406c48579102215c373835e90af027c42b4a5f804e076a52eca2318a22956013904294a31ad435483cf17d528b69af8d32945702548a24a29823e24320aacf631c5e3a742878154944f0f6c4f54127824e03e4040810e944716bc15f827b0de2172c49085c903b6042404988db00cd2826475821093fb005c00a801d02ca21424fcc9f702ca08424fbccd7022d202627584e323a620224d8d1eb13610096a478024939f00f41af49b191ce044249ac935060d267642e915b160e27045a88ba5174e08bc5ba49879d62162c08249818e2e45724bfc80b04c502160428b2e92f706dc098894684bf102c886825e810f2c045c280871375216638785190d4e16942ef885917d52586853923d23f52576a87830c92af1b3c75894b68ee30c043b8495595ea4eec1084947945a0f544c049458b0a54c2383c70715e524fe0af85b891073a3c6548883041524f657c8961150d215e40d8880866f0cdc42b4939806a477c8d9493598662f4248ac9152065248636d8954922b24549f19000922b0e741cd8e00920f32041d9469b820a08ec26845a38d36168a481d3e120bd23c65fa89db07962fb2475c015003a019246fc5af02bd236e02580b291b30cc422e48d5824a06921f9cf0307e63e22462c665024522ae52e8a8e913b473475448998db23b7a44bc2b903b5221e4438897163d12462488ebc912f0f4c5934887879a221a44ac51f02bd221e1ec8b3490f70c0425e483f8eca019a245c59d185a1664614428f891612e2146c907051a0a3c149477195ea090234cc6990ee23e6240ccf910d2e3e4a32bc31919c20412301c95d163915c622a853d0c06195a262c575186a15c428b8531188a2064262482f8aa64a123f1c6db0dc61b2203dc07b18ca06c23edc901112a06da39ec4dd0675163e63192390679050e03d81430b1e1cf22b8c4f109d215c23e5c8db219d1ed635b889c8f031664511437580fa0dd23b2c07b04e222ac57a446988d239923b0c27116491cce110926e88d30894807421f88d2087a394c72914560a6c58b472f9c5a3a6c7a3861d1e711ca614c82a514a91bd61cd8760843f087c4ab46df8a7e4632306c6ff1b720d0c33040db81b625fa2a6c60d16524fcc2a6428f96220a3c514467b82be075a339c4f32851194e37086d719750a3614682928c8f357c9cb865108b518ee4788eab0a063aa230cca351aea290a306ca9727e62a320e0cdf7038224846fb45a986fe) (ReplayFast.packedGroup 6 0xe064ed82bd14c202741268b85163e564456543338a3e335206ec5e7004e251a014c0290ba22b8c82f80dd208504f601e825300c900a62e883b3066214f429a854115c630041db84eb09c20e8c01486c9027a0cd4747846f29360cca09ec335027a05ec199846f17ce16ea199c14f1b923e247b98ea51e4a00cc1c092cf0f524d2a09ecb5f0dde23d449b814f2936316a014cae30ba20ecc198905f01560ccc29a8541076e13b427584e1027a00a429685e714860f5c319885c8a5b14b42ec929911ea1bbc49b88428a5b13b4270815f019a0934319838a805314d427584e1005213c494d815e89e3076c50081d6827b17441d98331066614d427684e1027a18cc0148694827b2b8c2e883b3066600f4032824709e20cc40da853509c204f483688f50a5a111209ed2b9027a23d453a46958ba21a541d946c98ba213ac42789028d33539c8e746958652410a2edc8a5094a0f1a181c28b10d9002e01883030f361ce400589388aa300c42ed80fb0017002c06543a587aa282a18fc5dd074a2d9c18f87de8a4f147c34a846a863f149c3cf871f063e119c2a842cf8a1217741cc9063059d1a56013929a81db112c5fe40d3a14e034c8cc80ec8d1312a4624467180c61c3c12f864d8bd617f62e486068bc3058c2dac3bd0ad3053c14b865b1261159608b897a8abf097c2f5455d8c9a228a255c9ab07b62c7a050c9470956028225ac3db28b911fe0928110885f045c4a3441b8d2a1a6440c44159ea23cfc12c8f2681af105406b8f5c882b10542108f7c85d7116c69786d905d51006685841b19ed0ff612f85e887ef3a9c6e581c71f210dae37186d70ab21792143c0b901fe10bc068c03901a243bc18341bb8a3a21646ab41a584ea10120aac005229e497a010c155037606d4010833f0cb2069465c8ca3189e0ff468241a5802e017c02c881f02aa214403181bb050e0afc013802f04964a441288021066e069444d897703d6075a0d2c0170bfa187c1b594852a2e1a4423f8d2f034a22ba1b5c5fd0c3e005c21b84b31a5e069487688ae866f005c02f805919a62142169c21b1b790a567c484131f0105560dd8287057e009c0da802f04964a440108063067e03dc00b8081012602540868059005a02dc9c8880d11a6174c058925902aa0a54150c2a1085e10a47c342a19c6e108471c429581ee055480584751c76381c71c8e3d239a317c37a415594ee2a040aa4287837600bc1259291002e449c03882812546025402c8127005a21cc9c885d3086e009c33390e901621004a2a889a8503005c6ac41bb805e092c948866704a2008419f81bb08164c54161807108761cbc059c9d701660a1a0ddc251005e092c948833f0376413c14081df0e5e2c1ca9c8521207a1f6a140c251004200bc125929103760fdc1618c711136005c40b88a48377018c128802f04964a440108017172e2e2c39a8295058631c436186c1094218a40dd82811c0d06ee0dd821b084a3cfa0ddc66d18ee38ac71e889b0f6e254ca108c5f1c4e06ec54481fb15150a56948829503be08844eb8215094208347154071802e044c08b807101c600f469c428797062c341438b78852b381c7528c09085210942ff8e9d1d4e54e440684b501c6101a140c4251d4d02ce349894f052a0a845b740218cde00841ad8359002e017c02c881f04960cfc01780f700ce1bc467583b906d63a4410682d3114900861258063005e049409582f329c619bc33880210ba63a440958b9710ba134410682d3075e157a017c0170cb20b5c073824b04120a04180818b05e6538c3348671016600bc19f85650d12157402f802103120cdc24e802d0f7e13548c789fa866f03dc1df8e91066d0efe1598864866f02dc3e580170b1646542da87d1149100be07382d705e6538c475835f10c6003c61a802f007a083c0879577180601dc19b8e8f1d2221743ad8b072702365a059c0170ace0efc2e485cb10c602ca2afc6dd18190a06337820984120a042e084e781225272140c5690412092c180855f01ce0b5c00b86670cda1784087811100ee0a0446887b30c3e139c364883325e21de2364c85b0ef1187e21d8f9e80ef01dc4c344e785ae092c180855f0ad208d4128825301ce178408782830222183c10482811d1e187c43186750926120c273461f81ce082414086e30cea09442b4825305ae092c180855f046a178474788c90222124c08782830cce183c179861f00f2139e6cb8b3909ce2c6230fc05f002e00b49c8861f200e43a40f880b28bc315a416b83348bab0eb41ae45b5922e11d466845698412092c180855f01ce005c1599577224e204c04a811304fa544c46d8263097210dc0d2420984960c042af80e705ae0bcc1288253002e15a427984e50412180446787130b6a0accabb91271a8916d627282f309e6005c2da85d5007e00b43df83e7110629222eac60109e613b48538d2f05e60b4c71185d500be00f419d88831f862c8a2eac0170f7e22922b4c56904d20994129824b041e23ac01190a70ba90ef657683d5077a26b22eac25104a634bc18080e705ae0bcc12580170bc219b444d831d0baa236c347c3b10d1e1f422eac5d50e861a3e290835c8bc30acc12583010abe094c048949d0bc24964324c0b10ba517862f0810d0b723a3c27745e18882170c6498595a93616262658be48ad315a4048871b293a))) (q (q (ReplayFast.packedGroup 6 0x3e431c433d81a200f40e59087130e019a0b4c0870f6a24bc3f5803123ca05eca4d816901ea14dc11684031716317c6138e990a0602e419e8be501fa11d40658e9d0e6200fc03285210f620c0c166433d8fd602e4742822d293654ec36193ed086e2a046608ea3101e21d42fb87911d3e1ec402795450679100e07a8c78845b1faca4d840b084a4fb45f2416981a2021c3da892f0fd600c40ee817b2936005c12a8615045a318c91c86d90dd2193c29684790bca05a441b805f007e2a041968429060a1e443aa8403271e2e2c44e440382f632ac656416982f6021c3da86150dd221fc12a8c63247211e4327822d125e1fac01881dd293602dc20188e50a0214845408429060a44ac3c88b8b18be1d540b44403816e005449787eb2936005c3ef86c317ca214407e84250582100c3d18ce48f6b03443008265041a2bd4108824b048608ec0f580b70f6a1f7e3f58633058a18d4280852101ee102c23a8a80810f05eca4d87df11d6021c0ca867904ca082c22d824b1d761d9c62a8caf02fa3ab474f8ea30cb64d3a043c7df125e479442e80870fea07343fb47f582f626ec3f5919b16020b449b180cd010618ec5408e9110c1021e0ce80868fbf47940bd87df033a099416887db8fb617ac273881c8fbf03448f284d50fbe0b449b181b11d6213cc3fa87f78bce1f6a3fac0d10d361b6417492c9058622844fb47eb92d638ea3efc02723ca1f1a3edc85d18f11f1e2f385d28f87080c10482548f3f034441a4729816e1bb62cb8a188b4303446ad459781ee11d22abc0f504a914461ce80fd001513a690c884f0aad10c60ea8f2f27b10aa61ab826e853f1ca45808b7b053e28e2151c0d10b410a7614e82a916d20a8c5b642a985520a6c5d8429d948a28cc14e8a46883316bc51540898a9e0a22042c089010a251a1a6ca071406165c4f54279833a09e4092834c85b303440208a1885af2d4c4c18a8285ab54fc84b81da8257143c2848f94824f3aac750837f14f503e606885230c5a18a462382f309ca130c017820d09d2258c9c880f9007a1fd207cc0d105e600bc2918629021e0b0c07c80a70ba503e644781d681c3009c94c40d198ee328c07c8d0b258a338c10d80d10a420b6437682d5024e196467d82550606018c22d80e0824f31dc65180f91a164b14671821b024e19bc4e2412798ee328c07c8d0b258a338c10d803719723414a3c835319f503e667d80f9194631dc1138037197205f43e1874f02561f9c67b92c12542338a07ccd0524ca034607c80d119ce0b5c16a81270509100602b805d0059034606880f981f20e4c67540d181f2020463b80d119c6106467540d199d60b5c16a92a1258a33dc2008d0b0176144483f87970fce10c4068926b28dd10c61138ca28833328c47d821b0f3e4c72181c43927e10a2e181828b0862106481147b382664c420cbca7914b228744c58a630a9e1c1409b81968a171a5c28587ea863f140c18f47a99f9e196c7e8479f96aa33aa0cbc19703051db638b83fc85e3097ca4e4065809e0d5c032412985e204a23b1cbcf10f504863b1876d0241090695882408ed721fc03247378c024d0a328cb5d29e517ce04c953f013915ae05c85f3255913ee1bf8f7681db0d0c076412b8ea200dc113873680ef04ac03b432b8dda231200fc01f065505be27d816e81b715ac06d41958dd20652109c65111b102fe05f82128dcf1b9c453475b8b5a225239ac13b1a291bd63e88cf88de300f43fb455d97ce3a3a195c0110655085e141821682df13b42ae4147828e05ba377c62b296d0ff61fe85ea8c232e1c1e489ba8b8b26ec1ea8b848b4313540d7442d8ef2005c38786c70c4e209a07ac0f5085a179a2a0c467156e2bbc9d38abc885b10b4a8c854105aa0cba2a0c0f50e2e17a42e2909b085a0b540eb84d505f510b607a824d0e2e46bc16a842d0a8217a43f782d11d1d150693285a10ac21bc407a82510e2e0b5400b85e920d61e242a080031aba17fc02f8059087e1bbc0b986f48a83150407a871720d61bc412886351d22023a2d0c0f52b1910b607a958d0e6a15048d782830de22c344d38251138a184419f80f5049a090c885893d0b423c0c3b5842d12a11cd62a0872f8e5e269a378c54122f21bc42fa472f87b62c02378c0f5235e45e415890e30e2e17a484d9421013a3a3a2a0d1af0a8245e415890e301ea0934128871704860b5400b86f10d561464948831b0ae617a484d87d70b8a50843c48ce50bfe116c02f8735129a3a3c37ac3e7012d1bc62a091af0e2e0ac412180f50bd2426c835945310b9150607a871720d6181c07a87d70e2e41ac59e845d24ca17a484d825105aa005c2b0805f00b21e242a085ff0c0243e437783e702e6425a377c0f50e2e047c83587d705aa005c377802d187a4e4454246efa0d613540eb86c99d1e0ef22a0c33f20d6426c2f480030a820f9c26a81d71d1e16ca2a0c01711b61f1a07ac5410bbe03d418ec5c90b8a181c137802710cd03d68d7824d0e2e090c36286af0b5e169487182b1063a03d48d285c90b2a266a18ec24d0e2e46bc12182d50b9622e483488e706391a5601385af2085150612f91a485770aec29ed1af20850e065fc849917e50aee1c082bb055a094412189be87030b544998b1f07022fe49b292f1049a2b2c5c2814b0a5a3ab4309825117ed14b642d8b3b21e1) (ReplayFast.packedGroup 6 0xae068817b09aa1faca4d801700d62b84053802b00a6088410b8ea90c02455c06480cf007a483c075805901f200b454080b7272604f6068817b29361fac214803d04423aa48ab86ec81ff03dc50c40eb81a223ac1af82710421033e06881db197e009ca1f82f3019a237a064c0d109aa06bc25e883f25ca09c402590e104aa06a402f803d021e0a7a029c7eb019200dc02940c981a200ac053806b15c205ec26a87eb29363aa406480cf241a455c075892f0ec603ec4028946819f03440158ea9019201ac0bd84d52936033c0ed803d01d60cfc1a591311d3d03ae01e8ae10fd6526c00b80eb00b200b405b80f915322a0207cd49b25461622075c0d1007a05ec898835f01d6492474e40eb8fd6526c2148861290603fc7518be5086e2c22067c0a700563aa4064806b15c21faca4d920f004e24bc07d9299150210a41a888608193151c4e2405381a2014c053806b15c21354a4d817d019e0324196812b007e1c042c440cf836a07149068f948193014c0be806b15c21fac0bd949b02ae1d243a8871d21e61e644618be5017a00fc032852108760c5493a8f6b1eee0cfc9a940bd8fd6526c540842912162d8406780fb1f8602dca74892e80a7034401580a700d62b8426a87eb29363a1478380370a12088406481570ea243cc46180bd17ca02dc05c80bb1dee3c043008211032a10dc31a827304e2069435a810500ce0ec402940c9836a07149068f08817b1fac7428221006e526c46180cf01922f942148d3f25463bea015c0d1014e01ac570817b09aa1faca4d824b04a2319415181b3036a095c104802b024a236c0758217221e02f47428f071dee00dc2848157017205843a88f0121e620340678429150103ae06880170c02083c13988eb0d1e226a05ec217221e0a740ad80f88057034426a80a718ca06cc104824b0cce19b432c806b15c21faca4d801700ce13dc0a1827701d603cc10b802b0c5212844ba8325159202f429986d502fa0a5205ecf07180a02f2015c0d10fd6085c128824b0cda1964a4d8017053a00ac205862d0c4a2b2423b840901f2056c05e8f0681f328c45a740bd9dfa3bdc780834b017900ae3f5949b0056556436a829502fa3012053c0d100d62b843f591e5014e092c1288c6501f21b8c2e581eb08f6019c3b08217040600841ee40f981a205ec05382510496199c33691e500d62b8400b889b03ea21fc1e7812502d218ac65e854301f223ac09e810f041e080e12e8279043d03e60bd8b5f04a2479419f826f06d603e401082d682d31faca4d859503c6187c62b8a810ef210a445240f9a9361fac5408429065a44ac43080b701f6127401e892e814f01ac57087eb02f6526c2ca80a715020cb4214816909c214741018217138a03e412a861518c61b84374924508f207d47e181252256218413e80b901ee29042a58f40840705a427284e102f6526c3f5806b0b2a029c5408429065a2b841018243041e083405b88eb033a0cfc2d0847501f624ba101c0a704aa08ec0d381f5045a1ad431a843705d611e47e1826b033a080ca52805f093909ae981825d016e165a116c0d1020a09cc354930304ba18d442a8656834f03440f58d1a82d303442ca806b02f6005c0b486011aba1edc87086b50d5222fc12a41698b2a01ac57087eb02f6005c10b80f9178e1e8c0d391d325ca12dc14940f995c21fac10b91e50805029e00b85210876474c31a920721c22f1a035c17b2936029c07c81cb00d647940ce8169067e23ac981822d007e0194607422d82f6526c5408fc306a2013c2c78b8b08060952035c0d10fd603e40e5892f006207340da80a7045a05ec26a949b002e01aca9d86c327da10dc540832d25ca0bec0d98a4304aa1f3c03380c511b61efc51b805f126a09043c8879b0f621d4c166815718be2e2a035c0d101f2072c49781cd036a029c116817b09aa1fac00b8be500d64b9417d8a4304aa2f1c28085211502144419f82411f8501ae06880f9039624bc3f58be501fa135470681cd036a029c11686b7056a211496a8ff10bca1a6c1358b8b00d63dda07cc0d1014e13543f580f92a9a06bc25e84e323a64b9436182b7085a2f94902892f01fa251c9c7826b984e0e845df40f981a205ec07c84d51d620b44053822d0fd6479413584e30b0e069c8e992e50d861adc2168be50d360cf41609205125e05a407e84030a922e2a19ec0d1024a1fac0bd80f7022200f43f7849d067e211c05b8a81065a11d2135c0d1014e05ec26a81b104ca123c19e826b0db20ba430a433d81a2029c247863509aa06c413291e501f20494168843b086e031441b805f007a191c19e448f81a205ec26a81b104ca479407c804b014e005c15882b704aa2f1c902858f0a420cf67e1816884d703440bd82d109aa3ac408283cf01f2029c11687eb0c6a18cc2808521150210fc13582cb240a090c0b485711f8509ae068812501ee044401e87ef093a0cfc5ed40f981a20b440fa8892814f034426a866d0cce319405382a305a2261c0fa40a781a2319412881cd01f2019c135897d23ca029c0fa86e30b9e11ec162810b0bb62f9207cc0d1039a13543368667067a319400b812501f213c446d8e0d284a226c2e883af0a5a2f9424780068a5b20cc26140f981a204940e684d50cda199c19e8c6504a2092c8f2819d03d60f3c44d86ab0d220b14088861f0966)) (q (ReplayFast.packedGroup 6 0x33d42be8065067e01a403685a91eee0eb4596406d879626aa034c6fb0e3a3c1c09f8d0305563dac225844d02524cbc33b85bf0819019606887eb00163aa4015803128ce014c540817b293610a498e822115c22e2c9e18f971f2a3ca447587ef260648fc497405380ca00ac029800b0062519c94d852118aa2c0a032c0d102f600fc029835f006200ac0eb81d5020e0b62029c00b007e05ec0328f6b005600c4a338ea91e523c1c3f58017067e01642f3806d1eee014c0eb882d251602dc07180f70ade13d47cb852112e600843194053867e179c0958f9500a601a44d583cb166901a62f3833f0a5e01247ca857d025600dc09f932f0f4a1e9c3d085ef0ea61f843e6815726163e5c11090470a4218cc31c825100424db2029c69304c229243ee83a319b900c6068802b00163ca4783817b2936005c0188f61007e019428f8f6b068e014c0368f772532149c6408059004e45140788333282a23f2029c0d1001600c47b0817b293600fc0328f6b068e147c0158f291e0e4a6c8a28027106a24bc5f483971eee2f9419984b1190100c60bd82ff04de218c018805317ca01ac497839d00d101ae06881d10fdd01a634e949b0fd610a40058ea9006e0c1c3cd872d00563ca449782971bc212ba029c0d102f60bfc1378863006223aca4d87eb0852002c754802b002e326c362829700a64f0c98e8f971716147406486e70c0250fc3c4889a80a705ec17f826f10c600c464d8393125d00c6a4d87eb00163aa40158ae1159e088448580f701f6425c497400b80d624bc05e8a8100620e4c005403182f602f4a4d87eb005601ac497808715020cb4034826f06a2014c5f280fd0a2212ec23a81b5037206dc75180b91d32429c305824b048627dc1658ce9032d002e05e949b0fd600ac035892f010e2a04196806906a200c4029800b036a06e40db8e850d8a022c2948b890bb216e2005c0bd29361fac015806b125e021c540832d00d20d4401883050f361d4c39687390f221f64029800b0aa203dc79a86c50116033406787cd1d0a14a45c485d9127d033636280c90bb203d45c48d8109b2095c0cd40c981a2057c11a408b82f6526c3f5802b00d624bc04380bd15020cb403486c5002e196432d80cf0a3a35749728bc701ea24fa034c35100620c143ca87e10f361cb402980691d1e309c1cf930b07be022a05ec595007e05ec032806b125e00ac029949b191e033c32d80bd0a3e4a6c1a98027019206e40db8e851d3e1b145f483331d41032601384ef12be26cc1ea8b36817b01ac01581d7184e3a3c49785e70bba0e6459a40878fd601ac49780310056014c0bd949b081610ac2148425019e2a045f2852124ea00fc0328701062a0cfc6268e8f184e1774093857d152a317c0be82210e6e3be2035c7eb293601ac2158429084a033c54092a317c901ae06883e7007a554c06880bd005600f40bd808711d607bc898806b00e60cb4a4d8a8106a21fac01c83050f361d4c3c8871d0fb22b84029814103223a1474f932f07464bac750857f21f6035412b82590bde255474c40bd81a205ec01e808706be01ac039832d29362a041a887eb00720c143ca87e115c20f9c0158053184e3cac0ea857d240a0e6c0848be4810f0344a4d806b00e62a041a887eb065a2b841f3803d002e016401680b7027a44aa039c0d107ce01cc9af8027108d01ce068803d07ce00ac6a1406b81a200f450c949b021a1622029cef502fa3a32015c0d10fd605eca4d84d5005601ac067842b010e014c28280731e6a072c3f79205067e03dc430884d150101ce068802b019e526c029865b010e00f43f5842b00d601cc613869709ae1fcc87980ff0009014e043803d00a62b8405e80731f29014e0688087007a135402940bd8fd63aa401b8087293600ac067842b00d6071484c87510e9e1d3487987990fce1f8400280bd0a1603dc94584fa810f03443f5892f0062526c01580cf0856135406480cd01d655340e6808726920cfc12b92991a3a26dc54040eba9361fac01580cf085601ac31d80eb1d523e542608f4081d700c42158c270cb6271412880eb1d3215ac0aa8d1d0d26249a075c17d038e0e32067cead18e63e5a066c0d1125e13543f58ae101f603340ed8901128e2f3c8ac937e819b0344067803f02f60194064802b09aa005c066929900b2009c01684e905fa162c3ed40cf925e1fac57080fb00d600aca4d8a8106ca3a44430800506a241bc7cb8ea917a61d3c3e640cd81a2161c49787eb15c203ec064806b005605ec26a949b05d603349a481b3036a1d6c0138ebb25363f0c1d340cd802e456451f80cd00b2017c37988b2819b119451c40c9925e01ac01587eb02f6526c0758ae101f6033406480ce819b034426a8017018642c4138915905e600b402f803f11ea28e2064c0d101f600c417580f904e245641798a3f019a009c4a381c317a6359c28280c8819b28e40668461088628f207cc0d109aa4d2401388eb0416092c3b340eb81a2135433c8265019e07349a440cf8fd624bc018806b0056526c31d80c9019e3e5c7c0938f0ffd033e0be8f0b014e3c02064cea91d5a3a8c053c65b168d01ae068802b02f61354a4d8c550e3632bc42e817d0a52455c09f867904ca3ab4751850505ea17c4035892f010e553496a81b3184e3a842bc84f30e8a25543928c4a80d700f4029c1cb0135) (q (ReplayFast.packedGroup 6 0x7e408c899515722b14561822f1539046608c8af1157e484c5504119a4861e0c3bb811907be264a08cc119215a2a7a0e1caa515462ac408c8a9a80d705e4423826f00d5066606c90e303861ba40e9819904aa073c03d419983a604b436281c30dc606640c7812d056e0364871802b022203a4a1993a105f5074e0e186e3025a4594085833d00562ab4835899a8387063c09682b701b2438c0d485eb03a60b8c35886830d02070c01581f503e20bee42e8aa515462abc9098a9a83eb1b8437e807703e9070e0c7812d056e03640e189b11d1d070e06c812d056e217408391eb0386456c63c42e381b204b415b85eb03a61b1c07f810b05b614fc12dc1b902ed074e0d486af046a21740e9802b1929074e4a9853f02ee343445c418f831e074c09682b704b60b5e858885c84b704b482e8e230516043412d41d3a1c6036409682b703a62c6c25b8c5310ba063a0e9c0d9031e04b414190e70f061ddc0e9885d056e2c4c14181f9216242b482e8b4083a704b40c782b7096e314c42e418f81b217d2096c12d01b21c6c2fa412d81b2063c09681b722b2161c0d8c1ad036104b638d8b97031e0b5c25b91dd0d721ab406c84510e36438c2d285ab039e005c137825507c604b445d81d300550b5e06c81bf88a2005c43e803d010d063e3f181bf05c62f3c36886cf09260364871810f059a240434f82d7031d0b8e0df87e301b253220dfc0d9037e1c6c1d885f4837f438c06c86cf09260bec0df82d70e36063a16bd21101b2005c1b5894b23b22204748871b0cfe1a044bf865c81b315bc06f82d7057e03643678419036a438c88d81db06ca0cfc16d82550472111216dc02b15590b5e15f80df083229520b7c25f05ad054616d83cd144d004e2c280170b561b14360855f0b92171c2ef878906e2248c1ba90bf171a4ff40b794150026006c0a891451a621bac8a2950f291e2fba127c51d1701092634489e90d1229820e7c3e90a3a1c4c00b866f043210240788027039e0744a4e882321fa040c2e386250bfe4bac17194610492093ca8c82bb0986292c7de424f8b8e005c1e788010f5509261278249079e4d9c3d542198e26199c0cb866f0a3a005c3118789043110261f487130cce065c41444038372066a1f4c25f09cd0f3e4ff88b112f105a628c816909fd06ee1e786c10376027c3e243cf90224bbc1e741bb83761a9c08243cf8f8a1464a5e83cf09fd0f9e35f822887bb0d442838304879f160c0824173821204bc0b943cb92020ec68e88f2e874f49940154335820a0cd431a439f9c5a333420f439d86760eb40a1425b8816096c8ec437384164b2c106425b88160dcc1c692a5007e49fc8a284e100b2250c35e86b1002e207c03185e7155a00ac14f812304b50e6e3bc9094871b102c00b91d9007e016442843738816005c25c94e500b2017c4284157806e51cc0ab436b80b2017c3cf894286d3049ca6a4365807a04240aa435fa5b6075a1a5ce5b0696398a02bc01700ba015c0434089826e02221a3d18d00550cf60dc8202866f1c1498987b2866b20bc387829283771b0404f81ba85170cd41458e751c7d0cd6145886d1c7e105c739432f835a3ac2192c9c1174e0f2c5ce4321848a4c946cb40d181a20cda0ddc0d1037505ce06881728637034419a431981a2273a18ac0d10ee10c1e0688858825b034409642fd81a21fba17dc0d10ec50bd6068890685e7034434d42eb81a21cf216cc0d109890b5e0688bb6859b03443b242ab81a22c9214fc0d112d90a7606888bc852b034450c429381a2256a13ec0d110e509e60688c8684ef034457a427181a2334a135c0d10ca509860688cc684bb03441b9425981a20c8211ac0d1112108b60688b3a843303444b7420981a22282101c0d1116907be068889a8387034446041b981a219920a2c0d1028906ce0688524835f034426e41ad81a213520d4c0d109a1066e06884c8832f0344263419181a212f20c4c0d107d105e606883e682d303441e7416181a20da20aac0d106bd050e06891a68283034418d413f81a20c6209ec0d105f904be06882f28253034410c412781a20622082c0d1025d03fe068810480cf034403340fb81a21c3c341831a81f3034400b909504323392078c02726bd03ae492849b094e12b461f40d581a2109c0118cfc8153034426a81b280f7446c129824b0e1a01ec37186290c46005c3db89530056205c1298ad080f70344129862b0496226c35386830d0a31c40f1929100f606b479780a900562a445498a8b092a1052054c24b24b101ee068889b03c631c434086850d4e188c31480d500f61b44054806d10fa481203dc0d1049605e403d806681ab532c4b340cf859600bc16140cd92b2180a064c587004e16ea05ec0270665022e068832e810f0344412407395ba2ad455d93a7155101b64808131085d01a658384a7092a251c82e8b0a80cb17241fe405580aa4df2029c02b02f628ba018d35f004e212a015c00b00623e5401584fb07220e641ca8f61125e2f94945810d00e500ae068802b001600c4754812b28ce1fac0bd949b002e014c540842927864c747cb8b8b0442180457093ab05e601940eb803d07ce0d7c016833f0e510196068800b005600c4a33805315023aa4a4d87eb08524c745c593c31f2e18041108ae12756019c7948f95025600dc18387950fc221dc3c8879d0436) (ReplayFast.packedGroup 6 0x14840a487890d6e17a2054c6010d6e148415a8265014605247478d0109dd028e01280a3056a0272051c601004a293a035c0170f1101a60ee81f70f6d009601280690d560642034c069096e1be4012862b0c4e102c0d880a900d6438c07c80ff032204b405181bd022227dc06880e504aa08f49bf865507e63a3c23740a3804a03e407f8069096e1be40c8812d0d6e02a4871862b036218bc216840b020e04bc01e8081002e05e4130802d04aa0bcc19580a32aba00ac1f987070e4202d443c41918152438c03480250c5612dc37c86270362005c8e0811710fa00f40438277274a095207fc069096e06c4012862f085a18ac31380a9002e438c36d93c90f821f4406a86e92926185207cc069096e06c405480250322050407f90bd0dd203e20c8c02500d218ac25b80a90e1e1adc038857481ff009403481b10152050407f87d7217901a6034806b063505160158c9280d306c403580250c1e438c0de830100ce03a4071955900d24c0c0a28283025a0b4474781ab03222c4c5a08b1b03ca1e0c3bb91f7161e092c5a28afd08b62cfa0c8c025037a019c07183012606051436180e92ab206420d5c06b036200940de806700d2038c1809303028a04b41688e8f0d8603a4aac8b0703230e346a84145836201ac0a24069804a06f418081b100d617ec13b8069028b240409f85f480d300942fd81bd060209dc054806b0db206c437086e9028a179403380e301d2556407280f70d86064400881ab1d1e01a20d5c6e90dc21b644d8937f04b2474a0c8c0250dd206f403380e501c60c040d8806b03563a3c41081908357009436185fb037a0c0413b80a900d61b640d886e10dd205142f2806701c603a4aac80f700d306ac0348b8b0cce03442a641ab9c723a9c7bf8f3f0256086c0d541bd824a2f3c3618110837300ac56841b1836202a40358179108e09bc43541b1804a1b0435f8116835b381c71e81c51c5906ae05d815683333d0c755821b1c7904b635b86ab01fd02a6054812c807700ec47b8e9c807700ec01b8e2e831f21f402b412d825a02a401286c302db2f3c02b4145820a0a4a09fc1df042e08c470340a980d6015203bc07706c23e4203bc391072a3d7a035c695057e076c15f869503aa0254035802500ee02a4056c4b723a502a615f869502da0afc08980e3002e21f40438695238201ac01290e32606013402b861480ef01dc0318a23208501de06f82bf224e025434a807701520074056827d12422082054c017010e0474058802b133501de06f8017057e449c8718c2f0152300c09787c3005901ae01286230d2a037c38680170c52209c010904280ab01743cf402580ee0afc15b806b004a47b42e9402580d601dc15f8055056e009427781ab0ba5015603b802500aa1b14096c111024a015a035c077056e0afc012806b00aa04b412f94db046a17242e591a90b6a2792096c7d700ee0adc15f802500aa005c09685c90b965084364412d8412341c4634077804a2f3c02b8054804b04fc15b8025057e01540b28247041500960a2806f027e0afc423885d027e0434096807700aa05ec07b83ab00490516130813e804b1f2c012413f80ee1c6c5cb412d80d601dc871838b024f070c137904280ef01dc338805481b31c3c2fe83fc80ef1c3c02a801700ee341c2b1932680ef1c3c51593c70bc901ae129805581b201540c7812d056e005c871806b024e04fc386866904961c4417e88631d1e01dc9bf413fa1c6005c09682b700aa01ac09380d9031e53540d882fd1d1d049e35d86af0a2e14c41b4812705e644d45e3406b80aa01ac932890e80d70cfc02a818f025a0adc07b806b027e1b149528e8f0fda2b543e58ad7064212ec2198b9315a6052c42e90b11d4504fe03580d900aa063c09682b702224a94072826f1d1e3ac44ab89b1212a380a035c0d90635015609680d921c60154387870d0d7a01ac083814510ba095433e8179035a04fc05885c3064904fe06c806b00aa1c3c38690e3025a063c36c86bb0d7a04fca33814510ba32b40bc81ad0c2a041c201829f21d213b40cc89fd221906b6423890e833304b403590e300aa1c340c786d90d76036409f814502f2041c30a81b90e1e519c42e8cad00be06f20a2d0e3025a015436d870f0e1a0adc09f81451a820b6a0a2ccc503e104fe096806b21c6036415b80550db21c3435e870f24f247ac279813f216209dc14581e7016200ac2208ade827f18540f38260823b079c0a2406b825a015435d818f01b21b6436d870d0d7a1c3c2ae938f02220494166885d01a232b202ac055023a04b415b80d9065e06440d682d1027e4d248f285e515a1015608e806b0332063c09682b71d1e1b141258111024a03440a78acd00aa1c2208ec06b0332063c09682b701b2005c0158119023a4c0474782970d8a0134125880110a2017c656411d833200ac11e811c827f0adc0d681e7269209c4363411d81b204b415b818f00d603fc2ae8681036101ae0cc818f025a0adc06c90e3021a041c03581d3023a04fc4fc41d3837251ec0f6867c823b438c06c812d056e063c0cc810d00d6041c00b81d30d5e399c14e811d04f1074e0c7812d021a066406c90e3056e01ac08c85c305061b1c2f2868306da074c4ce832483a7111c0e1c179108d046611c885c80d70a0c015806b22ca1b1c2f286750d060db40f881c310ba))))) (q (q (q (ReplayFast.packedGroup 6 0x52211fd4df0de908f628b814880d3005c3db8068846308242e941bb8376137c3118ba2845f13ac2718148843705040a4406d83b601b210bc3991b9903f607e80088413009c23594870765081e2f38423091212340929111111107fe6678f8e83fb0f7c61541f9981a0f541a641f793da0f6c5f841f5879a18820f9d20b236e0b3a0c3c025045105260c58572823b010404e809901e254fa060d2190bad025e12f8097029203042e5887f0f7600f40ef818b00be54d463481d7033a0a0c07a92650a8a095446e8519023a05640f3806710ba3a444e281870902478470c8446830f2dfc55587051dde0b8208ec25f012e03042e5887f0f7600f40ef818b00be54d4634881d2135030604b818b01ea077c00b88eb0ac21564060818703ea1f4a060c25f031623ac08f80970b9609ec84d80150b4617e42ac814901ea21fc93281df002e20740f980c100020b1408e81f706be000ca47885d011d07ce00a80c527221bcc1624149812e062c07a85cb10fe499412f81df002e05243b587bb0ac2156484d81d503b6068404084ff03ea07cc4b980e3011507d6103825483e722645e381e711a5052601e81da812f062c07a85cb10fe499412f81df002e07cc343909b24320d0438781f500be05240fc815d03fa025c476891b1a2d025e09f805f0046025c24984f8812f01c404b806c83fb017c07a85cb10fe005c16381f711d907e600185b283ef25cc8b641498316077c12f85cb10fe07cc343921903ea017c93283410076005c0a48f8b1eba38dc916890903fe437c9ba809716ee1e6c01680f705421ce443841498316077c12f85cb10fe07cc343921903ea017c93283412a96017c84d870f24ca00ec07a85cb10fe005c51b890115ae2b5416384290f1e23b43cd80b70e72052406541f5a4ca1a1c1a088e9146e4f6c0cd922c83e7062c0ef80f524ca097c00b909b0fae1c3c22e85a3167a0d6401e91ed23ca02c46209535146e08e418082cb0362087c0fe89011cb225a20f8cead263a3d920efc1df04be53020f6cf4f06a23d1a0efc5cb293907762bd87ad0fc20d9c24c859e83a704b46604139925250cc19e40dd8cce04b431186290f6d02263b689d280f3009c005c18b0bcd00260e2807903be077450d800914d618fc4c481d314ae022453081390512151406e81c500f2077c0ee8a1b001229ac31f898903a6295c0448a610792299c3c585c903ca1e1c3dc9331092648ac3078139051206d400585f9062e113c1f0841714d20d5c21e400b8a8a002c2f385eb2aea05d20efc00914d6119c03c41dd838a093452b8079001229ac31f873508ce4c5c38281e50f0e1fe433185450c1e4cc42498a3b108229cc338839a80130fac0e9800880f307144188a67131229c403c83db14c101e62e482f10aed002652b8989002e017c03c83c914ce5444874832714e21ba40048a6911c214e20e9c98901ea0f7c5374079931204dc02f80170792299ca8890e9064e1c2c538863d0dd2116417387870ff20f7c26581d30a720ecc537866300f20fec7e285452489074e4c483c922fa299a0e2ca6f07be26220e0c43b0a420c345f186bf004e4d920decd4b08da117c60f41b98cb600dc113876923721d3c26d87e71a1d02fe389906b2982218c46d824b01ae019c42e9433017e10c20d8d16d0a321c3c1838d00835f31040b8404b80964ada0d6c1cf0bcd06ae1508e2f084a3d720d3ca2717dd066e49b846508e2307a0c8c2c5146a0b2a0c4c0451ab90586012809c829303dc165412f835a322a07fc3db07aa0e0207cc72b07fd012e025826081db207c0cd40d7896a184206ac03b14ee064c0cc40a984922dc2051d20329da17b41af40698fa2236a022c0450d861b040548c13047601a406a80450c5e18ac3008149025a1e243e88063281606e2034c06901aa1adc35581f300c64632034c6c3008a1b04054944704ca304c317860100d21d0c11f812c808b180407c81490d861adc3608809250a03b406b80d5004a028c12280ff2522258444182b1008903fe11c802b0486091419f82c11952316c1238a9708da2a4207cc6ab03de1b0435b86290292180406b866f104e1ba403d40ed8d8202a206bc2b50d6e1aac1798601056a0844011820d0d82035c27180a303ae13c42aa81a681af180415a820d049618da06ac0d70496035206bc0d50c521b0c35586c10dde1804107801506264a4415a86b7003a429ca6f82eb056209944b080250146035c17c80f90cc2183437f80ed1116277c17b8a6281f32c8c1ed89ae81af24546dc804481ab1b0c360860101aa4a444b082b7056a0ac406b80f90c6e14840518915245a011207cc0d50d861b0407c40d781aa180436186c101ae18dc07cc0a91825035e06a9291056a1804107802304ca1b0c4b090a70d82138c28c862f0a42028c17c894b0cc207041bb835107122fba06ac0d5047604b206ac0d50d861adc36086ab0c02052405180a9048e035c3c481890c6e1f44510944702c232a47e189a881af1b0405480a30d8618bc06b86011411035e15a826504ae101465484631f0e035c3af40d58caa04b49be907521621b0c30080c301aa101ca4a917e81ab180435b86ab26fa06bc32a812d029218bc3e89396808b251c58c8b331606011459740a98152035435b86ab05e503562908601015203e40a487d10f6e1adc06a40f98c02) (ReplayFast.packedGroup 6 0x8841128edb1de23b8c2a5844b074a30720a2c2b9235e34dc0a281f5005a0ae40e79127050201c40b9801700b204240338243038a46bc85381f701be07840fc8469092107de04a835d0a460eb41948025051d05160fa824d0572090c92c91af254a05120fac2b9049a090c92c91af081605f40fa92a505b507d671190a71a6d00b601682b9235e07d45cb82b91c5a102c0fb817d1b6507de709817d0e4507d62058429172e1cfc0bec0250e9500b615c91af172e0ae412891af038a073c19f8071224e0a0404a801700b200b405b81f505fe05cc126824324b2042403380f703ee05f423a87cb105e4e4a0bece2d181a0e441bd8e171c4a39c4111817d09060ebc71f83351d0107de15c8251235e073c03881f505fe093412192591a4612dc8b0802a83eb093455641f19c3e088478841e1857246bc5cb41cf857214f20e2c2b9235e2952098c34f0722550a07fc29b0532251a07dcb2b1a69027e367841b048a2ce2040c09f010103e62d78bba819b244406640bf8ace02fa06dc0f10139026e2908302803f007400f4093836a220a03fc07f109d02261a9831e8027265c0fa8d088023036c3038493208600440098151094e128c0f840138d0617248f4801306de005c3138ce501f623f2009c70f0d8e004c36540118c0e410c2e4801701b6133426784cb092602241ed83d517f212b4252800917de024c0fb80ff062e00443f48bd905ce1e1c3dc84531766092c4794011862e005c04980e90b920aec5ec82e70f0e1ee42298bb30022044433e81b301f2539c6a4809a80230aec0089273046623ca07fc607002e410c04981f701d2081408880ff0576073c47940ff86de42dc2f3854510162fdc31f80f505122f62044c08909520f344f340f990fa47e448c89fd03a2047a049c5c907da4dcc37086d708ae0cc4415950d088102262498607208603e406d89f5094a27ac04480ff01d21724088852b01260744159811f0bce26f465391e905b20b5a093c6d707f903fe24980f901b603a408984cf099a124c303904301b627d425289eb0112274c17387870f72132c4de82c3247a0f841f681f703c20bb44e4824b13e502262e482dd0111036e06d80ff0781036e06d83cd07b6049c4f740db81b62fcc093c49b03e1036e1ea849713c102d62458b36810302043f140a58e1e28a42f480818c4e267a03cc9a307aa2b6a037c9c907be2ef200cc21900320704037808100f203c409340818d824bb203cc131022e0712037c0192532009c10c806f013a0094077406f80f2006494c802704560ef406d94db0432147c1ab950f0872115c037814f173e161c127406f980e058a00cc51f2536082403c80170a3e036c013822b047e020404e8847004a01bc9b292f1063a006441191a516c61bdc36980a5016908fe013820904560ef410c816301b6147c2b480c92ad620f2115c0db0b9217ac38780bd06ae5602104c21900f2410c11480250012009c1148025013a284c2e984ef0412020c1aa87af1b91086610c83e9208609dc10cc0170a3e19b4333866f0456065c2f582190b76171c01389488457147c1159187207a009c11483e719061b042b2422b802e147c44f86250c5610e42758585045208fc14f413b99b600aa03cc0792086077c03cc22b027601e494c413b935608ac28f8593137a0a944fa85bb054e1604044949f05ca27cc3c287f102750a96338822b81c226f411589f51332147c4d585bb0296160c2c082a501de0414a4e42a59d5a184c17889f2845726642d780251356002404e89bd02960a9474d86c5291104ee09d822b0c26132c35242c18586009416042e1886e556216cc5190cde4b94319863520aa0dda168c0dd223502fe0c5866f04be02fa03ec7bf005a01f482f42cf815e0eb4014833a859b087c1658046858f18f49228545066d0ade2c285bb0b6e1aec009407d80fa019a15ac09700850ac64298a7c853f23c41ec8c0b078a27c2102c20520850a762e585c9277509e6205952b0b8507c60128008825f1c6c0f8812f12d21a5c75593c31ec5081e79b853b0771011e0239265040e1f1a023c27906ae00fc04f8059008e0ed41dc85cd1276019a023c09f008e09e401f87bf024a0164031835724320d6c14e802b1092336c0d784eb0472250214ec20704f20d6c2f38063155909f622c87d507e214e213cc27d26f209e4821427da536146c13c820703b6240444342798bce081e94c804704f210e4647809f007e0d5c01381df022a3d3c1ad94db040e115c6b28f4b1e923d446618f4c84f3027c01f804706ae009c0ef81151e9e0d6c13b864502c509de4af81de822b172408a41df86ae08c208ac78b2b0214e41998585022a24ec1fa88ca818f23341da85ff0c022352023d2a5008e2b8413b91d9007e38b48a690470bce018c5728ab1018e287a023c277008e092c01f804d030a05c40d781df229a04740ed8901149109de023824b007e09dc02693671286138481e4277a54a2b8402391d906ae00fc8a690470bce018c5588ae5004252bc39f845f15d5011e01f952b23b2018c1ab92a504ee011c5cb927f0bcd011e2698e2d0d3e1cfc1138275034a1ea40238fe71fb63c641cf854b089608e42ab8c3a84ef271434f873f04ea0694502839f07aa305a138c25316bd0986a97873a84b328dc698825f05b1095e12f81ba849301140ae41498a6a)) (q (ReplayFast.packedGroup 6 0x461c2d7801304a60354261948f02a100d607c805b01b2018404e80c9043e0b2c00980f9031617640bd8f471ea636fc01a834f07260614aa18ef88193016c07c85fd0ed9018694c805b80260934137811501f2036c28f80130316536c08f835700b6018445480c9059606dc4a38017008e03343798838823f0614009411581f219c400940f9a086077c13740d581f218d205ec0c30881021604e8e91010a3722052c1ed1ea5004e009802702de02940a38115002609bc4cd85c9004a02f442b40a5802609bc01f80a5022a047c009802701aa12dc9788346814b004c013826f0386004c137803f022a0094009826f028e0454013851f002e02f4a6b831d022e029409d83e90bc1051e08a8187002504ee5e58850822b004c137851f004e045415b81470ba604ec55641478026009c08a81470b92266c400802a828f536c8d2823505950456009826f01b6047c28f8027002e051c154803f107a543c08a81b70779051e5ca84ee823f047c2e58013004e09bc28f82a900be48640a38c8f0f3e0ef417881632ad6535c2b441478026051c08f956b002e016402f80270f3e2144166826e823f004c013811f04dd051e009802704de458c08fc46b1a9d004e821825f0026181c08f9299028e4bc40a4801710c6558409d4149823e051c9b29299208605440a487130c623a420a4c64d2085051e82186070b92550208fd04304be047c82141418a360d540a4412f83a20c6a092ca2717de018c032cad300ca069c1288bdf024a05640f287870ede092c5dc9119046e448c60841258056159c6064065981a049403282b0824b3034387871717be27ac60b83db17de0ac460c86d921d206f460894571725048694c85e6823f179c01380130bce009c94c88630b5a169c2d7801700562004026949d0c0e23d40da8cdb035e15b411c811f2432456c75d814707f2324208fc17519821112084cc4100a1040e1db8585209a06cc1ce41018c0e0c741028151186e0bd206fc125236901460b88051040d03568a6826e815f0a840d58f5e814b1b0447f80ee80df410c037926504de28dc00b85d32086017c02c835900c6029470185b100ce1efc2a9926504de01bc045816501be45b45cb8077021a1c6a052d04300de4994137866f0dba2e5c38d807725c628da037d04300c62ab4052806f0ba60d6490c80af02b615140c087572086018c55680a500de174c1ac9219015e056c02180d50cde32bc5cb40d5a086017c0318aad014a01bc2e98359243202bc0ad80590086005c7018a130b62019c3df8f0302423074236845907e23032057cb6507be26e2052d04300c62ab42e983592432010c1d1934524ca4df41258b97014a3a947818f5d1ece38dc0a68c1b2a9102965098c1d07be0e1a04bc0970351027e4d083d515b1025e105829d055501fe12f807e8103097c0c5807f00320204abe81da810300640ed807f031602042e483b9015e23a2040c60700ff047c2b08559003207540ed809701020254038805906b205cc03f958081030b5400cc081013a035412f80310a8a02948978019013e28a426140a5a4ca097c00b80a50816020404e80d50062062c2a2801904b204bc59c40d5a4ca020404e825f0062151400c88850006130c04f4081804a042412f8031134e0f6c1b58b00806306d41e54019803200c438785e901aa076c48085190cde020451b9207027e2c0a06ac70f0d26176428c866f0d860624355824504360cfc5eb8101020605042bc80d503263a748c08dc0828319bc36181010e1e1aac0a0801702d233942e482b082073d8c6e78f431c7a3aac7c8819901721454437410188164a1c6a840318cde45b42fd815d01ea062c15a86148033057c12f803100323e3c7b0838f02fa3d0400c8f6100623e3c0af81031ea63e242108101032e06b47a98ea917a6085498e410191be009408041038d82040c0cbc0310032147487c410380323d840188f8f02be09bc7c48421032e189447a81031691065e0af866d002e1474411417d80323d840188f8f02be1474300806b071e05f47a9818910b607bc134944682fb180401880190a3a05f446f8d5d0e8e092c609417d8c0200c47c780170a3a04040128d5d0e8e4bc4116410180120274080415f80620064137851d02be09ac49f81bb0b6e320c4a286a30d661b047c78f611eee0e0c0be8a7f04fd05f67a98f41003200c475482151f1e3d847a98f411c760cb414340318d7e14740188bc5003224fc12f893f29b63e047b0826f1f1223d42078151063a46940be839306f637347bb8c9b25763d4c2598b21013a06d444e417d88b6066a018c0190d7e24fc18e82f08033147400c8bc90d7e08a401381c10e2616ec33381968033073c0be8019072e0df46e680311eed05f612b866f02fa097c11841cfa4ca3e3a0bec35502f9071603c854105dd003e2ba800f06c506fe287903082fb14d411e40b58b3a02d2076c01701d905160df8116821304fc0ae871a805b073c15c9127235e01c4140810900ce192415c81cf224e0a040388243049a07148d7825124b205cc0168145254605f429584b722c24b941ae90b9064e0ae48d781e1155a284c61c81f11d9e3b2c2a58c1c828b0ae40e79127050201c40b9824d0486025400b91af04a205140f08aad14261cfc34f8d23214e0c24023926506ae09f40fa8e3f0cb6088c70a41f59426) (ReplayFast.packedGroup 6 0x4c2bb85e7146e016c00181bc8017172413d807b00d20d6402d80030b92017c09d80130016028c6a684c3048a523c03240a380d20d64888805f0b9204ecac082b50026028c34680b303ad028e1ac9111015615842ac8013009621f424183bf014502f67cc8e3f1dd651b40ab408d836a0af404680f500de22ac128802b048633049b3408d8b2606d4157818b07ca26044898e8e80ef02f403b87fd1396285c3208703011a11b42388467140e279c5078063134a031c32f80f500c6017c02c900700560d6422e88e10dd201f45e140c780c626942a580f51429023604680f5142a152c12689a4817b276403b87fd1396285c4b889e708e20234148854500d2285203bc2830f1a01dc87389d880ef1dfc3ba874113960a0c05e82b9055a01dc4e3898f13a247bc8568135141e284450380f507da285422c83d913ce0c9c1e340bd942e271c4da875d049a03d44d28a150296152c0c14077855a271c0fd89d0809702f403490430ba6022c0128051017a031c0258077021a10fc1d1832d007602bc19f801306ba00a41db8b97064e2124393802b14ee2e2c0cc830501c217743ca8eff03ba3c12025c08b021a111c21f81070096175409e410780ea097497290be818f022c0868051015e01dc092404b809604ba03bc01300a2022c0868076817b01bc04580bd0316041c18c40bd81160144086805b291e004c001807702490146932808b021a010413c802500260144025835700d2174c09b8b9702a205540fc8309018e02f42e040c7818e4b9431990552171055671e8eab0332089c0368f9882a301a401040518082022c083805102a905362148f8a820b03d49d14017802e04120a4c0171aa9030600b80c0828f005c20040c7802e031a03ec01700f9021e00b80868287005c4bf413b802e14e209bc0170de104ce00b8c908263005c1bc412f802e20b2093c0171035048600b87d0823f177410b411b8b36049208ac7130bc50416389882682074f541a5834306a239aa065c039019641bc3cb86e50ff63e52080cf65298a3e5a00cc3590032092c05f90a70d3e0f5a00cc359009e062c47480190ae903ee01780ec81f30584012801305aa05e404582bf239d03c64f383d517f102b600986cd015a2432077c24311d6296a076cfb913c503ae086808a81c3177409840dd8cb211ca06ac4130249034e009950b20d50336303803d0b92004c00594a08123092c853407ba4ca01a2036c521031101a600985e680a3410c017c0130015008e37181268043410c0098015004201c408e806c804300fc932802100b2094c128824b002a005c017885100a205c4011405180262b9c02880dd2259014600982d115cd00be129803f24ca01641258017052a021c32480ed00a2008e12982da8043008c2e082510042016c333807b0599008e12580910a421804009825114b624b49488023005e01a40f7868504d209cc0ea82cc8123092c00a801312c2429c220828b24ca098ca5b8091005e0dca048c0350026005407581fe802b092c06680d501a600bc948820d0416182427284f3002a0aac932837306222464048835719e62992069c0d5019a4994129824b01a61c3425081e3041e007410182da81a712fc12580cd01aa094400980d32516410c0c88a5f120213ba06ac0d5002a54b493284e681ab0334932824b14b606541c28120819b033420880d481b7144c0df40d5a086033400b85d310ae194413883b9007e2352066d265191e0242064c61903ae068c6c340c59d563e647ca81b91c79030641587e481670eb427482b301810186146904f242202ca02ec23924b1006600981db0031016e037805b0492020202dc66f0316146407a825500b6005c97282b511c5016e28c80f5031619bc12a80170e1e016c14991d30b96010c471405b8cde005c31381b080af04dc099898c80ab005c08d8104806b280c1ea8124803704b4162401380c2015c01a802501f2004ca6b851f04de03343034013818a032400d8055006a009402b936525e2016c13780130316036c4958297126201741a789dd0391006e01a802500ae4d94978805b04de006c009818b02f6035406d805d06723f0c595933b01f5036e097871a81ab015c137872e80ab03244e28035004a015c9b292f100b6004c0c580550ad1018603080c504de181a030c01300c2031413780d500690316100801280af015c013860680af03e42e480350b4e009c012801705e2036c07881d1012a015c1d980df0a7242e432584b325660404062860125d1015e01a802701b602540e880f90026062ca6d8025002e013c40f811300ae084c403905312ca116a06dc0f900ba004c0c58423006a038406d833100af0b3c02b40e1806a03e42e482f1004a0bd4a8a81d92506461c08040db81f2005c40380350b4e1d6c00d802500260cec58a805708fe50c425c83f917550356081921880bb00d402e91ed0ab602c4073814280bb03e42e482f10026062c8d294db0846006c01a8025002e033494c80ef25e2091c02e894300fa4e14853849f08b60cec08040cd8b0e213c9f094f88037007400d80170802004a02dc017240208b43a34035806a0384009805b081603e401a85af0eb6009c0da818b02f623d40668979193e073418e82f1284e06341238d18819b03e42d7801303160c748d240c984a6004a030c16b23c9016e01a802701f2))) (q (q (ReplayFast.packedGroup 6 0x1ae001801312023a3c12892d70b8100260018013004a027404b885d00121af435884ef0ba632a474791ed28420bca004c013003e009404e84410006410c0358025013221a40b383a10142002424d808313dd02668478275064e00a204bc0130d9e4e6c4808095800613ba042c003138501be0018a1280d712c4035885d0e363264042406b80de01ac3bd406f800612c442e8961010a004c11d884b22ca1574277406b89620bfc223400f867e01ac001885d031623ac007406b80721dec62a835110750146009801e807301447b280190202004c00f8ead0e3600e4015806e8073025471f80511eca00e400c8f971d223e341ee87970f7a040442e8643219201ac03040959d5a1c6c00c8f9700a23d94a62817b0026007c037c50d00963742035cf6f01ba3e12028d2651f2e217438d8ead0026007c7c680510fda37440098353000607cc277817b005601a651a801c80c3046442e871b04aa0ba409c401d84720072029c003208500ce01e8013004a17ca014c0030ba5008e0018b96803f3e2c001806f1c7a008c7b184290052007c19f8f9511f23aac06282672ade08840cc81b51eaa01140198f83097603dc04e8ca9059100ce06190b1029205e46544029803e018c0118e3d003200ac7558f631f1610a419f861d1e8643241ae401f9f16000c00f80231ec638f4037842902f623ac7558f9500560d44026861d0cd63d0a00fceab00463d8c71e8f8b085200647ca92df06a208840cc80c52ade3d5400f81b505fa03bc65482c08047008c71e80031d5649947ca80211f1600a401792651d5604ac7ca92751a42102c7c1927701763d0c399806d008d00be93280528047000c9328f951c7a018c1ab8f8b1d560084011802998b23e62011cf951f163db40118f8308b2112c3be8003005228342a58a0a8053000c1ef83d51839008e290843912b9007e7558e3d1ec6007c5b082672ade1e4c1108199036a1c7c7aa818b030a01147ca8f090d42196431a92e5049a091c60993b50125007e71e814d1ec50066001806e802300cc01b8d90800b05042744003800a007c034805b24ca000c00c400b80160b2a002c00500d600fc017886311d603d430385c90046004401483ad00ce018402d954129b6108c0568377090a03cc243843f012a006c446812480c33a440928cb30c36110c9c08455025100a6017886300d600fc011801100520184117805b27023a440924061805e218c002806b007e181c01180110052172407a954129b63f0c054845d033500a600980bf0229004630385c9002202fca4e4011840a008c30385c90052337c008920901ea008c04b81e50f0a1fc49988005001201ac01f847108da049406c861b01e22e3c307877300c2467c5f9402380d600fc011807f802628da035c02f11d644c430385c90275008e017803d0046218c04c8005004701ac034802f02f203e403f80f50016052490281cb004628942ab4055802e0152056c1ef25c9019603291ce812f112404b89d280e3012c03840978f92007c4e14095850a26141e88a5280ab004c02a94b7024e31c2035c56700d1015600b8013110219fc3408263028601aa00bc055002e02bc315926280d7049c82140558c4618a402a806b0242174a02ac6a903dd005e31580b30c4618a40358055002d023e068868c802f004c00b40498e320122040c013112d01ee0098cb680bb061402e406180260b1a024c1fd13e9010e00987c680333a44158400b8032002c2b3806e80170064005805b24ca000c037400b80320d6c00c805b00162174748808f003e1972005c01900b6010c96e823b04724a9486d803b06b23a4422e800b195e1dec64283050a5e01243c8871d06460e8c158400b811e002c32e404f83ae01ec0644043867e00668218005810200140858067003203d4034818b00b608bca9a926511d6218c30380b10086095430380b1031604340098e91009e4e04536870918c655dc1328e8f0dba12aa027c013146e0492002c00500331c4c05f864c800b0334002808101ea004c087901d22b22f3c07480e5028e013c5af85572562025404b90b103b61a7c2e2801900261c544e283e31d22153c0308f52812f34bc40a833b09da0c5204ac2e12606205412040058c0e17240028bcf0771001604a86070b92020407b88d726f241b442392a3233a14040da840b086a0d940a3804708b205ec05b871b00261d9c05e8e37000a1ccc8798ee91dc21fcc6a340958c0e172407a85d9002603dc04a8255031603ec0b688d7028e473c805834902060d1405b81b50442055a04ac6070b92020404a810f203a2f3c07280df077616340568c4725ca4df46594095848e0d94040c0c7019e044c43e80d3012e020408b8145012a181c07189d50b92038c0099245027653e479b86732099025e06980cf10fa045c06380e10e26025c073805b0d3e035cabe911081cf033c0d6811681c3155c069c18f019f01a40c5804b019e02fc2ab40cf82220394a8a847f049608bc303837729f1031e073811300960442059c03507a60492055c251019d028e6648e3a810b32d4130407d805a047200ec20b041a007463f407b855607ac0d440658096075200fc0d30017019403485c900160cfc00f805f00f6499402d8003010901ee2e4807d016e004c07b85e71f1638dc932805b267e3d74748847480cb01ec00585c90d32) (ReplayFast.packedGroup 5 0x4634a49802302f64994015800303a60182008d26500560084009803f002e05ec5af921902b200f402c8005050649940eb819f03d2079c0d0819d0292021c0018067024604f4098801b01b6010400f8061182a00440448b4b1b8500460088f7b1ee2029c7194041810a06047028028807b00141de4017807e05ec0098021008e0e9c0268943002e02140ed80ff0045005e5af8013002e090c92c4017800a076c00b403784a2090c8bc802326ce330403040218042016400c802b011600d60bc8013007a021c025806503ce0174018c13f004500a616f924300ad00860bd8a2d0019005e90c83bc802b001404a400d803200aa005c063012d002623e8075256653b495d859125b6473a002c0050096004c0184005836a005c00280130156002c00a800915ae00343f6801f049a090c0828051067e024c01a821d15a9002e00a8005002e06d40054015801a00da004c00d0fda48b400f800924ca48bc32d824d138a01e4030802a8013499400687ed1d1e48b400f8005002e06d4917865b138a4b5c42e4005801a005c00987ed1d1e007c029833f15aa3094010800515ae13f410e8679006900160048013001a1fb4747922d036a00a400a865b000a4e3a00ac06f001300340da8013003e3094010800915aa014c19f87ed0d26196402a801522aa2b5a01bc7ed245a007c917865b00dd0036006801780262402006c09d036a004c02d800d015602740da801300b6003456a801f245e3a3c31a92e50816239c00b81c7006e019c01581e70545005e74781b525ca239c31a8cc115aa007c6ca801700820444a9d8437013e2b5a020c05b036a0b2c126824304b600ac3c08096802f330402d81b501ee020c165824d0486096c03b802b0b32025a006cad5003e48bc01280170d86011400683f7006a109405c804115ae0d44065861d2911010604d80fd0082371a04fd2ff1d4502765cf922d266a053a01ace99038e36f2010c11b0069003600682448007000c01040578006015a01ac0030069025e001809e811b000c33d407180062a0a028c0031c0500de009801f1b92365401b92771b7a01446e083dd0f361d4c1e18013036a240465480450582023416440518082371c21c9529034901060208dc90996372a020c43b001a03546e4400d80a2000c2c980410032025c038809d01420e646e88c4d023e0d4c32880ed1b8e00341ab8dc281430e640208dc9012f4a8c04b409d991e0102038c019042d010604e8041012e24741ca837f1eea01c4945409d87320e546e540978006025c5cb4099844e00e2035c1f31b15012604a8009000601240018013003e025c3f6806b0c2602d204bc04b0e35)) (q (ReplayFast.packedGroup 4 0x474d400d80023b92005c0011d09002674f80018002003401840018012003400792650046011c110801301460004005400f80120fbc0074009801e014c008833f000a000400a93c52ade022c2058009004a18d404889048023004c02d900b000a00045eb81530ea21e6402d800d004601fc00a938b014a00441108e3a802b00340118e2f04423d1a008c00d004602941108e2f06a238da007c00d0e36008a006c04b001a003c0088015067e004c93280230002007c5c581f305a6362a00ac00d07de003a008c00300d9003e011885d001a003c025833f002649940118001003e315404c806a801f012c006803f0026008c187929b0092139451a8211041a091c475400d80a6004c00f833f000a0004006956f0a1a4f1400480af085203ac6c5400d8096008c0298013003e143c00280010076054c3a88799001a016c7b0833f03e63702006c03b001e1dec7488304801338dc20e801307522acc15080091ef900060068021002a004400b80230026076c0bd942f009a048c00d885d000204b4017808f00a500be34588b7049633048c6401b802601a2000c01303b6217400d812d0f9e09b400081ef1981004600280110042023404a4017803205ec015803700290046008817b24ca0e9c121810900850046017817b002e4994008802b0dbe) (q (ReplayFast.packedGroup 3 0xc025807c80070c2c18480230002009c0ed82e9055a020403d8243049a094402c804f10ba1814a9d8cc125ca04cc0bb80c1000e00ac0e2800c8003003c1258063010a0cfc013801f0cb2000400880150a06000c01d801708520c143c9871f03ca1e1c3ac8009005616f4005400982b2416400991030011003e031800f004e016402f8087004a007c00085dd012e00ac01a81230046075c00d802f00c1003e0318023010a00840258027003e000400785dd006601c2010c085004e297c141801f000200a42ee8787012e1d640158159002500060008ea8802f000474e401580023a92009c00102fd00460008e06801f) (ReplayFast.packedGroup 2 0x1404a80530032000412680070046000c00091790e961c6a003c02300060004156825122f218d401c885d0c2e0074015400380060004016808a8007009c0eb800103b60ba4156807b0006008c121824d04a20164027885d198205dc01580790bda365c03940038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30691 : (runProg 6 (evenMask 217) (s30691,get4 s30691 0) p30691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h72 h76 h82 h88 h90 h92 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u76 (R u68 Z599 68) 76) 92)
  have u74 := (R u92 (R u76 (R u68 Z605 68) 76) 92)
  have u80 := (R u92 (R u76 (R u68 Z608 68) 76) 92)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7761 u108 108),(R u1 Z3 1)⟩,⟨Z1260,(R Z4883 u72 72),Z1260,Z1260⟩,⟨Z2130,Z5772,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R Z7029 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1499,Z5190,Z1499,Z1499⟩,⟨Z2328,(R Z6128 u74 74),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7170 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨Z1734,(R Z5330 u90 90),Z1734,Z1734⟩,⟨Z2541,(R (R Z6388 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),(R Z4752 u72 72),(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R u40 Z1928 40),(R Z5539 u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2727 113),(R Z6686 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R (R Z7554 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3986 u72 72),(R Z7834 u108 108),(R u65 Z27 65)⟩,⟨Z1305,Z5071,Z1305,Z1305⟩,⟨Z2147,(R Z5806 u102 102),Z2147,Z2147⟩,⟨Z2991,(R (R Z7063 u74 74) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4252,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1515,Z5219,Z1515,Z1515⟩,⟨Z2358,(R Z6176 u82 82),Z2358,Z2358⟩,⟨Z3200,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z5374,Z1787,Z1787⟩,⟨(R u113 Z2575 113),(R Z6430 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R (R Z7400 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z1053,(R Z4781 u72 72),Z1053,Z1053⟩,⟨Z1944,(R Z5563 u90 90),Z1944,Z1944⟩,⟨Z2776,(R (R Z6912 u82 82) u108 108),Z2776,Z2776⟩,⟨Z3645,Z7588,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1393 u75 75),(R Z5112 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5872,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u63 Z3025 63),(R Z7096 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4310,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1547 u90 90),Z5262,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2399 u102 102),Z6256,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3221,(R Z7244 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4584,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1819 40),Z5398,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2636 113),Z6536,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R (R Z7498 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z1086,(R (R Z4819 u72 72) u90 90),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5653,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z2815 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,(R Z7692 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4138,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1470,(R Z5148 u102 102),Z1470,Z1470⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R Z3094 u28 28),(R Z7133 u74 74),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4402 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5289,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2525 113),Z6348,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z925,Z4644,Z925,Z925⟩,⟨Z1873,Z5471,Z1873,Z1873⟩,⟨Z2685,(R Z6612 u108 108),Z2685,Z2685⟩,⟨Z3525,(R (R Z7528 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1142,(R Z4863 u72 72),Z1142,Z1142⟩,⟨Z2083,(R Z5720 u102 102),Z2083,Z2083⟩,⟨Z2896,Z6993,Z2896,Z2896⟩,⟨Z3813,(R Z7725 u108 108),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7765,(R u1 Z9 1)⟩,⟨Z1280,(R Z4889 u72 72),Z1280,Z1280⟩,⟨Z2135,(R Z5791 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z267,Z4204,Z267,Z267⟩,⟨Z1503,Z5195,Z1503,Z1503⟩,⟨Z2342,(R Z6138 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7177 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,Z4470,Z706,Z706⟩,⟨Z1752,(R Z5334 u90 90),Z1752,Z1752⟩,⟨(R u49 Z2545 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4759 u72 72) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1932,(R Z5545 u90 90),Z1932,Z1932⟩,⟨(R u113 Z2738 113),Z6712,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3998 u72 72),(R Z7843 u108 108),(R u65 Z31 65)⟩,⟨(R Z1310 u28 28),Z5077,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2151,(R Z5814 u102 102),Z2151,Z2151⟩,⟨Z3002,(R Z7072 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z4266,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1519,(R (R Z5226 u90 90) u102 102),Z1519,Z1519⟩,⟨(R u48 Z2362 48),(R Z6192 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3209,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4524,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,Z5380,Z1797,Z1797⟩,⟨(R u49 Z2598 49),Z6442,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,(R (R Z7408 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨Z1069,(R Z4789 u72 72),Z1069,Z1069⟩,⟨Z1989,(R Z5571 u90 90),Z1989,Z1989⟩,⟨Z2788,(R (R Z6918 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3661,(R Z7600 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4038 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1429 92),Z5127,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2189,(R Z6036 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R (R Z7102 u74 74) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4370 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1551 u90 90),Z5267,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6292,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,(R Z7248 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4598 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1824 40),Z5415,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2664,Z6548,Z2664,Z2664⟩,⟨Z3488,(R (R Z7513 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1096,(R (R Z4829 u72 72) u102 102),Z1096,Z1096⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5661,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z2840 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,Z7697,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4146,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,(R Z5158 u102 102),Z1480,Z1480⟩,⟨Z2250,Z6094,Z2250,Z2250⟩,⟨(R u92 Z3106 92),(R (R Z7140 u74 74) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4420 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u92 Z1645 92),Z5297,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2529 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z943,Z4664,Z943,Z943⟩,⟨Z1893,(R Z5510 u90 90),Z1893,Z1893⟩,⟨Z2691,Z6626,Z2691,Z2691⟩,⟨Z3560,(R (R Z7535 u24 24) u88 88),Z3560,Z3560⟩⟩,⟨⟨Z1168,(R (R Z4868 u72 72) u102 102),Z1168,Z1168⟩,⟨Z2107,Z5737,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),Z6999,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3830,Z7733,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z7774,(R u65 Z19 65)⟩,⟨(R Z1286 u90 90),(R Z4897 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2139,(R Z5796 u102 102),Z2139,Z2139⟩,⟨Z2977,(R (R Z7047 u74 74) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z273,(R Z4218 u102 102),Z273,Z273⟩,⟨Z1507,Z5201,Z1507,Z1507⟩,⟨Z2347,(R (R Z6150 u74 74) u108 108),Z2347,Z2347⟩,⟨Z3175,(R Z7192 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4484,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1761 u102 102),Z5352,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2549 49),Z6408,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z7343,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1031,(R (R Z4770 u72 72) u90 90),Z1031,Z1031⟩,⟨(R u40 Z1936 40),(R (R Z5551 u90 90) u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2745 113),(R Z6893 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R (R Z7562 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u72 72),Z7852,(R u1 Z40 1)⟩,⟨Z1356,(R Z5088 u90 90),Z1356,Z1356⟩,⟨Z2155,Z5820,Z2155,Z2155⟩,⟨Z3012,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),(R Z4278 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1530,(R Z5232 u90 90),Z1530,Z1530⟩,⟨Z2380,(R Z6212 u82 82),Z2380,Z2380⟩,⟨Z3213,(R Z7217 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z760 15),Z4550,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5384 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6496,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7451,Z3412,Z3412⟩⟩,⟨⟨Z1074,(R Z4796 u72 72),Z1074,Z1074⟩,⟨Z2022,Z5607,Z2022,Z2022⟩,⟨Z2797,Z6935,Z2797,Z2797⟩,⟨Z3697,Z7608,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4046 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5136,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R Z2212 u47 47),Z6050,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3061 127),(R Z7119 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,(R Z4378 u90 90),Z484,Z484⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6310,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3229,(R Z7255 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z882,(R Z4610 u102 102),Z882,Z882⟩,⟨Z1832,(R Z5424 u90 90),Z1832,Z1832⟩,⟨Z2668,Z6566,Z2668,Z2668⟩,⟨Z3495,(R (R Z7518 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1122,(R Z4848 u72 72),Z1122,Z1122⟩,⟨(R u40 Z2043 40),(R Z5675 u102 102),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z2849 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3767,Z7704,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1490,(R Z5163 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2259 48),(R (R Z6104 u74 74) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u92 Z3115 92),(R Z7150 u74 74),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4432,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5304,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z7291 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z964,Z4684,Z964,Z964⟩,⟨(R Z1918 u102 102),(R Z5522 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2696,Z6660,Z2696,Z2696⟩,⟨Z3577,(R (R Z7540 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨(R Z1177 u88 88),(R (R Z4873 u72 72) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2113,(R Z5755 u102 102),Z2113,Z2113⟩,⟨(R u49 Z2920 49),Z7010,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,Z7744,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u72 72),(R Z7808 u108 108),(R u65 Z23 65)⟩,⟨Z1295,Z5062,Z1295,Z1295⟩,⟨Z2143,(R Z5801 u102 102),Z2143,Z2143⟩,⟨Z2986,(R (R Z7052 u74 74) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4242,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1511,Z5207,Z1511,Z1511⟩,⟨(R u48 Z2351 48),(R Z6162 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3196,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z726 15),Z4502,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z5364 u102 102),Z1782,Z1782⟩,⟨(R u113 Z2569 113),Z6418,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u112 112),Z7352,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z1046,(R (R Z4775 u72 72) u102 102),Z1046,Z1046⟩,⟨(R u40 Z1940 40),(R (R Z5557 u90 90) u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2768,(R Z6907 u82 82),Z2768,Z2768⟩,⟨Z3639,(R (R Z7566 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4014 u72 72) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1369 92),(R Z5105 u90 90),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2170,Z5836,Z2170,Z2170⟩,⟨(R Z3016 u90 90),(R (R (R Z7091 u24 24) u74 74) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1540,Z5247,Z1540,Z1540⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6238 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3217,(R Z7224 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4564,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1814,(R Z5389 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6516 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R (R Z7490 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z1082,(R (R Z4804 u72 72) u102 102),Z1082,Z1082⟩,⟨(R Z2028 u104 104),(R Z5618 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2803 u102 102),(R Z6941 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3719,Z7631,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4126,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1452,Z5141,Z1452,Z1452⟩,⟨(R (R Z2237 u75 75) u108 108),Z6064,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3071,(R Z7127 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4392 u90 90),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5282 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6332 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z7263 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z917,(R Z4620 u102 102),Z917,Z917⟩,⟨(R u68 Z1854 68),Z5447,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z6596,Z2679,Z2679⟩,⟨Z3510,(R (R Z7522 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z1127 u82 82),(R Z4858 u72 72),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5708 u102 102),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2859,Z6986,Z2859,Z2859⟩,⟨Z3794,(R Z7718 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,Z5176,Z1494,Z1494⟩,⟨(R Z2319 u47 47),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3127 63),(R (R Z7163 u74 74) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z683,Z4450,Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z969,Z4724,Z969,Z969⟩,⟨Z1923,(R Z5531 u90 90),Z1923,Z1923⟩,⟨Z2700,(R Z6676 u108 108),Z2700,Z2700⟩,⟨Z3591,(R (R Z7544 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z1235,(R Z4877 u72 72),Z1235,Z1235⟩,⟨Z2121,(R Z5760 u102 102),Z2121,Z2121⟩,⟨Z2935,Z7023,Z2935,Z2935⟩,⟨Z3860,Z7757,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7762 u108 108),(R u1 Z4 1)⟩,⟨Z1273,(R Z4886 u72 72),Z1273,Z1273⟩,⟨Z2131,Z5777,Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z7032,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,Z4188,Z261,Z261⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨Z2329,(R Z6130 u74 74),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z7171 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4464,Z694,Z694⟩,⟨Z1735,(R (R Z5331 u90 90) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2542 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R (R Z4754 u72 72) u90 90),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z1929,(R Z5541 u90 90),Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z6688 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R (R Z7555 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u72 72),(R Z7836 u108 108),(R u65 Z28 65)⟩,⟨Z1306,Z5072,Z1306,Z1306⟩,⟨Z2148,(R Z5808 u102 102),Z2148,Z2148⟩,⟨Z2992,(R Z7064 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z4258 u90 90),Z300,Z300⟩,⟨Z1516,(R Z5223 u90 90),Z1516,Z1516⟩,⟨(R u48 Z2359 48),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3201,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4516,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,Z5375,Z1788,Z1788⟩,⟨(R Z2593 u82 82),(R Z6432 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3325,(R (R Z7401 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1057,(R Z4782 u72 72),Z1057,Z1057⟩,⟨Z1977,(R Z5566 u90 90),Z1977,Z1977⟩,⟨Z2778,(R Z6914 u82 82),Z2778,Z2778⟩,⟨Z3647,Z7591,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4026 u72 72),Z88,Z88⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z5114 u90 90),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5886 u82 82),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u63 Z3037 63),(R Z7097 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4334 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1548 u90 90),Z5263,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6260,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3222,(R Z7245 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4590 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1820,Z5400,Z1820,Z1820⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3460,(R (R Z7499 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1093,(R (R Z4823 u72 72) u90 90),Z1093,Z1093⟩,⟨(R u40 Z2036 40),(R Z5654 u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z2823 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3756,Z7693,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4140,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1471,Z5150,Z1471,Z1471⟩,⟨Z2245,(R Z6082 u108 108),Z2245,Z2245⟩,⟨(R Z3096 u28 28),(R Z7134 u74 74),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4410 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u28 28),Z5292,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2526 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7282 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z926,Z4648,Z926,Z926⟩,⟨Z1885,(R Z5473 u102 102),Z1885,Z1885⟩,⟨Z2686,Z6616,Z2686,Z2686⟩,⟨Z3536,(R (R Z7529 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4865 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,(R Z5722 u102 102),Z2095,Z2095⟩,⟨(R Z2906 u104 104),Z6995,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3814,(R Z7726 u108 108),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z7766,(R u1 Z12 1)⟩,⟨(R Z1282 u90 90),(R Z4891 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R Z5793 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R (R Z7042 u74 74) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨Z1504,Z5196,Z1504,Z1504⟩,⟨Z2343,(R Z6140 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z7187 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,Z4476,Z707,Z707⟩,⟨Z1753,(R Z5335 u90 90),Z1753,Z1753⟩,⟨(R u49 Z2546 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7319 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u92 (R u68 Z1016 68) 92),(R Z4761 u72 72),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1933,(R Z5546 u90 90),Z1933,Z1933⟩,⟨(R u113 Z2739 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4000 u72 72),(R Z7844 u108 108),(R u65 Z32 65)⟩,⟨(R Z1311 u28 28),Z5078,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2152,(R Z5815 u102 102),Z2152,Z2152⟩,⟨Z3003,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4270,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1520,(R Z5228 u90 90),Z1520,Z1520⟩,⟨(R u48 Z2363 48),(R Z6196 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3210,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),Z4542,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,Z5381,Z1798,Z1798⟩,⟨(R u49 Z2606 49),Z6444,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,(R (R Z7409 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1070,(R (R Z4790 u72 72) u102 102),Z1070,Z1070⟩,⟨Z2015,Z5591,Z2015,Z2015⟩,⟨Z2790,Z6921,Z2790,Z2790⟩,⟨Z3663,Z7601,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4040 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5128,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z7104 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4372 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1552 u90 90),(R Z5268 u102 102),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6294 u24 24) u88 88),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3226,(R Z7249 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z875,(R Z4600 u102 102),Z875,Z875⟩,⟨Z1826,Z5417,Z1826,Z1826⟩,⟨Z2665,(R Z6552 u108 108),Z2665,Z2665⟩,⟨Z3489,(R (R Z7514 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1110,(R Z4837 u72 72),Z1110,Z1110⟩,⟨(R u40 Z2040 40),Z5662,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2841 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,Z7699,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4152,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1481,(R Z5159 u102 102),Z1481,Z1481⟩,⟨(R u48 Z2253 48),Z6096,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R Z7142 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5300,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z950,Z4668,Z950,Z950⟩,⟨Z1894,(R Z5514 u90 90),Z1894,Z1894⟩,⟨Z2692,Z6628,Z2692,Z2692⟩,⟨Z3563,(R (R Z7536 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z1171,(R (R Z4869 u72 72) u102 102),Z1171,Z1171⟩,⟨Z2108,Z5752,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),Z7001,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3835,Z7739,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7782 u108 108),(R u65 Z20 65)⟩,⟨Z1287,(R Z4901 u72 72),Z1287,Z1287⟩,⟨Z2140,(R Z5797 u102 102),Z2140,Z2140⟩,⟨Z2978,(R (R (R Z7048 u74 74) u82 82) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z281,Z4224,Z281,Z281⟩,⟨Z1508,Z5203,Z1508,Z1508⟩,⟨Z2348,(R (R Z6152 u74 74) u108 108),Z2348,Z2348⟩,⟨Z3177,(R Z7193 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4488,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1762,Z5356,Z1762,Z1762⟩,⟨(R u49 Z2550 49),Z6410,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7345,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1032,(R Z4772 u72 72),Z1032,Z1032⟩,⟨(R u40 Z1937 40),(R (R Z5552 u90 90) u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2753,(R Z6895 u74 74),Z2753,Z2753⟩,⟨Z3633,(R (R Z7563 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),(R Z5102 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2156,Z5821,Z2156,Z2156⟩,⟨(R Z3013 u90 90),(R (R (R Z7087 u24 24) u74 74) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4280 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1534,Z5236,Z1534,Z1534⟩,⟨Z2381,(R (R Z6216 u82 82) u108 108),Z2381,Z2381⟩,⟨Z3214,(R Z7218 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),(R Z4554 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R Z5385 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2622 113),Z6500,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z7459,Z3415,Z3415⟩⟩,⟨⟨Z1075,(R Z4797 u72 72),Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z5608 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2800 u102 102),Z6936,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3699,Z7622,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4048 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z5137,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R Z2214 u47 47),Z6052,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3062 127),(R Z7122 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4384 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6312,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3237 63),(R Z7256 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z887,(R Z4612 u102 102),Z887,Z887⟩,⟨(R u40 Z1835 40),(R Z5430 u90 90),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2670,Z6568,Z2670,Z2670⟩,⟨Z3496,(R (R Z7519 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z4850 u72 72) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5679 u102 102),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z2850 127),Z6962,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,Z7706,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1491,(R Z5164 u102 102),Z1491,Z1491⟩,⟨(R Z2266 u12 12),(R Z6108 u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3118 u108 108),(R (R Z7158 u74 74) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4434 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),(R Z7292 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z965,Z4688,Z965,Z965⟩,⟨(R Z1919 u102 102),(R (R Z5523 u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2697,Z6668,Z2697,Z2697⟩,⟨Z3578,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z4874 u72 72) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,(R Z5756 u102 102),Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z7011 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,Z7746,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u72 72),(R Z7809 u108 108),(R u65 Z24 65)⟩,⟨Z1296,(R Z5064 u102 102),Z1296,Z1296⟩,⟨Z2144,(R Z5802 u102 102),Z2144,Z2144⟩,⟨Z2988,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4244,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1512,(R Z5208 u90 90),Z1512,Z1512⟩,⟨(R u48 Z2352 48),(R Z6166 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3197,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4504,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z5366,Z1783,Z1783⟩,⟨(R u113 Z2570 113),Z6420,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z7357 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z1048,(R Z4776 u72 72),Z1048,Z1048⟩,⟨Z1941,(R (R Z5558 u90 90) u102 102),Z1941,Z1941⟩,⟨Z2769,(R Z6908 u82 82),Z2769,Z2769⟩,⟨Z3641,(R Z7583 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4016 u72 72) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1371 92),(R (R Z5106 u90 90) u102 102),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2179,Z5840,Z2179,Z2179⟩,⟨(R Z3017 u90 90),(R (R (R Z7092 u24 24) u74 74) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4304,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1541,(R Z5249 u102 102),Z1541,Z1541⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6240 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3218,(R Z7226 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4568,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1815,Z5390,Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6518,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z7491 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z1083,(R (R Z4816 u72 72) u90 90),Z1083,Z1083⟩,⟨Z2029,(R Z5620 u102 102),Z2029,Z2029⟩,⟨(R Z2804 u102 102),Z6943,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3725,Z7688,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4128,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1464,Z5145,Z1464,Z1464⟩,⟨(R (R Z2238 u75 75) u108 108),Z6068,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3085,(R Z7128 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R Z4394 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5283 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6334,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z7264 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z922,Z4628,Z922,Z922⟩,⟨(R u68 Z1860 68),Z5463,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z6600,Z2680,Z2680⟩,⟨Z3512,(R (R Z7523 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R Z4859 u72 72) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5716,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2860,(R Z6987 u108 108),Z2860,Z2860⟩,⟨Z3800,Z7722,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4180,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,Z5177,Z1495,Z1495⟩,⟨(R Z2321 u47 47),(R Z6118 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3128 63),(R (R Z7164 u74 74) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4452,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5327 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z970,Z4726,Z970,Z970⟩,⟨(R u40 Z1925 40),(R Z5532 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2706 49),(R Z6677 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R (R Z7545 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z1236,(R Z4880 u72 72),Z1236,Z1236⟩,⟨Z2122,Z5761,Z2122,Z2122⟩,⟨(R u113 Z2940 113),Z7025,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,Z7758,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,Z7763,(R u1 Z5 1)⟩,⟨Z1274,(R Z4887 u72 72),Z1274,Z1274⟩,⟨Z2133,(R Z5789 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z7034,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z262,Z4190,Z262,Z262⟩,⟨Z1501,Z5192,Z1501,Z1501⟩,⟨Z2330,(R Z6132 u74 74),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4466,Z695,Z695⟩,⟨Z1736,(R Z5332 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R Z4756 u72 72),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1930,(R (R Z5542 u90 90) u102 102),Z1930,Z1930⟩,⟨(R u113 Z2732 113),Z6700,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R (R Z7556 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u72 72) u90 90),Z7837,(R u65 Z29 65)⟩,⟨Z1307,(R Z5074 u90 90),Z1307,Z1307⟩,⟨Z2149,(R Z5809 u102 102),Z2149,Z2149⟩,⟨Z2994,(R Z7066 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z308 15),Z4262,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1517,(R Z5224 u90 90),Z1517,Z1517⟩,⟨(R u48 Z2360 48),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3203,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z748 79),(R Z4518 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5376,Z1789,Z1789⟩,⟨Z2594,Z6434,Z2594,Z2594⟩,⟨Z3326,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z1058,(R Z4783 u72 72),Z1058,Z1058⟩,⟨(R u40 Z1978 40),(R Z5567 u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2781,(R Z6915 u82 82),Z2781,Z2781⟩,⟨Z3649,Z7596,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4028 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1427 92),Z5116,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2187 u74 74),Z5914,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3045 127),(R Z7098 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4336 u102 102),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1549 u90 90),Z5265,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6272,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,(R Z7246 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,Z5401,Z1821,Z1821⟩,⟨Z2647,Z6540,Z2647,Z2647⟩,⟨Z3465,(R (R Z7500 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1094,(R (R Z4824 u72 72) u90 90),Z1094,Z1094⟩,⟨(R u40 Z2037 40),Z5656,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z2834 127),(R (R Z6951 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,Z7694,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4142,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1478,Z5156,Z1478,Z1478⟩,⟨(R u48 Z2247 48),(R Z6084 u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,(R Z7135 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),(R Z4412 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5295,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,Z4652,Z934,Z934⟩,⟨Z1886,(R Z5478 u102 102),Z1886,Z1886⟩,⟨Z2687,Z6622,Z2687,Z2687⟩,⟨Z3538,(R (R Z7530 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4866 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R Z5724 u102 102),Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R Z6996 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3816,Z7729,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7767,(R u1 Z15 1)⟩,⟨(R Z1283 u90 90),(R Z4892 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2137,(R Z5794 u102 102),Z2137,Z2137⟩,⟨Z2961,(R (R Z7043 u74 74) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z271,Z4208,Z271,Z271⟩,⟨Z1505,Z5198,Z1505,Z1505⟩,⟨Z2344,(R Z6146 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,(R Z4478 u102 102),Z717,Z717⟩,⟨(R Z1759 u102 102),(R Z5339 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2547 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7321,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1023,(R Z4765 u72 72),Z1023,Z1023⟩,⟨Z1934,(R Z5548 u90 90),Z1934,Z1934⟩,⟨(R u113 Z2743 113),(R Z6891 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4002 u72 72),(R Z7845 u108 108),(R u65 Z34 65)⟩,⟨Z1341,(R Z5079 u102 102),Z1341,Z1341⟩,⟨Z2153,(R Z5816 u102 102),Z2153,Z2153⟩,⟨Z3005,(R (R (R Z7084 u24 24) u74 74) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),Z4274,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1528,(R Z5229 u90 90),Z1528,Z1528⟩,⟨(R u48 Z2364 48),(R Z6200 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3211,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z755 79),Z4544,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R Z5382 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2608 49),Z6446,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,(R (R Z7410 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1071,(R Z4791 u72 72),Z1071,Z1071⟩,⟨Z2016,Z5598,Z2016,Z2016⟩,⟨Z2792,Z6928,Z2792,Z2792⟩,⟨Z3665,Z7604,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4042 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u92 (R u76 Z1437 76) 92),(R Z5129 u102 102),(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨Z2197,Z6044,Z2197,Z2197⟩,⟨(R u127 Z3056 127),(R Z7106 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4374 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5271,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6298,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3227,(R (R Z7252 u82 82) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z879,(R Z4602 u102 102),Z879,Z879⟩,⟨(R u40 Z1829 40),(R Z5419 u90 90),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2666,Z6562,Z2666,Z2666⟩,⟨Z3491,(R (R Z7516 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1111,(R Z4838 u72 72),Z1111,Z1111⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5663 u102 102),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z2846 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7700 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4154 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1482,(R Z5160 u102 102),Z1482,Z1482⟩,⟨(R u48 Z2254 48),Z6098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u92 Z3110 92),(R Z7144 u74 74),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4424,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u113 Z2531 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z7289 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z960,Z4672,Z960,Z960⟩,⟨Z1896,(R Z5520 u90 90),Z1896,Z1896⟩,⟨Z2694,(R Z6654 u108 108),Z2694,Z2694⟩,⟨Z3572,(R (R Z7537 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1174,(R (R Z4870 u72 72) u102 102),Z1174,Z1174⟩,⟨Z2110,(R Z5753 u102 102),Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7004 u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3842,Z7742,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7788 u108 108),(R u65 Z21 65)⟩,⟨Z1293,(R Z4902 u72 72),Z1293,Z1293⟩,⟨Z2141,(R Z5799 u102 102),Z2141,Z2141⟩,⟨Z2981,(R (R Z7050 u74 74) u82 82),Z2981,Z2981⟩⟩,⟨⟨Z290,Z4230,Z290,Z290⟩,⟨Z1509,Z5205,Z1509,Z1509⟩,⟨(R u48 Z2349 48),(R Z6154 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3194,(R (R Z7197 u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z721 u80 80),Z4492,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u102 102),Z5362,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2551 49),Z6412,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R Z7348 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1037,(R Z4773 u72 72),Z1037,Z1037⟩,⟨(R u40 Z1938 40),(R (R Z5554 u90 90) u102 102),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2755,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2755,Z2755⟩,⟨Z3635,(R (R Z7564 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4010 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),(R Z5103 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2167,Z5825,Z2167,Z2167⟩,⟨(R Z3014 u90 90),(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4284,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1535,(R Z5238 u102 102),Z1535,Z1535⟩,⟨Z2384,(R Z6228 u82 82),Z2384,Z2384⟩,⟨Z3215,(R Z7221 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4556 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1812,(R Z5387 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2623 113),Z6504,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z7481 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z1076,(R Z4798 u72 72),Z1076,Z1076⟩,⟨(R Z2025 u104 104),Z5611,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2801,Z6937,Z2801,Z2801⟩,⟨Z3701,(R Z7626 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R Z1442 u90 90) 92),Z5138,(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R (R Z7123 u74 74) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4386 u90 90) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5279 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6326,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7260 u82 82) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z888,(R Z4616 u102 102),Z888,Z888⟩,⟨Z1847,Z5436,Z1847,Z1847⟩,⟨Z2671,Z6580,Z2671,Z2671⟩,⟨Z3498,(R (R Z7520 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z4851 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5692,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z2852 127),Z6965,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7707 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1492,Z5172,Z1492,Z1492⟩,⟨Z2295,(R Z6110 u74 74),Z2295,Z2295⟩,⟨Z3124,(R Z7159 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4436 u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z966,Z4692,Z966,Z966⟩,⟨(R Z1920 u102 102),(R Z5525 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2698,Z6670,Z2698,Z2698⟩,⟨Z3579,(R (R Z7542 u24 24) u88 88),Z3579,Z3579⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z4875 u72 72) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,(R Z5758 u102 102),Z2116,Z2116⟩,⟨(R u49 Z2930 49),Z7012,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3854,(R Z7754 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u72 72),Z7813,(R u65 Z25 65)⟩,⟨Z1297,Z5066,Z1297,Z1297⟩,⟨Z2145,(R Z5804 u102 102),Z2145,Z2145⟩,⟨Z2989,(R Z7057 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4246,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1513,Z5211,Z1513,Z1513⟩,⟨Z2355,(R Z6168 u74 74),Z2355,Z2355⟩,⟨Z3198,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4508,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1784,Z5372,Z1784,Z1784⟩,⟨(R u113 Z2572 113),Z6426,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z7394,Z3318,Z3318⟩⟩,⟨⟨Z1051,(R Z4777 u72 72),Z1051,Z1051⟩,⟨Z1942,(R Z5559 u90 90),Z1942,Z1942⟩,⟨Z2773,(R Z6909 u82 82),Z2773,Z2773⟩,⟨Z3642,Z7584,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4018 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u92 Z1376 92),(R Z5108 u90 90),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2183 u108 108),Z5841,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4306,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1542,Z5252,Z1542,Z1542⟩,⟨(R Z2397 u112 112),Z6244,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3219,(R Z7238 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4572,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5394,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6530,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1084,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5622 u102 102),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R Z2805 u102 102),(R (R Z6946 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3729,Z7689,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4134 u90 90),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨(R (R Z2240 u75 75) u108 108),Z6070,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3092,(R Z7131 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),(R Z4396 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z5284 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6344,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z923,Z4638,Z923,Z923⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5464 u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,Z6608,Z2681,Z2681⟩,⟨Z3515,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z1129,(R Z4860 u72 72),Z1129,Z1129⟩,⟨(R u40 Z2049 40),(R Z5717 u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2871 40),Z6990,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3810,(R Z7723 u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4182,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨Z2326,(R Z6120 u74 74),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z7165 u74 74) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4458,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7311 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z974,Z4730,Z974,Z974⟩,⟨(R u40 Z1926 40),(R (R Z5533 u90 90) u102 102),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2707 49),(R Z6682 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z1248,(R Z4881 u72 72),Z1248,Z1248⟩,⟨Z2125,Z5768,Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R Z7027 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3864,(R Z7759 u108 108),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,Z7764,(R u1 Z8 1)⟩,⟨Z1277,(R Z4888 u72 72),Z1277,Z1277⟩,⟨Z2134,(R Z5790 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z263,(R Z4198 u90 90),Z263,Z263⟩,⟨Z1502,(R Z5194 u90 90),Z1502,Z1502⟩,⟨Z2339,(R Z6136 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7175 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4468,Z705,Z705⟩,⟨Z1737,(R Z5333 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7317 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u92 Z1005 92),(R Z4757 u72 72),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z1931,(R Z5543 u90 90),Z1931,Z1931⟩,⟨(R u113 Z2733 113),Z6710,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3996 u72 72) u90 90),Z7839,(R u65 Z30 65)⟩,⟨Z1308,Z5076,Z1308,Z1308⟩,⟨Z2150,(R Z5810 u102 102),Z2150,Z2150⟩,⟨Z2997,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z4264,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1518,(R Z5225 u90 90),Z1518,Z1518⟩,⟨(R u48 Z2361 48),(R Z6184 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3208,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z749 79),(R Z4520 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,Z5379,Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z6438,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z7407 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z1064,(R (R Z4785 u72 72) u90 90),Z1064,Z1064⟩,⟨(R u40 Z1983 40),(R Z5569 u90 90),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2783,(R Z6916 u82 82),Z2783,Z2783⟩,⟨Z3651,Z7597,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4032 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z5126,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6030 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3049 127),(R Z7101 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,Z4360,Z478,Z478⟩,⟨Z1550,Z5266,Z1550,Z1550⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6276 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R Z7247 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1823 40),Z5406,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2662,Z6546,Z2662,Z2662⟩,⟨Z3467,(R (R Z7512 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z1095,(R (R Z4825 u72 72) u90 90),Z1095,Z1095⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5660,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z2837 127),(R (R Z6953 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7696,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4144,Z194,Z194⟩,⟨Z1479,(R Z5157 u102 102),Z1479,Z1479⟩,⟨(R u48 Z2248 48),Z6086,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u92 Z3101 92),(R Z7136 u74 74),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4418 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5296,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2528 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,Z4656,Z935,Z935⟩,⟨Z1892,(R Z5509 u90 90),Z1892,Z1892⟩,⟨Z2690,Z6624,Z2690,Z2690⟩,⟨Z3553,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z1167,(R Z4867 u72 72),Z1167,Z1167⟩,⟨Z2105,Z5729,Z2105,Z2105⟩,⟨(R (R Z2908 u88 88) u104 104),Z6997,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3823,Z7731,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7768,(R u1 Z18 1)⟩,⟨(R Z1285 u90 90),(R Z4893 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2138,(R Z5795 u102 102),Z2138,Z2138⟩,⟨Z2965,(R (R Z7044 u74 74) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z272,Z4210,Z272,Z272⟩,⟨Z1506,(R Z5199 u102 102),Z1506,Z1506⟩,⟨Z2345,(R Z6148 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7191 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4480 u102 102),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1760 u102 102),Z5345,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2548 49),Z6406,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7331,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1025,(R Z4767 u72 72),Z1025,Z1025⟩,⟨(R u40 Z1935 40),(R Z5550 u90 90),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2744 113),(R Z6892 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R (R Z7561 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R Z4004 u72 72),Z7850,Z35⟩,⟨Z1355,Z5087,Z1355,Z1355⟩,⟨Z2154,Z5817,Z2154,Z2154⟩,⟨Z3008,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4276,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1529,(R Z5230 u90 90),Z1529,Z1529⟩,⟨Z2368,(R Z6204 u82 82),Z2368,Z2368⟩,⟨Z3212,(R Z7216 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4546,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1800,(R Z5383 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z7442,Z3397,Z3397⟩⟩,⟨⟨Z1072,(R Z4792 u72 72),Z1072,Z1072⟩,⟨Z2019,Z5602,Z2019,Z2019⟩,⟨Z2794,(R (R Z6932 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3668,Z7606,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4044 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u92 Z1438 92),Z5135,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2210 u47 47),(R (R Z6046 u24 24) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3057 127),(R Z7118 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4376 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5275,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6300,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3228,(R Z7254 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z881,(R Z4604 u102 102),Z881,Z881⟩,⟨(R u40 Z1830 40),(R Z5420 u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2667,Z6564,Z2667,Z2667⟩,⟨Z3493,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1112,(R Z4843 u72 72),Z1112,Z1112⟩,⟨(R u40 Z2042 40),Z5671,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z2847 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,Z7702,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4156 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1483,(R Z5162 u102 102),Z1483,Z1483⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨(R u92 Z3112 92),(R (R Z7147 u74 74) u108 108),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4426,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R Z7290 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z961,Z4676,Z961,Z961⟩,⟨Z1911,(R Z5521 u90 90),Z1911,Z1911⟩,⟨Z2695,(R Z6656 u108 108),Z2695,Z2695⟩,⟨Z3575,(R (R Z7538 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z4871 u72 72) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,(R Z5754 u102 102),Z2112,Z2112⟩,⟨Z2912,Z7007,Z2912,Z2912⟩,⟨Z3843,(R Z7743 u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7806,(R u65 Z22 65)⟩,⟨Z1294,(R Z4903 u72 72),Z1294,Z1294⟩,⟨Z2142,(R Z5800 u102 102),Z2142,Z2142⟩,⟨Z2984,(R (R Z7051 u74 74) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R Z294 u72 72),Z4234,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1510,Z5206,Z1510,Z1510⟩,⟨(R u48 Z2350 48),(R Z6158 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3195,(R Z7199 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4496,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6416,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),Z7349,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1038,(R Z4774 u72 72),Z1038,Z1038⟩,⟨(R u40 Z1939 40),(R (R Z5556 u90 90) u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2767,(R Z6906 u82 82),Z2767,Z2767⟩,⟨Z3637,(R (R Z7565 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1366 u28 28),(R Z5104 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2168,Z5835,Z2168,Z2168⟩,⟨(R Z3015 u90 90),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z406,Z4290,Z406,Z406⟩,⟨Z1536,Z5241,Z1536,Z1536⟩,⟨Z2393,(R Z6232 u82 82),Z2393,Z2393⟩,⟨Z3216,(R (R Z7222 u82 82) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z766 15),Z4560,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5388 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6512,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7486,Z3418,Z3418⟩⟩,⟨⟨Z1081,(R Z4802 u72 72),Z1081,Z1081⟩,⟨(R Z2027 u104 104),Z5615,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2802 u102 102),Z6940,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3703,Z7629,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4124,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1447,(R Z5139 u102 102),Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,(R Z7124 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4388 u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5280 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6330 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z7262 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z889,(R Z4618 u102 102),Z889,Z889⟩,⟨(R u68 Z1848 68),Z5443,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,(R Z6584 u108 108),Z2678,Z2678⟩,⟨Z3508,(R (R Z7521 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z4856 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u40 Z2046 40),Z5707,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2855,Z6983,Z2855,Z2855⟩,⟨Z3793,Z7708,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4168,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,Z5173,Z1493,Z1493⟩,⟨Z2300,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z7162 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,(R (R Z7307 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z967,Z4704,Z967,Z967⟩,⟨(R Z1922 u102 102),(R Z5529 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2699,Z6672,Z2699,Z2699⟩,⟨Z3589,(R (R Z7543 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z1181,(R Z4876 u72 72),Z1181,Z1181⟩,⟨Z2119,(R Z5759 u102 102),Z2119,Z2119⟩,⟨(R u49 Z2932 49),Z7014,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3858,Z7755,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u72 72),(R Z7833 u108 108),(R u65 Z26 65)⟩,⟨Z1298,Z5070,Z1298,Z1298⟩,⟨Z2146,(R Z5805 u102 102),Z2146,Z2146⟩,⟨Z2990,(R Z7058 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R Z298 u102 102),Z4250,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1514,Z5217,Z1514,Z1514⟩,⟨Z2356,(R Z6172 u82 82),Z2356,Z2356⟩,⟨Z3199,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4510,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R Z5373 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2573 113),Z6428,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R (R Z7398 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1052,(R Z4778 u72 72),Z1052,Z1052⟩,⟨Z1943,(R Z5560 u90 90),Z1943,Z1943⟩,⟨Z2774,(R Z6911 u82 82),Z2774,Z2774⟩,⟨Z3644,Z7587,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4020 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1382,(R Z5109 u90 90),Z1382,Z1382⟩,⟨(R (R Z2184 u74 74) u108 108),Z5846,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4308,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1546,Z5255,Z1546,Z1546⟩,⟨(R (R Z2398 u102 102) u112 112),Z6252,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3220,(R (R Z7243 u82 82) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4578,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨(R u113 Z2635 113),Z6532,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z7497 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1085,(R (R Z4818 u72 72) u90 90),Z1085,Z1085⟩,⟨(R u40 Z2034 40),(R Z5624 u102 102),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2814 63),(R (R Z6948 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,Z7691,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4136 u90 90),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1469,Z5147,Z1469,Z1469⟩,⟨(R u48 Z2243 48),Z6078,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3093 u28 28),(R (R Z7132 u74 74) u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4400 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5285,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2524 49),Z6346,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R Z7270 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z924,Z4640,Z924,Z924⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨Z2684,(R Z6610 u108 108),Z2684,Z2684⟩,⟨Z3517,(R (R Z7527 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1141,(R Z4861 u72 72),Z1141,Z1141⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5718 u102 102),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2886,Z6992,Z2886,Z2886⟩,⟨Z3811,(R Z7724 u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4184,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,Z5186,Z1497,Z1497⟩,⟨Z2327,(R Z6126 u74 74),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4460,Z690,Z690⟩,⟨Z1712,(R Z5329 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),Z4732,(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨(R u40 Z1927 40),(R Z5535 u90 90),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2719 49),(R Z6684 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R Z7553 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z1259,(R Z4882 u72 72),Z1259,Z1259⟩,⟨Z2128,Z5769,Z2128,Z2128⟩,⟨(R u113 Z2946 113),(R Z7028 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R Z7760 u108 108),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30691 ok30691)
